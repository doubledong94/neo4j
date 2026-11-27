/*
 * Copyright (c) "Neo4j"
 * Neo4j Sweden AB [https://neo4j.com]
 *
 * This file is part of Neo4j.
 *
 * Neo4j is free software: you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program.  If not, see <https://www.gnu.org/licenses/>.
 */
package org.neo4j.cypher.internal.runtime.interpreted.trace

import org.neo4j.cypher.internal.runtime.interpreted.pipes.StackActionRuntime
import org.neo4j.values.AnyValue
import org.neo4j.values.storable.TextValue
import org.neo4j.values.storable.Values

import java.io.BufferedWriter
import java.io.FileOutputStream
import java.io.OutputStreamWriter
import java.nio.charset.StandardCharsets

import scala.collection.mutable

/**
 * Optional, structured trace of the depth first search performed by a quantified path pattern.
 *
 * The trace is written as one JSON value per line (JSONL) and is meant to be replayed by an external
 * viewer. It is disabled unless the system property `neo4j.qpp.trace` is set, so the cost when it is
 * off is a single static boolean read on the hot path.
 *
 * Configuration:
 *  - `neo4j.qpp.trace`      file to write, or `1`/`true` for `/tmp/qpp-trace.jsonl`
 *  - `neo4j.qpp.trace.max`  maximum number of events per session (default 2,000,000)
 *
 * Lifecycle: every repeated pattern calls [[begin]] when its search starts. That opens the file
 * truncated and resets all tables, so each search overwrites the previous trace instead of silently
 * appending to (or being dropped by) a stale session. [[end]] writes a closing marker and closes
 * the file. A search that is killed before finishing leaves a trace without a closing marker, which
 * the viewer reports explicitly.
 *
 * Event grammar (arrays keep the file small; `i` is an intern id):
 *  `["begin", node]`
 *  `["descend", depth, node, stackDepth]`   + `["keytop", key]` when the stack is not empty
 *  `["prune",  depth, node, stackDepth, key]`
 *  `["pop",    depth]`
 *  `["goal",   depth, node]`
 *  `["end",    reason, events]`
 *  `["node",   i, id]`, `["key", i, text]`, `["meta", key, value]`
 */
object QppTrace {

  private val DefaultFile = "/tmp/qpp-trace.jsonl"

  private val configured: String =
    Option(System.getProperty("neo4j.qpp.trace")).orElse(Option(System.getenv("NEO4J_QPP_TRACE_FILE"))) match {
      case Some(v) => v
      case None    => ""
    }

  /** Fast path check: read once, never re-evaluated. */
  val enabled: Boolean =
    configured.nonEmpty && configured != "false" && configured != "0" && configured != "off"

  private val file: String =
    if (configured == "1" || configured == "true" || configured == "on") DefaultFile else configured

  private val maxEvents: Long = java.lang.Long.getLong("neo4j.qpp.trace.max", 2000000L)

  private var writer: BufferedWriter = _
  private var line: StringBuilder = new StringBuilder(128)
  private var events: Long = 0L
  private var truncated = false
  private var sessionOpen = false
  private var reportedError = false
  private var nodes: mutable.HashMap[String, Int] = mutable.HashMap.empty
  private var keys: mutable.HashMap[String, Int] = mutable.HashMap.empty

  private def reportError(e: Throwable): Unit = {
    if (!reportedError) {
      reportedError = true
      System.err.println("[qpp-trace] cannot write " + file + ": " + e.getMessage)
    }
  }

  private def openSession(): Unit = {
    try {
      if (writer != null) writer.close()
    } catch { case e: Throwable => reportError(e) }
    writer = null
    events = 0L
    truncated = false
    sessionOpen = true
    nodes = mutable.HashMap.empty
    keys = mutable.HashMap.empty
    try {
      writer = new BufferedWriter(
        new OutputStreamWriter(new FileOutputStream(file, false), StandardCharsets.UTF_8),
        1 << 16
      )
    } catch { case e: Throwable => reportError(e) }
  }

  private def flush(): Unit = {
    if (writer != null) {
      try writer.flush()
      catch { case e: Throwable => reportError(e) }
    }
  }

  private def writeLine(): Unit = {
    if (writer == null) return
    try {
      writer.write(line.toString)
      writer.write('\n')
      if (events % 8192 == 0) writer.flush()
    } catch { case e: Throwable => reportError(e) }
  }

  /** @return true if another event may be recorded. */
  private def reserve(): Boolean = {
    if (!sessionOpen || truncated) return false
    if (events >= maxEvents) {
      truncated = true
      closeWith("truncated")
      return false
    }
    events += 1
    true
  }

  private def closeWith(reason: String): Unit = {
    line.setLength(0)
    line.append("[\"end\",\"").append(reason).append("\",").append(events).append(']')
    writeLine()
    flush()
    try {
      if (writer != null) writer.close()
    } catch { case e: Throwable => reportError(e) }
    writer = null
    sessionOpen = false
  }

  private def nodeRef(id: String): Int =
    nodes.get(id) match {
      case Some(i) => i
      case None =>
        val i = nodes.size
        nodes.put(id, i)
        line.setLength(0)
        line.append("[\"node\",").append(i).append(',')
        escape(id)
        line.append(']')
        writeLine()
        i
    }

  private def keyRef(text: String): Int =
    keys.get(text) match {
      case Some(i) => i
      case None =>
        val i = keys.size
        keys.put(text, i)
        line.setLength(0)
        line.append("[\"key\",").append(i).append(',')
        escape(text)
        line.append(']')
        writeLine()
        i
    }

  private def escape(s: String): Unit = {
    line.append('"')
    var i = 0
    while (i < s.length) {
      val c = s.charAt(i)
      c match {
        case '"'          => line.append("\\\"")
        case '\\'         => line.append("\\\\")
        case '\n'         => line.append("\\n")
        case '\r'         => line.append("\\r")
        case '\t'         => line.append("\\t")
        case _ if c < ' ' => line.append('?')
        case _            => line.append(c)
      }
      i += 1
    }
    line.append('"')
  }

  private def textOf(value: AnyValue): String =
    value match {
      case t: TextValue    => t.stringValue()
      case Values.NO_VALUE => "<null>"
      case other           => String.valueOf(other)
    }

  /** Short description of the top of the first non empty stack, or null. */
  private def stackTop(stacks: Map[String, StackActionRuntime.StackValue]): String = {
    val it = stacks.valuesIterator
    while (it.hasNext) {
      val stack = it.next()
      if (stack.positive.nonEmpty) return textOf(stack.positive.head)
      if (stack.negative.nonEmpty) return "! " + textOf(stack.negative.head.getOrElse(Values.NO_VALUE))
    }
    null
  }

  /** Depth of the deepest stack, for callers that want to label a step with the stack it started from. */
  def depthOf(stacks: Map[String, StackActionRuntime.StackValue]): Int = stackDepth(stacks)

  private def stackDepth(stacks: Map[String, StackActionRuntime.StackValue]): Int = {
    var d = 0
    val it = stacks.valuesIterator
    while (it.hasNext) d = math.max(d, it.next().depth)
    d
  }

  // ---------------------------------------------------------------------------------------------
  // Recording API. Each method is a no-op (one branch) when tracing is disabled.
  // ---------------------------------------------------------------------------------------------

  def begin(startNodeId: String): Unit = {
    if (!enabled) return
    openSession()
    if (!reserve()) return
    line.setLength(0)
    line.append("[\"meta\",\"format\",2]")
    writeLine()
    if (!reserve()) return
    val n = nodeRef(startNodeId)
    line.setLength(0)
    line.append("[\"begin\",").append(n).append(']')
    writeLine()
  }

  def descend(
    depth: Int,
    nodeId: String,
    stacks: Map[String, StackActionRuntime.StackValue],
    stackDepthBefore: Int
  ): Unit = {
    if (!enabled || !reserve()) return
    val top = stackTop(stacks)
    val keyId = if (top == null) -1 else keyRef(top)
    val n = nodeRef(nodeId)
    val sd = stackDepth(stacks)
    line.setLength(0)
    line.append("[\"descend\",").append(depth).append(',').append(n).append(',')
      .append(sd).append(',').append(stackDepthBefore).append(']')
    writeLine()
    if (keyId >= 0 && reserve()) {
      line.setLength(0)
      line.append("[\"keytop\",").append(keyId).append(']')
      writeLine()
    }
  }

  def prune(depth: Int, nodeId: String, stacks: Map[String, StackActionRuntime.StackValue]): Unit = {
    if (!enabled || !reserve()) return
    val keyId = {
      val top = stackTop(stacks)
      if (top == null) -1 else keyRef(top)
    }
    val n = nodeRef(nodeId)
    val sd = stackDepth(stacks)
    line.setLength(0)
    line.append("[\"prune\",").append(depth).append(',').append(n).append(',')
      .append(sd).append(',').append(keyId).append(']')
    writeLine()
  }

  def pop(depth: Int): Unit = {
    if (!enabled || !reserve()) return
    line.setLength(0)
    line.append("[\"pop\",").append(depth).append(']')
    writeLine()
  }

  def goal(depth: Int, nodeId: String): Unit = {
    if (!enabled || !reserve()) return
    val n = nodeRef(nodeId)
    line.setLength(0)
    line.append("[\"goal\",").append(depth).append(',').append(n).append(']')
    writeLine()
  }

  def end(reason: String): Unit = {
    if (!enabled || !sessionOpen) return
    closeWith(reason)
  }
}
