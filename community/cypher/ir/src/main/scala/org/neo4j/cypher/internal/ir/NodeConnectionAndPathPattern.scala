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
package org.neo4j.cypher.internal.ir

import org.neo4j.cypher.internal.expressions.Expression
import org.neo4j.cypher.internal.expressions.LogicalVariable
import org.neo4j.cypher.internal.expressions.RelTypeName
import org.neo4j.cypher.internal.expressions.SemanticDirection
import org.neo4j.cypher.internal.expressions.ShortestPathsPatternPart
import org.neo4j.cypher.internal.expressions.StackAction
import org.neo4j.cypher.internal.expressions.VariableGrouping
import org.neo4j.cypher.internal.ir.ExhaustivePathPattern.NodeConnections
import org.neo4j.cypher.internal.macros.AssertMacros3
import org.neo4j.cypher.internal.util.NonEmptyList
import org.neo4j.cypher.internal.util.Repetition
import org.neo4j.cypher.internal.util.Rewritable
import org.neo4j.cypher.internal.util.UpperBound
import org.neo4j.util.Stringifier.backtick

sealed trait PathVariable {
  val variable: LogicalVariable
}

case class NodePathVariable(variable: LogicalVariable) extends PathVariable
case class RelationshipPathVariable(variable: LogicalVariable) extends PathVariable

/**
 * Part of a pattern that is connecting nodes (as in "connected components").
 * This is a generalisation of relationships.
 *
 * The implicit contract holds that
 *
 * boundaryNodes == (left, right)
 * boundaryNodesSet == Set(left, right)
 */
sealed trait NodeConnection {

  val left: LogicalVariable
  val right: LogicalVariable
  val nodes: Set[LogicalVariable]
  val relationships: Set[LogicalVariable]

  /**
   * The nodes connected by this node connection. That is, the outer-most nodes in this part of the pattern.
   */
  val boundaryNodes: (LogicalVariable, LogicalVariable)

  lazy val boundaryNodesSet: Set[LogicalVariable] = Set(left, right)

  def withLeft(left: LogicalVariable): NodeConnection
  def withRight(right: LogicalVariable): NodeConnection

  /**
   * All node/relationship/group variables along the path of this node connection, from left to right.
   */
  def pathVariables: Seq[PathVariable]

  /**
   * Same as [[pathVariables]], but as a Set and without PathVariable wrapper class
   */
  final lazy val coveredIds: Set[LogicalVariable] = pathVariables.map(_.variable).toSet

  def otherSide(node: LogicalVariable): LogicalVariable =
    if (node == left) {
      right
    } else if (node == right) {
      left
    } else {
      throw new IllegalArgumentException(
        s"Did not provide either side as an argument to otherSide. Rel: $this, argument: $node"
      )
    }

  /**
   * @return A Cypher representation of this node connection
   */
  def solvedString: String
}

/**
 * This is a node connection that is not restricted by a selector.
 */
sealed trait ExhaustiveNodeConnection extends NodeConnection {

  /**
   * @return same as solvedString, but omitting the left node of the node connection
   */
  def solvedStringSuffix: String

  override def withLeft(left: LogicalVariable): ExhaustiveNodeConnection
  override def withRight(right: LogicalVariable): ExhaustiveNodeConnection
}

object ExhaustiveNodeConnection {

  /**
   * A Cypher String from the given node connections forming a path pattern, left to right.
   */
  def solvedString(ncs: Seq[ExhaustiveNodeConnection]): String = {
    (ncs.head.solvedString +: ncs.tail.map(_.solvedStringSuffix)).mkString("")
  }
}

final case class PatternRelationship(
  variable: LogicalVariable,
  boundaryNodes: (LogicalVariable, LogicalVariable),
  dir: SemanticDirection,
  types: Seq[RelTypeName],
  length: PatternLength,
  stackAction: Option[StackAction] = None
) extends ExhaustiveNodeConnection {

  def directionRelativeTo(node: LogicalVariable): SemanticDirection = if (node == left) dir else dir.reversed

  override def pathVariables: Seq[PathVariable] =
    Seq(NodePathVariable(left), RelationshipPathVariable(variable), NodePathVariable(right))

  override val left: LogicalVariable = boundaryNodes._1
  override val right: LogicalVariable = boundaryNodes._2
  override val nodes: Set[LogicalVariable] = Set(left, right)
  override val relationships: Set[LogicalVariable] = Set(variable)
  val selfLoop: Boolean = left == right

  override def withLeft(left: LogicalVariable): PatternRelationship = copy(boundaryNodes = (left, right))

  override def withRight(right: LogicalVariable): PatternRelationship = copy(boundaryNodes = (left, right))

  /**
   * If the relationship is directed, the order of the nodes is determined by the direction.
   * If the relationship is undirected, the nodes are returned (left, right)
   */
  def inOrder: (LogicalVariable, LogicalVariable) = dir match {
    case SemanticDirection.INCOMING => (right, left)
    case _                          => (left, right)
  }

  override def toString: String = solvedString(withTypes = true)

  override def solvedString: String = solvedString(withTypes = false)

  def solvedString(withTypes: Boolean): String =
    s"(${backtick(boundaryNodes._1.name)})${solvedStringSuffix(withTypes)}"

  override def solvedStringSuffix: String = solvedStringSuffix(withTypes = false)

  private def solvedStringSuffix(withTypes: Boolean): String = {
    val lArrow = if (dir == SemanticDirection.INCOMING) "<" else ""
    val rArrow = if (dir == SemanticDirection.OUTGOING) ">" else ""
    val typesStr =
      if (!withTypes || types.isEmpty) {
        ""
      } else {
        types.map(_.asCanonicalStringVal).mkString(":", "|", "")
      }
    val lengthStr = length match {
      case SimplePatternLength              => ""
      case VarPatternLength(1, None)        => "*"
      case VarPatternLength(x, None)        => s"*$x.."
      case VarPatternLength(min, Some(max)) => s"*$min..$max"
    }
    s"$lArrow-[${backtick(variable.name)}$typesStr$lengthStr]-$rArrow(${backtick(boundaryNodes._2.name)})"
  }
}

sealed trait PatternLength {
  def isSimple: Boolean

  infix def intersect(patternLength: PatternLength): PatternLength
}

case object SimplePatternLength extends PatternLength {
  def isSimple = true

  override def intersect(patternLength: PatternLength): PatternLength = SimplePatternLength
}

final case class VarPatternLength(min: Int, max: Option[Int]) extends PatternLength {
  def isSimple = false

  override infix def intersect(patternLength: PatternLength): PatternLength = patternLength match {
    case VarPatternLength(otherMin, otherMax) =>
      val newMax = Seq(max, otherMax).flatten.reduceOption(_ min _)
      VarPatternLength(min.max(otherMin), newMax)
    case _ => throw new IllegalArgumentException("VarPatternLength may only be intersected with VarPatternLength")
  }
}

object VarPatternLength {
  def unlimited: VarPatternLength = VarPatternLength(1, None)

  def fixed(length: Int): VarPatternLength = VarPatternLength(length, Some(length))
}

/**
 * Describes the connection between two juxtaposed nodes - one inside of a [[QuantifiedPathPattern]]
 * and the other one outside.
 */
case class NodeBinding(inner: LogicalVariable, outer: LogicalVariable) {
  override def toString: String = s"(inner=$inner, outer=$outer)"
}

final case class QuantifiedPathPattern(
  leftBinding: NodeBinding,
  rightBinding: NodeBinding,
  patternRelationships: NonEmptyList[ExhaustiveNodeConnection],
  selections: Selections = Selections(),
  repetition: Repetition,
  nodeVariableGroupings: Set[VariableGrouping],
  relationshipVariableGroupings: Set[VariableGrouping]
) extends ExhaustiveNodeConnection {

  /**
   * All simple [[PatternRelationship]]s contained in this QPP, recursively descending into nested QPPs.
   */
  def allPatternRelationships: Seq[PatternRelationship] =
    patternRelationships.toIndexedSeq.flatMap {
      case pr: PatternRelationship    => Seq(pr)
      case qpp: QuantifiedPathPattern => qpp.allPatternRelationships
    }

  /**
   * All quantified path patterns contained in this pattern, recursively descending into nested ones.
   */
  def allQuantifiedPathPatterns: Set[QuantifiedPathPattern] =
    patternRelationships.iterator.flatMap {
      case qpp: QuantifiedPathPattern => Set(qpp) ++ qpp.allQuantifiedPathPatterns
      case _: PatternRelationship     => Set.empty
    }.toSet

  /**
   * The relationships traversed by one repetition of this pattern, with nested quantified path patterns
   * expanded according to their lower repetition bound (but at least once). Used for cardinality estimation,
   * where treating a nested repetition as a single relationship would underestimate the pattern considerably.
   * The total expansion is capped at [[QuantifiedPathPattern.MaxNestedRepetitionExpansion]] relationships; a
   * per-level cap would still grow multiplicatively for deeply nested patterns.
   */
  def relationshipsPerRepetition: Seq[PatternRelationship] =
    relationshipsPerRepetitionWithin(QuantifiedPathPattern.MaxNestedRepetitionExpansion)

  private def relationshipsPerRepetitionWithin(limit: Long): Seq[PatternRelationship] = {
    val relationships = Vector.newBuilder[PatternRelationship]
    var remaining = limit

    def collect(qpp: QuantifiedPathPattern): Unit = {
      val connections = qpp.patternRelationships.iterator
      while (remaining > 0 && connections.hasNext) {
        connections.next() match {
          case pr: PatternRelationship =>
            relationships += pr
            remaining -= 1
          case nested: QuantifiedPathPattern =>
            val repetitions =
              Math.max(1L, Math.min(nested.repetition.min, QuantifiedPathPattern.MaxNestedRepetitionExpansion))
            var i = 0L
            while (i < repetitions && remaining > 0) {
              collect(nested)
              i += 1
            }
        }
      }
    }

    collect(this)
    relationships.result()
  }

  /**
   * Lower bound of the number of relationships traversed by one repetition of this pattern, taking nested
   * quantified path patterns into account.
   */
  def minRelationshipsPerRepetition: Long =
    patternRelationships.toIndexedSeq.foldLeft(0L) { (acc, connection) =>
      val amount = connection match {
        case pr: PatternRelationship => pr.length match {
            case VarPatternLength(min, _) => min.toLong
            case _                        => 1L
          }
        case nested: QuantifiedPathPattern =>
          QuantifiedPathPattern.saturatingMultiply(nested.repetition.min, nested.minRelationshipsPerRepetition)
      }
      QuantifiedPathPattern.saturatingAdd(acc, amount)
    }

  /**
   * Upper bound of the number of relationships traversed by one repetition of this pattern, taking nested
   * quantified path patterns into account. `None` if the pattern can traverse an unbounded number of relationships.
   */
  def maxRelationshipsPerRepetition: Option[Long] =
    patternRelationships.toIndexedSeq.foldLeft(Option(0L)) { (acc, connection) =>
      val amount = connection match {
        case pr: PatternRelationship => pr.length match {
            case VarPatternLength(_, max) => max.map(_.toLong)
            case _                        => Some(1L)
          }
        case nested: QuantifiedPathPattern =>
          nested.repetition.max match {
            case UpperBound.Unlimited =>
              None
            case UpperBound.Limited(limit) =>
              nested.maxRelationshipsPerRepetition.map(QuantifiedPathPattern.saturatingMultiply(limit, _))
          }
      }
      for {
        accumulated <- acc
        connectionAmount <- amount
      } yield QuantifiedPathPattern.saturatingAdd(accumulated, connectionAmount)
    }

  // all pattern nodes are part of a relationship because a QPP has always at least one relationship and is linear in shape
  val patternNodes: Set[LogicalVariable] = patternRelationships.iterator.flatMap {
    case pr: PatternRelationship => pr.boundaryNodesSet
    // A nested QPP contributes all of its own pattern nodes plus its boundary nodes, which connect it to the enclosing pattern
    case qpp: QuantifiedPathPattern => qpp.patternNodes ++ qpp.boundaryNodesSet
  }.toSet

  /**
   * The node variables this pattern exposes to an enclosing pattern. For a plain relationship these are its boundary
   * nodes; for a nested QPP these are its boundary nodes and the node group variables it exposes, since an enclosing
   * pattern refers to the nested pattern through those group variables.
   */
  private val exposedNodeVariables: Set[LogicalVariable] = patternRelationships.iterator.flatMap {
    case pr: PatternRelationship    => pr.boundaryNodesSet
    case qpp: QuantifiedPathPattern => qpp.nodes
  }.toSet

  /**
   * The relationship variables this pattern exposes to an enclosing pattern. See [[exposedNodeVariables]].
   */
  private val exposedRelationshipVariables: Set[LogicalVariable] = patternRelationships.iterator.flatMap {
    case pr: PatternRelationship    => Set(pr.variable)
    case qpp: QuantifiedPathPattern => qpp.relationships ++ qpp.allPatternRelationships.map(_.variable)
  }.toSet

  // all variables are meant as singletons except those in the groupings
  AssertMacros3.checkOnlyWhenAssertionsAreEnabled(
    patternRelationships.head.left == leftBinding.inner,
    s"${leftBinding.inner} is not the left node of the first relationship ${patternRelationships.head.left}"
  )

  AssertMacros3.checkOnlyWhenAssertionsAreEnabled(
    patternRelationships.last.right == rightBinding.inner,
    s"${rightBinding.inner} is not the right node of the last relationship ${patternRelationships.last.right}"
  )

  AssertMacros3.checkOnlyWhenAssertionsAreEnabled(
    nodeVariableGroupings.forall(grouping => exposedNodeVariables.contains(grouping.singleton)),
    s"Not all singleton node variables ${nodeVariableGroupings.map(_.singleton)} were pattern nodes"
  )

  AssertMacros3.checkOnlyWhenAssertionsAreEnabled(
    relationshipVariableGroupings.forall(grouping =>
      exposedRelationshipVariables.contains(grouping.singleton)
    ),
    s"Not all singleton relationship variables ${relationshipVariableGroupings.map(_.singleton)} were relationship names"
  )

  override val left: LogicalVariable = leftBinding.outer
  override val right: LogicalVariable = rightBinding.outer
  override val nodes: Set[LogicalVariable] = Set(left, right) ++ nodeVariableGroupings.map(_.group)
  override val relationships: Set[LogicalVariable] = relationshipVariableGroupings.map(_.group)
  override val boundaryNodes: (LogicalVariable, LogicalVariable) = (left, right)
  val variableGroupings: Set[VariableGrouping] = nodeVariableGroupings ++ relationshipVariableGroupings
  val groupVariables: Set[LogicalVariable] = variableGroupings.map(_.group)

  override def withLeft(left: LogicalVariable): QuantifiedPathPattern =
    copy(leftBinding = leftBinding.copy(outer = left))

  override def withRight(right: LogicalVariable): QuantifiedPathPattern =
    copy(rightBinding = rightBinding.copy(outer = right))

  override def pathVariables: Seq[PathVariable] = {
    val lastRight = patternRelationships.last match {
      case pr: PatternRelationship    => pr.right
      case qpp: QuantifiedPathPattern => qpp.right
    }
    val rightTail: Seq[PathVariable] =
      VariableGrouping.singletonToGroup(nodeVariableGroupings, lastRight)
        .map(NodePathVariable.apply) ++: Seq(NodePathVariable(right))

    NodePathVariable(left) +: patternRelationships.iterator.foldRight(rightTail) {
      case (pr: PatternRelationship, acc) =>
        VariableGrouping.singletonToGroup(nodeVariableGroupings, pr.left)
          .map(NodePathVariable.apply) ++:
          VariableGrouping.singletonToGroup(relationshipVariableGroupings, pr.variable)
            .map(RelationshipPathVariable.apply) ++:
          acc
      case (nested: QuantifiedPathPattern, acc) =>
        // A nested QPP is represented in the enclosing pattern by its group variables. Map every variable it
        // exposes to the variable of the enclosing pattern, preserving the order of the nested pattern. Its first
        // and last path variables are the boundary nodes, which are plain nodes of the enclosing pattern and are
        // emitted by the surrounding connections (or by the right tail above).
        val nestedGroupVariables: Seq[PathVariable] =
          nested.pathVariables.drop(1).dropRight(1).flatMap {
            case NodePathVariable(variable) =>
              VariableGrouping.singletonToGroup(nodeVariableGroupings, variable).map(NodePathVariable.apply)
            case RelationshipPathVariable(variable) =>
              VariableGrouping.singletonToGroup(relationshipVariableGroupings, variable)
                .map(RelationshipPathVariable.apply)
          }
        nestedGroupVariables ++: acc
    }
  }

  override def toString: String =
    s"QPP($leftBinding, $rightBinding, $asQueryGraph, $repetition, $nodeVariableGroupings, $relationshipVariableGroupings)"

  override def solvedStringSuffix: String =
    s" (${ExhaustiveNodeConnection.solvedString(patternRelationships.toIndexedSeq)})${repetition.solvedString} (${backtick(rightBinding.outer.name)})"

  override def solvedString: String =
    s"(${backtick(leftBinding.outer.name)})$solvedStringSuffix"

  /**
   * Variables referenced by the keys of the stack actions of this pattern. The keys are evaluated once
   * per repetition on the inner row of the [[Repeat]], so variables from the enclosing scope have to be
   * made available as arguments of the inner plan.
   */
  val stackKeyDependencies: Set[LogicalVariable] =
    allPatternRelationships.iterator
      .flatMap(_.stackAction.iterator)
      .flatMap(_.expressions.iterator)
      .flatMap(_.dependencies)
      .toSet

  /**
   * Variables introduced by this pattern, i.e. the singletons bound by one repetition of it. Stack key
   * dependencies that are in this set are bound by the inner plan and must therefore not be treated as
   * outer variables.
   */
  def variablesIntroducedByPattern: Set[LogicalVariable] =
    patternRelationships.iterator.flatMap {
      case relationship: PatternRelationship => relationship.boundaryNodesSet + relationship.variable
      case nested: QuantifiedPathPattern =>
        nested.variablesIntroducedByPattern ++ nested.boundaryNodesSet ++ nested.relationships
    }.toSet

  /**
   * The variables referenced by stack action keys that are not bound inside this pattern and therefore
   * have to be imported as arguments of the inner plan.
   */
  lazy val externalStackKeyDependencies: Set[LogicalVariable] =
    stackKeyDependencies -- variablesIntroducedByPattern

  /**
   * Variables referenced by the selections of this pattern and of all quantified path patterns nested in it
   * that are not bound inside this pattern and therefore have to be imported as arguments of the inner plan.
   *
   * Predicates of a top-level quantified path pattern are lifted into the enclosing query graph by
   * MoveQuantifiedPathPatternPredicates, so this is mainly relevant for nested quantified path patterns,
   * whose selections are planned inside of the enclosing quantified path pattern instead. They are
   * collected recursively because the inner plan of the enclosing pattern may rewrite a nested pattern
   * into a different shape (e.g. a var-length expand) that still evaluates the nested selections.
   */
  lazy val externalSelectionDependencies: Set[LogicalVariable] =
    (selections.predicates.iterator ++
      allQuantifiedPathPatterns.iterator.flatMap(_.selections.predicates))
      .flatMap(_.dependencies)
      .toSet -- variablesIntroducedByPattern

  val dependencies: Set[LogicalVariable] =
    selections.predicates.flatMap(_.dependencies) ++ stackKeyDependencies

  /**
   * Creates a QueryGraph representation of the Quantified Path Pattern and collects all dependent selections eg.
   * MATCH (start) ((a:L)-[r]->(b)-[s]->(c))+ (end) =>
   * MATCH (a)-[r]->(b), (b)-[s]->(c) WHERE a:L
   */
  lazy val asQueryGraph: QueryGraph =
    patternRelationships.iterator
      .foldLeft(QueryGraph.empty)((qg, connection) => qg.addNodeConnection(connection))
      .addSelections(selections)

  /**
   * Get the group node version of a singleton node
   */
  def getGroupVariable(singletonVariable: LogicalVariable): Option[LogicalVariable] = {
    val maybeFoundVariableGrouping = nodeVariableGroupings.find(_.singleton == singletonVariable)
    maybeFoundVariableGrouping.map(_.group)
  }
}

object QuantifiedPathPattern {

  /**
   * Cap for how often the relationships of a nested quantified path pattern are repeated when flattening
   * them for cardinality estimation. Mirrors the maximum var-length used by the cardinality model.
   */
  val MaxNestedRepetitionExpansion: Long = 32L

  private[ir] def saturatingAdd(a: Long, b: Long): Long = {
    val sum = a + b
    if (sum < a) Long.MaxValue else sum
  }

  private[ir] def saturatingMultiply(a: Long, b: Long): Long =
    if (a == 0 || b == 0) 0L
    else if (a > Long.MaxValue / b) Long.MaxValue
    else a * b
}

sealed trait PathPattern {

  /**
   * @return all quantified sub-path patterns contained in this path pattern
   */
  def allQuantifiedPathPatterns: Set[QuantifiedPathPattern]

  /**
   * @return all node connection sub-path patterns contained in this path pattern
   */
  def allNodeConnections: Set[NodeConnection]
}

/**
 * List of path patterns making up a graph pattern.
 */
case class PathPatterns(pathPatterns: List[PathPattern]) extends AnyVal {

  /**
   * @return all quantified sub-path patterns contained in these path patterns
   */
  def allQuantifiedPathPatterns: Set[QuantifiedPathPattern] =
    pathPatterns.view.flatMap(_.allQuantifiedPathPatterns).toSet

  /**
   * @return all node connections in these path patterns
   */
  def allNodeConnections: Set[NodeConnection] =
    pathPatterns.view.flatMap(_.allNodeConnections).toSet
}

/**
 * A path pattern made of either a single node or a list of node connections.
 * It is exhaustive in that it represents all the paths matching this pattern.
 * Node connections are stored as a list, preserving the order of the pattern as expressed in the query.
 * Each connection contains a reference to the nodes it connects, effectively allowing us to reconstruct the alternating sequence of node and relationship patterns from this type.
 *
 * @tparam A In most cases, should be [[ExhaustiveNodeConnection]], but can be used to narrow down the type of node connections to [[PatternRelationship]] only.
 */
sealed trait ExhaustivePathPattern[+A <: ExhaustiveNodeConnection] extends PathPattern

object ExhaustivePathPattern {

  /**
   * A path pattern of length 0, made of a single node.
   *
   * @param variable the variable bound to the node pattern
   */
  final case class SingleNode[A <: ExhaustiveNodeConnection](variable: LogicalVariable)
      extends ExhaustivePathPattern[A] {
    override def allQuantifiedPathPatterns: Set[QuantifiedPathPattern] = Set.empty
    override def allNodeConnections: Set[NodeConnection] = Set.empty
  }

  /**
   * A path pattern of length 1 or more, made of at least one node connection.
   *
   * @param connections the connections making up the path pattern, in the order in which they appear in the original query.
   * @tparam A In most cases, should be [[ExhaustiveNodeConnection]], but can be used to narrow down the type of node connections to [[PatternRelationship]] only.
   */
  final case class NodeConnections[+A <: ExhaustiveNodeConnection](connections: NonEmptyList[A])
      extends ExhaustivePathPattern[A] {

    AssertMacros3.checkOnlyWhenAssertionsAreEnabled(
      connections.toIndexedSeq.sliding(2).forall {
        case Seq(_)    => true
        case Seq(a, b) => a.right == b.left
        case _         => false
      },
      s"NodeConnections.connections seem to be out-of order: $connections"
    )

    override def allQuantifiedPathPatterns: Set[QuantifiedPathPattern] =
      connections.toSet[ExhaustiveNodeConnection].flatMap {
        case qpp: QuantifiedPathPattern => Set(qpp) ++ qpp.allQuantifiedPathPatterns
        case _: PatternRelationship     => Set.empty
      }

    override def allNodeConnections: Set[NodeConnection] =
      connections.toSet
  }
}

/**
 * A path pattern, its predicates, and a selector limiting the number of paths to find.
 *
 * @param pathPattern path pattern for which we want to find solutions
 * @param selections  so-called "pre-filters", predicates that are applied to the path pattern as part of the path finding algorithm
 * @param selector    path selector such as ANY k, SHORTEST k, or SHORTEST k GROUPS, defining the type of path finding algorithm as well as the number paths to find
 */
final case class SelectivePathPattern(
  pathPattern: NodeConnections[ExhaustiveNodeConnection],
  selections: Selections,
  selector: SelectivePathPattern.Selector
) extends PathPattern with NodeConnection {
  override def allQuantifiedPathPatterns: Set[QuantifiedPathPattern] = pathPattern.allQuantifiedPathPatterns

  override def allNodeConnections: Set[NodeConnection] = pathPattern.allNodeConnections

  override val left: LogicalVariable = pathPattern.connections.head.left
  override val right: LogicalVariable = pathPattern.connections.last.right
  override val nodes: Set[LogicalVariable] = pathPattern.connections.map(_.nodes).toSet.flatten
  override val relationships: Set[LogicalVariable] = pathPattern.connections.map(_.relationships).toSet.flatten
  override val boundaryNodes: (LogicalVariable, LogicalVariable) = (left, right)

  override def withLeft(left: LogicalVariable): SelectivePathPattern = copy(
    pathPattern = pathPattern.copy(
      connections = pathPattern.connections.head.withLeft(left) +: pathPattern.connections.tailOption
    )
  )

  override def withRight(right: LogicalVariable): SelectivePathPattern = copy(
    pathPattern = pathPattern.copy(
      connections = pathPattern.connections.initOption :+ pathPattern.connections.last.withRight(right)
    )
  )

  override def pathVariables: Seq[PathVariable] =
    pathPattern.connections.foldLeft(Seq[PathVariable](NodePathVariable(left))) {
      case (acc, nc) => acc ++ nc.pathVariables.tail
    }

  val dependencies: Set[LogicalVariable] = selections.predicates.flatMap(_.dependencies)

  def solvedString: String =
    s"${selector.solvedString} ${ExhaustiveNodeConnection.solvedString(pathPattern.connections.toIndexedSeq)}"

  /**
   * Creates a QueryGraph representation of the Selective Path Pattern without the QPPs outer nodes and collects all dependent selections eg.
   * MATCH SHORTEST (foo)-[x]->(start) ((a:L)-[r]->(b)-[s]->(c))+ (end)=>
   * MATCH (foo)-[x]->(start), (a)-[r]->(b), (b)-[s]->(c) WHERE a:L
   */
  lazy val asQueryGraph: QueryGraph =
    pathPattern.connections.foldLeft(QueryGraph
      .empty) { (acc, nodeCon) =>
      nodeCon match {
        case patternRelationship: PatternRelationship =>
          acc.addPatternRelationship(patternRelationship)
        case innerQpp: QuantifiedPathPattern =>
          val innerQppAsQueryGraph = innerQpp.asQueryGraph

          // The nested quantified path patterns of `innerQpp` are recorded on its query graph rather
          // than flattened into its pattern relationships. Copy them over, so that the query graph of
          // the selective path pattern also covers everything read inside of them.
          val withNestedQpps = innerQppAsQueryGraph.quantifiedPathPatterns
            .foldLeft(acc)((graph, nestedQpp) => graph.addQuantifiedPathPattern(nestedQpp))

          // We do not need to take the outer nodes into consideration here
          withNestedQpps
            .addPatternRelationships(innerQppAsQueryGraph.patternRelationships)
            // since they are added in the pattern relationship part of the selective path pattern or are considered for analysis in the outer QueryGraph
            .addPatternNodes(innerQppAsQueryGraph.patternNodes.diff(boundaryNodesSet).toList: _*)
            .addSelections(innerQppAsQueryGraph.selections)
            .addArgumentIds(innerQppAsQueryGraph.argumentIds.toSeq)
      }
    }.addSelections(selections)

  lazy val varLengthRelationships: Seq[LogicalVariable] = pathPattern.connections.toIndexedSeq.collect {
    case PatternRelationship(name, _, _, _, _: VarPatternLength, _) => name
  }
}

object SelectivePathPattern {

  sealed trait PathCount {

    /**
     * @return A Cypher representation of this count
     */
    def solvedString: String
    def effectiveCardinality: Long
  }

  case class CountInteger(k: Long) extends PathCount {
    override def solvedString: String = s"$k"
    override def effectiveCardinality: Long = k
  }

  // Note this will always be a parameter, but when runtime rewrites, it fails if this
  // is explicitly a Parameter
  case class CountParam(k: Expression) extends PathCount {
    override def solvedString: String = k.asCanonicalStringVal
    override def effectiveCardinality: Long = 1
  }

  /**
   * Defines the paths to find for each combination of start and end nodes.
   */
  sealed trait Selector {

    /**
     * @return A Cypher representation of this selector
     */
    def solvedString: String
  }

  object Selector {

    /**
     * Finds up to k paths arbitrarily.
     */
    case class Any(k: PathCount) extends Selector {
      override def solvedString: String = s"ANY ${k.solvedString}"
    }

    /**
     * Returns the shortest, second-shortest, etc. up to k paths.
     * If there are multiple paths of same length, picks arbitrarily.
     */
    case class Shortest(k: PathCount) extends Selector {
      override def solvedString: String = s"SHORTEST ${k.solvedString}"
    }

    /**
     * Finds all shortest paths, all second shortest paths, etc. up to all Kth shortest paths.
     */
    case class ShortestGroups(k: PathCount) extends Selector {
      override def solvedString: String = s"SHORTEST ${k.solvedString} GROUPS"
    }
  }
}

//noinspection ZeroIndexToHead
final case class ShortestRelationshipPattern(
  maybePathVar: Option[LogicalVariable],
  rel: PatternRelationship,
  single: Boolean
)(
  val expr: ShortestPathsPatternPart
) extends PathPattern with Rewritable {

  def dup(children: Seq[AnyRef]): this.type =
    copy(
      children(0).asInstanceOf[Option[LogicalVariable]],
      children(1).asInstanceOf[PatternRelationship],
      children(2).asInstanceOf[Boolean]
    )(expr).asInstanceOf[this.type]

  def isFindableFrom(symbols: Set[LogicalVariable]): Boolean = symbols.contains(rel.left) && symbols.contains(rel.right)

  def availableSymbols: Set[LogicalVariable] = maybePathVar.toSet ++ rel.coveredIds

  override def allQuantifiedPathPatterns: Set[QuantifiedPathPattern] = Set.empty

  override def allNodeConnections: Set[NodeConnection] = Set.empty

  def pathAndRelationshipVariables: Set[LogicalVariable] = maybePathVar.toSet + rel.variable
}
