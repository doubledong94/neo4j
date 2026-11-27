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
package org.neo4j.procedure.builtin;

import static org.neo4j.procedure.Mode.READ;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicLong;
import java.util.stream.Stream;
import org.neo4j.graphdb.Direction;
import org.neo4j.graphdb.GraphDatabaseService;
import org.neo4j.graphdb.Label;
import org.neo4j.graphdb.Node;
import org.neo4j.graphdb.Relationship;
import org.neo4j.graphdb.RelationshipType;
import org.neo4j.graphdb.ResourceIterator;
import org.neo4j.graphdb.Transaction;
import org.neo4j.procedure.Context;
import org.neo4j.procedure.Description;
import org.neo4j.procedure.Name;
import org.neo4j.procedure.Procedure;

/**
 * Subgraph reachability for shishanMCP.
 *
 * <p>Quantified path patterns over this code graph have an enormous number of distinct trails: the
 * same region is re-entered through thousands of statement level paths, mainly because a return node
 * fans out to every caller that was ever recorded. Enumerating trails does not terminate in practice.
 *
 * <p>This procedure answers the question the application actually asks ("how do I get from A to B,
 * and which subgraph is involved") by searching over <b>states</b> instead of trails:
 *
 * <ul>
 *   <li>a state is {@code (node, callSiteStack)}; a state is expanded at most once, so the search is
 *       finite even though the graph contains cycles;
 *   <li>the result is the union of the traversed subgraph, so reusing an already explored state is
 *       sound (set union is idempotent);
 *   <li>a return only follows the edge whose {@code site} equals the top of the call stack, so a
 *       method with many callers contributes exactly one return per call site.
 * </ul>
 *
 * <p>{@code granularity=statement} walks NEXT/CALLS/CALL_RETURN and returns the statement level
 * subgraph. {@code granularity=function} collapses each method body into a summary (entry -&gt; call
 * sites) and walks the call graph, which reduces the path count to the number of distinct call
 * chains.
 *
 * <p>Caps ({@code maxStates}, {@code maxNodes}, {@code maxEdges}, {@code maxHops}) are opt-in: the
 * default {@code 0} means unlimited, so the search runs until the state space is exhausted. Pass a
 * positive value to bound it. Note that a cycle which pushes a call site (recursion) creates
 * unbounded distinct stacks, so an unlimited run over such a graph will not terminate on its own.
 *
 * <h2>Graph contract</h2>
 *
 * <p>The code graph is written by scip-java, and the only thing that makes a node a function here is
 * the data: one {@code (:Method)} node per function, its body hanging below it on {@code NEXT}, and
 * no {@code NEXT} ever pointing back into a {@code Method} (so a body walk cannot leave the
 * function). All names involved are declared once in {@link Schema} and can be overridden with
 * {@code config = {schema: {...}}}; {@link #schemaCheck} reports which of them are missing, and a
 * fatal mismatch becomes an explicit {@code stats.error} instead of a silently smaller subgraph.
 *
 * <p>Two failure modes that used to be silent are now reported in {@code stats.anomalies}: a
 * {@code CALLS}/{@code CALL_RETURN} edge without a {@code site} (it cannot be paired, so it is
 * dropped), and a {@code CalledMethod} without {@code inProject}. The latter is treated as
 * <b>in-project</b> (fail closed): assuming "external" would let the search skip a call with
 * {@code NEXT} and over-approximate reachability.
 */
public class ShishanReachProcedures {

    /**
     * 跨查询缓存：LRU，同时受条数与估算字节数约束。
     *
     * <p>之前是"满了 512 条就整表 clear"，命中率会周期性归零，而且单条结果可能有数千节点，
     * 512 条的上界并不等于内存上界。现在按访问顺序淘汰最久未用的条目，并累计估算字节，
     * 任何一项超预算就继续淘汰。所有访问都在 {@link #CACHE} 上同步。
     */
    private static final int CACHE_MAX_ENTRIES = 64;

    private static final long CACHE_MAX_BYTES = 128L << 20;

    private static final LinkedHashMap<String, ReachRow> CACHE =
            new LinkedHashMap<>(16, 0.75f, /* accessOrder = */ true);

    private static long CACHE_BYTES = 0;
    private static final AtomicLong CACHE_HITS = new AtomicLong();
    private static final AtomicLong CACHE_MISSES = new AtomicLong();

    @Context
    public GraphDatabaseService db;

    @Context
    public Transaction tx;

    public static class ReachRow {
        public List<Map<String, Object>> nodes;
        public List<Map<String, Object>> relationships;
        public Map<String, Object> stats;
        public List<String> shortestPath;
    }

    @Description("Subgraph reachability between two code-graph nodes: state dedup, one return per call site.")
    @Procedure(name = "shishan.reach", mode = READ)
    public Stream<ReachRow> reach(
            @Name("from") String fromId,
            @Name("to") String toId,
            @Name(value = "config", defaultValue = "{}") Map<String, Object> config) {
        final Map<String, Object> cfg = config == null ? Map.of() : config;
        final ReachRow row = runWithCache(fromId, toId, cfg);
        return Stream.of(row);
    }

    public static class CacheStats {
        public long entries;
        public long bytes;
        public long maxEntries;
        public long maxBytes;
        public long hits;
        public long misses;
    }

    @Description("Statistics of the shishan.reach cross-query cache.")
    @Procedure(name = "shishan.reach.cacheStats", mode = READ)
    public Stream<CacheStats> cacheStats() {
        final CacheStats s = new CacheStats();
        synchronized (CACHE) {
            s.entries = CACHE.size();
            s.bytes = CACHE_BYTES;
        }
        s.maxEntries = CACHE_MAX_ENTRIES;
        s.maxBytes = CACHE_MAX_BYTES;
        s.hits = CACHE_HITS.get();
        s.misses = CACHE_MISSES.get();
        return Stream.of(s);
    }

    public static class SchemaRow {
        public String element;
        public String name;
        public boolean present;
        public boolean fatal;
        public String usedBy;
    }

    /**
     * Reports every label / relationship type / property {@code shishan.reach} depends on, so a
     * rename on the writer side shows up as a diff instead of as a smaller subgraph. Pass the same
     * {@code {schema: {...}}} overrides you intend to use with {@code shishan.reach}.
     */
    @Description("Checks that the graph has the labels/types/properties shishan.reach depends on.")
    @Procedure(name = "shishan.reach.schema", mode = READ)
    public Stream<SchemaRow> schemaCheck(@Name(value = "config", defaultValue = "{}") Map<String, Object> config) {
        final Schema schema = Schema.from(config == null ? Map.of() : config);
        return schema.check(tx).stream();
    }

    /**
     * Same as {@link #reach} but takes node values, so it composes with MATCH/WHERE:
     *
     * <pre>MATCH (a:Method {name:'onStream'}), (b:Method {name:'toCanonicalHost'})
     * CALL shishan.reachNodes(a, b, {granularity:'function'}) YIELD nodes, relationships, stats</pre>
     */
    @Description("Same as shishan.reach but accepts node values, so it composes with MATCH.")
    @Procedure(name = "shishan.reachNodes", mode = READ)
    public Stream<ReachRow> reachNodes(
            @Name("from") Node from,
            @Name("to") Node to,
            @Name(value = "config", defaultValue = "{}") Map<String, Object> config) {
        final Schema schema = Schema.from(config == null ? Map.of() : config);
        if (from == null) {
            final ReachRow row = newReachRow();
            row.stats.put("error", "from node is null");
            return Stream.of(row);
        }
        final String fromId = idOfNode(from, schema);
        final String toId = to == null ? null : idOfNode(to, schema);
        return Stream.of(runWithCache(fromId, toId, config == null ? Map.of() : config));
    }

    private ReachRow runWithCache(String fromId, String toId, Map<String, Object> cfg) {
        final String generation = str(cfg, "generation", "");
        if (generation.isEmpty()) return run(fromId, toId, cfg);

        final Schema schema = Schema.from(cfg);
        final String key = String.join(
                "|",
                generation,
                String.valueOf(fromId),
                String.valueOf(toId),
                str(cfg, "granularity", "statement"),
                String.valueOf(num(cfg, "maxHops", 0)),
                String.valueOf(bool(cfg, "mustEnterInProject", true)),
                schema.signature());

        final ReachRow cached = cacheGet(key);
        if (cached != null) {
            CACHE_HITS.incrementAndGet();
            final ReachRow copy = new ReachRow();
            copy.nodes = cached.nodes;
            copy.relationships = cached.relationships;
            copy.shortestPath = cached.shortestPath;
            copy.stats = new LinkedHashMap<>(cached.stats);
            copy.stats.put("cacheHit", true);
            return copy;
        }

        CACHE_MISSES.incrementAndGet();
        final ReachRow row = run(fromId, toId, cfg);
        if (!Boolean.TRUE.equals(row.stats.get("truncated")) && row.stats.get("error") == null) {
            cachePut(key, row);
        }
        row.stats.put("cacheHit", false);
        return row;
    }

    private static ReachRow cacheGet(String key) {
        synchronized (CACHE) {
            return CACHE.get(key); // accessOrder=true，get 即刷新 LRU
        }
    }

    /**
     * 粗估一条结果占的堆：节点 map 按 800B（id/name/kind/file/symbol 等若干字符串），
     * 关系 map 按 600B，路径元素按 64B，再加固定开销。只用于淘汰决策，不需要精确。
     */
    private static long estimateBytes(ReachRow row) {
        return 1024L + row.nodes.size() * 800L + row.relationships.size() * 600L + row.shortestPath.size() * 64L;
    }

    private static void cachePut(String key, ReachRow row) {
        synchronized (CACHE) {
            final ReachRow prev = CACHE.put(key, row);
            if (prev != null) CACHE_BYTES -= estimateBytes(prev);
            CACHE_BYTES += estimateBytes(row);

            // 按访问顺序淘汰最久未用的；刚插入的这条只有在自己独占且仍超预算时才可能被移除。
            final Iterator<Map.Entry<String, ReachRow>> it = CACHE.entrySet().iterator();
            while ((CACHE.size() > CACHE_MAX_ENTRIES || CACHE_BYTES > CACHE_MAX_BYTES) && it.hasNext()) {
                final Map.Entry<String, ReachRow> eldest = it.next();
                if (eldest.getKey().equals(key) && CACHE.size() == 1) break;
                CACHE_BYTES -= estimateBytes(eldest.getValue());
                it.remove();
            }
        }
    }

    // ------------------------------------------------------------------ config helpers

    private static String str(Map<String, Object> cfg, String key, String def) {
        Object v = cfg.get(key);
        return v == null ? def : String.valueOf(v);
    }

    private static String strOf(Map<?, ?> m, String key, String def) {
        Object v = m.get(key);
        if (v == null) return def;
        final String s = String.valueOf(v);
        return s.isBlank() ? def : s;
    }

    private static long num(Map<String, Object> cfg, String key, long def) {
        Object v = cfg.get(key);
        return v instanceof Number n ? n.longValue() : def;
    }

    private static boolean bool(Map<String, Object> cfg, String key, boolean def) {
        Object v = cfg.get(key);
        return v instanceof Boolean b ? b : def;
    }

    /** 上限的展示形式：0 或负数表示不设限。 */
    private static String cap(long v) {
        return v <= 0 ? "none" : Long.toString(v);
    }

    private static ReachRow newReachRow() {
        final ReachRow row = new ReachRow();
        row.nodes = new ArrayList<>();
        row.relationships = new ArrayList<>();
        row.stats = new LinkedHashMap<>();
        row.shortestPath = new ArrayList<>();
        return row;
    }

    // ------------------------------------------------------------------ graph schema

    /**
     * The graph contract. scip-java's ({@code GraphModel}) names are the defaults; nothing is
     * inferred from the data, so a rename has to be reflected either here or in
     * {@code config.schema}. Keeping them in one object also makes {@link #check(Transaction)}
     * possible: an up-front "these labels/types/properties are absent" beats a search that quietly
     * walks a graph it does not understand.
     */
    static final class Schema {
        final String methodLabel;
        final String calledMethodLabel;
        final String idProp;
        final String siteProp;
        final String inProjectProp;
        final String nextType;
        final String callsType;
        final String callReturnType;
        final List<String> searchLabels;
        final RelationshipType next;
        final RelationshipType calls;
        final RelationshipType callReturn;

        private Schema(Map<String, Object> cfg) {
            final Object raw = cfg.get("schema");
            final Map<?, ?> o = raw instanceof Map<?, ?> m ? m : Map.of();
            this.methodLabel = strOf(o, "methodLabel", "Method");
            this.calledMethodLabel = strOf(o, "calledMethodLabel", "CalledMethod");
            this.idProp = strOf(o, "idProperty", "id");
            this.siteProp = strOf(o, "siteProperty", "site");
            this.inProjectProp = strOf(o, "inProjectProperty", "inProject");
            this.nextType = strOf(o, "nextType", "NEXT");
            this.callsType = strOf(o, "callsType", "CALLS");
            this.callReturnType = strOf(o, "callReturnType", "CALL_RETURN");

            final List<String> labels = new ArrayList<>();
            for (String l : strOf(o, "labelSearchOrder", "Method,CalledMethod,Value,Condition,Class,Field")
                    .split(",")) {
                if (!l.isBlank() && !labels.contains(l.trim())) labels.add(l.trim());
            }
            // The two labels the search itself reasons about must be checked even when the caller
            // overrides the lookup order, otherwise a renamed Method label goes unnoticed.
            if (!labels.contains(methodLabel)) labels.add(methodLabel);
            if (!labels.contains(calledMethodLabel)) labels.add(calledMethodLabel);
            this.searchLabels = List.copyOf(labels);

            // getRelationships(type...) rejects duplicates, so fail early with a readable message.
            if (nextType.equals(callsType) || nextType.equals(callReturnType) || callsType.equals(callReturnType)) {
                throw new IllegalArgumentException("schema overrides must use distinct relationship types: nextType="
                        + nextType + ", callsType=" + callsType + ", callReturnType=" + callReturnType);
            }
            this.next = RelationshipType.withName(nextType);
            this.calls = RelationshipType.withName(callsType);
            this.callReturn = RelationshipType.withName(callReturnType);
        }

        static Schema from(Map<String, Object> cfg) {
            return new Schema(cfg == null ? Map.of() : cfg);
        }

        /** Cache key component: two different schemas must not share a cached result. */
        String signature() {
            return methodLabel
                    + ','
                    + calledMethodLabel
                    + ','
                    + nextType
                    + ','
                    + callsType
                    + ','
                    + callReturnType
                    + ','
                    + idProp
                    + ','
                    + siteProp
                    + ','
                    + inProjectProp
                    + ','
                    + String.join(".", searchLabels);
        }

        List<SchemaRow> check(Transaction tx) {
            final Set<String> labels = new HashSet<>();
            for (Label label : tx.getAllLabels()) labels.add(label.name());
            final Set<String> types = new HashSet<>();
            for (RelationshipType type : tx.getAllRelationshipTypes()) types.add(type.name());
            final Set<String> props = new HashSet<>();
            for (String key : tx.getAllPropertyKeys()) props.add(key);

            final List<SchemaRow> rows = new ArrayList<>();
            for (String label : searchLabels) {
                final boolean core = label.equals(methodLabel) || label.equals(calledMethodLabel);
                rows.add(row(
                        "label",
                        label,
                        labels.contains(label),
                        core,
                        core ? "start lookup and function summary" : "start lookup by id"));
            }
            rows.add(row("relationship", nextType, types.contains(nextType), true, "intra-method body walk"));
            rows.add(row("relationship", callsType, types.contains(callsType), true, "call site -> callee"));
            rows.add(row(
                    "relationship",
                    callReturnType,
                    types.contains(callReturnType),
                    false,
                    "return to the matching call site (without it, calls never come back)"));
            rows.add(row("property", idProp, props.contains(idProp), true, "identity, start lookup, state key"));
            rows.add(row(
                    "property",
                    siteProp,
                    props.contains(siteProp),
                    false,
                    "pairs CALLS with CALL_RETURN; without it statement search drops every call edge"));
            rows.add(row(
                    "property",
                    inProjectProp,
                    props.contains(inProjectProp),
                    false,
                    "lets NEXT skip only provably external calls; missing means fail closed"));
            return rows;
        }

        private static SchemaRow row(String element, String name, boolean present, boolean fatal, String usedBy) {
            final SchemaRow r = new SchemaRow();
            r.element = element;
            r.name = name;
            r.present = present;
            r.fatal = fatal;
            r.usedBy = usedBy;
            return r;
        }
    }

    // ------------------------------------------------------------------ search

    private ReachRow run(String fromId, String toId, Map<String, Object> cfg) {
        final Schema schema = Schema.from(cfg);
        final String granularity = str(cfg, "granularity", "statement");
        // 0 = 不设上限（默认）。正数才生效；见类注释里关于递归环不会自行终止的说明。
        final long maxStates = num(cfg, "maxStates", 0);
        final long maxNodes = num(cfg, "maxNodes", 0);
        final long maxEdges = num(cfg, "maxEdges", 0);
        final int maxHops = (int) num(cfg, "maxHops", 0);
        final boolean mustEnterInProject = bool(cfg, "mustEnterInProject", true);
        final boolean stopAtFirst = bool(cfg, "stopAtFirst", false);

        final long started = System.currentTimeMillis();
        final ReachRow row = newReachRow();
        final Anomalies anomalies = new Anomalies();
        final List<String> warnings = new ArrayList<>();

        // Fail before searching, not after: a renamed label/type/property would otherwise produce an
        // empty (or quietly truncated) subgraph that looks like a real answer.
        final List<String> fatal = new ArrayList<>();
        for (SchemaRow issue : schema.check(tx)) {
            if (issue.present) continue;
            if (issue.fatal) {
                fatal.add(issue.element + " '" + issue.name + "'");
            } else {
                warnings.add("missing " + issue.element + " '" + issue.name + "': " + issue.usedBy);
            }
        }
        if (!fatal.isEmpty()) {
            row.stats.put(
                    "error",
                    "graph schema mismatch: missing " + String.join(", ", fatal)
                            + "; run `CALL shishan.reach.schema()` for the full contract, or pass schema:{...}");
            row.stats.put("schemaMismatch", fatal);
            return row;
        }

        Node start = findById(fromId, schema);
        if (start == null) {
            row.stats.put(
                    "error",
                    "start node not found by `" + schema.idProp + "`: " + fromId + " (searched labels: "
                            + String.join(", ", schema.searchLabels) + ")");
            return row;
        }

        final boolean byFunction = granularity.equalsIgnoreCase("function");
        String targetId = (toId == null || toId.isBlank()) ? null : toId;
        if (byFunction) {
            final Node startMethod = owningMethod(start, schema, anomalies);
            if (startMethod == null) {
                row.stats.put(
                        "error",
                        "granularity=function needs a function for `from`, but no enclosing " + schema.methodLabel
                                + " was found for " + fromId + "; pass a " + schema.methodLabel + " id");
                return row;
            }
            if (startMethod.getId() != start.getId()) {
                warnings.add("from resolved to owning function: " + idOfNode(startMethod, schema));
            }
            start = startMethod;

            if (targetId != null) {
                final Node to = findById(targetId, schema);
                if (to == null) {
                    row.stats.put(
                            "error",
                            "target node not found by `" + schema.idProp + "`: " + targetId + " (searched labels: "
                                    + String.join(", ", schema.searchLabels) + ")");
                    return row;
                }
                final Node target = functionTarget(to, schema, anomalies);
                if (target == null) {
                    row.stats.put(
                            "error",
                            "granularity=function needs a function for `to`, but no " + schema.methodLabel
                                    + " could be resolved for " + targetId);
                    return row;
                }
                targetId = idOfNode(target, schema);
                if (!targetId.equals(toId)) {
                    warnings.add("to resolved to " + targetId);
                }
            }
            row.stats.put("functionEnds", idOfNode(start, schema) + " -> " + (targetId == null ? "(none)" : targetId));
        }

        final Map<Long, List<CallSite>> bodyCache = new HashMap<>();
        final Set<String> visited = new HashSet<>();
        final Map<String, String> parentOf = new HashMap<>();
        final Map<String, String> idOfState = new HashMap<>();
        final Map<Long, Map<String, Object>> nodes = new LinkedHashMap<>();
        final Map<String, Map<String, Object>> rels = new LinkedHashMap<>();

        final ArrayDeque<State> frontier = new ArrayDeque<>();
        final State init = new State(start.getId(), List.of(), 0);
        frontier.add(init);
        visited.add(init.key());
        idOfState.put(init.key(), idOfNode(start, schema));

        long states = 0;
        long pruned = 0;
        long attempts = 0;
        int maxDepth = 0;
        boolean truncated = false;
        String goal = null;

        while (!frontier.isEmpty()) {
            if ((maxStates > 0 && states >= maxStates)
                    || (maxNodes > 0 && nodes.size() >= maxNodes)
                    || (maxEdges > 0 && rels.size() >= maxEdges)) {
                truncated = true;
                break;
            }
            final State s = frontier.poll();
            states++;
            if (s.depth > maxDepth) maxDepth = s.depth;

            final Node node = getNode(s.nodeId);
            if (node == null) continue;
            addNode(nodes, node, schema);

            // BFS order means the first goal we pop is the shortest one; later goals are only
            // useful for the subgraph, never for the shortest path.
            if (goal == null && targetId != null && targetId.equals(idOfNode(node, schema))) {
                goal = s.key();
                if (stopAtFirst) break;
            }

            if (byFunction) {
                for (CallSite cs : callSitesOfMethod(node, bodyCache, schema, anomalies)) {
                    attempts++;
                    addRel(rels, cs.rel, node, cs.callee, schema);
                    // Function granularity does not model returns: the call site is implicit in the
                    // edge, so the context is just the method itself. Carrying a stack here would grow
                    // without bound along call chains (and never repeat), which is what made the first
                    // version run out of memory.
                    final State next = new State(cs.callee.getId(), List.of(), s.depth + 1);
                    if (enqueue(next, s, visited, parentOf, idOfState, frontier, maxHops, schema)) pruned++;
                }
            } else {
                for (Relationship r : outgoing(node, schema)) {
                    attempts++;
                    final String type = r.getType().name();
                    final Node to = r.getEndNode();
                    List<String> stack = s.stack;

                    if (type.equals(schema.nextType)) {
                        // A NEXT hop is only allowed to skip a call site when the callee is provably
                        // external; an unknown `inProject` must not be read as "external".
                        if (mustEnterInProject && !nextSkipAllowed(node, schema, anomalies)) continue;
                    } else if (type.equals(schema.callsType)) {
                        final String site = siteOf(r, schema);
                        if (site == null) {
                            anomalies.callsWithoutSite++;
                            anomalies.sample("CALLS rel " + r.getId() + " has no '" + schema.siteProp + "'");
                            continue;
                        }
                        stack = append(s.stack, site);
                    } else if (type.equals(schema.callReturnType)) {
                        final String site = siteOf(r, schema);
                        if (site == null) {
                            anomalies.returnsWithoutSite++;
                            anomalies.sample("CALL_RETURN rel " + r.getId() + " has no '" + schema.siteProp + "'");
                            continue;
                        }
                        if (s.stack.isEmpty()) continue;
                        if (!s.stack.get(s.stack.size() - 1).equals(site)) continue; // one return per call site
                        stack = pop(s.stack);
                    } else {
                        continue;
                    }

                    addRel(rels, r, node, to, schema);
                    final State next = new State(to.getId(), stack, s.depth + 1);
                    if (enqueue(next, s, visited, parentOf, idOfState, frontier, maxHops, schema)) pruned++;
                }
            }
        }

        if (goal != null) row.shortestPath = reconstruct(goal, parentOf, idOfState);

        row.nodes.addAll(nodes.values());
        row.relationships.addAll(rels.values());
        row.stats.put("granularity", granularity);
        row.stats.put("states", states);
        row.stats.put("pruned", pruned);
        row.stats.put("nodes", nodes.size());
        row.stats.put("edges", rels.size());
        row.stats.put("transitionAttempts", attempts);
        row.stats.put("maxDepth", maxDepth);
        row.stats.put("truncated", truncated);
        row.stats.put("found", goal != null);
        row.stats.put("shortestHops", row.shortestPath.isEmpty() ? -1 : row.shortestPath.size() - 1);
        row.stats.put(
                "limits",
                "maxStates=" + cap(maxStates) + ", maxNodes=" + cap(maxNodes) + ", maxEdges=" + cap(maxEdges)
                        + ", maxHops=" + cap(maxHops));
        if (anomalies.any()) row.stats.put("anomalies", anomalies.describe());
        if (!warnings.isEmpty()) row.stats.put("warnings", warnings);
        row.stats.put("elapsedMs", System.currentTimeMillis() - started);
        return row;
    }

    /** @return true when the successor was already known (i.e. the attempt was pruned). */
    private boolean enqueue(
            State next,
            State from,
            Set<String> visited,
            Map<String, String> parentOf,
            Map<String, String> idOfState,
            ArrayDeque<State> frontier,
            int maxHops,
            Schema schema) {
        if (maxHops > 0 && next.depth > maxHops) return true;
        final String key = next.key();
        if (!visited.add(key)) return true;
        parentOf.put(key, from.key());
        final Node n = getNode(next.nodeId);
        idOfState.put(key, n == null ? String.valueOf(next.nodeId) : idOfNode(n, schema));
        frontier.add(next);
        return false;
    }

    private Node getNode(long id) {
        try {
            return tx.getNodeById(id);
        } catch (RuntimeException e) {
            return null;
        }
    }

    private static String idOfNode(Node n, Schema schema) {
        Object id = n.getProperty(schema.idProp, null);
        return id == null ? String.valueOf(n.getId()) : String.valueOf(id);
    }

    private static List<String> append(List<String> stack, String site) {
        final List<String> next = new ArrayList<>(stack.size() + 1);
        next.addAll(stack);
        next.add(site);
        return next;
    }

    private static List<String> pop(List<String> stack) {
        return new ArrayList<>(stack.subList(0, stack.size() - 1));
    }

    private static String siteOf(Relationship r, Schema schema) {
        Object site = r.getProperty(schema.siteProp, null);
        return site == null ? null : String.valueOf(site);
    }

    private static boolean hasLabel(Node n, String label) {
        for (Label l : n.getLabels()) {
            if (l.name().equals(label)) return true;
        }
        return false;
    }

    /**
     * Whether a NEXT hop may leave a {@code CalledMethod} without entering it. Only a call site whose
     * callee is known to be external may be skipped; a missing flag is treated as in-project, since
     * guessing "external" silently adds reachability that is not there.
     */
    private static boolean nextSkipAllowed(Node n, Schema schema, Anomalies anomalies) {
        if (!hasLabel(n, schema.calledMethodLabel)) return true;
        final Object flag = n.getProperty(schema.inProjectProp, null);
        if (flag == null) {
            anomalies.inProjectMissing = true;
            anomalies.sample("CalledMethod " + idOfNode(n, schema) + " has no '" + schema.inProjectProp + "'");
            return false;
        }
        return !Boolean.TRUE.equals(flag);
    }

    private static Iterable<Relationship> outgoing(Node n, Schema schema) {
        return n.getRelationships(Direction.OUTGOING, schema.next, schema.calls, schema.callReturn);
    }

    private static void addRel(
            Map<String, Map<String, Object>> rels, Relationship r, Node from, Node to, Schema schema) {
        final String key = String.valueOf(r.getId());
        if (rels.containsKey(key)) return;
        final Map<String, Object> m = new LinkedHashMap<>();
        m.put("identity", r.getId());
        m.put("type", r.getType().name());
        m.put("from", idOfNode(from, schema));
        m.put("to", idOfNode(to, schema));
        m.put("fromIdentity", from.getId());
        m.put("toIdentity", to.getId());
        final Object site = r.getProperty(schema.siteProp, null);
        if (site != null) m.put("site", String.valueOf(site));
        rels.put(key, m);
    }

    private static void addNode(Map<Long, Map<String, Object>> nodes, Node n, Schema schema) {
        if (nodes.containsKey(n.getId())) return;
        final Map<String, Object> m = new LinkedHashMap<>();
        m.put("id", idOfNode(n, schema));
        m.put("identity", n.getId());
        final List<String> labels = new ArrayList<>();
        for (Label l : n.getLabels()) labels.add(l.name());
        m.put("labels", labels);
        final Object name = n.getProperty("name", null);
        if (name != null) m.put("name", String.valueOf(name));
        final Object line = n.getProperty("line", null);
        if (line != null) m.put("line", line);
        final Object file = n.getProperty("file", null);
        if (file != null) m.put("file", String.valueOf(file));
        final Object symbol = n.getProperty("symbol", null);
        if (symbol != null) m.put("symbol", String.valueOf(symbol));
        nodes.put(n.getId(), m);
    }

    private static List<String> reconstruct(String goal, Map<String, String> parentOf, Map<String, String> idOfState) {
        final List<String> path = new ArrayList<>();
        String cur = goal;
        while (cur != null) {
            path.add(idOfState.get(cur));
            cur = parentOf.get(cur);
        }
        Collections.reverse(path);
        return path;
    }

    private Node findById(String id, Schema schema) {
        for (String label : schema.searchLabels) {
            try (ResourceIterator<Node> it = tx.findNodes(Label.label(label), schema.idProp, id)) {
                if (it.hasNext()) return it.next();
            }
        }
        return null;
    }

    // ------------------------------------------------------------------ function endpoints

    /**
     * The function whose body contains {@code n}. The graph has no "owner" edge, so this walks
     * {@code NEXT} backwards; that terminates at a {@code Method} because no {@code NEXT} ever points
     * into one, and the walk is bounded by the size of a single function body.
     *
     * <p>Breadth first, so the innermost enclosing function wins when a body is nested (lambdas);
     * ties are broken by id so the choice is stable across runs and recorded as an anomaly.
     */
    private Node owningMethod(Node n, Schema schema, Anomalies anomalies) {
        if (hasLabel(n, schema.methodLabel)) return n;

        List<Node> level = new ArrayList<>();
        level.add(n);
        final Set<Long> seen = new HashSet<>();
        seen.add(n.getId());
        long visited = 0;
        while (!level.isEmpty() && visited < 200_000) {
            final List<Node> found = new ArrayList<>();
            final List<Node> next = new ArrayList<>();
            for (Node cur : level) {
                visited++;
                for (Relationship r : cur.getRelationships(Direction.INCOMING, schema.next)) {
                    final Node from = r.getStartNode();
                    if (hasLabel(from, schema.methodLabel)) {
                        found.add(from);
                    } else if (seen.add(from.getId())) {
                        next.add(from);
                    }
                }
            }
            if (!found.isEmpty()) {
                if (found.size() > 1) {
                    anomalies.ambiguousOwner++;
                    anomalies.sample("several owning " + schema.methodLabel + " for " + idOfNode(n, schema));
                }
                Node best = found.get(0);
                for (Node candidate : found) {
                    if (idOfNode(candidate, schema).compareTo(idOfNode(best, schema)) < 0) best = candidate;
                }
                return best;
            }
            level = next;
        }
        return null;
    }

    /**
     * The function a {@code to} endpoint denotes. A {@code CalledMethod} is a call, so as a target it
     * means the function being called (one hop along CALLS); anything else means the function whose
     * body contains it.
     */
    private Node functionTarget(Node n, Schema schema, Anomalies anomalies) {
        if (hasLabel(n, schema.methodLabel)) return n;
        if (hasLabel(n, schema.calledMethodLabel)) {
            for (Relationship r : n.getRelationships(Direction.OUTGOING, schema.calls)) {
                final Node callee = r.getEndNode();
                if (hasLabel(callee, schema.methodLabel)) return callee;
            }
        }
        return owningMethod(n, schema, anomalies);
    }

    // ------------------------------------------------------------------ anomalies

    /** Data problems that used to disappear silently; reported as {@code stats.anomalies}. */
    private static final class Anomalies {
        long callsWithoutSite;
        long returnsWithoutSite;
        long ambiguousOwner;
        long nonMethodCallee;
        boolean inProjectMissing;
        final List<String> samples = new ArrayList<>();

        void sample(String s) {
            if (samples.size() < 3) samples.add(s);
        }

        boolean any() {
            return callsWithoutSite > 0
                    || returnsWithoutSite > 0
                    || ambiguousOwner > 0
                    || nonMethodCallee > 0
                    || inProjectMissing;
        }

        String describe() {
            final List<String> parts = new ArrayList<>();
            if (callsWithoutSite > 0) parts.add("CALLS without site=" + callsWithoutSite);
            if (returnsWithoutSite > 0) parts.add("CALL_RETURN without site=" + returnsWithoutSite);
            if (inProjectMissing) parts.add("CalledMethod without inProject (treated as in-project, fail closed)");
            if (nonMethodCallee > 0) parts.add("CALLS target that is not a Method=" + nonMethodCallee);
            if (ambiguousOwner > 0) parts.add("node with several owning functions=" + ambiguousOwner);
            if (!samples.isEmpty()) parts.add("samples=" + samples);
            return String.join(", ", parts);
        }
    }

    // ------------------------------------------------------------------ function summary

    private static final class CallSite {
        final String site;
        final Node callee;
        final Relationship rel;

        CallSite(String site, Node callee, Relationship rel) {
            this.site = site;
            this.callee = callee;
            this.rel = rel;
        }
    }

    /**
     * Every call reachable inside one method body: this is the function summary used by
     * {@code granularity=function}. The body is walked with NEXT only, so the walk never leaves the
     * method, and each {@code CalledMethod} found contributes exactly one call.
     */
    private List<CallSite> callSitesOfMethod(
            Node method, Map<Long, List<CallSite>> cache, Schema schema, Anomalies anomalies) {
        final List<CallSite> cached = cache.get(method.getId());
        if (cached != null) return cached;

        final List<CallSite> result = new ArrayList<>();
        final Set<Long> seen = new HashSet<>();
        final ArrayDeque<Node> queue = new ArrayDeque<>();
        queue.add(method);
        seen.add(method.getId());
        int guard = 0;
        while (!queue.isEmpty() && guard++ < 50_000) {
            final Node n = queue.poll();
            for (Relationship r : n.getRelationships(Direction.OUTGOING, schema.next, schema.calls)) {
                if (r.getType().name().equals(schema.callsType)) {
                    final String site = siteOf(r, schema);
                    if (site == null) {
                        anomalies.callsWithoutSite++;
                        anomalies.sample("CALLS rel " + r.getId() + " has no '" + schema.siteProp + "'");
                        continue;
                    }
                    final Node callee = r.getEndNode();
                    if (!hasLabel(callee, schema.methodLabel)) anomalies.nonMethodCallee++;
                    result.add(new CallSite(site, callee, r));
                } else {
                    final Node to = r.getEndNode();
                    if (seen.add(to.getId())) queue.add(to);
                }
            }
        }
        cache.put(method.getId(), result);
        return result;
    }

    // ------------------------------------------------------------------ state

    private static final class State {
        final long nodeId;
        final List<String> stack;
        final int depth;

        State(long nodeId, List<String> stack, int depth) {
            this.nodeId = nodeId;
            this.stack = stack;
            this.depth = depth;
        }

        String key() {
            if (stack.isEmpty()) return nodeId + "|";
            final StringBuilder sb = new StringBuilder(32 + stack.size() * 24);
            sb.append(nodeId).append('|');
            for (String s : stack) sb.append(s).append('\u0001');
            return sb.toString();
        }
    }
}
