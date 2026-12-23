#!/usr/bin/env python3
"""Computational tests for Section 4.1 (sec:time-minimal) of paper/main.tex.

Claims tested (line numbers refer to paper/main.tex):
  def:minimal (4063-4067)            G-minimal linkages, evaluated in two independent ways
                                     (maximum number of disjoint paths / exhaustive enumeration)
  sec_time_minimal.in_other_words    the reformulation of def:minimal (4069)
  fig:minimal (4073-4098)            every assertion of the caption (4094-4096)
  lem:reroute-exists (4104-4117)     a lexicographic minimizer as in the proof is G-minimal and
                                     G0-minimal, with the same order and terminal sets, inside D(R u G)
  sec_time_minimal.rerouting (4119-4121)
                                     rerouting keeps the order, the set of starts and the set of ends,
                                     and it may change which start is joined to which end

Conventions (those of the paper, section sec:prelim-digraphs, lines 3207-3308):
  a digraph is finite, without loops and parallel arcs (antiparallel arcs allowed); a path is a
  sequence of distinct vertices joined by arcs (a single vertex is a trivial path); a linkage is a set
  of pairwise vertex-disjoint paths; D(R u G) is the union of the paths of R and of G, with no other
  arcs.  Only D(R u G) enters the definitions, so every instance is given by its rows and by G.

Method: exhaustive enumeration of all instances with at most 3 vertices (all linkages, all G, all
G0 <= G), of all instances with 4 vertices (all linkages up to relabelling, all arc sets of G, and
three choices of G0), and seeded random instances with up to 8 vertices.  Exits with status 1 on a FAIL.
"""
import itertools
import random
import sys
from collections import deque

FAILS = []
COUNTS = {}


def count(key, k=1):
    COUNTS[key] = COUNTS.get(key, 0) + k


def check(cond, label, detail=""):
    if not cond:
        if callable(detail):
            detail = detail()
        FAILS.append((label, detail))
        if len(FAILS) <= 20:
            print("FAIL", label, detail)
    return cond


# ----------------------------------------------------------------------------------------------
# basic digraph routines
# ----------------------------------------------------------------------------------------------

def path_arcs(p):
    return [(p[i], p[i + 1]) for i in range(len(p) - 1)]


def is_path(p, E):
    return len(p) >= 1 and len(set(p)) == len(p) and all(a in E for a in path_arcs(p))


def adjacency(V, E):
    adj = {v: [] for v in V}
    for (a, b) in sorted(E):
        adj[a].append(b)
    return adj


def max_disjoint_paths(V, E, X, Y):
    """Maximum number of pairwise vertex-disjoint X-Y-paths in (V, E): a maximum flow in the
    network in which every vertex v is split into (v,0) -> (v,1) of capacity one."""
    S, T = ("S",), ("T",)
    cap = {}

    def add(a, b, c):
        cap.setdefault(a, {})
        cap.setdefault(b, {})
        cap[a][b] = cap[a].get(b, 0) + c
        cap[b].setdefault(a, 0)

    for v in V:
        add((v, 0), (v, 1), 1)
    for (a, b) in E:
        add((a, 1), (b, 0), 1)
    for x in X:
        if x in V:
            add(S, (x, 0), 1)
    for y in Y:
        if y in V:
            add((y, 1), T, 1)
    if S not in cap or T not in cap:
        return 0
    flow = 0
    while True:
        par = {S: None}
        dq = deque([S])
        while dq and T not in par:
            x = dq.popleft()
            for y, c in cap[x].items():
                if c > 0 and y not in par:
                    par[y] = x
                    dq.append(y)
        if T not in par:
            return flow
        y = T
        while par[y] is not None:
            x = par[y]
            cap[x][y] -= 1
            cap[y][x] += 1
            y = x
        flow += 1


def paths_from(adj, s, blocked):
    """All paths starting at s that avoid the vertex set `blocked` (s itself not blocked)."""
    out = []
    stack = [(s, (s,))]
    while stack:
        v, p = stack.pop()
        out.append(p)
        for w in adj[v]:
            if w not in blocked and w not in p:
                stack.append((w, p + (w,)))
    return out


def linkages_between(V, E, X, Y, order):
    """All linkages of `order` pairwise disjoint X-Y-paths in (V, E), as frozensets of paths.
    Enumerated by choosing, for the starts in increasing order, the path that starts there."""
    adj = adjacency(V, E)
    Xs = sorted(x for x in X if x in V)
    Y = set(Y)
    res = []

    def rec(i, chosen, used, picked):
        if picked == order:
            res.append(frozenset(chosen))
            return
        if i == len(Xs) or len(Xs) - i < order - picked:
            return
        # option: the start Xs[i] is not used as the start of a path
        rec(i + 1, chosen, used, picked)
        s = Xs[i]
        if s in used:
            return
        for p in paths_from(adj, s, used):
            if p[-1] in Y:
                rec(i + 1, chosen + [p], used | set(p), picked + 1)

    rec(0, [], frozenset(), 0)
    return list(set(res))


def starts(L):
    return frozenset(p[0] for p in L)


def ends(L):
    return frozenset(p[-1] for p in L)


def link_arcs(L):
    return frozenset(a for p in L for a in path_arcs(p))


def link_verts(L):
    return frozenset(v for p in L for v in p)


def union_graph(L, GV, GE):
    """D(L u G): the union of the paths of L and of G."""
    return link_verts(L) | frozenset(GV), link_arcs(L) | frozenset(GE)


# ----------------------------------------------------------------------------------------------
# def:minimal and its reformulation
# ----------------------------------------------------------------------------------------------

def minimal_flow(R, GV, GE):
    """def:minimal (4063-4067) via the maximum number of disjoint st(R)-en(R)-paths in D(R u G)-e."""
    V, E = union_graph(R, GV, GE)
    r = len(R)
    for e in link_arcs(R) - frozenset(GE):
        if max_disjoint_paths(V, E - {e}, starts(R), ends(R)) >= r:
            return False
    return True


def minimal_enum(R, GV, GE):
    """def:minimal literally: for every e in E(R)\\E(G) there is no st(R)-en(R)-linkage of order
    |R| in D(R u G)-e (all such linkages enumerated)."""
    V, E = union_graph(R, GV, GE)
    r = len(R)
    for e in link_arcs(R) - frozenset(GE):
        if linkages_between(V, E - {e}, starts(R), ends(R), r):
            return False
    return True


def minimal_other_words(R, GV, GE, cands=None):
    """Line 4069: no linkage in D(R u G) with the same order and terminal sets as R avoids an arc of
    R outside G."""
    V, E = union_graph(R, GV, GE)
    if cands is None:
        cands = same_terminal_linkages(R, V, E)
    need = link_arcs(R) - frozenset(GE)
    for L in cands:
        if not need <= link_arcs(L):
            return False
    return True


def same_terminal_linkages(R, V, E):
    """All linkages in (V, E) with the same order, set of starts and set of ends as R."""
    out = []
    for L in linkages_between(V, E, starts(R), ends(R), len(R)):
        if len(L) == len(R) and starts(L) == starts(R) and ends(L) == ends(R):
            out.append(L)
    return out


def check_linkage(L, E):
    ok = all(is_path(p, E) for p in L)
    vs = [v for p in L for v in p]
    return ok and len(vs) == len(set(vs))


# ----------------------------------------------------------------------------------------------
# lem:reroute-exists
# ----------------------------------------------------------------------------------------------

def test_instance(R, GV, GE, G0E, tag):
    R = frozenset(R)
    GV = frozenset(GV) | frozenset(v for a in GE for v in a)
    GE = frozenset(GE)
    G0E = frozenset(G0E)
    assert G0E <= GE
    V, E = union_graph(R, GV, GE)
    if not check(check_linkage(R, E), "instance-is-linkage", tag):
        return
    cands = same_terminal_linkages(R, V, E)
    check(R in cands, "R-is-candidate", tag)
    m1 = minimal_flow(R, GV, GE)
    m2 = minimal_enum(R, GV, GE)
    m3 = minimal_other_words(R, GV, GE, cands)
    check(m1 == m2, "def:minimal (4063-4067): flow version = enumeration version",
          lambda: "%s R=%s G=%s: %s %s" % (tag, sorted(R), sorted(GE), m1, m2))
    check(m2 == m3, "in-other-words (4069) = def:minimal",
          lambda: "%s R=%s G=%s: %s %s" % (tag, sorted(R), sorted(GE), m2, m3))
    count("instances")
    count("G-minimal" if m1 else "not G-minimal")
    # lem:reroute-exists: lexicographic minimizers of (|E(R')\E(G)|, |E(R')\E(G0)|)
    keyf = lambda L: (len(link_arcs(L) - GE), len(link_arcs(L) - G0E))
    best = min(keyf(L) for L in cands)
    minimizers = [L for L in cands if keyf(L) == best]
    for L in minimizers:
        ok_terms = len(L) == len(R) and starts(L) == starts(R) and ends(L) == ends(R)
        ok_inside = link_arcs(L) <= E and link_verts(L) <= V
        g = minimal_flow(L, GV, GE)
        # D(L u G0): GV contains V(G0) (and possibly further isolated vertices, which do not change
        # whether an st(L)-en(L)-linkage of order |L| exists, since st(L), en(L) lie in V(L))
        g0 = minimal_flow(L, GV, G0E)
        check(ok_terms and ok_inside and g and g0, "lem:reroute-exists(4104-4117)",
              lambda: "%s R=%s G=%s G0=%s minimizer=%s G-min=%s G0-min=%s" %
              (tag, sorted(R), sorted(GE), sorted(G0E), sorted(L), g, g0))
        count("reroute minimizers checked")
        if sorted(tuple(sorted((p[0], p[-1]) for p in L))) != sorted(tuple(sorted((p[0], p[-1]) for p in R))):
            count("reroutings that change the pairing of starts and ends")
    # informative: a minimizer of the first quantity alone need not be G0-minimal
    best1 = min(len(link_arcs(L) - GE) for L in cands)
    for L in cands:
        if len(link_arcs(L) - GE) == best1 and not minimal_flow(L, GV, G0E):
            count("INFO first-quantity minimizers that are not G0-minimal")
            break


# ----------------------------------------------------------------------------------------------
# instance families
# ----------------------------------------------------------------------------------------------

def partitions(m, maxpart=None):
    if maxpart is None:
        maxpart = m
    if m == 0:
        yield ()
        return
    for k in range(min(m, maxpart), 0, -1):
        for rest in partitions(m - k, k):
            yield (k,) + rest


def shapes(n):
    """Rows on the vertices 0..m-1 (consecutive labels), m <= n; vertices m..n-1 are not on rows."""
    for m in range(n + 1):
        for part in partitions(m):
            rows, x = [], 0
            for k in part:
                rows.append(tuple(range(x, x + k)))
                x += k
            yield rows


def all_linkages_on(n):
    """All linkages whose vertices lie in range(n) (labelled): every set partition of a subset into
    ordered sequences."""
    verts = list(range(n))
    out = set()
    for m in range(n + 1):
        for sub in itertools.combinations(verts, m):
            for perm in itertools.permutations(sub):
                for cutmask in range(1 << max(m - 1, 0)):
                    rows, cur = [], [perm[0]] if m else []
                    for i in range(1, m):
                        if cutmask >> (i - 1) & 1:
                            rows.append(tuple(cur))
                            cur = [perm[i]]
                        else:
                            cur.append(perm[i])
                    if cur:
                        rows.append(tuple(cur))
                    out.add(frozenset(rows))
    return sorted(out, key=lambda L: sorted(L))


def random_instance(rng, n):
    verts = list(range(n))
    rng.shuffle(verts)
    r = rng.randint(0, min(4, n))
    m = rng.randint(r, n) if r > 0 else 0
    rowverts = verts[:m]
    cuts = sorted(rng.sample(range(1, m), r - 1)) if r > 1 else []
    bounds = [0] + cuts + [m]
    rows = [tuple(rowverts[bounds[i]:bounds[i + 1]]) for i in range(r)]
    others = verts[m:]
    GV = set(others) | set(v for v in rowverts if rng.random() < 0.5)
    mode = rng.random()
    GE = set()
    if mode < 0.25:
        # G = D(Q) for a random linkage Q (the main use, "Q-minimal")
        pool = verts[:]
        rng.shuffle(pool)
        q = rng.randint(1, 3)
        i = 0
        for _ in range(q):
            ln = rng.randint(1, 4)
            path = pool[i:i + ln]
            i += ln
            if not path:
                break
            GV |= set(path)
            GE |= set(path_arcs(path))
    else:
        p = rng.choice([0.1, 0.2, 0.3, 0.45])
        for a in verts:
            for b in verts:
                if a != b and rng.random() < p:
                    GE.add((a, b))
        # some arcs of the rows are also arcs of G
        for row in rows:
            for a in path_arcs(row):
                if rng.random() < 0.25:
                    GE.add(a)
    GE = {a for a in GE}
    GV |= {v for a in GE for v in a}
    G0E = {a for a in sorted(GE) if rng.random() < 0.5}
    return rows, GV, GE, G0E


# ----------------------------------------------------------------------------------------------
# figures
# ----------------------------------------------------------------------------------------------

def test_fig_minimal():
    print("fig:minimal (lines 4073-4098, caption 4094-4096)")
    R = frozenset([("s", "u", "v", "t")])
    GV = {"u", "g1", "g2", "v"}
    GE = {("u", "g1"), ("g1", "g2"), ("g2", "v")}
    e = ("u", "v")
    V, E = union_graph(R, GV, GE)
    rowverts = {"s", "u", "v", "t"}
    # G is a u-v-path internally disjoint from R
    ok1 = is_path(("u", "g1", "g2", "v"), GE) and not ({"g1", "g2"} & rowverts)
    ok2 = e in link_arcs(R) and e not in GE
    newp = ("s", "u", "g1", "g2", "v", "t")
    ok3 = is_path(newp, E - {e})
    ok4 = not minimal_flow(R, GV, GE) and not minimal_enum(R, GV, GE)
    Rn = frozenset([newp])
    ok5 = minimal_flow(Rn, GV, GE) and minimal_enum(Rn, GV, GE) and minimal_other_words(Rn, GV, GE)
    for ok, what in [(ok1, "G is a u-v-path internally disjoint from R"),
                     (ok2, "e=(u,v) is an arc of R and not of G"),
                     (ok3, "D(R u G)-e contains the s-t-path s,u,g1,g2,v,t"),
                     (ok4, "R is not G-minimal"),
                     (ok5, "the linkage consisting of the new path is G-minimal")]:
        print("  %-60s %s" % (what, "PASS" if ok else "FAIL"))
        check(ok, "fig:minimal", what)


def residual_cycle_instance():
    R = frozenset([("s1", "u", "v", "t1"), ("s2", "x", "y", "z", "t2")])
    GE = {("u", "z"), ("x", "v")}
    GV = {"u", "z", "x", "v"}
    return R, GV, GE


def test_rerouting_changes_pairing():
    print("sec_time_minimal.rerouting (4119-4121) on the instance of fig:residual-cycle (4462-4472)")
    R, GV, GE = residual_cycle_instance()
    V, E = union_graph(R, GV, GE)
    cands = same_terminal_linkages(R, V, E)
    reroutes = [L for L in cands if minimal_flow(L, GV, GE)]
    print("  linkages with the same order and terminal sets: %d; G-minimal among them: %d"
          % (len(cands), len(reroutes)))
    for L in reroutes:
        print("    G-minimal rerouting:", sorted(L))
    pairing = lambda L: sorted((p[0], p[-1]) for p in L)
    ok = (len(reroutes) >= 1 and all(pairing(L) != pairing(R) for L in reroutes)
          and all(len(L) == 2 and starts(L) == starts(R) and ends(L) == ends(R) for L in reroutes))
    print("  every rerouting keeps order/starts/ends and joins s1,s2 to other ends: %s"
          % ("PASS" if ok else "FAIL"))
    check(ok, "rerouting may change pairing (4121)")


def main():
    print("tools/%s: %s" % (__file__.split("/")[-1], __doc__.strip().splitlines()[0]))
    print("(deterministic: fixed seeds; the saved output was produced with pypy3)")
    print()
    rng = random.Random(20261221)
    test_fig_minimal()
    test_rerouting_changes_pairing()

    print("Edge cases")
    # empty linkage; G empty; trivial rows; arcs of R in G; G0 = empty and G0 = G
    edge = [
        ([], set(), set(), set(), "empty linkage, empty G"),
        ([], {0, 1}, {(0, 1)}, set(), "empty linkage, G one arc"),
        ([(0,)], set(), set(), set(), "one trivial row"),
        ([(0, 1)], set(), set(), set(), "one row with one arc, G empty"),
        ([(0, 1), (2, 3)], set(), set(), set(), "two rows, G empty"),
        ([(0, 1)], {0, 1}, {(0, 1)}, set(), "row arc in G, G0 empty"),
        ([(0, 1)], {0, 1}, {(0, 1)}, {(0, 1)}, "row arc in G, G0 = G"),
        ([(0, 1, 2)], {0, 2}, {(0, 2)}, {(0, 2)}, "shortcut arc in G"),
        ([(0, 1), (2,)], {0, 2, 1}, {(0, 2), (2, 1)}, set(), "trivial row blocks a detour"),
        ([(0, 1, 2), (3, 4)], {0, 1, 2, 3, 4}, {(0, 4), (3, 2), (1, 0)}, {(0, 4)}, "two rows crossing"),
    ]
    for rows, GV, GE, G0E, name in edge:
        before = len(FAILS)
        test_instance(rows, GV, GE, G0E, "edge:" + name)
        print("  %-45s G-minimal=%-5s %s" % (name, minimal_flow(frozenset(rows), frozenset(GV) | {v for a in GE for v in a}, frozenset(GE)),
                                            "PASS" if len(FAILS) == before else "FAIL"))

    print("Exhaustive: all instances with at most 3 vertices (all linkages, all G, all G0 <= G)")
    for n in range(0, 4):
        pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
        for R in all_linkages_on(n):
            for gm in range(1 << len(pairs)):
                GE = {pairs[i] for i in range(len(pairs)) if gm >> i & 1}
                GEl = sorted(GE)
                for g0 in range(1 << len(GEl)):
                    G0E = {GEl[i] for i in range(len(GEl)) if g0 >> i & 1}
                    test_instance(R, set(range(n)), GE, G0E, "n=%d" % n)
    print("  instances so far: %d, failures so far: %d" % (COUNTS.get("instances", 0), len(FAILS)))

    print("Exhaustive: all instances with 4 vertices up to relabelling (all arc sets of G, all G0 <= G)")
    n = 4
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    for rows in shapes(n):
        for gm in range(1 << len(pairs)):
            GE = {pairs[i] for i in range(len(pairs)) if gm >> i & 1}
            GEl = sorted(GE)
            for g0 in range(1 << len(GEl)):
                G0E = {GEl[i] for i in range(len(GEl)) if g0 >> i & 1}
                test_instance(rows, set(range(n)), GE, G0E, "n=4")
    print("  instances so far: %d, failures so far: %d" % (COUNTS.get("instances", 0), len(FAILS)))

    print("Random instances with 5 to 9 vertices (seeded)")
    for it in range(60000):
        n = rng.randint(5, 9)
        rows, GV, GE, G0E = random_instance(rng, n)
        test_instance(rows, GV, GE, G0E, "random#%d" % it)
    # random G-minimal instances obtained by rerouting are covered by the minimizer checks above

    print()
    print("Counts:")
    for k in sorted(COUNTS):
        print("  %-60s %d" % (k, COUNTS[k]))
    print()
    print("def:minimal (4063-4067): flow version = enumeration version on all instances: %s"
          % ("PASS" if not [f for f in FAILS if f[0].startswith("def:minimal")] else "FAIL"))
    print("in other words (4069): equivalent to def:minimal on all instances: %s"
          % ("PASS" if not [f for f in FAILS if f[0].startswith("in-other-words")] else "FAIL"))
    print("fig:minimal (4073-4098) and rerouting may change the pairing (4121): %s"
          % ("PASS" if not [f for f in FAILS if f[0].startswith(("fig:", "rerouting"))] else "FAIL"))
    print("lem:reroute-exists (4104-4117): every lexicographic minimizer is G- and G0-minimal: %s"
          % ("PASS" if not [f for f in FAILS if f[0].startswith("lem:reroute")] else "FAIL"))
    if FAILS:
        print("RESULT: FAIL (%d failures)" % len(FAILS))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
