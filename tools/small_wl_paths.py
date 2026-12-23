#!/usr/bin/env pypy3
# -*- coding: utf-8 -*-
"""
Small-case tests for well-linkedness, linked sets, paths and cycles of well-linked sets, parts,
trims, and the figures fig:trim and fig:parts-concat of main.tex.

Run:  pypy3 tools/small_wl_paths.py        (python3 also works, more slowly)

All notions are implemented literally from Section 3 of main.tex.  Linkages are found by
augmenting paths in the vertex-split digraph; the existence of a linkage of order s is the
statement "a family of s pairwise disjoint X-Y-paths exists", decided by this maximum flow
(the flow is decomposed into explicit paths, which are re-checked).

Claims tested (labels and lines of main.tex):
  def:linked (3462-3466), obs:linked (3473-3482) items (i)-(iii), and the remark of line 3469
      that a linked set need not be well-linked to itself (minimal example searched exhaustively).
  def:wl-path (3487-3497), obs:wl-basic (3515-3526), rem:restrict (3530-3538),
      lem:reverse (3543-3548), def:part (3584-3593), lem:s3-parts (3675-3722) items (i)-(iii),
      obs:concat (3370-3387) as used in lem:s3-parts (iii),
      lem:consecutive (3724-3736) and its footnote (3732-3734), including the three other
      combinations of interfaces stated in HKMM26a Lemma 8.4,
      def:wl-cycle (3552-3560) and rem:cycle (3568-3575), including length 1 and 2.
  def:trim (3314-3325) and fig:trim (3327-3357).
  fig:parts-concat (3595-3670): an explicit instance with the data of the figure.
Random instances use fixed seeds.  Exit status is nonzero if a check fails.
"""
import sys
import random
import itertools
import subprocess
import time

FAILS = []
NCHECK = [0]
INFO = []


def check(cond, label, detail=""):
    NCHECK[0] += 1
    if not cond:
        FAILS.append((label, detail))
        if len(FAILS) <= 30:
            print("  FAIL", label, detail)
    return cond


# ---------------------------------------------------------------- subgraphs and paths

class G(object):
    """A digraph (or a subgraph of one): a vertex set and a set of arcs between its vertices."""

    def __init__(self, verts, arcs):
        self.V = frozenset(verts)
        self.E = frozenset(arcs)
        for (u, v) in self.E:
            assert u != v and u in self.V and v in self.V, (u, v)
        self.out = {x: [] for x in self.V}
        self.inn = {x: [] for x in self.V}
        for (u, v) in sorted(self.E):
            self.out[u].append(v)
            self.inn[v].append(u)

    def rev(self):
        return G(self.V, [(v, u) for (u, v) in self.E])

    def sub_of(self, other):
        return self.V <= other.V and self.E <= other.E

    def union(self, other):
        return G(self.V | other.V, self.E | other.E)


def path_arcs(Q):
    return set(zip(Q, Q[1:]))


def is_path(D, Q):
    return (len(Q) >= 1 and len(set(Q)) == len(Q) and all(x in D.V for x in Q)
            and all(a in D.E for a in zip(Q, Q[1:])))


def path_graph(Q):
    return G(Q, path_arcs(Q))


def family_graph(paths):
    V = set()
    E = set()
    for Q in paths:
        V |= set(Q)
        E |= path_arcs(Q)
    return G(V, E)


def is_linkage(D, R):
    seen = set()
    for Q in R:
        if not is_path(D, Q):
            return False
        if seen & set(Q):
            return False
        seen |= set(Q)
    return True


def is_XY_linkage(D, R, X, Y):
    return is_linkage(D, R) and all(Q[0] in X and Q[-1] in Y for Q in R)


def link(F, X, Y, s=None, rng=None):
    """Find a maximum family of pairwise disjoint X-Y-paths in F (or one of order s if s is given and
    reachable); returns a list of paths.  Vertex capacities 1 via splitting; augmenting paths by BFS
    (neighbour order shuffled if rng is given)."""
    X = [x for x in X if x in F.V]
    Y = set(y for y in Y if y in F.V)
    # nodes: ('i', v), ('o', v), 'S', 'T'
    cap = {}
    adj = {}

    def add(a, b, c):
        cap[(a, b)] = cap.get((a, b), 0) + c
        cap.setdefault((b, a), 0)
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    verts = sorted(F.V, key=repr)
    if rng is not None:
        rng.shuffle(verts)
    for v in verts:
        add(('i', v), ('o', v), 1)
    arcs = sorted(F.E, key=repr)
    if rng is not None:
        rng.shuffle(arcs)
    for (u, v) in arcs:
        add(('o', u), ('i', v), 1)
    for x in X:
        add('S', ('i', x), 1)
    for y in sorted(Y, key=repr):
        add(('o', y), 'T', 1)
    flow = 0
    while s is None or flow < s:
        par = {'S': None}
        q = ['S']
        k = 0
        while k < len(q) and 'T' not in par:
            a = q[k]
            k += 1
            for b in adj.get(a, []):
                if b not in par and cap[(a, b)] > 0:
                    par[b] = a
                    q.append(b)
        if 'T' not in par:
            break
        b = 'T'
        while par[b] is not None:
            a = par[b]
            cap[(a, b)] -= 1
            cap[(b, a)] += 1
            b = a
        flow += 1
    # decompose: follow saturated split arcs
    paths = []
    used_out = {}
    for (a, b), c in cap.items():
        pass
    for x in X:
        if cap.get(('S', ('i', x)), 1) == 0:
            Q = [x]
            v = x
            while True:
                # does v end here?
                if v in Y and cap.get((('o', v), 'T'), 1) == 0 and (('o', v), 'T') not in used_out:
                    used_out[(('o', v), 'T')] = True
                    break
                nxt = None
                for w in F.out[v]:
                    if cap.get((('o', v), ('i', w)), 1) == 0 and ((v, w) not in used_out):
                        nxt = w
                        break
                if nxt is None:
                    break
                used_out[(v, nxt)] = True
                Q.append(nxt)
                v = nxt
            paths.append(Q)
    return paths


def has_linkage(F, X, Y, s):
    if s == 0:
        return True
    R = link(F, X, Y, s)
    ok = len(R) >= s
    if ok:
        assert is_XY_linkage(F, R, set(X), set(Y)), (R, X, Y)
    return ok


def subsets(X, k):
    return itertools.combinations(sorted(X, key=repr), k)


def well_linked(F, X, Y):
    """def:linked: X is well-linked to Y in F."""
    for k in range(1, min(len(X), len(Y)) + 1):
        for Xp in subsets(X, k):
            for Yp in subsets(Y, k):
                if not has_linkage(F, Xp, Yp, k):
                    return False
    return True


def linked_set(F, X):
    """def:linked: X is a linked set in F."""
    Xs = sorted(X, key=repr)
    for k in range(1, len(Xs) // 2 + 1):
        for X1 in itertools.combinations(Xs, k):
            rest = [x for x in Xs if x not in X1]
            for X2 in itertools.combinations(rest, k):
                if not has_linkage(F, X1, X2, k):
                    return False
    return True


# ---------------------------------------------------------------- paths of well-linked sets

class WLP(object):
    """Data of a path of well-linked sets: clusters S[a..b] (G objects), interfaces A, B (sets),
    linkages P[i] for a <= i < b (lists of paths).  Indices are those of the paper."""

    def __init__(self, a, b, S, A, B, P):
        self.a, self.b = a, b
        self.S, self.A, self.B, self.P = S, A, B, P

    def sub(self, i, j):
        return WLP(i, j, {h: self.S[h] for h in range(i, j + 1)}, {h: self.A[h] for h in range(i, j + 1)},
                   {h: self.B[h] for h in range(i, j + 1)}, {h: self.P[h] for h in range(i, j)})

    def union(self):
        V, E = set(), set()
        for h in range(self.a, self.b + 1):
            V |= self.S[h].V
            E |= self.S[h].E
        for h in range(self.a, self.b):
            F = family_graph(self.P[h])
            V |= F.V
            E |= F.E
        return G(V, E)

    def part(self, i, j):
        """def:part: D_{i,j}."""
        V, E = set(), set()
        for h in range(i, j + 1):
            V |= self.S[h].V
            E |= self.S[h].E
        for h in range(i, j):
            F = family_graph(self.P[h])
            V |= F.V
            E |= F.E
        return G(V, E)


def is_wl_path(D, p, w, why=None):
    """def:wl-path, literally (lines 3487-3497), with clusters numbered a..b (line 3510)."""
    def bad(msg):
        if why is not None:
            why.append(msg)
        return False

    if w < 1 or p.b < p.a:
        return bad("w or length")
    idx = list(range(p.a, p.b + 1))
    for h in idx:
        if not p.S[h].sub_of(D):
            return bad("cluster not subgraph")
    for h, g in itertools.combinations(idx, 2):
        if p.S[h].V & p.S[g].V:
            return bad("clusters meet")
    for h in idx:
        A, B = p.A[h], p.B[h]
        if not (A <= p.S[h].V and B <= p.S[h].V and not (A & B) and len(A) == w and len(B) == w):
            return bad("interfaces")
        if not well_linked(p.S[h], A, B):
            return bad("A not well-linked to B in cluster %d" % h)
    allv = []
    for i in range(p.a, p.b):
        R = p.P[i]
        if len(R) != w or not is_XY_linkage(D, R, p.B[i], p.A[i + 1]):
            return bad("P_%d not a B-A linkage of order w" % i)
        for Q in R:
            inner = set(Q[1:-1])
            if inner & (p.S[i].V | p.S[i + 1].V):
                return bad("P_%d not internally disjoint" % i)
            for h in idx:
                if h not in (i, i + 1) and set(Q) & p.S[h].V:
                    return bad("P_%d meets another cluster" % i)
        allv.append(set().union(*[set(Q) for Q in R]))
    for x, y in itertools.combinations(allv, 2):
        if x & y:
            return bad("linkages meet")
    return True


def is_good(D, p):
    return well_linked(D, p.B[p.b], p.A[p.a])


def is_wl_cycle(D, p, ret, w, why=None):
    """def:wl-cycle (lines 3552-3560): p is a path of length l-1 (clusters 0..l-1) and ret the return
    linkage from B(S_{l-1}) to A(S_0); its paths meet the path only in their own end vertices."""
    if not is_wl_path(D, p, w, why):
        return False
    if len(ret) != w or not is_XY_linkage(D, ret, p.B[p.b], p.A[p.a]):
        if why is not None:
            why.append("return linkage")
        return False
    U = set()
    for h in range(p.a, p.b + 1):
        U |= p.S[h].V
    for h in range(p.a, p.b):
        for Q in p.P[h]:
            U |= set(Q)
    for R in ret:
        if not (set(R) & U) <= {R[0], R[-1]}:
            if why is not None:
                why.append("return path meets the path")
            return False
    return True


# ---------------------------------------------------------------- random generators

class Namer(object):
    def __init__(self):
        self.k = 0

    def __call__(self, tag):
        self.k += 1
        return "%s%d" % (tag, self.k)


def random_cluster(rng, nm, w, i):
    """A random cluster with interfaces A, B of size w such that A is well-linked to B in it."""
    for attempt in range(200):
        A = [nm("a%d_" % i) for _ in range(w)]
        B = [nm("b%d_" % i) for _ in range(w)]
        extra = [nm("s%d_" % i) for _ in range(rng.randint(0, 3))]
        V = A + B + extra
        kind = rng.random()
        E = set()
        if kind < 0.25:
            # the cluster of the footnote: all arcs from A to B (plus nothing else)
            E = set((x, y) for x in A for y in B)
        elif kind < 0.5:
            # a hub cycle: A -> cycle -> B, with w hub vertices
            hub = [nm("h%d_" % i) for _ in range(w)]
            V += hub
            for t in range(w):
                E.add((A[t], hub[t]))
                E.add((hub[t], B[(t + rng.randint(0, w - 1)) % w]))
                if w >= 2:
                    E.add((hub[t], hub[(t + 1) % w]))
            for x in extra:
                if rng.random() < 0.5:
                    E.add((rng.choice(A + hub), x))
                    E.add((x, rng.choice(hub + B)))
        else:
            p = rng.choice([0.2, 0.35, 0.5])
            for u in V:
                for v in V:
                    if u != v and rng.random() < p:
                        E.add((u, v))
        S = G(V, E)
        if well_linked(S, set(A), set(B)):
            return S, set(A), set(B)
    S = G(A + B, [(x, y) for x in A for y in B])
    return S, set(A), set(B)


def random_wl_path(rng, w, ell, noise=0.05, sub=0.5):
    nm = Namer()
    S, A, B, P = {}, {}, {}, {}
    V, E = set(), set()
    for i in range(ell + 1):
        S[i], A[i], B[i] = random_cluster(rng, nm, w, i)
        V |= S[i].V
        E |= S[i].E
    for i in range(ell):
        Bs = sorted(B[i])
        As = sorted(A[i + 1])
        rng.shuffle(As)
        R = []
        for x, y in zip(Bs, As):
            Q = [x]
            while rng.random() < sub and len(Q) < 4:
                Q.append(nm("p%d_" % i))
            Q.append(y)
            R.append(Q)
            V |= set(Q)
            E |= path_arcs(Q)
        P[i] = R
    # a return gadget from B(S_l) to A(S_0), so that about half of the instances are good
    r = rng.random()
    if r < 0.3:
        E |= set((x, y) for x in B[ell] for y in A[0] if x != y)
    elif r < 0.55:
        hub = [nm("g") for _ in range(w)]
        V |= set(hub)
        for t, x in enumerate(sorted(B[ell])):
            E.add((x, hub[t]))
        for t in range(w):
            if w >= 2:
                E.add((hub[t], hub[(t + 1) % w]))
            E.add((hub[t], sorted(A[0])[(t + rng.randint(0, w - 1)) % w]))
    for _ in range(rng.randint(0, 3)):
        V.add(nm("x"))
    Vl = sorted(V)
    for u in Vl:
        for v in Vl:
            if u != v and rng.random() < noise:
                E.add((u, v))
    D = G(V, E)
    return D, WLP(0, ell, S, A, B, P)


def all_paths(D, starts, ends, limit=3000, budget=20000):
    """Paths from starts to ends, by depth-first search; stops after `limit` paths or after
    `budget` search steps (so that dense random digraphs do not make the search explode)."""
    res = []
    ends = set(ends)
    steps = [0]

    def rec(Q):
        steps[0] += 1
        if len(res) >= limit or steps[0] > budget:
            return
        if Q[-1] in ends:
            res.append(list(Q))
        for v in D.out[Q[-1]]:
            if v not in Q:
                Q.append(v)
                rec(Q)
                Q.pop()

    for s in sorted(starts):
        rec([s])
    return res


# ---------------------------------------------------------------- nauty digraphs

def nauty_digraphs(n):
    g = subprocess.run(["geng", "-q", str(n)], capture_output=True, check=True).stdout
    out = subprocess.run(["directg", "-q", "-T"], input=g, capture_output=True, check=True).stdout
    res = []
    for line in out.decode().split("\n"):
        if not line.strip():
            continue
        a = list(map(int, line.split()))
        nn, m = a[0], a[1]
        res.append(G(range(nn), [(a[2 + 2 * i], a[3 + 2 * i]) for i in range(m)]))
    return res


def powerset(X):
    X = sorted(X)
    for k in range(len(X) + 1):
        for c in itertools.combinations(X, k):
            yield frozenset(c)


# ---------------------------------------------------------------- tests: linked sets

def test_linked(rng):
    print("== def:linked (3462-3466), obs:linked (3473-3482), remark of line 3469")
    t0 = time.time()
    counts = {"pairs": 0, "linked_not_selfwl": 0}
    smallest = None
    for n in range(1, 5):
        for F in nauty_digraphs(n):
            Fr = F.rev()
            P = list(powerset(F.V))
            wl = {}
            for X in P:
                for Y in P:
                    wl[(X, Y)] = well_linked(F, X, Y)
            wlr = {}
            for X in P:
                for Y in P:
                    wlr[(X, Y)] = well_linked(Fr, X, Y)
            ls = {X: linked_set(F, X) for X in P}
            for X in P:
                for Y in P:
                    counts["pairs"] += 1
                    # (iii) reversal
                    check(wl[(X, Y)] == wlr[(Y, X)], "obs:linked (iii) reversal", str((sorted(F.E), X, Y)))
                    # (i) subsets: removing one element of X or of Y keeps well-linkedness
                    if wl[(X, Y)]:
                        for x in X:
                            check(wl[(X - {x}, Y)], "obs:linked (i) subsets", str((sorted(F.E), X, Y)))
                        for y in Y:
                            check(wl[(X, Y - {y})], "obs:linked (i) subsets", str((sorted(F.E), X, Y)))
                # (i) subsets of linked sets are linked
                if ls[X]:
                    for x in X:
                        check(ls[X - {x}], "obs:linked (i) linked subsets", str((sorted(F.E), X)))
                # well-linked to itself implies linked set
                if wl[(X, X)]:
                    check(ls[X], "well-linked to itself => linked set", str((sorted(F.E), X)))
                # linked set but not well-linked to itself
                if ls[X] and not wl[(X, X)]:
                    counts["linked_not_selfwl"] += 1
                    if smallest is None or (len(X), len(F.V), len(F.E)) < smallest[0]:
                        smallest = ((len(X), len(F.V), len(F.E)), sorted(F.E), sorted(X))
                if len(X) <= 2:
                    check(ls[X] == wl[(X, X)], "|X|<=2: linked set iff well-linked to itself",
                          str((sorted(F.E), X)))
                if len(X) <= 1:
                    check(ls[X], "sets of size <= 1 are linked", str((sorted(F.E), X)))
            # (ii) supergraphs: add one arc (every missing arc for n <= 3, two random ones for n = 4)
            missing = sorted((u, v) for u in F.V for v in F.V if u != v and (u, v) not in F.E)
            if n == 4 and len(missing) > 2:
                missing = rng.sample(missing, 2)
            for e in missing:
                F2 = G(F.V, F.E | {e})
                for X in P:
                    if ls[X]:
                        check(linked_set(F2, X), "obs:linked (ii) linked set in supergraph",
                              str((sorted(F.E), e, X)))
                    for Y in P:
                        if wl[(X, Y)]:
                            check(well_linked(F2, X, Y), "obs:linked (ii) supergraph",
                                  str((sorted(F.E), e, X, Y)))
    # adding a vertex (supergraph with more vertices)
    print("  all digraphs with 1..4 vertices, all X, Y: %d pairs (X, Y) (%.0fs)" % (counts["pairs"], time.time() - t0))
    print("  obs:linked (i)-(iii); (ii) for supergraphs obtained by adding one arc (all arcs for n <= 3,")
    print("    two random arcs for n = 4): PASS" if not FAILS else "  see FAILs")
    print("  line 3469: linked sets that are not well-linked to themselves: %d (with |X| <= 2: none);"
          % counts["linked_not_selfwl"])
    print("    a smallest example (|X|, n, m) = %s: arcs %s, X = %s" % smallest)
    # the directed triangle
    C3 = G([0, 1, 2], [(0, 1), (1, 2), (2, 0)])
    X = {0, 1, 2}
    check(linked_set(C3, X) and not well_linked(C3, X, X), "line 3469 directed triangle example")
    check(not has_linkage(C3, [0, 1], [1, 2], 2), "directed triangle: no {0,1}-{1,2}-linkage of order 2")
    print("  directed triangle: V is a linked set, not well-linked to itself ({0,1} -> {1,2} fails): PASS")
    check(smallest is not None and smallest[0][0] == 3, "smallest linked-not-self-wl set has 3 vertices")


# ---------------------------------------------------------------- tests: paths of well-linked sets

def reverse_wlp(p):
    """lem:reverse: reverse clusters and joining paths, reverse the order, exchange interfaces."""
    a, b = p.a, p.b
    S, A, B, P = {}, {}, {}, {}
    for h in range(a, b + 1):
        hh = a + b - h
        S[hh] = p.S[h].rev()
        A[hh] = p.B[h]
        B[hh] = p.A[h]
    for i in range(a, b):
        # P_i runs from B(S_i) to A(S_{i+1}); reversed it runs from A(S_{i+1}) = B'(S'_{a+b-i-1})
        # to B(S_i) = A'(S'_{a+b-i})
        P[a + b - i - 1] = [list(reversed(Q)) for Q in p.P[i]]
    return WLP(a, b, S, A, B, P)


def restrict_wlp(rng, p, wp):
    """rem:restrict: a consistent restriction to width wp, with random independent choices."""
    a, b = p.a, p.b
    A, B, P = {}, {}, {}
    for i in range(a, b):
        P[i] = rng.sample(p.P[i], wp)
        B[i] = set(Q[0] for Q in P[i])
        A[i + 1] = set(Q[-1] for Q in P[i])
    A[a] = set(rng.sample(sorted(p.A[a]), wp))
    B[b] = set(rng.sample(sorted(p.B[b]), wp))
    return WLP(a, b, dict(p.S), A, B, P)


def test_wl_paths(rng, count):
    print("== def:wl-path, obs:wl-basic, rem:restrict, lem:reverse, def:part, lem:s3-parts,")
    print("   lem:consecutive: %d random paths of well-linked sets (w in 1..3, length 0..4)" % count)
    t0 = time.time()
    st = {"good": 0, "paths_i": 0, "concat": 0, "concat_trivial": 0, "combo": {}}
    for it in range(count):
        w = rng.choice([1, 2, 2, 3, 3])
        ell = rng.choice([0, 1, 2, 3, 4] if w <= 2 else [0, 1, 2, 3])
        D, p = random_wl_path(rng, w, ell, noise=rng.choice([0.0, 0.02, 0.06]), sub=rng.choice([0.0, 0.4]))
        why = []
        check(is_wl_path(D, p, w, why), "generator: def:wl-path", str(why))
        good = is_good(D, p)
        st["good"] += good
        Dr = D.rev()
        U = p.union()
        # obs:wl-basic (i): all B(S_i)-A(S_{i+1}) paths of D (up to a cap)
        for i in range(ell):
            clusters = [p.S[h].V for h in range(ell + 1)]
            allc = set().union(*clusters)
            for R in all_paths(D, p.B[i], p.A[i + 1], limit=400):
                st["paths_i"] += 1
                inner = set(R[1:-1])
                cond1 = (not inner & (p.S[i].V | p.S[i + 1].V)) and all(
                    not (set(R) & p.S[h].V) for h in range(ell + 1) if h not in (i, i + 1))
                cond2 = (set(R) & allc) <= {R[0], R[-1]}
                check(cond1 == cond2, "obs:wl-basic (i) equivalence", str(R))
                if cond1:
                    check(set(R) & p.S[i].V == {R[0]} and set(R) & p.S[i + 1].V == {R[-1]},
                          "obs:wl-basic (i) intersections", str(R))
        # obs:wl-basic (ii): sub-paths
        for i in range(ell + 1):
            for j in range(i, ell + 1):
                check(is_wl_path(D, p.sub(i, j), w), "obs:wl-basic (ii)", "%d %d" % (i, j))
        # obs:wl-basic (iii): in F with U <= F <= D, and goodness in F implies goodness in D
        Fv = set(U.V) | set(x for x in D.V if rng.random() < 0.5)
        Fe = set(U.E) | set(e for e in D.E if e[0] in Fv and e[1] in Fv and rng.random() < 0.5)
        F = G(Fv, Fe)
        check(is_wl_path(F, p, w), "obs:wl-basic (iii) path in F containing the union")
        if is_good(F, p):
            check(good, "obs:wl-basic (iii) good in F => good in D")
        # rem:restrict
        for wp in range(1, w + 1):
            pr = restrict_wlp(rng, p, wp)
            why = []
            check(is_wl_path(D, pr, wp, why), "rem:restrict is a path of width w'", str(why))
            check(pr.union().sub_of(U), "rem:restrict union is a subgraph of the union")
            if good:
                check(is_good(D, pr), "rem:restrict good if original good")
        # lem:reverse
        prv = reverse_wlp(p)
        why = []
        check(is_wl_path(Dr, prv, w, why), "lem:reverse is a path in D^rev", str(why))
        Ur = prv.union()
        check(Ur.V == U.V and Ur.E == set((v, u) for (u, v) in U.E), "lem:reverse union is reversed")
        check(is_good(Dr, prv) == good, "lem:reverse good iff good")
        # def:part and lem:s3-parts (i), (ii)
        parts = {(i, j): p.part(i, j) for i in range(ell + 1) for j in range(i, ell + 1)}
        for i in range(ell + 1):
            check(parts[(i, i)].V == p.S[i].V and parts[(i, i)].E == p.S[i].E, "def:part D_ii = S_i")
        check(parts[(0, ell)].V == U.V and parts[(0, ell)].E == U.E, "def:part D_0l = union")
        for (i, j), X in parts.items():
            for (k, l), Y in parts.items():
                if j < k:
                    check(not (X.V & Y.V), "lem:s3-parts (i) disjoint intervals => disjoint parts")
                if j == k:
                    check(X.V & Y.V == p.S[j].V, "lem:s3-parts (i) V(D_ij) cap V(D_jj') = V(S_j)")
        for g in range(ell):
            for R in p.P[g]:
                for i in range(0, g + 1):
                    check(set(R) & parts[(i, g)].V == {R[0]}, "lem:s3-parts (ii) meets D_ig only in st(R)")
                for j in range(g + 1, ell + 1):
                    check(set(R) & parts[(g + 1, j)].V == {R[-1]}, "lem:s3-parts (ii) meets D_g+1,j only in en(R)")
                for (a, b), X in parts.items():
                    if b < g or a > g + 1:
                        check(not (set(R) & X.V), "lem:s3-parts (ii) avoids far parts")
                for h in range(ell):
                    for R2 in p.P[h]:
                        if R2 is not R:
                            check(not (set(R) & set(R2)), "lem:s3-parts (ii) avoids other joining paths")
        # lem:s3-parts (iii): random alternating concatenations
        for rep in range(3):
            res = random_concat(rng, D, p, parts, w, ell, st)
        # lem:consecutive and the other three combinations (HKMM26a Lemma 8.4)
        for i in range(ell + 1):
            for j in range(i, ell + 1):
                Dij = parts[(i, j)]
                check(well_linked(Dij, p.A[i], p.B[j]), "lem:consecutive A(S_i) -> B(S_j) in D_ij",
                      "w=%d i=%d j=%d" % (w, i, j))
                if i < j:
                    for name, X, Y in (("A->A", p.A[i], p.A[j]), ("B->B", p.B[i], p.B[j]),
                                       ("B->A", p.B[i], p.A[j])):
                        key = (name, "j=i+1" if j == i + 1 else "j>=i+2", w)
                        ok = well_linked(Dij, X, Y)
                        a = st["combo"].setdefault(key, [0, 0])
                        a[0] += ok
                        a[1] += 1
    print("  instances: %d (good: %d), B-A paths examined for obs:wl-basic (i): %d, time %.0fs" %
          (count, st["good"], st["paths_i"], time.time() - t0))
    print("  lem:s3-parts (iii): %d alternating concatenations checked (%d with a trivial path)" %
          (st["concat"], st["concat_trivial"]))
    print("  lem:consecutive (paper's case A(S_i) -> B(S_j), all 0 <= i <= j <= l): %s" %
          ("PASS" if not [f for f in FAILS if "consecutive" in f[0]] else "FAIL"))
    print("  other combinations of HKMM26a Lemma 8.4 in D_ij (information; held / tested):")
    for key in sorted(st["combo"]):
        print("    %-5s %-8s w=%d: %d / %d" % (key[0], key[1], key[2], st["combo"][key][0], st["combo"][key][1]))
    for key in sorted(st["combo"]):
        if key[0] != "B->A" or key[1] != "j=i+1" or key[2] == 1:
            check(st["combo"][key][0] == st["combo"][key][1],
                  "combination %s %s w=%d always holds (expected from the proof pattern)" % key)


def random_concat(rng, D, p, parts, w, ell, st):
    """lem:s3-parts (iii) on a random choice of intervals, s, linkages L_mu and sublinkages M_mu."""
    a1 = rng.randint(0, ell)
    bm = rng.randint(a1, ell)
    cuts = sorted(rng.sample(range(a1, bm), rng.randint(0, bm - a1)))
    alphas = [a1] + [c + 1 for c in cuts]
    betas = cuts + [bm]
    m = len(alphas)
    s = rng.randint(0, w)
    M = {}
    for mu in range(m - 1):
        M[mu] = rng.sample(p.P[betas[mu]], s)
    L = {}
    for mu in range(m):
        part = parts[(alphas[mu], betas[mu])]
        if mu > 0:
            X = [Q[-1] for Q in M[mu - 1]]
        else:
            # arbitrary starts: from A(S_alpha) or arbitrary vertices of the part
            cand = sorted(p.A[alphas[0]]) if rng.random() < 0.5 else sorted(part.V)
            X = rng.sample(cand, min(len(cand), s + rng.randint(0, 2)))
        if mu < m - 1:
            Y = [Q[0] for Q in M[mu]]
        else:
            cand = sorted(p.B[betas[-1]]) if rng.random() < 0.5 else sorted(part.V)
            Y = rng.sample(cand, min(len(cand), s + rng.randint(0, 2)))
        R = link(part, X, Y, s, rng)
        if len(R) < s:
            if 0 < mu < m - 1:
                check(False, "lem:consecutive gives the inner linkages L_mu", str((alphas, betas, mu)))
            return False
        # the inner L_mu must have exactly the prescribed starts / ends
        if mu > 0:
            check(set(Q[0] for Q in R) == set(X), "L_mu starts at en(M_mu-1)")
        if mu < m - 1:
            check(set(Q[-1] for Q in R) == set(Y), "L_mu ends at st(M_mu)")
        L[mu] = R
    st["concat"] += 1
    if any(len(Q) == 1 for mu in L for Q in L[mu]):
        st["concat_trivial"] += 1
    # obs:concat hypotheses for the sequence L_1, M_1, L_2, ..., L_m
    seq = []
    for mu in range(m):
        seq.append(L[mu])
        if mu < m - 1:
            seq.append(M[mu])
    for c in range(len(seq)):
        Vc = set().union(*[set(Q) for Q in seq[c]]) if seq[c] else set()
        for c2 in range(c + 1, len(seq)):
            Vc2 = set().union(*[set(Q) for Q in seq[c2]]) if seq[c2] else set()
            if c2 == c + 1:
                check(Vc & Vc2 == set(Q[-1] for Q in seq[c]), "obs:concat consecutive meet in ends")
                check(set(Q[-1] for Q in seq[c]) == set(Q[0] for Q in seq[c2]), "obs:concat en = st")
            else:
                check(not (Vc & Vc2), "obs:concat far linkages disjoint")
    # concatenation
    Qs = []
    pieces_all = []
    for L1 in L[0]:
        pieces = [L1]
        cur = L1
        for c in range(1, len(seq)):
            nxt = [Q for Q in seq[c] if Q[0] == cur[-1]]
            check(len(nxt) == 1, "obs:concat unique next piece")
            cur = nxt[0]
            pieces.append(cur)
        Q = list(pieces[0])
        for pc in pieces[1:]:
            Q += pc[1:]
        Qs.append(Q)
        pieces_all.append(pieces)
    Dab = parts[(alphas[0], betas[-1])]
    check(len(Qs) == s and is_linkage(Dab, Qs), "lem:s3-parts (iii) linkage of order s in D_a1,bm")
    check(set(Q[0] for Q in Qs) == set(Q[0] for Q in L[0]), "lem:s3-parts (iii) starts")
    check(set(Q[-1] for Q in Qs) == set(Q[-1] for Q in L[m - 1]), "lem:s3-parts (iii) ends")
    for c in range(len(seq)):
        used = [pcs[c] for pcs in pieces_all]
        check(sorted(map(tuple, used)) == sorted(map(tuple, seq[c])), "lem:s3-parts (iii) each path used once")
    for Q, pcs in zip(Qs, pieces_all):
        Lp = pcs[0::2]
        Mp = pcs[1::2]
        pos = {x: k for k, x in enumerate(Q)}

        def Qmn(mu, nu):
            seg = list(Lp[mu])
            for k in range(mu, nu):
                seg += Mp[k][1:]
                seg += Lp[k + 1][1:]
            return seg

        for mu in range(m):
            for nu in range(mu, m):
                part = parts[(alphas[mu], betas[nu])]
                seg = Qmn(mu, nu)
                interV = set(Q) & part.V
                interE = path_arcs(Q) & part.E
                check(interV == set(seg) and interE == path_arcs(seg),
                      "lem:s3-parts (iii) Q cap D_{alpha_mu,beta_nu} = Q_{mu,nu}",
                      str((alphas, betas, mu, nu)))
        for mu in range(m):
            for nu in range(mu, m):
                for mu2 in range(nu + 1, m):
                    for nu2 in range(mu2, m):
                        A1, A2 = Qmn(mu, nu), Qmn(mu2, nu2)
                        check(max(pos[x] for x in A1) < min(pos[x] for x in A2), "lem:s3-parts (iii) ordering")
        for mu in range(m):
            for nu in range(mu + 1, m):
                Pm = parts[(alphas[mu], betas[mu])]
                Pn = parts[(alphas[nu], betas[nu])]
                big = parts[(alphas[mu], betas[nu])]
                for u in set(Q) & Pm.V:
                    for v in set(Q) & Pn.V:
                        check(pos[u] < pos[v], "lem:s3-parts (iii) u before v")
                        seg = Q[pos[u]:pos[v] + 1]
                        check(set(seg) <= big.V and path_arcs(seg) <= big.E, "lem:s3-parts (iii) Q[u,v] in part")
    return True


def test_footnote():
    print("== footnote of lem:consecutive (lines 3732-3734): B(S_i) -> A(S_{i+1}) fails for w >= 2")
    for w in range(1, 5):
        for ell in range(1, 3):
            S, A, B, P = {}, {}, {}, {}
            V, E = set(), set()
            for h in range(ell + 1):
                A[h] = set("a%d_%d" % (h, t) for t in range(w))
                B[h] = set("b%d_%d" % (h, t) for t in range(w))
                S[h] = G(A[h] | B[h], [(x, y) for x in A[h] for y in B[h]])
                V |= S[h].V
                E |= S[h].E
            for i in range(ell):
                P[i] = [["b%d_%d" % (i, t), "a%d_%d" % (i + 1, t)] for t in range(w)]
                E |= set((Q[0], Q[1]) for Q in P[i])
            D = G(V, E)
            p = WLP(0, ell, S, A, B, P)
            check(is_wl_path(D, p, w), "footnote example is a path of well-linked sets", "w=%d" % w)
            for i in range(ell):
                Dii = p.part(i, i + 1)
                reach = {}
                for b in B[i]:
                    seen = set([b])
                    stack = [b]
                    while stack:
                        x = stack.pop()
                        for y in Dii.out[x]:
                            if y not in seen:
                                seen.add(y)
                                stack.append(y)
                    reach[b] = seen & A[i + 1]
                check(all(len(r) == 1 for r in reach.values()), "footnote: each b reaches one vertex of A(S_i+1)")
                wl = well_linked(Dii, B[i], A[i + 1])
                if w >= 2:
                    check(not wl, "footnote: B(S_i) not well-linked to A(S_i+1) in D_i,i+1", "w=%d" % w)
                else:
                    check(wl, "w=1: B(S_i) is well-linked to A(S_i+1)", "w=%d" % w)
                check(well_linked(Dii, A[i], B[i + 1]), "footnote example: lem:consecutive case holds")
    print("  w = 2, 3, 4 (lengths 1, 2): the example is a path of well-linked sets, each vertex of B(S_i)")
    print("  reaches exactly one vertex of A(S_i+1) in D_i,i+1, and B(S_i) is not well-linked to A(S_i+1);")
    print("  for w = 1 the assertion holds (P_i itself is the linkage): PASS" if not FAILS else "  see FAILs")


def test_wl_cycles(rng, count):
    print("== def:wl-cycle (3552-3560), rem:cycle (3568-3575): %d random cycles, lengths 1..4" % count)
    nl = 0
    for it in range(count):
        w = rng.choice([1, 2, 3])
        ell = rng.choice([1, 1, 2, 3, 4])
        D, p = random_wl_path(rng, w, ell - 1, noise=0.0, sub=rng.choice([0.0, 0.5]))
        nm = Namer()
        ret = []
        V, E = set(D.V), set(D.E)
        As = sorted(p.A[0])
        rng.shuffle(As)
        for x, y in zip(sorted(p.B[ell - 1]), As):
            Q = [x] + ["r%d_%s" % (it, nm("q")) for _ in range(rng.randint(0, 2))] + [y]
            ret.append(Q)
            V |= set(Q)
            E |= path_arcs(Q)
        for _ in range(int(len(V) * 0.05)):
            u, v = rng.sample(sorted(V), 2)
            E.add((u, v))
        D2 = G(V, E)
        why = []
        if not check(is_wl_cycle(D2, p, ret, w, why), "generator: def:wl-cycle", str(why)):
            continue
        nl += 1
        # rem:cycle with indices mod l
        Pall = dict(p.P)
        Pall[ell - 1] = ret
        for i in range(ell):
            for Q in Pall[i]:
                inner = set(Q[1:-1])
                check(not inner & (p.S[i].V | p.S[(i + 1) % ell].V), "rem:cycle internally disjoint")
                for h in range(ell):
                    if h not in (i, (i + 1) % ell):
                        check(not (set(Q) & p.S[h].V), "rem:cycle disjoint from other clusters")
            for j in range(i + 1, ell):
                Vi = set().union(*[set(Q) for Q in Pall[i]])
                Vj = set().union(*[set(Q) for Q in Pall[j]])
                check(not (Vi & Vj), "rem:cycle linkages pairwise disjoint", "l=%d" % ell)
        # the checker rejects a return path through a vertex of a joining path
        if ell >= 3 and w >= 1:
            y = p.P[0][0][-1]  # end of a joining path: a vertex of A(S_1)
            bad = [list(ret[0][:-1]) + [y]]
            badret = bad + ret[1:]
            E2 = set(E) | path_arcs(bad[0])
            check(not is_wl_cycle(G(V, E2), p, badret, w), "def:wl-cycle checker rejects bad return linkage")
    print("  cycles generated and checked: %d; rem:cycle (indices mod l) holds, also for l = 1, 2: %s" %
          (nl, "PASS" if not FAILS else "see FAILs"))


# ---------------------------------------------------------------- trim and figures

def trim(Q, S, T):
    """def:trim: requires Q meets T and Q[st, y] meets S, y the first vertex of Q in T."""
    yi = min(k for k, x in enumerate(Q) if x in T)
    xi = max(k for k in range(yi + 1) if Q[k] in S)
    return Q[xi:yi + 1]


def test_trim(rng, count):
    print("== def:trim (3314-3325) and fig:trim (3327-3357)")
    Q = ["v%d" % i for i in range(1, 9)]
    S = {"v2", "v4", "v7"}
    T = {"v6", "v8"}
    tr = trim(Q, S, T)
    check(tr == ["v4", "v5", "v6"], "fig:trim trim = Q[x,y] = v4 v5 v6", str(tr))
    check(tr[0] == "v4" and tr[-1] == "v6", "fig:trim x = v4, y = v6")
    QS = [x for x in Q if x in S]
    check(tr[0] != QS[0] and tr[0] != QS[-1], "fig:trim x is neither the first nor the last vertex in S")
    check(set(tr) & S == {tr[0]} and set(tr) & T == {tr[-1]}, "fig:trim meets S only in x, T only in y")
    check(min(k for k, x in enumerate(Q) if x in T) == 5, "fig:trim y is the first vertex of Q in T")
    print("  fig:trim data: trim = v4 v5 v6, x neither first (v2) nor last (v7) vertex in S: PASS")
    nlink = 0
    for it in range(count):
        n = rng.randint(4, 9)
        Vs = list(range(n))
        E = set((u, v) for u in Vs for v in Vs if u != v and rng.random() < 0.35)
        D = G(Vs, E)
        k1 = rng.randint(1, n - 1)
        Sx = set(rng.sample(Vs, k1))
        rest = [v for v in Vs if v not in Sx]
        Tx = set(rng.sample(rest, rng.randint(1, len(rest))))
        for Qp in all_paths(D, Vs, Vs, limit=300):
            if not set(Qp) & Tx:
                continue
            yi = min(k for k, x in enumerate(Qp) if x in Tx)
            if not set(Qp[:yi + 1]) & Sx:
                continue
            tq = trim(Qp, Sx, Tx)
            check(set(tq) & Sx == {tq[0]} and set(tq) & Tx == {tq[-1]}, "def:trim meets S, T only in ends")
            check(is_path(D, tq), "def:trim is a subpath")
        R = link(D, Sx, Tx, None, rng)
        if R:
            nlink += 1
            trims = [trim(Qp, Sx, Tx) for Qp in R]
            check(is_XY_linkage(D, trims, Sx, Tx) and len(trims) == len(R), "def:trim trims of a linkage")
            for tq in trims:
                check(set(tq) & (Sx | Tx) <= {tq[0], tq[-1]}, "def:trim linkage meets S u T only in ends")
    print("  random paths and S-T-linkages (%d linkages): trims meet S and T only in their ends, and the" % nlink)
    print("  trims of an S-T-linkage form an S-T-linkage of the same order: %s" % ("PASS" if not FAILS else "see FAILs"))


def test_fig_parts_concat():
    print("== fig:parts-concat (3595-3670): instance with the data of the figure")
    w, ell = 3, 4
    S, A, B, P = {}, {}, {}, {}
    V, E = set(), set()
    internal = {0: ["q0"], 1: ["r1"], 3: ["r3"], 4: ["q4"]}
    internal_arcs = {0: [("q0", "B01")], 1: [("r1", "B13")], 3: [("A32", "r3")], 4: [("A41", "q4")]}
    for i in range(ell + 1):
        A[i] = set("A%d%d" % (i, j) for j in (1, 2, 3))
        B[i] = set("B%d%d" % (i, j) for j in (1, 2, 3))
        Vi = A[i] | B[i] | set(internal.get(i, []))
        Ei = set((x, y) for x in A[i] for y in B[i]) | set(internal_arcs.get(i, []))
        S[i] = G(Vi, Ei)
        V |= Vi
        E |= Ei
    for i in range(ell):
        P[i] = [["B%d%d" % (i, j), "A%d%d" % (i + 1, j)] for j in (1, 2, 3)]
        E |= set((Q[0], Q[1]) for Q in P[i])
    D = G(V, E)
    p = WLP(0, ell, S, A, B, P)
    check(is_wl_path(D, p, w), "fig:parts-concat instance is a path of well-linked sets of width 3, length 4")
    alphas, betas = [0, 2, 3], [1, 2, 4]
    L = {0: [["q0", "B01", "A11", "B11"], ["r1", "B13"]],
         1: [["A21", "B21"], ["A23", "B22"]],
         2: [["A31", "B31", "A41", "q4"], ["A32", "r3"]]}
    M = {0: [["B11", "A21"], ["B13", "A23"]], 1: [["B21", "A31"], ["B22", "A32"]]}
    parts = {(i, j): p.part(i, j) for i in range(ell + 1) for j in range(i, ell + 1)}
    s = 2
    for mu in range(3):
        check(is_linkage(parts[(alphas[mu], betas[mu])], L[mu]) and len(L[mu]) == s,
              "fig:parts-concat L_mu linkage of order 2 in its part", str(mu))
    for mu in range(2):
        check(all(Q in P[betas[mu]] for Q in M[mu]), "fig:parts-concat M_mu sublinkage of P_beta_mu")
        check(set(Q[0] for Q in M[mu]) == set(Q[-1] for Q in L[mu]), "fig:parts-concat st(M) = en(L)")
        check(set(Q[-1] for Q in M[mu]) == set(Q[0] for Q in L[mu + 1]), "fig:parts-concat en(M) = st(L next)")
    # caption: each part contains the linkages between its clusters: here P_0 and P_3
    inside = sorted(set(i for (a, b) in zip(alphas, betas) for i in range(a, b)))
    check(inside == [0, 3], "fig:parts-concat linkages inside the parts are P_0 and P_3", str(inside))
    # P_1 = P_beta_1 and P_2 = P_beta_2 meet the parts only in their end vertices
    for g in (1, 2):
        for R in P[g]:
            for (a, b) in zip(alphas, betas):
                X = parts[(a, b)].V & set(R)
                check(X <= {R[0], R[-1]}, "fig:parts-concat P_1, P_2 meet parts only in end vertices")
    # used and unused lanes
    used = set()
    for mu in L:
        for Q in L[mu]:
            used |= path_arcs(Q)
    for mu in M:
        for Q in M[mu]:
            used |= path_arcs(Q)
    unused = set()
    for i in range(ell):
        for j in (1, 2, 3):
            if ("B%d%d" % (i, j), "A%d%d" % (i + 1, j)) not in used:
                unused.add((i, i + 1, j))
    fig_unused = {(0, 1, 2), (0, 1, 3), (1, 2, 2), (2, 3, 3), (3, 4, 2), (3, 4, 3)}
    check(unused == fig_unused, "fig:parts-concat unused (light blue) lanes as drawn", str(sorted(unused)))
    # D_{alpha_2,beta_3} = D_{2,4} contains D_{2,2}, D_{3,4} and P_2
    D24 = parts[(2, 4)]
    check(parts[(2, 2)].sub_of(D24) and parts[(3, 4)].sub_of(D24) and family_graph(P[2]).sub_of(D24),
          "fig:parts-concat D_2,4 contains D_2,2, D_3,4 and P_2")
    # Q meets D_2,4 exactly in Q_2,3 = L_2 M_2 L_3
    Q = L[0][0] + M[0][0][1:] + L[1][0][1:] + M[1][0][1:] + L[2][0][1:]
    check(is_path(D, Q), "fig:parts-concat Q is a path")
    Q23 = L[1][0] + M[1][0][1:] + L[2][0][1:]
    check(set(Q) & D24.V == set(Q23) and path_arcs(Q) & D24.E == path_arcs(Q23),
          "fig:parts-concat Q cap D_2,4 = Q_2,3")
    for mu in range(3):
        Pm = parts[(alphas[mu], betas[mu])]
        check(set(Q) & Pm.V == set(L[mu][0]) and path_arcs(Q) & Pm.E == path_arcs(L[mu][0]),
              "fig:parts-concat Q cap D_mu,mu = L_mu")
    # the full lemma (iii) on this instance
    st = {"concat": 0, "concat_trivial": 0}
    print("  instance: w = 3, l = 4, intervals [0,1], [2,2], [3,4], s = 2; P_0, P_3 inside the parts;")
    print("  P_1, P_2 meet the parts only in end vertices; unused lanes as drawn; Q cap D_2,4 = L_2 M_2 L_3: %s"
          % ("PASS" if not FAILS else "see FAILs"))


def main():
    rng = random.Random(20261221)
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    t0 = time.time()
    test_trim(rng, 150)
    test_fig_parts_concat()
    test_footnote()
    test_linked(rng)
    test_wl_cycles(rng, 150)
    test_wl_paths(rng, count)
    print()
    print("checks: %d, failures: %d, time %.0fs" % (NCHECK[0], len(FAILS), time.time() - t0))
    if FAILS:
        print("RESULT: FAIL")
        seen = set()
        for f in FAILS:
            if f[0] not in seen:
                seen.add(f[0])
                print("   first failure of:", f)
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
