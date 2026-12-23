#!/usr/bin/env pypy3
# -*- coding: utf-8 -*-
"""
Tests for butterfly contractions and minors, the cylindrical grid, and lem:butterfly-cycles.

Run:  pypy3 tools/small_butterfly_grid.py      (python3 also works, more slowly)

Digraphs up to isomorphism come from nauty (geng | directg); isomorphism classes of the minors are
compared through a canonical form computed by trying all vertex permutations (at most 5 vertices).

Claims tested (labels and lines of main.tex):
  def:butterfly (3917-3922) and fig:butterfly (3924-3972): the contraction of the figure, with every
      claim of the caption.
  par:butterfly-compose (3974-3981): for every digraph D with at most 4 vertices, and for random
      sparse digraphs with 5 vertices, the set of butterfly minors of D in the sense of def:butterfly
      (a subgraph, then butterfly contractions) equals the set obtained when deletions of vertices
      and arcs are allowed between contractions; transitivity is checked directly.
  lem:butterfly-cycles (10015-10033): for every digraph D with at most 5 vertices and every
      butterfly contraction (and, for at most 4 vertices, every butterfly minor M), the largest
      number of pairwise disjoint cycles of length at least l in M is at most that in D, for
      every l >= 2; on G_2, random sequences of contractions and deletions.
  def:cyl-grid (3984-3998): G_k for k = 2..7: the three conditions, the vertices v_{i,j} are
      distinct, the order of the cycles along P_j (line 3994), 2k^2 vertices and 4k^2-2k arcs,
      the isomorphism v_{i,j} -> v_{i,j} between two cylindrical grids of order k built with
      different vertex names; G_k has k disjoint cycles of length 2k (used in cor:younger and
      thm:long-cycle-algorithm).
  prop:grid-lower-bound, proof (4036-4037): the underlying graph of a butterfly contraction is the
      edge contraction of the underlying graph (all digraphs with at most 5 vertices), and the
      underlying graph of G_k contains the k x k grid on the v_{i,j} with i, j in [k] (k = 2..8).
Exit status is nonzero if a check fails.
"""
import sys
import random
import itertools
import subprocess
import time

FAILS = []
NCHECK = [0]


def check(cond, label, detail=""):
    NCHECK[0] += 1
    if not cond:
        FAILS.append((label, detail))
        if len(FAILS) <= 30:
            print("  FAIL", label, detail)
    return cond


# ---------------------------------------------------------------- digraphs as (n, frozenset of arcs)

PERMS = {n: list(itertools.permutations(range(n))) for n in range(0, 7)}


def canon(n, arcs):
    """Canonical form of a digraph on {0..n-1}: lexicographically least sorted arc tuple over all
    vertex permutations, together with n."""
    best = None
    arcs = list(arcs)
    for p in PERMS[n]:
        t = tuple(sorted((p[u], p[v]) for (u, v) in arcs))
        if best is None or t < best:
            best = t
    return (n, best)


def relabel(verts, arcs):
    idx = {v: i for i, v in enumerate(sorted(verts))}
    return len(idx), frozenset((idx[u], idx[v]) for (u, v) in arcs)


def contractible(n, arcs, u, v):
    """def:butterfly: uv is the only arc leaving u or the only arc entering v."""
    if (u, v) not in arcs:
        return False
    outu = sum(1 for (a, b) in arcs if a == u)
    inv = sum(1 for (a, b) in arcs if b == v)
    return outu == 1 or inv == 1


def contract(n, arcs, u, v):
    """Butterfly contraction of uv: delete uv, identify u and v into a new vertex, delete loops,
    replace parallel arcs by single arcs.  The new vertex is labelled 'x'; returns (verts, arcs)."""
    def m(z):
        return "x" if z in (u, v) else z

    verts = set(m(z) for z in range(n))
    new = set()
    for (a, b) in arcs:
        if (a, b) == (u, v):
            continue
        a2, b2 = m(a), m(b)
        if a2 != b2:
            new.add((a2, b2))
    return verts, new


def contract_relabel(n, arcs, u, v):
    verts, new = contract(n, arcs, u, v)
    key = {z: (1, z) if z != "x" else (0, 0) for z in verts}
    order = sorted(verts, key=lambda z: key[z])
    idx = {z: i for i, z in enumerate(order)}
    return len(order), frozenset((idx[a], idx[b]) for (a, b) in new)


CONTR = {}


def contraction_closure(c):
    """All canonical forms reachable from canonical form c by butterfly contractions (incl. c)."""
    if c in CONTR:
        return CONTR[c]
    n, arcs = c
    arcs = frozenset(arcs)
    res = set([c])
    for (u, v) in arcs:
        if contractible(n, arcs, u, v):
            n2, a2 = contract_relabel(n, arcs, u, v)
            res |= contraction_closure(canon(n2, a2))
    CONTR[c] = frozenset(res)
    return CONTR[c]


def subgraphs(n, arcs):
    arcs = sorted(arcs)
    for k in range(n + 1):
        for U in itertools.combinations(range(n), k):
            Us = set(U)
            inside = [e for e in arcs if e[0] in Us and e[1] in Us]
            for r in range(len(inside) + 1):
                for sub in itertools.combinations(inside, r):
                    yield relabel(Us, sub)


MINORS_A = {}


def minors_def(c):
    """def:butterfly: canonical forms of digraphs obtained from a subgraph by butterfly contractions."""
    if c in MINORS_A:
        return MINORS_A[c]
    n, arcs = c
    res = set()
    seen = set()
    for (m, sub) in subgraphs(n, arcs):
        cs = canon(m, sub)
        if cs in seen:
            continue
        seen.add(cs)
        res |= contraction_closure(cs)
    MINORS_A[c] = frozenset(res)
    return MINORS_A[c]


MINORS_B = {}


def minors_interleaved(c):
    """Closure of {c} under single vertex deletions, single arc deletions and butterfly
    contractions, in any order."""
    if c in MINORS_B:
        return MINORS_B[c]
    n, arcs = c
    arcs = frozenset(arcs)
    res = set([c])
    for x in range(n):
        m, a = relabel([z for z in range(n) if z != x], [e for e in arcs if x not in e])
        res |= minors_interleaved(canon(m, a))
    for e in arcs:
        res |= minors_interleaved(canon(n, arcs - {e}))
    for (u, v) in arcs:
        if contractible(n, arcs, u, v):
            n2, a2 = contract_relabel(n, arcs, u, v)
            res |= minors_interleaved(canon(n2, a2))
    MINORS_B[c] = frozenset(res)
    return MINORS_B[c]


def nauty_digraphs(n):
    g = subprocess.run(["geng", "-q", str(n)], capture_output=True, check=True).stdout
    out = subprocess.run(["directg", "-q", "-T"], input=g, capture_output=True, check=True).stdout
    res = []
    for line in out.decode().split("\n"):
        if not line.strip():
            continue
        a = list(map(int, line.split()))
        nn, m = a[0], a[1]
        res.append((nn, frozenset((a[2 + 2 * i], a[3 + 2 * i]) for i in range(m))))
    return res


# ---------------------------------------------------------------- cycles

def cycle_sets(n, arcs, minlen):
    out = [0] * n
    for (u, v) in arcs:
        out[u] |= 1 << v
    res = []
    for C in range(1, 1 << n):
        k = bin(C).count("1")
        if k < max(2, minlen):
            continue
        s = (C & -C).bit_length() - 1
        states = {(1 << s, s)}
        fr = [(1 << s, s)]
        while fr:
            nf = []
            for (S, v) in fr:
                m = out[v] & C & ~S
                while m:
                    b = m & -m
                    w = b.bit_length() - 1
                    m ^= b
                    st = (S | b, w)
                    if st not in states:
                        states.add(st)
                        nf.append(st)
            fr = nf
        if any(S == C and (out[v] >> s) & 1 for (S, v) in states):
            res.append(C)
    return res


def max_packing(sets):
    best = [0]

    def rec(i, used, cnt):
        if cnt + len(sets) - i <= best[0]:
            return
        if i == len(sets):
            best[0] = max(best[0], cnt)
            return
        if not sets[i] & used:
            rec(i + 1, used | sets[i], cnt + 1)
        rec(i + 1, used, cnt)

    rec(0, 0, 0)
    return best[0]


def nu_profile(n, arcs):
    """[nu_l for l = 2..max(2,n)]: largest number of disjoint cycles of length >= l."""
    return [max_packing(cycle_sets(n, arcs, l)) for l in range(2, max(2, n) + 1)]


# ---------------------------------------------------------------- tests

def test_fig_butterfly():
    print("== fig:butterfly (lines 3924-3972)")
    names = ["u", "v", "a", "b", "c", "d", "e"]
    ix = {s: i for i, s in enumerate(names)}
    F = [("a", "u"), ("b", "u"), ("c", "u"), ("c", "v"), ("v", "d"), ("e", "v"), ("u", "v")]
    arcs = frozenset((ix[x], ix[y]) for x, y in F)
    u, v = ix["u"], ix["v"]
    outu = [e for e in arcs if e[0] == u]
    inv = [e for e in arcs if e[1] == v]
    check(outu == [(u, v)], "fig:butterfly uv is the only arc leaving u")
    check(len(inv) == 3, "fig:butterfly uv is not the only arc entering v (cv, ev also enter v)")
    check(contractible(7, arcs, u, v), "fig:butterfly uv is contractible")
    verts, new = contract(7, arcs, u, v)
    named = set((names[a] if a != "x" else "x", names[b] if b != "x" else "x") for (a, b) in new)
    expect = {("a", "x"), ("b", "x"), ("c", "x"), ("x", "d"), ("e", "x")}
    check(named == expect, "fig:butterfly resulting digraph", str(sorted(named)))
    check(len(verts) == 6, "fig:butterfly 6 vertices after contraction")
    # the two arcs cu and cv become parallel arcs from c to x, replaced by one arc
    images = [(a if a not in (u, v) else "x", b if b not in (u, v) else "x") for (a, b) in arcs if (a, b) != (u, v)]
    check(images.count((ix["c"], "x")) == 2, "fig:butterfly cu, cv become two parallel arcs c -> x")
    print("  uv only arc leaving u, not only arc entering v; result {ax, bx, cx, xd, ex}; cu, cv merged: %s"
          % ("PASS" if not FAILS else "see FAILs"))


def test_compose(rng, n5count):
    print("== par:butterfly-compose (3974-3981): def:butterfly minors = minors with interleaved deletions;")
    print("   transitivity")
    t0 = time.time()
    tests = []
    for n in range(0, 5):
        if n == 0:
            tests.append((0, frozenset()))
            continue
        tests += nauty_digraphs(n)
    for _ in range(n5count):
        n = 5
        arcs = set()
        m = rng.randint(3, 9)
        while len(arcs) < m:
            a, b = rng.sample(range(5), 2)
            arcs.add((a, b))
        tests.append((5, frozenset(arcs)))
    total_minors = 0
    for (n, arcs) in tests:
        c = canon(n, arcs)
        A = minors_def(c)
        B = minors_interleaved(c)
        total_minors += len(A)
        check(A == B, "par:butterfly-compose deletions between contractions change nothing",
              "D=%s |A|=%d |B|=%d" % (sorted(arcs), len(A), len(B)))
        for M in A:
            check(minors_def(M) <= A, "par:butterfly-compose transitivity", "D=%s M=%s" % (sorted(arcs), M))
    print("  %d digraphs (all with <= 4 vertices, %d random with 5 vertices and 3..9 arcs); %d pairs (D, M)"
          % (len(tests), n5count, total_minors))
    print("  the two notions agree and the relation is transitive: %s (%.0fs)" %
          ("PASS" if not FAILS else "see FAILs", time.time() - t0))
    return tests


def test_butterfly_cycles(tests):
    print("== lem:butterfly-cycles (10015-10033)")
    t0 = time.time()
    nc = 0
    allD = []
    for n in range(1, 6):
        allD += nauty_digraphs(n)
    prof = {}

    def profile(n, arcs):
        c = canon(n, arcs) if n <= 6 else (n, tuple(sorted(arcs)))
        if c not in prof:
            prof[c] = nu_profile(n, arcs)
        return prof[c]

    # every single butterfly contraction of every digraph with <= 5 vertices
    for (n, arcs) in allD:
        pD = nu_profile(n, arcs)
        for (u, v) in sorted(arcs):
            if contractible(n, arcs, u, v):
                n2, a2 = contract_relabel(n, arcs, u, v)
                pM = nu_profile(n2, a2)
                nc += 1
                for l in range(2, max(2, n2) + 1):
                    check(pM[l - 2] <= pD[l - 2], "lem:butterfly-cycles single contraction",
                          "D=%s uv=%s l=%d" % (sorted(arcs), (u, v), l))
    # every butterfly minor of the digraphs with <= 4 vertices (and the random 5-vertex ones)
    npairs = 0
    for (n, arcs) in tests:
        c = canon(n, arcs)
        pD = profile(n, arcs)
        for M in minors_def(c):
            m, ma = M[0], frozenset(M[1])
            pM = profile(m, ma)
            npairs += 1
            for l in range(2, max(2, m) + 1):
                if m >= 2:
                    check(pM[l - 2] <= (pD[l - 2] if l - 2 < len(pD) else 0), "lem:butterfly-cycles minors",
                          "D=%s M=%s l=%d" % (sorted(arcs), M, l))
    print("  %d single contractions (all digraphs with <= 5 vertices) and %d pairs (D, minor M):" % (nc, npairs))
    print("  nu_l(M) <= nu_l(D) for every l >= 2: %s (%.0fs)" % ("PASS" if not FAILS else "see FAILs", time.time() - t0))


def test_underlying_contraction():
    print("== prop:grid-lower-bound proof (line 4036): underlying graph of a butterfly contraction")
    cnt = 0
    for n in range(2, 6):
        for (nn, arcs) in nauty_digraphs(n):
            und = set(frozenset(e) for e in arcs)
            for (u, v) in sorted(arcs):
                if not contractible(nn, arcs, u, v):
                    continue
                verts, new = contract(nn, arcs, u, v)
                und_c = set(frozenset(e) for e in new)
                # edge contraction of the simple graph: merge u, v into x, drop loops, merge parallels
                und_e = set()
                for e in und:
                    a, b = tuple(e)
                    a2 = "x" if a in (u, v) else a
                    b2 = "x" if b in (u, v) else b
                    if a2 != b2:
                        und_e.add(frozenset((a2, b2)))
                check(und_c == und_e, "underlying graph of a butterfly contraction is an edge contraction",
                      "D=%s uv=%s" % (sorted(arcs), (u, v)))
                cnt += 1
    print("  %d contractions (all digraphs with 2..5 vertices): PASS" % cnt if not FAILS else "  see FAILs")


def cyl_grid(k, name=lambda i, j: (i, j)):
    """def:cyl-grid: returns (vertices, arcs, cycles, paths) with v_{i,j} = name(i, j)."""
    v = {(i, j): name(i, j) for i in range(1, k + 1) for j in range(1, 2 * k + 1)}
    cycles = []
    for i in range(1, k + 1):
        C = [v[(i, j)] for j in range(1, 2 * k + 1)]
        cycles.append((C, set((C[t], C[(t + 1) % (2 * k)]) for t in range(2 * k))))
    paths = []
    for j in range(1, 2 * k + 1):
        if j % 2 == 1:
            P = [v[(i, j)] for i in range(1, k + 1)]
        else:
            P = [v[(i, j)] for i in range(k, 0, -1)]
        paths.append((P, set(zip(P, P[1:]))))
    V = set(v.values())
    A = set()
    for (_, a) in cycles + paths:
        A |= a
    return V, A, cycles, paths, v


def test_cyl_grid(rng):
    print("== def:cyl-grid (3984-3998)")
    for k in range(2, 8):
        V, A, cycles, paths, v = cyl_grid(k)
        check(len(V) == 2 * k * k, "def:cyl-grid 2k^2 vertices", str(k))
        check(len(A) == 4 * k * k - 2 * k, "def:cyl-grid 4k^2-2k arcs", str(k))
        check(all(a != b for (a, b) in A), "def:cyl-grid no loops")
        # cycles pairwise disjoint, each a cycle of length 2k
        for (C, ca) in cycles:
            check(len(set(C)) == 2 * k and len(ca) == 2 * k, "def:cyl-grid C_i is a cycle of length 2k")
        for (C1, _), (C2, _) in itertools.combinations(cycles, 2):
            check(not set(C1) & set(C2), "def:cyl-grid cycles disjoint")
        for (P1, _), (P2, _) in itertools.combinations(paths, 2):
            check(not set(P1) & set(P2), "def:cyl-grid paths disjoint")
        for i, (C, _) in enumerate(cycles, 1):
            for j, (P, _) in enumerate(paths, 1):
                check(set(C) & set(P) == {v[(i, j)]}, "def:cyl-grid C_i and P_j meet exactly in v_ij")
        for j, (P, pa) in enumerate(paths, 1):
            order = [next(i for i, (C, _) in enumerate(cycles, 1) if x in C) for x in P]
            exp = list(range(1, k + 1)) if j % 2 == 1 else list(range(k, 0, -1))
            check(order == exp, "line 3994 order of the cycles along P_j", str((k, j)))
            check(len(set(P)) == k and len(pa) == k - 1, "def:cyl-grid P_j is a path on k vertices")
        # cycle arcs and path arcs are distinct (no parallel arcs in the union)
        ca = set().union(*[a for (_, a) in cycles])
        pa = set().union(*[a for (_, a) in paths])
        check(not ca & pa, "def:cyl-grid cycle and path arcs distinct")
        # two grids with different vertex names: v_ij -> v_ij is an isomorphism
        names = list(range(10 * k * k))
        rng.shuffle(names)
        perm = {}
        it = iter(names)
        V2, A2, _, _, v2 = cyl_grid(k, lambda i, j: ("w", next(it)))
        f = {v[key]: v2[key] for key in v}
        check(len(set(f.values())) == len(V) and set((f[a], f[b]) for (a, b) in A) == A2,
              "line 3997 v_ij -> v_ij is an isomorphism between two cylindrical grids")
        # k disjoint cycles of length 2k
        check(len(cycles) == k and all(len(C) == 2 * k for (C, _) in cycles), "G_k has k disjoint cycles of length 2k")
    for k in range(2, 9):
        V, A, cycles, paths, v = cyl_grid(k)
        und = set(frozenset(e) for e in A)
        ok = True
        for i in range(1, k + 1):
            for j in range(1, k + 1):
                if j < k:
                    ok = ok and frozenset((v[(i, j)], v[(i, j + 1)])) in und
                if i < k:
                    ok = ok and frozenset((v[(i, j)], v[(i + 1, j)])) in und
        check(ok, "line 4037 underlying graph of G_k contains the k x k grid", str(k))
    print("  k = 2..7: conditions, distinct v_ij, order along P_j, 2k^2 vertices, 4k^2-2k arcs, isomorphism")
    print("  v_ij -> v_ij, k disjoint cycles of length 2k; k = 2..8: k x k grid in the underlying graph: %s"
          % ("PASS" if not FAILS else "see FAILs"))
    # information: is G_2 isomorphic to the variant J_2 of JRST Section 5?
    V, A, _, _, v = cyl_grid(2)
    # J_2: C_i = u_i1 u_i2 v_i1 v_i2 (in order); P_i = u_1i u_2i; Q_i = v_2i v_1i
    J = set()
    for i in (1, 2):
        cyc = [("u", i, 1), ("u", i, 2), ("v", i, 1), ("v", i, 2)]
        J |= set((cyc[t], cyc[(t + 1) % 4]) for t in range(4))
    for i in (1, 2):
        J.add((("u", 1, i), ("u", 2, i)))
        J.add((("v", 2, i), ("v", 1, i)))
    Vs = sorted(V)
    Js = sorted(set(x for e in J for x in e))
    Aset = set(A)
    iso = False
    for p in itertools.permutations(range(8)):
        f = {Vs[t]: Js[p[t]] for t in range(8)}
        if set((f[a], f[b]) for (a, b) in Aset) == J:
            iso = True
            break
    print("  (information: G_2 is %sisomorphic to the variant J_2 of JRST Section 5)" % ("" if iso else "not "))


def test_grid_contractions(rng, count):
    """lem:butterfly-cycles on G_2: random sequences of butterfly contractions and deletions."""
    print("== lem:butterfly-cycles on G_2: %d random sequences of butterfly contractions and deletions" % count)
    V, A, cycles, paths, v = cyl_grid(2)
    Vs = sorted(V)
    idx = {x: i for i, x in enumerate(Vs)}
    n0 = len(Vs)
    a0 = frozenset((idx[a], idx[b]) for (a, b) in A)
    p0 = nu_profile(n0, a0)
    check(p0[4 - 2] == 2, "G_2 has 2 disjoint cycles of length >= 4", str(p0))
    steps = 0
    for it in range(count):
        n, arcs = n0, a0
        prof = p0
        for st in range(rng.randint(1, 8)):
            r = rng.random()
            if r < 0.6:
                cand = [(u, w) for (u, w) in sorted(arcs) if contractible(n, arcs, u, w)]
                if not cand:
                    break
                u, w = rng.choice(cand)
                n2, a2 = contract_relabel(n, arcs, u, w)
            elif r < 0.8 and arcs:
                e = rng.choice(sorted(arcs))
                n2, a2 = n, arcs - {e}
            else:
                if n <= 1:
                    break
                x = rng.randrange(n)
                n2, a2 = relabel([z for z in range(n) if z != x], [e for e in arcs if x not in e])
            p2 = nu_profile(n2, a2)
            for l in range(2, max(2, n2) + 1):
                check(p2[l - 2] <= p0[l - 2], "lem:butterfly-cycles on G_2", "l=%d" % l)
                check(p2[l - 2] <= prof[l - 2], "lem:butterfly-cycles on G_2, each step", "l=%d" % l)
            n, arcs = n2, frozenset(a2)
            prof = p2
            steps += 1
    print("  nu_l(G_2) for l = 2..8: %s; %d steps: nu_l never increases along a sequence: %s"
          % (p0, steps, "PASS" if not FAILS else "see FAILs"))


def main():
    rng = random.Random(20261221)
    n5 = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    t0 = time.time()
    test_fig_butterfly()
    test_cyl_grid(rng)
    test_underlying_contraction()
    tests = test_compose(rng, n5)
    test_butterfly_cycles(tests)
    test_grid_contractions(rng, 2000)
    print()
    print("checks: %d, failures: %d, time %.0fs" % (NCHECK[0], len(FAILS), time.time() - t0))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
