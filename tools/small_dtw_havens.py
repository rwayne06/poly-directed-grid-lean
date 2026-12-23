#!/usr/bin/env pypy3
# -*- coding: utf-8 -*-
"""
Small-case tests for directed treewidth, havens and related claims of main.tex.

Run with pypy3 (python3 also works, but is about 20 times slower):
    pypy3 tools/small_dtw_havens.py

Digraphs up to isomorphism are generated with nauty (geng | directg); random samples use fixed seeds.

What is computed, directly from the definitions of the paper:
  * dtw(D) (def:dtw, lines 3806-3817) by exhaustive search over all arboreal decompositions.
    Since the sets Omega_y are non-empty and partition V(D), the arborescence has at most |V(D)|
    vertices, so the search is finite: every set partition of V(D) into m blocks, every rooted
    labelled tree on the m blocks (an arborescence: underlying tree, root reaching every vertex),
    and, for each arc e, every set Theta_e for which the union below e is Theta_e-normal.
    Enlarging Theta_e (outside the union below e) preserves normality and never decreases a width
    term, so only inclusion-minimal Theta_e need to be tried; this is the only reduction used.
  * the largest order of a haven (sec:algorithms, lines 10185-10186) by exhaustive backtracking.
  * tau (minimum feedback vertex set) and nu (maximum number of disjoint cycles) by brute force.
  * the treewidth of undirected graphs by the exact elimination-ordering recursion, cross-checked
    against the largest haven order of the graph (Seymour-Thomas duality, JRST (1.1)), and the
    tree decomposition read off an optimal ordering is checked against Diestel's definition.

Claims tested (labels and lines of main.tex):
  def:dtw (3806-3817): values on empty digraph, acyclic digraphs, directed cycles, bidirected
      cliques, paths and cycles; dtw <= n-1.
  fig:normal (3821-3888): caption data, and "every cycle of D - Theta that meets a Theta-normal set
      lies in it" (line 3885); Johnson's remark that normal sets are unions of strong components.
  prop:haven-dtw (10188-10191, Johnson2001 (3.1)): haven of order q implies dtw >= q-1.
  prop:clms-width-test (10193-10196), existence part (Johnson2001 (3.3)): no haven of order q>=1
      implies dtw <= 3q-2.
  prop:dtw-bidirected (4016-4021, Johnson2001 (2.1)): dtw of the bidirected graph equals tw.
  prop:cycle-packing (9977-9979): tau(D) <= (dtw(D)+1) nu(D).
  sec:algorithms (10260-10261): a strongly connected Theta-normal set is exactly the vertex set
      of a strong component of D - Theta.
  fig:jrst-example (10327-10373): every claim of the caption.
  sec:algorithms (10304-10309, 10375-10383): the refinement step of the width test, with random
      admissible X, yields arboreal decompositions with the property required by JRST (4.4).
  rem:clms (3906-3910): g(N) arithmetic, 3g(N)-2 = 3(N+1)(floor(N/2)+1)-5.
Exit status is nonzero if any check fails.
"""
import sys
import random
import subprocess
import itertools
import time

FAILS = []
NCHECK = [0]


def check(cond, label, detail=""):
    NCHECK[0] += 1
    if not cond:
        FAILS.append((label, detail))
        print("  FAIL", label, detail)
    return cond


# ---------------------------------------------------------------- digraph basics (bitmasks)

class Dg(object):
    """Digraph on vertices 0..n-1, loopless, no parallel arcs; out/inn are bitmask lists."""

    def __init__(self, n, arcs):
        self.n = n
        self.full = (1 << n) - 1
        self.out = [0] * n
        self.inn = [0] * n
        self.arcs = sorted(set(arcs))
        for (u, v) in self.arcs:
            assert u != v
            self.out[u] |= 1 << v
            self.inn[v] |= 1 << u


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def popc(m):
    return bin(m).count("1")


def reach(adj, start, allowed):
    seen = start & allowed
    fr = seen
    while fr:
        new = 0
        for v in bits(fr):
            new |= adj[v]
        new &= allowed & ~seen
        seen |= new
        fr = new
    return seen


def is_normal(D, W, Th):
    """def:dtw: W (disjoint from Th) is Th-normal iff no walk of D - Th with both ends in W uses a
    vertex outside Th u W, i.e. no vertex x outside W u Th is reachable from W and reaches W in
    D - Th (concatenating the two paths gives such a walk, and conversely)."""
    if W & Th:
        return False
    allowed = D.full & ~Th
    F = reach(D.out, W, allowed)
    B = reach(D.inn, W, allowed)
    return (F & B & ~W) == 0


def strong_components(D, allowed):
    comps = []
    rest = allowed
    while rest:
        v = (rest & -rest).bit_length() - 1
        c = reach(D.out, 1 << v, allowed) & reach(D.inn, 1 << v, allowed)
        comps.append(c)
        rest &= ~c
    return comps


def is_acyclic_on(D, mask):
    # loopless: a cycle exists iff some strong component has at least two vertices
    for c in strong_components(D, mask):
        if popc(c) >= 2:
            return False
    return True


# ---------------------------------------------------------------- set partitions and arborescences

def set_partitions(n):
    """All set partitions of {0..n-1}, as lists of bitmasks (restricted growth strings)."""
    res = []

    def rec(i, blocks):
        if i == n:
            res.append(list(blocks))
            return
        for j in range(len(blocks)):
            blocks[j] |= 1 << i
            rec(i + 1, blocks)
            blocks[j] &= ~(1 << i)
        blocks.append(1 << i)
        rec(i + 1, blocks)
        blocks.pop()

    if n == 0:
        return [[]]
    rec(0, [])
    return res


def rooted_trees(m):
    """All arborescences on node set {0..m-1}: (root, parent) with parent[root] = -1, such that
    the underlying graph is a tree and every node is reachable from the root."""
    res = []
    for root in range(m):
        others = [i for i in range(m) if i != root]
        for choice in itertools.product(range(m), repeat=len(others)):
            par = [-1] * m
            ok = True
            for i, p in zip(others, choice):
                if p == i:
                    ok = False
                    break
                par[i] = p
            if not ok:
                continue
            # every node must reach the root by following parents (no cycle)
            good = True
            for i in range(m):
                seen = 0
                x = i
                steps = 0
                while x != root and steps <= m:
                    x = par[x]
                    steps += 1
                if x != root:
                    good = False
                    break
            if good:
                res.append((root, par))
    return res


TREES = {}
PARTS = {}


def structures(n):
    if n not in PARTS:
        PARTS[n] = set_partitions(n)
        for m in range(1, n + 1):
            if m not in TREES:
                TREES[m] = rooted_trees(m)
    return PARTS[n]


def minimal_guards(D, W):
    cand = []
    comp = D.full & ~W
    # enumerate subsets of comp by increasing size, keep inclusion-minimal normal ones
    subs = []
    s = comp
    while True:
        subs.append(s)
        if s == 0:
            break
        s = (s - 1) & comp
    subs.sort(key=popc)
    for T in subs:
        if any((g & T) == g for g in cand):
            continue
        if is_normal(D, W, T):
            cand.append(T)
    return cand


def dtw_bruteforce(D, want_decomp=False):
    """Exhaustive minimum width over all arboreal decompositions (def:dtw); -1 if no vertex."""
    n = D.n
    if n == 0:
        return (-1, None) if want_decomp else -1
    guard_cache = {}
    best = n - 1  # trivial decomposition: one node carrying V(D)
    best_dec = ("trivial",)
    for blocks in structures(n):
        m = len(blocks)
        bmax = max(popc(b) for b in blocks) - 1
        if bmax >= best:
            continue
        for (root, par) in TREES[m]:
            # union below the arc entering each non-root node
            children = [[] for _ in range(m)]
            for i in range(m):
                if par[i] >= 0:
                    children[par[i]].append(i)
            below = [0] * m
            order = []
            stack = [root]
            while stack:
                x = stack.pop()
                order.append(x)
                stack.extend(children[x])
            for x in reversed(order):
                b = blocks[x]
                for c in children[x]:
                    b |= below[c]
                below[x] = b
            nonroot = [i for i in range(m) if i != root]
            glists = []
            for c in nonroot:
                W = below[c]
                if W not in guard_cache:
                    guard_cache[W] = minimal_guards(D, W)
                glists.append(guard_cache[W])
            # minimise max_y |Omega_y u union of incident Theta| over guard choices
            for choice in itertools.product(*glists):
                bag = list(blocks)
                for c, T in zip(nonroot, choice):
                    bag[c] |= T
                    bag[par[c]] |= T
                wdt = max(popc(b) for b in bag) - 1
                if wdt < best:
                    best = wdt
                    best_dec = (blocks, root, par, dict(zip(nonroot, choice)))
                    if best <= bmax:
                        break
            if best <= bmax:
                break
    return (best, best_dec) if want_decomp else best


def check_decomposition(D, blocks, root, par, theta):
    """Independent check of def:dtw for an explicit decomposition; returns its width."""
    m = len(blocks)
    # Omega non-empty and partition V(D)
    assert all(b != 0 for b in blocks)
    u = 0
    for b in blocks:
        assert (u & b) == 0
        u |= b
    assert u == D.full
    for c in range(m):
        if c == root:
            continue
        # subtree below arc (par[c], c): nodes reachable from c
        sub = set([c])
        changed = True
        while changed:
            changed = False
            for i in range(m):
                if i not in sub and par[i] in sub and i != root:
                    sub.add(i)
                    changed = True
        W = 0
        for i in sub:
            W |= blocks[i]
        assert is_normal(D, W, theta[c])
    wd = -1
    for y in range(m):
        b = blocks[y]
        for c in range(m):
            if c != root and (c == y or par[c] == y):
                b |= theta[c]
        wd = max(wd, popc(b) - 1)
    return wd


# ---------------------------------------------------------------- havens

def haven_exists(D, q):
    """Is there a haven of order q (sec:algorithms, line 10185)?  beta assigns to every Z with
    |Z| < q the vertex set of a strong component of D - Z, with beta(Z) <= beta(Z') whenever
    Z' <= Z.  It suffices to impose beta(Z) <= beta(Z - {x}) for x in Z (chains)."""
    if q <= 0:
        return True  # the empty function
    n = D.n
    Zs = [Z for Z in range(1 << n) if popc(Z) < q]
    Zs.sort(key=popc)
    comps = {Z: strong_components(D, D.full & ~Z) for Z in Zs}
    beta = {}

    def rec(idx):
        if idx == len(Zs):
            return True
        Z = Zs[idx]
        req = D.full
        for x in bits(Z):
            req &= beta[Z & ~(1 << x)]
        for C in comps[Z]:
            if (C & req) == C:
                beta[Z] = C
                if rec(idx + 1):
                    return True
                del beta[Z]
        return False

    return rec(0)


def max_haven(D):
    q = 0
    while haven_exists(D, q + 1):
        q += 1
    return q


# ---------------------------------------------------------------- cycles: tau, nu

def cycle_vertex_sets(D, minlen=2):
    """Vertex sets C with |C| >= minlen such that D[C] has a Hamiltonian (directed) cycle."""
    n = D.n
    res = []
    for C in range(1, 1 << n):
        k = popc(C)
        if k < max(2, minlen):
            continue
        s = (C & -C).bit_length() - 1
        # DP over paths starting at s inside C
        reachable = {(1 << s, s)}
        frontier = [(1 << s, s)]
        found = False
        while frontier and not found:
            nf = []
            for (S, v) in frontier:
                for w in bits(D.out[v] & C & ~S):
                    st = (S | (1 << w), w)
                    if st not in reachable:
                        reachable.add(st)
                        nf.append(st)
            frontier = nf
        for (S, v) in reachable:
            if S == C and (D.out[v] >> s) & 1:
                found = True
                break
        if found:
            res.append(C)
    return res


def max_packing(sets):
    best = [0]
    sets = sorted(sets, key=popc)

    def rec(i, used, cnt):
        if cnt + (len(sets) - i) <= best[0]:
            return
        if i == len(sets):
            best[0] = max(best[0], cnt)
            return
        if (sets[i] & used) == 0:
            rec(i + 1, used | sets[i], cnt + 1)
        rec(i + 1, used, cnt)
        best[0] = max(best[0], cnt)

    rec(0, 0, 0)
    return best[0]


def tau(D):
    for k in range(D.n + 1):
        for F in itertools.combinations(range(D.n), k):
            m = D.full
            for x in F:
                m &= ~(1 << x)
            if is_acyclic_on(D, m):
                return k
    return D.n


# ---------------------------------------------------------------- undirected treewidth

def tw_elimination(n, adj):
    """Exact treewidth by the elimination-ordering recursion (Bodlaender et al.):
    TW(S) = min_{v in S} max(TW(S - v), |Q(S - v, v)|), Q(S, v) = vertices outside S u {v}
    reachable from v through S.  Returns (tw, ordering)."""
    if n == 0:
        return -1, []
    full = (1 << n) - 1

    def Q(S, v):
        # vertices w not in S u {v} with a path v ... w whose inner vertices lie in S
        seen = 1 << v
        fr = 1 << v
        res = 0
        while fr:
            nb = 0
            for x in bits(fr):
                nb |= adj[x]
            nb &= ~seen
            res |= nb & ~S
            fr = nb & S
            seen |= nb
        return popc(res & ~(1 << v))

    TW = {0: (-1, [])}
    for S in sorted(range(1, full + 1), key=popc):
        best = None
        for v in bits(S):
            prev = TW[S & ~(1 << v)]
            val = max(prev[0], Q(S & ~(1 << v), v))
            if best is None or val < best[0]:
                best = (val, prev[1] + [v])
        TW[S] = best
    return TW[full]


def tw_check_ordering(n, adj, order):
    """Build the tree decomposition of an elimination ordering and check Diestel's (T1)-(T3);
    return its width."""
    pos = {v: i for i, v in enumerate(order)}
    nb = [set(bits(adj[v])) for v in range(n)]
    bags = []
    parent = []
    for v in order:
        higher = set(w for w in nb[v] if pos[w] > pos[v])
        bags.append(set([v]) | higher)
        for a in higher:
            for b in higher:
                if a != b:
                    nb[a].add(b)
    for i, v in enumerate(order):
        higher = [w for w in bags[i] if w != v]
        parent.append(min(higher, key=lambda w: pos[w]) if higher else None)
    # tree: node i (vertex order[i]) attached to node of parent vertex; roots chained together
    idx = {v: i for i, v in enumerate(order)}
    edges = []
    roots = []
    for i, v in enumerate(order):
        if parent[i] is None:
            roots.append(i)
        else:
            edges.append((i, idx[parent[i]]))
    for a, b in zip(roots, roots[1:]):
        edges.append((a, b))
    # (T1) every vertex in a bag, (T2) every edge in a bag, (T3) bags containing v connected
    ok = all(any(v in B for B in bags) for v in range(n))
    for u in range(n):
        for w in bits(adj[u]):
            ok = ok and any(u in B and w in B for B in bags)
    tadj = [[] for _ in range(n)]
    for a, b in edges:
        tadj[a].append(b)
        tadj[b].append(a)
    ok = ok and len(edges) == n - 1
    for v in range(n):
        nodes = [i for i in range(n) if v in bags[i]]
        seen = set([nodes[0]])
        st = [nodes[0]]
        while st:
            x = st.pop()
            for y in tadj[x]:
                if y not in seen and v in bags[y]:
                    seen.add(y)
                    st.append(y)
        ok = ok and len(seen) == len(nodes)
    return ok, max(len(B) for B in bags) - 1


# ---------------------------------------------------------------- generators

def nauty_digraphs(n):
    if n == 0:
        return [Dg(0, [])]
    g = subprocess.run(["geng", "-q", str(n)], capture_output=True, check=True).stdout
    out = subprocess.run(["directg", "-q", "-T"], input=g, capture_output=True, check=True).stdout
    res = []
    for line in out.decode().split("\n"):
        if not line.strip():
            continue
        a = list(map(int, line.split()))
        nn, m = a[0], a[1]
        arcs = [(a[2 + 2 * i], a[3 + 2 * i]) for i in range(m)]
        res.append(Dg(nn, arcs))
    return res


def nauty_graphs(n):
    if n == 0:
        return [(0, [])]
    g = subprocess.run(["geng", "-q", str(n)], capture_output=True, check=True).stdout
    # convert graph6 to edge lists with listg? parse graph6 directly
    res = []
    for line in g.decode().split("\n"):
        line = line.strip()
        if not line:
            continue
        data = [ord(c) - 63 for c in line]
        nn = data[0]
        bitsl = []
        for d in data[1:]:
            for k in range(5, -1, -1):
                bitsl.append((d >> k) & 1)
        edges = []
        t = 0
        for j in range(1, nn):
            for i in range(j):
                if bitsl[t]:
                    edges.append((i, j))
                t += 1
        res.append((nn, edges))
    return res


def bidirected(n, edges):
    arcs = []
    for (u, v) in edges:
        arcs.append((u, v))
        arcs.append((v, u))
    return Dg(n, arcs)


def random_digraph(rng, n, p, pdigon):
    arcs = []
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < pdigon:
                arcs += [(u, v), (v, u)]
            elif r < pdigon + p:
                arcs.append((u, v) if rng.random() < 0.5 else (v, u))
    return Dg(n, arcs)


# ---------------------------------------------------------------- tests

def test_dtw_families():
    print("== def:dtw (lines 3806-3817): exact values on families")
    check(dtw_bruteforce(Dg(0, [])) == -1, "def:dtw empty digraph", "dtw != -1")
    print("  dtw(empty digraph) = -1 (convention of line 3817): PASS")
    for n in range(1, 7):
        cyc = Dg(n, [(i, (i + 1) % n) for i in range(n)] if n >= 2 else [])
        v = dtw_bruteforce(cyc)
        exp = 1 if n >= 2 else 0
        check(v == exp, "def:dtw directed cycle C_%d" % n, "got %d expected %d" % (v, exp))
        K = bidirected(n, [(i, j) for i in range(n) for j in range(i + 1, n)])
        v = dtw_bruteforce(K)
        check(v == n - 1, "def:dtw bidirected K_%d" % n, "got %d" % v)
        P = bidirected(n, [(i, i + 1) for i in range(n - 1)])
        v = dtw_bruteforce(P)
        check(v == (1 if n >= 2 else 0), "def:dtw bidirected path P_%d" % n, "got %d" % v)
        if n >= 3:
            C = bidirected(n, [(i, (i + 1) % n) for i in range(n)])
            v = dtw_bruteforce(C)
            check(v == 2, "def:dtw bidirected cycle %d" % n, "got %d" % v)
        T = Dg(n, [(i, j) for i in range(n) for j in range(i + 1, n)])
        v = dtw_bruteforce(T)
        check(v == 0, "def:dtw transitive tournament %d" % n, "got %d" % v)
    print("  directed cycles C_n (n=2..6): 1; bidirected K_n (n=1..6): n-1; bidirected paths: 1;")
    print("  bidirected cycles (n>=3): 2; transitive tournaments: 0.  Checked: %s" %
          ("PASS" if not FAILS else "see FAILs"))


def test_all_small(nmax_all, rand_specs, rng, nmax_normal=5):
    print("== exhaustive tests on all digraphs with at most %d vertices (up to isomorphism)" % nmax_all)
    for (n_rand, n_rand_count) in rand_specs:
        print("   and %d random digraphs on %d vertices (seeded)" % (n_rand_count, n_rand))
    stats = {"graphs": 0, "acyclic": 0, "normal_pairs": 0, "cyc_pack_tight": 0}
    ratio_max = (0, None)
    gap_hist = {}
    upper_hist = {}
    tests = []
    for n in range(0, nmax_all + 1):
        for D in nauty_digraphs(n):
            tests.append(D)
    for (n_rand, n_rand_count) in rand_specs:
        for _ in range(n_rand_count):
            p = rng.choice([0.15, 0.3, 0.5])
            pd = rng.choice([0.0, 0.1, 0.3, 0.6])
            tests.append(random_digraph(rng, n_rand, p, pd))
    t0 = time.time()
    for D in tests:
        stats["graphs"] += 1
        n = D.n
        w, dec = dtw_bruteforce(D, want_decomp=True)
        # independent re-check of the optimal decomposition
        if n > 0:
            if dec[0] == "trivial":
                wd = check_decomposition(D, [D.full], 0, [-1], {})
            else:
                blocks, root, par, theta = dec
                wd = check_decomposition(D, blocks, root, par, theta)
            check(wd == w, "def:dtw decomposition recheck", str(D.arcs))
            check(0 <= w <= n - 1, "def:dtw range 0..n-1", str(D.arcs))
        acyc = is_acyclic_on(D, D.full)
        if acyc:
            stats["acyclic"] += 1
            check(w == (0 if n > 0 else -1), "def:dtw acyclic => dtw 0 (CLMS22 remark)", str(D.arcs))
        # havens
        h = max_haven(D)
        # monotonicity of havens (restriction to smaller order) is used implicitly in max_haven:
        for q in range(0, h + 1):
            check(haven_exists(D, q), "haven restriction to order %d" % q, str(D.arcs))
        check(not haven_exists(D, n + 1), "no haven of order n+1", str(D.arcs))
        # prop:haven-dtw (Johnson (3.1)): haven of order q => dtw >= q-1
        check(w >= h - 1, "prop:haven-dtw dtw >= q-1", "D=%s h=%d dtw=%d" % (D.arcs, h, w))
        gap_hist[w - (h - 1)] = gap_hist.get(w - (h - 1), 0) + 1
        # prop:clms-width-test existence part / Johnson (3.3): no haven of order q=h+1 => dtw <= 3q-2
        if n >= 1:
            q = h + 1
            check(w <= 3 * q - 2, "prop:clms-width-test (3.3) dtw <= 3q-2 without haven of order q",
                  "D=%s h=%d dtw=%d" % (D.arcs, h, w))
            upper_hist[(h, w)] = upper_hist.get((h, w), 0) + 1
        # prop:cycle-packing
        cyc = cycle_vertex_sets(D)
        nu = max_packing(cyc)
        t = tau(D)
        check(nu <= t, "nu <= tau (line 9967)", str(D.arcs))
        check(t <= (w + 1) * nu, "prop:cycle-packing tau <= (dtw+1) nu",
              "D=%s tau=%d dtw=%d nu=%d" % (D.arcs, t, w, nu))
        if nu > 0:
            r = t / float((w + 1) * nu)
            if r > ratio_max[0]:
                ratio_max = (r, (D.n, D.arcs, t, w, nu))
            if t == (w + 1) * nu:
                stats["cyc_pack_tight"] += 1
        # fig:normal claim (line 3885) and Johnson's remark, on all (W, Theta) for small n
        if n <= nmax_normal:
            comps_cache = {}
            for Th in range(1 << n):
                allowed = D.full & ~Th
                comps = strong_components(D, allowed)
                for W in range(1, 1 << n):
                    if W & Th:
                        continue
                    nrm = is_normal(D, W, Th)
                    if not nrm:
                        continue
                    stats["normal_pairs"] += 1
                    # every cycle of D - Th meeting W lies in W
                    for C in cyc:
                        if (C & Th) == 0 and (C & W) and (C & ~W):
                            check(False, "fig:normal cycle of D-Theta meeting normal set lies in it",
                                  "D=%s W=%d Th=%d C=%d" % (D.arcs, W, Th, C))
                    # Johnson: every normal set is a union of strong components of D - Theta
                    for c in comps:
                        check((c & W) == 0 or (c & W) == c,
                              "JRST: normal sets are unions of strong components", str(D.arcs))
                    # sec:algorithms line 10260-10261: strongly connected normal set = strong component
                    sc = len(strong_components(D, W)) == 1
                    check(sc == (W in comps), "sec:algorithms strongly connected normal set = strong comp",
                          "D=%s W=%d Th=%d" % (D.arcs, W, Th))
                # conversely, every strong component of D - Theta is Theta-normal
                for c in comps:
                    check(is_normal(D, c, Th), "strong component of D-Theta is Theta-normal", str(D.arcs))
    print("  digraphs tested: %d (of which acyclic: %d), time %.0fs" % (stats["graphs"], stats["acyclic"],
                                                                        time.time() - t0))
    print("  def:dtw: optimal decompositions re-checked independently; 0 <= dtw <= n-1 for n >= 1;")
    print("    acyclic digraphs have dtw 0, the empty digraph -1.")
    print("  prop:haven-dtw: dtw - (h-1) histogram (h = largest haven order):", sorted(gap_hist.items()))
    print("    (all values >= 0 required)")
    print("  prop:clms-width-test / JRST (3.3): pairs (h, dtw) seen:", sorted(upper_hist.items()))
    print("    (dtw <= 3(h+1)-2 required)")
    print("  prop:cycle-packing: max ratio tau/((dtw+1)nu) = %.3f at %s; equality cases: %d" %
          (ratio_max[0], ratio_max[1], stats["cyc_pack_tight"]))
    print("  fig:normal (line 3885) and normal-set facts: %d pairs (W, Theta) with W Theta-normal, n <= %d"
          % (stats["normal_pairs"], nmax_normal))


def test_bidirected(nmax, rng, n7count):
    print("== prop:dtw-bidirected (lines 4016-4021): dtw(bidirected U) = tw(U)")
    cnt = 0
    for n in range(0, nmax + 1):
        for (nn, edges) in nauty_graphs(n):
            adj = [0] * nn
            for (u, v) in edges:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            tw, order = tw_elimination(nn, adj)
            if nn > 0:
                ok, wd = tw_check_ordering(nn, adj, order)
                check(ok and wd == tw, "tw: decomposition from ordering is a Diestel tree decomposition",
                      str(edges))
            D = bidirected(nn, edges)
            h = max_haven(D)
            check(h - 1 == tw, "tw = (largest haven order) - 1 (Seymour-Thomas, JRST (1.1))",
                  "U=%s tw=%d h=%d" % (edges, tw, h))
            d = dtw_bruteforce(D)
            check(d == tw, "prop:dtw-bidirected", "U=%s dtw=%d tw=%d" % (edges, d, tw))
            cnt += 1
    # a few random graphs on 7 vertices
    for _ in range(n7count):
        nn = 7
        edges = [(i, j) for i in range(nn) for j in range(i + 1, nn) if rng.random() < rng.choice([0.3, 0.5, 0.7])]
        adj = [0] * nn
        for (u, v) in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        tw, order = tw_elimination(nn, adj)
        d = dtw_bruteforce(bidirected(nn, edges))
        check(d == tw, "prop:dtw-bidirected (n=7)", "U=%s dtw=%d tw=%d" % (edges, d, tw))
        cnt += 1
    print("  graphs tested: %d (all graphs with <= %d vertices, incl. the empty graph, + %d random on 7)"
          % (cnt, nmax, n7count))
    print("  note: for the graph with no vertex, tw = -1 (empty bag) and dtw = -1 by convention (line 3817).")


def test_fig_normal_data():
    print("== fig:normal (lines 3821-3888): arborescence data of panel (a)")
    # nodes: r, y1' (left child), z, y1, y2, and the two children of the left child
    names = ["r", "l", "z", "y1", "y2", "l1", "l2"]
    arcs = [("r", "l"), ("r", "z"), ("z", "y1"), ("z", "y2"), ("l", "l1"), ("l", "l2")]
    idx = {s: i for i, s in enumerate(names)}
    out = [[] for _ in names]
    for a, b in arcs:
        out[idx[a]].append(idx[b])
    # arborescence: tree with 7 nodes and 6 arcs, every node reachable from r
    seen = set([idx["r"]])
    st = [idx["r"]]
    while st:
        x = st.pop()
        for y in out[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    check(len(seen) == 7 and len(arcs) == 6, "fig:normal Y is an arborescence")
    # subtree below e = (r, z): vertices reachable from z
    seen = set([idx["z"]])
    st = [idx["z"]]
    while st:
        x = st.pop()
        for y in out[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    check(set(names[i] for i in seen) == {"z", "y1", "y2"}, "fig:normal subtree below e = {z, y1, y2}")
    check(set(names[i] for i in out[idx["z"]]) == {"y1", "y2"}, "fig:normal out-neighbours of z")
    # panel (b): the black walk w1 -> t1 -> w2 meets Theta; the purple walk w3 -> x -> w4 avoids it
    # encoding of panel (b): V_z = {w1,w2,w3,w4}, Theta = {t1,t2}, x outside; arcs as drawn
    V = ["w1", "w2", "w3", "w4", "t1", "t2", "x"]
    vi = {s: i for i, s in enumerate(V)}
    good = Dg(7, [(vi["w1"], vi["t1"]), (vi["t1"], vi["w2"])])
    bad = Dg(7, [(vi["w1"], vi["t1"]), (vi["t1"], vi["w2"]), (vi["w3"], vi["x"]), (vi["x"], vi["w4"])])
    Vz = sum(1 << vi[s] for s in ["w1", "w2", "w3", "w4"])
    Th = (1 << vi["t1"]) | (1 << vi["t2"])
    check(is_normal(good, Vz, Th), "fig:normal black walk (through Theta) allowed")
    check(not is_normal(bad, Vz, Th), "fig:normal purple walk (avoiding Theta) violates normality")
    print("  Y has 7 vertices; subtree below e = {z, y1, y2}; black walk allowed, purple walk forbidden: %s"
          % ("PASS" if not FAILS else "see FAILs"))


def test_fig_jrst():
    print("== fig:jrst-example (lines 10327-10373): every caption claim")
    V = ["a'", "a", "b", "b'", "v"]
    vi = {s: i for i, s in enumerate(V)}
    A = [("a", "a'"), ("a'", "a"), ("b", "b'"), ("b'", "b"), ("a", "b"), ("b", "a")]
    D = Dg(5, [(vi[x], vi[y]) for x, y in A])

    def S(*names):
        return sum(1 << vi[s] for s in names)

    # arborescence: r -> l -> ll, r -> q -> qq
    nodes = ["r", "l", "ll", "q", "qq"]
    ni = {s: i for i, s in enumerate(nodes)}
    blocks = [S("v"), S("a'"), S("a"), S("b'"), S("b")]
    par = [-1, ni["r"], ni["l"], ni["r"], ni["q"]]
    theta = {ni["l"]: S("b"), ni["ll"]: S("a'", "b"), ni["q"]: S("a"), ni["qq"]: S("a", "b'")}
    wd = check_decomposition(D, blocks, 0, par, theta)
    check(wd == 2, "fig:jrst-example decomposition of width 2", "width %d" % wd)
    # union below every arc is the vertex set of a strong component of D - Theta_e (JRSTadd; CLMS22 (iii))
    below = {ni["l"]: S("a'", "a"), ni["ll"]: S("a"), ni["q"]: S("b'", "b"), ni["qq"]: S("b")}
    for c, W in below.items():
        comps = strong_components(D, D.full & ~theta[c])
        check(W in comps, "fig:jrst-example union below arc is a strong component of D - Theta_e",
              nodes[c])
    # CLMS22 Definition 2.4 (iv): for every node r with out-neighbours r_1..r_l,
    # (union of W_{r_i}) is disjoint from (union of Theta_e over arcs incident to r)
    for y in range(5):
        outs = [c for c in range(5) if par[c] == y]
        Wout = 0
        for c in outs:
            Wout |= blocks[c]
        inc = 0
        for c in range(5):
            if c != 0 and (c == y or par[c] == y):
                inc |= theta[c]
        check((Wout & inc) == 0, "fig:jrst-example nice (CLMS22 Def. 2.4 (iv))", nodes[y])
    # neither numbering of the two arcs leaving the root is as required in JRST (4.4):
    # numbering e_1, e_2 needs: no arc of D with head in S_1 and tail in S_2
    S1, S2 = below[ni["l"]], below[ni["q"]]
    check(S1 == S("a", "a'") and S2 == S("b", "b'"), "fig:jrst-example S_1, S_2 as stated")

    def arc_from_to(X, Y):
        return any(((X >> u) & 1) and ((Y >> v) & 1) for (u, v) in D.arcs)

    check(arc_from_to(S2, S1) and arc_from_to(S1, S2), "fig:jrst-example neither numbering works")
    # S_1 meets Theta of the other arc leaving the root (line 10327)
    check((S1 & theta[ni["q"]]) != 0, "fig:jrst-example S_1 meets Theta_{e_2}")
    # v is isolated, arcs are exactly those listed
    check(D.out[vi["v"]] == 0 and D.inn[vi["v"]] == 0, "fig:jrst-example v isolated")
    d = dtw_bruteforce(D)
    print("  width 2, strong-component property under every arc, nice (CLMS22 Def. 2.4), no valid numbering:",
          "PASS" if not FAILS else "see FAILs")
    print("  (information: dtw of this digraph is %d; the caption does not claim optimality)" % d)


def test_rem_clms_arith():
    print("== rem:clms (lines 3901-3912): g(N) arithmetic, N = 2..2000")
    for N in range(2, 2001):
        g = (N + 1) * (N // 2 + 1) - 1
        check(3 * g - 2 == 3 * (N + 1) * (N // 2 + 1) - 5, "rem:clms 3g(N)-2", str(N))
        # hypothesis of prop:linked-path excludes the first case: dtw >= 3(N+1)(fl(N/2)+1)-4 > 3g-2
        check(3 * (N + 1) * (N // 2 + 1) - 4 == 3 * g - 1, "rem:clms threshold = 3g(N)-1", str(N))
        check(g >= 1 and 2 * g - 1 >= 1, "rem:clms g(N) >= 1", str(N))
    # symbolic: write N = 2M or 2M+1
    print("  identity checked for N = 2..2000 (and it is linear in g(N)): PASS" if not FAILS else "")


def test_width_test_refinement(rng, count):
    """sec:algorithms, lines 10304-10309 and 10375-10383: the refinement step of the width test.
    Any X that meets Omega_y with |X| < |Omega_y| is allowed (the argument of the paper uses only
    this), so X is chosen at random.  After several refinements we check: the result is an
    arboreal decomposition (def:dtw); every refined vertex y received a child; Theta^y = T u X;
    every set V(B) is disjoint from T u X; and the union below every arc leaving y is the vertex
    set of a strong component of D - Theta^y, so that the numbering required in JRST (4.4) exists."""
    print("== sec:algorithms (10304-10309, 10375-10383): refinements of the width test, %d runs" % count)
    nref = 0
    nprop = 0
    for it in range(count):
        n = rng.randint(2, 9)
        D = random_digraph(rng, n, rng.choice([0.15, 0.3, 0.5]), rng.choice([0.0, 0.1, 0.3, 0.6]))
        blocks = [D.full]
        par = [-1]
        theta = {}
        refined = {}
        for step in range(rng.randint(1, 6)):
            leaves = [y for y in range(len(blocks)) if y not in par and popc(blocks[y]) >= 2]
            if not leaves:
                break
            y = rng.choice(leaves)
            Om = blocks[y]
            T = theta.get(y, 0)
            check((Om & T) == 0, "width test: Omega_y disjoint from T")
            # random X meeting Omega_y with |X| < |Omega_y|
            while True:
                X = 0
                for v in range(n):
                    if rng.random() < 0.35:
                        X |= 1 << v
                if (X & Om) and popc(X) < popc(Om):
                    break
            newkids = []
            for C in strong_components(D, D.full & ~X):
                for B in strong_components(D, C & ~T):
                    if (B & Om) == B:
                        newkids.append((B, X | (C & T)))
                        check((B & (T | X)) == 0, "line 10378 V(B) disjoint from T u X")
            check(len(newkids) >= 1, "line 10380 y receives at least one child")
            cover = Om & X
            for (B, Th) in newkids:
                cover |= B
            check(cover == Om, "refinement partitions Omega_y")
            blocks[y] = Om & X
            for (B, Th) in newkids:
                blocks.append(B)
                par.append(y)
                theta[len(blocks) - 1] = Th
            refined[y] = (T, X)
            nref += 1
        try:
            check_decomposition(D, blocks, 0, par, theta)
            ok = True
        except AssertionError:
            ok = False
        check(ok, "width test refinements give an arboreal decomposition", str(D.arcs))
        m = len(blocks)
        below = {}

        def below_of(c):
            b = blocks[c]
            for d in range(m):
                if par[d] == c:
                    b |= below_of(d)
            return b

        for y, (T, X) in refined.items():
            kids = [c for c in range(m) if par[c] == y]
            Thy = theta.get(y, 0)
            for c in kids:
                Thy |= theta[c]
            check(Thy == (T | X), "line 10380 Theta^y = T u X")
            comps = strong_components(D, D.full & ~Thy)
            S = [below_of(c) for c in kids]
            for Si in S:
                check(Si in comps, "line 10381 union below each arc leaving y is a strong component of D - Theta^y")
            # numbering: the relation 'an arc of D from S_j to S_i' must be acyclic
            rel = [[j for j in range(len(S)) if j != i and any(((S[i] >> u) & 1) and ((S[j] >> v) & 1)
                                                            for (u, v) in D.arcs)] for i in range(len(S))]
            colour = [0] * len(S)

            def cyc(i):
                colour[i] = 1
                for j in rel[i]:
                    if colour[j] == 1 or (colour[j] == 0 and cyc(j)):
                        return True
                colour[i] = 2
                return False

            check(not any(colour[i] == 0 and cyc(i) for i in range(len(S))),
                  "line 10315 numbering of the arcs leaving y exists")
            nprop += 1
    print("  %d refinements; %d refined vertices checked: decomposition valid, at least one child, Theta^y = T u X,"
          % (nref, nprop))
    print("  V(B) disjoint from T u X, unions below are strong components of D - Theta^y, numbering exists: %s"
          % ("PASS" if not FAILS else "see FAILs"))


def main():
    rng = random.Random(20261221)
    nmax_all = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    n6 = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    n7 = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    t0 = time.time()
    test_dtw_families()
    test_fig_normal_data()
    test_fig_jrst()
    test_rem_clms_arith()
    test_width_test_refinement(rng, 3000)
    test_bidirected(6, rng, 40)
    test_all_small(nmax_all, [(6, n6), (7, n7)], rng)
    print()
    print("checks: %d, failures: %d, time %.0fs" % (NCHECK[0], len(FAILS), time.time() - t0))
    if FAILS:
        print("RESULT: FAIL")
        for f in FAILS[:50]:
            print("  ", f)
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
