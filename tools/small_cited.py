#!/usr/bin/env pypy3
# -*- coding: utf-8 -*-
"""
Small-case tests of the cited results of main.tex that make sense on small graphs, in the form in
which the paper states them (and, for Mader's theorem, also in the stronger form of the source).

Run:  pypy3 tools/small_cited.py      (python3 also works, more slowly)

Every quantity is computed by brute force from the definitions (no flow algorithm is used here):
linkages are maximum families of pairwise vertex-disjoint X-Y-paths among all paths, separators
are minimum hitting sets of these paths, colourings and independent sets by exhaustive search.

Claims tested (labels and lines of main.tex):
  prop:menger (3363-3366): for every s >= 0, an X-Y-linkage of order s exists iff every
      X-Y-separator has at least s vertices; all digraphs with <= 4 vertices and all X, Y; all
      digraphs with 5 vertices with 40 random pairs (X, Y) each; 1000 random digraphs with 6 and
      200 with 7 vertices, 12 random pairs each.
  line 3360: every X-Y-separator contains X cap Y.
  obs:full-linkage (3301-3305).
  prop:pym (3428-3435, Schrijver Cor. 9.12a): all digraphs with <= 4 vertices and all quadruples
      (X1, Y1, X2, Y2) satisfying the hypothesis; 30 random such quadruples on every digraph with
      5 vertices.
  prop:grv (3417-3426): all digraphs with <= 5 vertices: with L the number of vertices of a
      longest path, a colouring V -> [L] with different colours on the ends of every arc exists.
  obs:greedy (3447-3456): all graphs with <= 7 vertices, d = largest minimum degree of a subgraph.
  prop:mader (5616-5619) for q = 1, 2, and Diestel Thm 1.4.3 for k = 1, 2 ((k+1)-connected
      subgraph H with eps(H) > eps(G) - k) on graphs of average degree >= 4q with <= 10 vertices.
  prop:indep-transversal (6245-6249, RW12 Lemma 4.2): random graphs with r <= 5 colour classes,
      t = min |V_i| / (2e) and as many edges as the hypothesis m_i <= t|V_i| allows.
  obs:walk-path (3277-3280): random walks in random digraphs (including closed walks).
Exit status is nonzero if a check fails.
"""
import sys
import random
import itertools
import subprocess
import math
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


def popc(m):
    return bin(m).count("1")


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def nauty_digraphs(n):
    if n == 0:
        return [(0, [])]
    g = subprocess.run(["geng", "-q", str(n)], capture_output=True, check=True).stdout
    out = subprocess.run(["directg", "-q", "-T"], input=g, capture_output=True, check=True).stdout
    res = []
    for line in out.decode().split("\n"):
        if not line.strip():
            continue
        a = list(map(int, line.split()))
        res.append((a[0], [(a[2 + 2 * i], a[3 + 2 * i]) for i in range(a[1])]))
    return res


def nauty_graphs(n, args=()):
    if n == 0:
        return [(0, [])]
    g = subprocess.run(["geng", "-q", str(n)] + list(args), capture_output=True, check=True).stdout
    res = []
    for line in g.decode().split("\n"):
        line = line.strip()
        if not line:
            continue
        data = [ord(c) - 63 for c in line]
        nn = data[0]
        bl = []
        for d in data[1:]:
            for k in range(5, -1, -1):
                bl.append((d >> k) & 1)
        edges = []
        t = 0
        for j in range(1, nn):
            for i in range(j):
                if bl[t]:
                    edges.append((i, j))
                t += 1
        res.append((nn, edges))
    return res


def all_paths(n, arcs):
    """All paths (as (vertex list, vertex mask))."""
    out = [[] for _ in range(n)]
    for (u, v) in arcs:
        out[u].append(v)
    res = []

    def rec(Q, m):
        res.append((list(Q), m))
        for v in out[Q[-1]]:
            if not (m >> v) & 1:
                Q.append(v)
                rec(Q, m | (1 << v))
                Q.pop()

    for s in range(n):
        rec([s], 1 << s)
    return res


def max_disjoint(masks):
    masks = sorted(set(masks), key=popc)
    best = [0]

    def rec(i, used, cnt):
        if cnt + len(masks) - i <= best[0]:
            return
        if i == len(masks):
            best[0] = max(best[0], cnt)
            return
        if not masks[i] & used:
            rec(i + 1, used | masks[i], cnt + 1)
        rec(i + 1, used, cnt)

    rec(0, 0, 0)
    return best[0]


def min_hitting(n, masks):
    masks = set(masks)
    for k in range(n + 1):
        for Z in itertools.combinations(range(n), k):
            zm = sum(1 << z for z in Z)
            if all(m & zm for m in masks):
                return k, zm
    return n, (1 << n) - 1


# ---------------------------------------------------------------- Menger, full linkage, Pym

def xy_masks(paths, X, Y):
    return [m for (Q, m) in paths if (X >> Q[0]) & 1 and (Y >> Q[-1]) & 1]


def test_menger(rng):
    print("== prop:menger (3363-3366), line 3360, obs:full-linkage (3301-3305)")
    t0 = time.time()
    cnt = 0
    for n in range(0, 8):
        if n <= 5:
            graphs = nauty_digraphs(n)
        else:
            graphs = []
            for _ in range(1000 if n == 6 else 200):
                p = rng.choice([0.15, 0.3, 0.5])
                graphs.append((n, [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < p]))
        for (nn, arcs) in graphs:
            paths = all_paths(nn, arcs)
            if nn <= 4:
                pairs = [(X, Y) for X in range(1 << nn) for Y in range(1 << nn)]
            else:
                pairs = [(rng.randrange(1 << nn), rng.randrange(1 << nn)) for _ in range(40 if nn == 5 else 12)]
            for (X, Y) in pairs:
                ms = xy_masks(paths, X, Y)
                lk = max_disjoint(ms)
                sep, Z = min_hitting(nn, ms)
                cnt += 1
                # for every s >= 0: linkage of order s exists iff every separator has >= s vertices
                check(lk == sep, "prop:menger max linkage = min separator", "n=%d arcs=%s X=%d Y=%d %d %d"
                      % (nn, arcs, X, Y, lk, sep))
                check((Z & X & Y) == (X & Y), "line 3360 separator contains X cap Y")
                # obs:full-linkage: |X| = |Y| = s and a linkage of order s: starts = X, ends = Y
                if popc(X) == popc(Y) and lk == popc(X) and lk > 0:
                    # find one maximum family and check its starts and ends
                    fam = find_family(paths, X, Y, lk)
                    st = sum(1 << Q[0] for Q in fam)
                    en = sum(1 << Q[-1] for Q in fam)
                    check(st == X and en == Y, "obs:full-linkage starts = X, ends = Y")
    print("  %d pairs (X, Y): max linkage order = min separator size (so the 'iff' holds for every s):"
          % cnt, "PASS" if not FAILS else "see FAILs", "(%.0fs)" % (time.time() - t0))


def find_family(paths, X, Y, k):
    cand = [(Q, m) for (Q, m) in paths if (X >> Q[0]) & 1 and (Y >> Q[-1]) & 1]

    def rec(i, used, fam):
        if len(fam) == k:
            return list(fam)
        for j in range(i, len(cand)):
            Q, m = cand[j]
            if not m & used:
                fam.append(Q)
                r = rec(j + 1, used | m, fam)
                if r:
                    return r
                fam.pop()
        return None

    return rec(0, 0, [])


def test_pym(rng):
    print("== prop:pym (3428-3435; Schrijver Cor. 9.12a)")
    t0 = time.time()
    nq = 0
    for n in range(1, 6):
        graphs = nauty_digraphs(n)

        for (nn, arcs) in graphs:
            paths = all_paths(nn, arcs)
            full = 1 << nn
            linked = {}

            def is_linked(X, Y):
                key = (X, Y)
                if key not in linked:
                    linked[key] = popc(X) == popc(Y) and max_disjoint(xy_masks(paths, X, Y)) == popc(X)
                return linked[key]

            if nn <= 4:
                lp = [(X, Y) for X in range(full) for Y in range(full) if is_linked(X, Y)]
                quads = [(a, b) for a in lp for b in lp]
            else:
                quads = []
                while len(quads) < 30:
                    X1, Y1, X2, Y2 = [rng.randrange(full) for _ in range(4)]
                    if is_linked(X1, Y1) and is_linked(X2, Y2):
                        quads.append(((X1, Y1), (X2, Y2)))
            for ((X1, Y1), (X2, Y2)) in quads:
                nq += 1
                found = False
                extraX = X2 & ~X1
                extraY = Y1 & ~Y2
                # X1 <= X <= X1 u X2, Y2 <= Y <= Y1 u Y2, |X| = |Y|, X linked to Y
                subX = [s for s in sub_masks(extraX)]
                subY = [s for s in sub_masks(extraY)]
                for sx in subX:
                    X = X1 | sx
                    for sy in subY:
                        Y = Y2 | sy
                        if popc(X) == popc(Y) and is_linked(X, Y):
                            found = True
                            break
                    if found:
                        break
                check(found, "prop:pym", "n=%d arcs=%s X1=%d Y1=%d X2=%d Y2=%d" % (nn, arcs, X1, Y1, X2, Y2))
    print("  %d quadruples (all for <= 4 vertices; 30 random ones on each digraph with 5 vertices):"
          % nq, "PASS" if not FAILS else "see FAILs", "(%.0fs)" % (time.time() - t0))


def sub_masks(m):
    res = []
    s = m
    while True:
        res.append(s)
        if s == 0:
            break
        s = (s - 1) & m
    return res


# ---------------------------------------------------------------- colourings

def colourable(n, adj, k):
    """Is the graph (bitmask adjacency) properly k-colourable?  (k >= 0; n = 0 always)."""
    col = [-1] * n
    order = sorted(range(n), key=lambda v: -popc(adj[v]))

    def rec(i):
        if i == n:
            return True
        v = order[i]
        used = set(col[u] for u in bits(adj[v]) if col[u] >= 0)
        maxc = max(col) + 1 if i > 0 else 0
        for c in range(min(k, maxc + 1)):
            if c not in used:
                col[v] = c
                if rec(i + 1):
                    return True
                col[v] = -1
        return False

    return rec(0)


def test_grv():
    print("== prop:grv (3417-3426): all digraphs with <= 5 vertices")
    cnt = 0
    for n in range(0, 6):
        for (nn, arcs) in nauty_digraphs(n):
            paths = all_paths(nn, arcs)
            p = max([len(Q) for (Q, m) in paths] + [0])   # vertices of a longest path
            adj = [0] * nn
            for (u, v) in arcs:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            L = max(1, p)   # smallest L >= 1 such that there is no path with L+1 vertices
            check(colourable(nn, adj, L), "prop:grv colouring with L colours", "arcs=%s L=%d" % (arcs, L))
            # BJG Thm 8.4.1 form: chi <= (number of arcs of a longest path) + 1 = p
            cnt += 1
    print("  %d digraphs: a proper colouring with L = (vertices of a longest path) colours exists: %s"
          % (cnt, "PASS" if not FAILS else "see FAILs"))


def test_greedy():
    print("== obs:greedy (3447-3456): all graphs with <= 7 vertices")
    cnt = 0
    for n in range(0, 8):
        for (nn, edges) in nauty_graphs(n):
            adj = [0] * nn
            for (u, v) in edges:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            # smallest d such that every non-empty subgraph has a vertex of degree <= d in it;
            # induced subgraphs suffice, since deleting edges only lowers degrees
            d = 0
            for S in range(1, 1 << nn):
                mind = min(popc(adj[v] & S) for v in bits(S))
                d = max(d, mind)
            for dd in (d, d + 1):
                check(colourable(nn, adj, dd + 1), "obs:greedy (d+1)-colourable", "edges=%s d=%d" % (edges, dd))
                alpha = 0
                for S in range(1 << nn):
                    if all(not (adj[v] & S) for v in bits(S)):
                        alpha = max(alpha, popc(S))
                check(alpha * (dd + 1) >= nn, "obs:greedy independent set >= |V|/(d+1)", "edges=%s" % edges)
            cnt += 1
    print("  %d graphs, d = degeneracy and d+1: colouring and independent set bounds: %s" %
          (cnt, "PASS" if not FAILS else "see FAILs"))


# ---------------------------------------------------------------- Mader

def connected(adj, S):
    if S == 0:
        return False
    v = (S & -S).bit_length() - 1
    seen = 1 << v
    fr = seen
    while fr:
        nb = 0
        for x in bits(fr):
            nb |= adj[x]
        nb &= S & ~seen
        seen |= nb
        fr = nb
    return seen == S


def q_connected(adj, S, q):
    """Diestel Sec. 1.4 (line 5613): more than q vertices, connected after deleting < q vertices."""
    if popc(S) <= q:
        return False
    vs = list(bits(S))
    for k in range(q):
        for X in itertools.combinations(vs, k):
            xm = sum(1 << x for x in X)
            if not connected(adj, S & ~xm):
                return False
    return True


def test_mader():
    print("== prop:mader (5616-5619) for q = 1, 2, and Diestel Thm 1.4.3 for k = 1, 2")
    cnt = {1: 0, 2: 0}
    for q, nrange in ((1, range(1, 9)), (2, range(1, 11))):
        for n in nrange:
            minm = (4 * q * n + 1) // 2  # average degree 2m/n >= 4q
            if minm > n * (n - 1) // 2:
                continue
            for (nn, edges) in nauty_graphs(n, ["%d:%d" % (minm, n * (n - 1) // 2)]):
                m = len(edges)
                if 2 * m < 4 * q * nn:
                    continue
                adj = [0] * nn
                for (u, v) in edges:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                cnt[q] += 1
                # paper's form: a q-connected subgraph (induced subgraphs suffice: adding edges on the
                # same vertex set preserves q-connectedness)
                found_q = any(q_connected(adj, S, q) for S in range(1, 1 << nn))
                check(found_q, "prop:mader q-connected subgraph", "q=%d edges=%s" % (q, edges))
                # Diestel 1.4.3 with k = q: a (k+1)-connected subgraph H with eps(H) > eps(G) - k
                eps = m / float(nn)
                best = None
                for S in range(1, 1 << nn):
                    if q_connected(adj, S, q + 1):
                        eh = sum(popc(adj[v] & S) for v in bits(S)) / 2.0 / popc(S)
                        if best is None or eh > best:
                            best = eh
                check(best is not None and best > eps - q, "Diestel Thm 1.4.3", "k=%d edges=%s" % (q, edges))
    print("  graphs with average degree >= 4q: q = 1: %d graphs (<= 8 vertices), q = 2: %d graphs (<= 10"
          % (cnt[1], cnt[2]))
    print("  vertices): q-connected subgraph, and (q+1)-connected subgraph with eps(H) > eps(G) - q: %s"
          % ("PASS" if not FAILS else "see FAILs"))


# ---------------------------------------------------------------- independent transversals

def test_indep_transversal(rng, count):
    print("== prop:indep-transversal (6245-6249; RW12 Lemma 4.2): %d random instances" % count)
    E = math.e
    hist = {}
    tight = 0
    for it in range(count):
        r = rng.randint(1, 5)
        sizes = [rng.randint(1, 8 if r <= 4 else 6) for _ in range(r)]
        t = min(sizes) / (2 * E)       # the largest t allowed by |V_i| >= 2et
        cls = []
        V = 0
        for s in sizes:
            cls.append(list(range(V, V + s)))
            V += s
        colour = {}
        for i, c in enumerate(cls):
            for v in c:
                colour[v] = i
        edges = set()
        m = [0] * r
        cand = [(u, v) for u in range(V) for v in range(u + 1, V) if colour[u] != colour[v]]
        rng.shuffle(cand)
        # bias: concentrate edges on few vertices (stars), which is the hard case for transversals
        if rng.random() < 0.5 and V > 0:
            hubs = set(rng.sample(range(V), max(1, V // 4)))
            cand.sort(key=lambda e: -((e[0] in hubs) + (e[1] in hubs)))
        for (u, v) in cand:
            i, j = colour[u], colour[v]
            if m[i] + 1 <= t * sizes[i] and m[j] + 1 <= t * sizes[j]:
                edges.add((u, v))
                m[i] += 1
                m[j] += 1
        # hypotheses (m_i counts edges with an end in V_i)
        for i in range(r):
            mi = sum(1 for (u, v) in edges if colour[u] == i or colour[v] == i)
            check(mi == m[i] and mi <= t * sizes[i] and sizes[i] >= 2 * E * t - 1e-12, "hypotheses")
        adj = [set() for _ in range(V)]
        for (u, v) in edges:
            adj[u].add(v)
            adj[v].add(u)
        # exhaustive search for an independent transversal
        found = False
        for choice in itertools.product(*cls):
            ok = True
            for a in range(r):
                for b in range(a + 1, r):
                    if choice[b] in adj[choice[a]]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found = True
                break
        check(found, "prop:indep-transversal", "sizes=%s edges=%s" % (sizes, sorted(edges)))
        hist[len(edges)] = hist.get(len(edges), 0) + 1
    print("  classes r = 1..5 of sizes 1..8, t = min|V_i|/(2e), up to %d edges: an independent transversal"
          % max(hist), "always exists: %s" % ("PASS" if not FAILS else "see FAILs"))
    # the instantiation of cor:weight (line 6283): |V_a| = d = 2et with t = d/(2e), at most 3d^2/128 edges
    for d in range(1, 200):
        t = d / (2 * E)
        check(abs(2 * E * t - d) < 1e-9 and 3 * d * d / 128.0 < t * d, "cor:weight instantiation 3d^2/128 < t d")
    print("  cor:weight instantiation (line 6283): 3d^2/128 < t|V_a| = d^2/(2e) for d = 1..199: PASS"
          if not FAILS else "  see FAILs")


# ---------------------------------------------------------------- walks

def test_walk_path(rng, count):
    print("== obs:walk-path (3277-3280): %d random walks" % count)
    for it in range(count):
        n = rng.randint(1, 8)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.35]
        out = [[] for _ in range(n)]
        for (u, v) in arcs:
            out[u].append(v)
        W = [rng.randrange(n)]
        for _ in range(rng.randint(0, 12)):
            if not out[W[-1]]:
                break
            W.append(rng.choice(out[W[-1]]))
        if rng.random() < 0.3:
            # try to close the walk
            for _ in range(10):
                if W[-1] == W[0] or not out[W[-1]]:
                    break
                W.append(rng.choice(out[W[-1]]))
        Wv = set(W)
        Wa = set(zip(W, W[1:]))
        u, v = W[0], W[-1]
        # BFS from u in the subgraph formed by the vertices and arcs of W
        seen = {u: None}
        st = [u]
        while st:
            x = st.pop()
            for (a, b) in Wa:
                if a == x and b not in seen:
                    seen[b] = x
                    st.append(b)
        check(v in seen, "obs:walk-path a u-v path in the vertices and arcs of W", str((W, arcs)))
        P = [v]
        while P[-1] != u:
            P.append(seen[P[-1]])
        P.reverse()
        check(len(set(P)) == len(P) and set(P) <= Wv and set(zip(P, P[1:])) <= Wa, "obs:walk-path path")
        if u == v:
            check(P == [u], "obs:walk-path closed walk gives the trivial path")
    print("  a path from st(W) to en(W) using vertices and arcs of W always exists (trivial if closed): %s"
          % ("PASS" if not FAILS else "see FAILs"))


def main():
    rng = random.Random(20261221)
    t0 = time.time()
    test_walk_path(rng, 3000)
    test_grv()
    test_greedy()
    test_mader()
    test_indep_transversal(rng, 10000)
    test_menger(rng)
    test_pym(rng)
    print()
    print("checks: %d, failures: %d, time %.0fs" % (NCHECK[0], len(FAILS), time.time() - t0))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
