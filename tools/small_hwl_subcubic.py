#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Tests for the digraph H_{w,l} (def:Hwl), its counts (eq:Hwl-count), lem:read-path on explicit
H_{w,l}-expansions, and lem:subcubic.

Run:  python3 tools/small_hwl_subcubic.py    (cross-checks the polynomial identity with sympy;
      pypy3 also works, faster, and then skips the sympy cross-check)

Claims tested (labels and lines of main.tex):
  def:Hwl (3752-3763): H_{w,l} is a digraph (no loops, no parallel arcs) for every choice of the
      bijections chi_j; the three arc classes are disjoint.
  line 3765: |V(H_{w,l})| = 2(l+1)w and |E(H_{w,l})| = (l+1)w^2 + lw + w^2.
  eq:Hwl-count (3766-3769): k_H = 2(l+1)w + (l+2)w^2 + lw <= 8 w^2 l for all integers w, l >= 1,
      checked symbolically (substitution w = 1+a, l = 1+b, all coefficients of the difference are
      nonnegative) and by enumeration; equality exactly at w = l = 1; the bound fails at l = 0
      (outside the hypothesis), which shows that l >= 1 is needed.
  def:expansion (3742-3745) and lem:read-path (3773-3801): for (w, l) in {(1,1),(1,2),(1,3),(1,5),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,1)}, random
      H_{w,l}-expansions in random digraphs D (with extra vertices and arcs); the construction of
      the proof is carried out and the result is checked against def:wl-path and goodness in D and
      in the union of the expansion.
  lem:subcubic (6224-6242): for every digraph H with at most 4 vertices (up to isomorphism) and
      random digraphs with up to 7 vertices, and several assignments each: H_3 is a digraph,
      |V(H_3)| <= 3|V(H)| + 2|E(H)| <= 3k_H, |E(H_3)| = |V(H_3)| + |E(H)| <= 3k_H, distinct added
      arcs have no common end, every vertex has total degree <= 3; equality cases are reported.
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


# ---------------------------------------------------------------- polynomials in a, b (exact)

def pmul(p, q):
    r = {}
    for (i, j), c in p.items():
        for (k, l), d in q.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return {m: c for m, c in r.items() if c != 0}


def padd(*ps):
    r = {}
    for p in ps:
        for m, c in p.items():
            r[m] = r.get(m, 0) + c
    return {m: c for m, c in r.items() if c != 0}


def pconst(c):
    return {(0, 0): c} if c else {}


def pscale(p, c):
    return {m: c * v for m, v in p.items() if c * v != 0}


def test_count_symbolic():
    print("== eq:Hwl-count (lines 3765-3769): symbolic check over the whole range w, l >= 1")
    # w = 1 + a, l = 1 + b with a, b >= 0
    W = {(0, 0): 1, (1, 0): 1}
    L = {(0, 0): 1, (0, 1): 1}
    W2 = pmul(W, W)
    nV = pmul(pscale(padd(L, pconst(1)), 2), W)                     # 2(l+1)w
    nE = padd(pmul(padd(L, pconst(1)), W2), pmul(L, W), W2)         # (l+1)w^2 + lw + w^2
    k = padd(nV, nE)
    k_paper = padd(pmul(pscale(padd(L, pconst(1)), 2), W), pmul(padd(L, pconst(2)), W2), pmul(L, W))
    check(padd(k, pscale(k_paper, -1)) == {}, "eq:Hwl-count first equality (as polynomials)")
    # middle expression 4w^2 l + 3w^2 l + w^2 l, and term-wise bounds used in the paper
    w2l = pmul(W2, L)
    diff = padd(pscale(w2l, 8), pscale(k, -1))
    print("  8w^2l - k_H with w = 1+a, l = 1+b:", " + ".join("%d a^%d b^%d" % (c, i, j)
                                                        for (i, j), c in sorted(diff.items())))
    check(all(c >= 0 for c in diff.values()), "eq:Hwl-count difference has nonnegative coefficients")
    check(diff.get((0, 0), 0) == 0 and diff.get((1, 0), 0) > 0 and diff.get((0, 1), 0) > 0,
          "eq:Hwl-count equality exactly at w = l = 1")
    # term-wise: 2(l+1)w <= 4w^2 l, (l+2)w^2 <= 3w^2 l, lw <= w^2 l
    t1 = padd(pscale(w2l, 4), pscale(nV, -1))
    t2 = padd(pscale(w2l, 3), pscale(pmul(padd(L, pconst(2)), W2), -1))
    t3 = padd(w2l, pscale(pmul(L, W), -1))
    for nm, t in (("2(l+1)w <= 4w^2l", t1), ("(l+2)w^2 <= 3w^2l", t2), ("lw <= w^2l", t3)):
        check(all(c >= 0 for c in t.values()), "eq:Hwl-count term bound " + nm, str(t))
    try:
        import sympy
        w, l = sympy.symbols("w l")
        e = sympy.expand(8 * w ** 2 * l - (2 * (l + 1) * w + (l + 2) * w ** 2 + l * w))
        a, b = sympy.symbols("a b")
        e2 = sympy.Poly(sympy.expand(e.subs({w: 1 + a, l: 1 + b})), a, b)
        check(all(c >= 0 for c in e2.coeffs()), "sympy cross-check of eq:Hwl-count")
        print("  sympy cross-check:", e2.as_expr())
    except ImportError:
        print("  (sympy not available under this interpreter; the exact expansion above is used)")
    # boundary l = 0 (outside the hypothesis of def:Hwl): the bound fails for every w >= 1
    for w in range(1, 20):
        kk = 2 * (0 + 1) * w + (0 + 2) * w * w + 0
        check(kk > 8 * w * w * 0, "eq:Hwl-count needs l >= 1 (fails at l = 0)")
    print("  all coefficients nonnegative; equality only at w = l = 1; term-wise bounds hold; at l = 0")
    print("  (excluded by the hypothesis) the bound fails, as it must: %s" % ("PASS" if not FAILS else "see FAILs"))


# ---------------------------------------------------------------- digraphs and linkages

class G(object):
    def __init__(self, verts, arcs):
        self.V = frozenset(verts)
        self.E = frozenset(arcs)
        for (u, v) in self.E:
            assert u != v and u in self.V and v in self.V, (u, v)
        self.out = {x: [] for x in self.V}
        for (u, v) in sorted(self.E, key=repr):
            self.out[u].append(v)

    def sub_of(self, other):
        return self.V <= other.V and self.E <= other.E


def path_arcs(Q):
    return set(zip(Q, Q[1:]))


def is_path(D, Q):
    return (len(Q) >= 1 and len(set(Q)) == len(Q) and all(x in D.V for x in Q)
            and all(a in D.E for a in zip(Q, Q[1:])))


def is_XY_linkage(D, R, X, Y):
    seen = set()
    for Q in R:
        if not is_path(D, Q) or Q[0] not in X or Q[-1] not in Y or (seen & set(Q)):
            return False
        seen |= set(Q)
    return True


def maxflow_order(F, X, Y, s):
    """Is there an X-Y-linkage of order s in F?  (vertex-disjoint paths; split vertices)."""
    if s == 0:
        return True
    X = [x for x in X if x in F.V]
    Y = set(y for y in Y if y in F.V)
    cap = {}
    adj = {}

    def add(a, b):
        cap[(a, b)] = cap.get((a, b), 0) + 1
        cap.setdefault((b, a), 0)
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    for v in F.V:
        add(('i', v), ('o', v))
    for (u, v) in F.E:
        add(('o', u), ('i', v))
    for x in X:
        add('S', ('i', x))
    for y in Y:
        add(('o', y), 'T')
    flow = 0
    while flow < s:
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
            return False
        b = 'T'
        while par[b] is not None:
            a = par[b]
            cap[(a, b)] -= 1
            cap[(b, a)] += 1
            b = a
        flow += 1
    return True


def well_linked(F, X, Y):
    for k in range(1, min(len(X), len(Y)) + 1):
        for Xp in itertools.combinations(sorted(X, key=repr), k):
            for Yp in itertools.combinations(sorted(Y, key=repr), k):
                if not maxflow_order(F, Xp, Yp, k):
                    return False
    return True


def is_wl_path(D, S, A, B, P, w, ell, why):
    """def:wl-path (lines 3487-3497), literally."""
    for h in range(ell + 1):
        if not S[h].sub_of(D):
            why.append("cluster not a subgraph")
            return False
    for h, g in itertools.combinations(range(ell + 1), 2):
        if S[h].V & S[g].V:
            why.append("clusters meet")
            return False
    for h in range(ell + 1):
        if not (A[h] <= S[h].V and B[h] <= S[h].V and not (A[h] & B[h]) and len(A[h]) == w and len(B[h]) == w):
            why.append("interfaces of S_%d" % h)
            return False
        if not well_linked(S[h], A[h], B[h]):
            why.append("A(S_%d) not well-linked to B(S_%d)" % (h, h))
            return False
    used = []
    for i in range(ell):
        R = P[i]
        if len(R) != w or not is_XY_linkage(D, R, B[i], A[i + 1]):
            why.append("P_%d" % i)
            return False
        for Q in R:
            if set(Q[1:-1]) & (S[i].V | S[i + 1].V):
                why.append("P_%d not internally disjoint" % i)
                return False
            for h in range(ell + 1):
                if h not in (i, i + 1) and set(Q) & S[h].V:
                    why.append("P_%d meets S_%d" % (i, h))
                    return False
        used.append(set().union(*[set(Q) for Q in R]))
    for x, y in itertools.combinations(used, 2):
        if x & y:
            why.append("linkages meet")
            return False
    return True


# ---------------------------------------------------------------- H_{w,l}

def Hwl(w, ell, sigma):
    """def:Hwl with chi_j(O_j[t]) = I_{j+1}[sigma[j][t]]; returns (vertex list, arc list) with
    arcs as a list (duplicates kept, so that parallel arcs would be detected)."""
    I = {j: [("I", j, t) for t in range(w)] for j in range(ell + 1)}
    O = {j: [("O", j, t) for t in range(w)] for j in range(ell + 1)}
    V = [x for j in range(ell + 1) for x in I[j] + O[j]]
    E1 = [(u, v) for j in range(ell + 1) for u in I[j] for v in O[j]]
    E2 = [(O[j][t], I[j + 1][sigma[j][t]]) for j in range(ell) for t in range(w)]
    E3 = [(v, u) for v in O[ell] for u in I[0]]
    return V, E1, E2, E3, I, O


def test_Hwl_counts(rng):
    print("== def:Hwl (3752-3763) and line 3765: counts for w, l in 1..5, all or random bijections")
    ncase = 0
    for w in range(1, 6):
        for ell in range(1, 6):
            perms = list(itertools.permutations(range(w)))
            if len(perms) ** ell <= 400:
                choices = list(itertools.product(perms, repeat=ell))
            else:
                choices = [tuple(tuple(rng.sample(range(w), w)) for _ in range(ell)) for _ in range(30)]
            for sigma in choices:
                V, E1, E2, E3, I, O = Hwl(w, ell, sigma)
                E = E1 + E2 + E3
                check(len(set(V)) == len(V) == 2 * (ell + 1) * w, "line 3765 |V(H)| = 2(l+1)w")
                check(len(set(E)) == len(E), "def:Hwl no parallel arcs (classes disjoint)")
                check(all(u != v for (u, v) in E), "def:Hwl no loops")
                check(len(E) == (ell + 1) * w * w + ell * w + w * w, "line 3765 |E(H)|")
                kH = len(V) + len(E)
                check(kH == 2 * (ell + 1) * w + (ell + 2) * w * w + ell * w, "eq:Hwl-count equality")
                check(kH <= 8 * w * w * ell, "eq:Hwl-count bound", "w=%d l=%d k=%d" % (w, ell, kH))
                if w == 1 and ell == 1:
                    check(kH == 8, "eq:Hwl-count equality at w = l = 1")
                # chi_j bijections O_j -> I_{j+1}
                for j in range(ell):
                    check(sorted(sigma[j]) == list(range(w)), "def:Hwl chi_j bijection")
                # isomorphism to the choice chi = identity (relabel I_{j+1} along the bijections)
                ident = tuple(tuple(range(w)) for _ in range(ell))
                V0, F1, F2, F3, _, _ = Hwl(w, ell, ident)
                perm = {}
                cum = list(range(w))  # cum[t]: image index in I_j
                for j in range(ell + 1):
                    for t in range(w):
                        perm[("O", j, t)] = ("O", j, t)
                    if j == 0:
                        for t in range(w):
                            perm[("I", 0, t)] = ("I", 0, t)
                    else:
                        inv = {sigma[j - 1][t]: t for t in range(w)}
                        for t in range(w):
                            perm[("I", j, t)] = ("I", j, inv[t])
                mapped = set((perm[u], perm[v]) for (u, v) in E)
                check(mapped == set(F1 + F2 + F3), "H_{w,l} independent of chi up to isomorphism")
                ncase += 1
    print("  %d digraphs H_{w,l}: counts as in line 3765, k_H formula and bound (3769): %s" %
          (ncase, "PASS" if not FAILS else "see FAILs"))
    print("  (information: every choice of the bijections gives a digraph isomorphic to chi = identity)")


def strongly_connected(F):
    if not F.V:
        return False
    v0 = min(F.V, key=repr)

    def reach(adj):
        seen = set([v0])
        st = [v0]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return seen

    radj = {x: [] for x in F.V}
    for (u, v) in F.E:
        radj[v].append(u)
    return reach(F.out) == set(F.V) and reach(radj) == set(F.V)


def is_expansion(D, Hv, He, Z, R):
    """def:expansion (lines 3742-3745)."""
    allZ = set()
    for v in Hv:
        if not Z[v].sub_of(D) or not Z[v].V or not strongly_connected(Z[v]):
            return False
        if allZ & Z[v].V:
            return False
        allZ |= Z[v].V
    seen = set()
    for (u, v) in He:
        Q = R[(u, v)]
        if not is_path(D, Q) or (seen & set(Q)):
            return False
        seen |= set(Q)
        if Q[0] not in Z[u].V or Q[-1] not in Z[v].V:
            return False
        if set(Q) & allZ != {Q[0], Q[-1]}:
            return False
    return True


def random_strong(rng, names):
    """A random strongly connected digraph on the given vertices (a Hamiltonian cycle plus chords,
    or a single vertex, or a cycle with a 'figure-eight' second cycle)."""
    n = len(names)
    E = set()
    if n == 1:
        return G(names, [])
    order = list(names)
    rng.shuffle(order)
    for t in range(n):
        E.add((order[t], order[(t + 1) % n]))
    for u in names:
        for v in names:
            if u != v and rng.random() < rng.choice([0.0, 0.15, 0.4]):
                E.add((u, v))
    return G(names, E)


def test_read_path(rng, count):
    print("== def:expansion (3742-3745) and lem:read-path (3773-3801): %d random H_{w,l}-expansions" % count)
    t0 = time.time()
    stats = {}
    for it in range(count):
        w, ell = rng.choice([(1, 1), (1, 2), (1, 3), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 1)])
        sigma = tuple(tuple(rng.sample(range(w), w)) for _ in range(ell))
        Hv, E1, E2, E3, I, O = Hwl(w, ell, sigma)
        He = E1 + E2 + E3
        deg = {v: 0 for v in Hv}
        for (u, v) in He:
            deg[u] += 1
            deg[v] += 1
        Z = {}
        V, E = set(), set()
        cnt = [0]

        def new(tag):
            cnt[0] += 1
            return "%s%d" % (tag, cnt[0])

        port = {}
        for v in Hv:
            size = deg[v] + rng.randint(0, 2)
            names = [new("z") for _ in range(size)]
            Z[v] = random_strong(rng, names)
            V |= Z[v].V
            E |= Z[v].E
            port[v] = list(names)
            rng.shuffle(port[v])
        R = {}
        for (u, v) in He:
            a = port[u].pop()
            b = port[v].pop()
            Q = [a] + [new("r") for _ in range(rng.choice([0, 0, 1, 2]))] + [b]
            R[(u, v)] = Q
            V |= set(Q)
            E |= path_arcs(Q)
        U = G(V, E)
        for _ in range(rng.randint(0, 4)):
            V.add(new("x"))
        Vl = sorted(V)
        noise = rng.choice([0.0, 0.01, 0.03])
        for x in Vl:
            for y in Vl:
                if x != y and rng.random() < noise:
                    E.add((x, y))
        D = G(V, E)
        if not check(is_expansion(D, Hv, He, Z, R), "generator: def:expansion"):
            continue
        # the construction of the proof
        S, A, B, P = {}, {}, {}, {}
        for j in range(ell + 1):
            Vs, Es = set(), set()
            for v in I[j] + O[j]:
                Vs |= Z[v].V
                Es |= Z[v].E
            for a in I[j]:
                for b in O[j]:
                    Vs |= set(R[(a, b)])
                    Es |= path_arcs(R[(a, b)])
            S[j] = G(Vs, Es)
        for j in range(ell):
            P[j] = [R[(b, I[j + 1][sigma[j][t]])] for t, b in enumerate(O[j])]
            B[j] = set(Q[0] for Q in P[j])
            A[j + 1] = set(Q[-1] for Q in P[j])
        A[0] = set(rng.choice(sorted(Z[v].V)) for v in I[0])
        B[ell] = set(rng.choice(sorted(Z[v].V)) for v in O[ell])
        why = []
        ok = is_wl_path(D, S, A, B, P, w, ell, why)
        check(ok, "lem:read-path: the constructed object is a path of well-linked sets",
              "w=%d l=%d %s" % (w, ell, why))
        for j in range(ell + 1):
            for v in I[j]:
                check(len(A[j] & Z[v].V) == 1, "lem:read-path A(S_j) has one vertex in each Z_v, v in I_j")
            for v in O[j]:
                check(len(B[j] & Z[v].V) == 1, "lem:read-path B(S_j) has one vertex in each Z_v, v in O_j")
        # negative control: without one path R_ab inside S_j, A(S_j) is no longer well-linked to B(S_j)
        j = rng.randint(0, ell)
        a, b = rng.choice(I[j]), rng.choice(O[j])
        Q = R[(a, b)]
        Sv = set(S[j].V) - set(Q[1:-1])
        Se = set(e for e in S[j].E if e not in path_arcs(Q) and e[0] in Sv and e[1] in Sv)
        check(not well_linked(G(Sv, Se), A[j], B[j]), "negative control: cluster without R_ab is not well-linked")
        check(well_linked(U, B[ell], A[0]), "lem:read-path good in the union U of the expansion")
        check(well_linked(D, B[ell], A[0]), "lem:read-path good in D")
        stats[(w, ell)] = stats.get((w, ell), 0) + 1
    print("  instances per (w, l):", sorted(stats.items()), "time %.0fs" % (time.time() - t0))
    print("  every construction is a path of well-linked sets of width w and length l, good in U and in D: %s"
          % ("PASS" if not FAILS else "see FAILs"))


# ---------------------------------------------------------------- lem:subcubic

def nauty_digraphs(n):
    g = subprocess.run(["geng", "-q", str(n)], capture_output=True, check=True).stdout
    out = subprocess.run(["directg", "-q", "-T"], input=g, capture_output=True, check=True).stdout
    res = []
    for line in out.decode().split("\n"):
        if not line.strip():
            continue
        a = list(map(int, line.split()))
        nn, m = a[0], a[1]
        res.append((nn, [(a[2 + 2 * i], a[3 + 2 * i]) for i in range(m)]))
    return res


def subcubic(rng, n, arcs):
    """lem:subcubic construction with a random assignment; returns (V3, arcs3 list, added arcs)."""
    d = [0] * n
    for (u, v) in arcs:
        d[u] += 1
        d[v] += 1
    cyc = {}
    V3 = []
    A3 = []
    for v in range(n):
        s = max(3, d[v])
        cyc[v] = [(v, t) for t in range(s)]
        V3 += cyc[v]
        A3 += [(cyc[v][t], cyc[v][(t + 1) % s]) for t in range(s)]
    # assign distinct vertices of Z_v to the arcs with end v, in a random way
    slots = {v: rng.sample(cyc[v], len(cyc[v])) for v in range(n)}
    added = []
    for (u, v) in arcs:
        a = slots[u].pop()
        b = slots[v].pop()
        added.append((a, b))
    A3 += added
    return V3, A3, added


def test_subcubic(rng):
    print("== lem:subcubic (lines 6224-6242)")
    tests = []
    for n in range(0, 5):
        if n == 0:
            tests.append((0, []))
            continue
        tests += nauty_digraphs(n)
    for _ in range(600):
        n = rng.randint(5, 7)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < rng.choice([0.1, 0.3, 0.6])]
        tests.append((n, arcs))
    eqV = eqE = 0
    tot = 0
    for (n, arcs) in tests:
        kH = n + len(arcs)
        for rep in range(4):
            V3, A3, added = subcubic(rng, n, arcs)
            tot += 1
            check(len(set(A3)) == len(A3), "lem:subcubic no parallel arcs", str(arcs))
            check(all(u != v for (u, v) in A3), "lem:subcubic no loops")
            check(len(V3) <= 3 * n + 2 * len(arcs) <= 3 * kH, "lem:subcubic |V(H_3)| <= 3|V|+2|E| <= 3k_H")
            check(len(A3) == len(V3) + len(arcs), "lem:subcubic |E(H_3)| = |V(H_3)| + |E(H)|")
            check(len(A3) <= 3 * kH, "lem:subcubic |E(H_3)| <= 3k_H")
            ends = [x for e in added for x in e]
            check(len(set(ends)) == len(ends), "lem:subcubic distinct added arcs have no common end")
            td = {}
            for (u, v) in A3:
                td[u] = td.get(u, 0) + 1
                td[v] = td.get(v, 0) + 1
            check(max(td.values()) <= 3 if td else True, "lem:subcubic total degree <= 3")
            eqV += (len(V3) == 3 * kH)
            eqE += (len(A3) == 3 * kH)
            if len(A3) == 3 * kH:
                check(len(arcs) == 0, "lem:subcubic: equality |E(H_3)| = 3k_H only for arcless H")
    print("  %d constructions (all H with <= 4 vertices, 600 random with 5..7, four assignments each):" % tot)
    print("  digraph, |V|, |E| bounds, disjoint ends of added arcs, total degree <= 3: %s" %
          ("PASS" if not FAILS else "see FAILs"))
    print("  equality |V(H_3)| = 3k_H in %d cases, |E(H_3)| = 3k_H in %d cases (exactly the arcless H)" % (eqV, eqE))


def main():
    rng = random.Random(20261221)
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    t0 = time.time()
    test_count_symbolic()
    test_Hwl_counts(rng)
    test_subcubic(rng)
    test_read_path(rng, count)
    print()
    print("checks: %d, failures: %d, time %.0fs" % (NCHECK[0], len(FAILS), time.time() - t0))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
