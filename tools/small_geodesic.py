#!/usr/bin/env pypy3
# -*- coding: utf-8 -*-
"""
Tests of the distance lemmas of Section 9 (sec:geo) of main.tex on small weighted digraphs.

Run:  pypy3 tools/small_geodesic.py      (python3 also works)

Vertex lengths are exact rationals (fractions.Fraction) drawn from a small set, so that ties and
many shortest paths occur; infinity is float('inf').  Distances are computed from their definition
as minima over all paths (def:geo), and cross-checked against a walk-based relaxation.

Claims tested (labels and lines of main.tex):
  def:geo (5923-5943): d(S, s) = omega(s) for s in S (line 5943); values infinite iff no path.
  sec:geo-tight, walk bound (5946-5949): walks may replace paths in upper bounds on distances.
  eq:geo-triangle (5952-5956) for every arc.
  def:tight (5958-5962), lem:shortest (5967-5999): (i) every arc of a union U of shortest S-T-paths is
      phi-tight and psi-tight; (ii) every S-T-path in U is shortest; the remark after the proof
      (6001-6003): the two subpaths of a shortest S-T-path at any of its vertices are shortest.
  lem:monotone (6078-6113): for random linkages of phi-tight paths starting in S and of psi-tight
      paths ending in T: (i) Phi = phi + psi is non-decreasing, resp. non-increasing, along them;
      (ii) every non-empty level {Phi = c}, c real, on such a path is a subpath; the level segments
      form linkages; phi strictly increases along every arc of their union, which is acyclic.
Edge cases included: S or T empty, S and T overlapping (trivial S-T-paths), one-vertex digraphs.
Exit status is nonzero if a check fails.
"""
import sys
import random
import time
from fractions import Fraction

INF = float("inf")
FAILS = []
NCHECK = [0]


def check(cond, label, detail=""):
    NCHECK[0] += 1
    if not cond:
        FAILS.append((label, detail))
        if len(FAILS) <= 30:
            print("  FAIL", label, detail)
    return cond


def all_paths(n, out):
    res = []

    def rec(Q, seen):
        res.append(list(Q))
        for v in out[Q[-1]]:
            if v not in seen:
                Q.append(v)
                seen.add(v)
                rec(Q, seen)
                seen.discard(v)
                Q.pop()

    for s in range(n):
        rec([s], {s})
    return res


def wlen(om, Q):
    return sum((om[x] for x in Q), Fraction(0))


def distances(n, out, om, S, T, paths):
    phi = [INF] * n
    psi = [INF] * n
    dST = INF
    for Q in paths:
        L = wlen(om, Q)
        if Q[0] in S and L < phi[Q[-1]]:
            phi[Q[-1]] = L
        if Q[-1] in T and L - om[Q[0]] < psi[Q[0]]:
            psi[Q[0]] = L - om[Q[0]]
        if Q[0] in S and Q[-1] in T and L < dST:
            dST = L
    return phi, psi, dST


def relax(n, arcs, om, S, T):
    """Walk-based relaxation (vertex lengths are positive, so shortest walks are paths)."""
    phi = [om[v] if v in S else INF for v in range(n)]
    for _ in range(n + 1):
        for (u, v) in arcs:
            if phi[u] + om[v] < phi[v]:
                phi[v] = phi[u] + om[v]
    psi = [Fraction(0) if v in T else INF for v in range(n)]
    for _ in range(n + 1):
        for (u, v) in arcs:
            if om[v] + psi[v] < psi[u]:
                psi[u] = om[v] + psi[v]
    return phi, psi


def has_cycle(verts, arcs):
    out = {v: [] for v in verts}
    for (u, v) in arcs:
        out[u].append(v)
    colour = {v: 0 for v in verts}

    def dfs(v):
        colour[v] = 1
        for w in out[v]:
            if colour[w] == 1:
                return True
            if colour[w] == 0 and dfs(w):
                return True
        colour[v] = 2
        return False

    return any(colour[v] == 0 and dfs(v) for v in verts)


def random_tight_linkage(rng, n, start_set, step_ok, nxt, forward=True):
    """Random linkage of paths built greedily along arcs accepted by step_ok, starting (forward) in
    start_set, or ending (backward) in start_set."""
    used = set()
    R = []
    starts = sorted(start_set)
    rng.shuffle(starts)
    for s in starts:
        if s in used or rng.random() < 0.3:
            continue
        Q = [s]
        used.add(s)
        while rng.random() < 0.85:
            cand = [y for y in nxt[Q[-1]] if y not in used and
                    (step_ok(Q[-1], y) if forward else step_ok(y, Q[-1]))]
            if not cand:
                break
            y = rng.choice(cand)
            Q.append(y)
            used.add(y)
        R.append(Q if forward else list(reversed(Q)))
    return R


def test(rng, count):
    print("== def:geo, eq:geo-triangle, lem:shortest, lem:monotone: %d random weighted digraphs" % count)
    t0 = time.time()
    st = {"shortest_paths": 0, "unions": 0, "T_paths": 0, "V_paths": 0, "levels": 0, "emptyS": 0,
          "overlap": 0, "union_paths": 0}
    weights = [Fraction(1), Fraction(2), Fraction(3), Fraction(1, 2), Fraction(5, 2), Fraction(1, 3)]
    for it in range(count):
        n = rng.randint(1, 7)
        p = rng.choice([0.2, 0.35, 0.5, 0.7])
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < p]
        out = [[] for _ in range(n)]
        inn = [[] for _ in range(n)]
        for (u, v) in arcs:
            out[u].append(v)
            inn[v].append(u)
        wset = rng.sample(weights, rng.randint(1, 3))
        om = [rng.choice(wset) for _ in range(n)]
        S = set(v for v in range(n) if rng.random() < rng.choice([0.0, 0.3, 0.3, 0.5, 0.5, 0.7]))
        T = set(v for v in range(n) if rng.random() < rng.choice([0.0, 0.3, 0.3, 0.5, 0.5, 0.7]))
        st["emptyS"] += (not S or not T)
        st["overlap"] += bool(S & T)
        paths = all_paths(n, out)
        phi, psi, dST = distances(n, out, om, S, T, paths)
        rphi, rpsi = relax(n, arcs, om, S, T)
        check(phi == rphi and psi == rpsi, "def:geo minimum over paths = minimum over walks")
        for s in S:
            check(phi[s] == om[s], "def:geo d(S,s) = omega(s) for s in S")
        # walk bounds
        for _ in range(10):
            x = rng.randrange(n)
            W = [x]
            for _ in range(rng.randint(0, 8)):
                if not out[W[-1]]:
                    break
                W.append(rng.choice(out[W[-1]]))
            L = wlen(om, W)
            y = W[-1]
            if x in S:
                check(phi[y] <= L, "walk bound d(S,y) <= omega(W)")
            if y in T:
                check(psi[x] <= L - om[x], "walk bound d(x,T) <= omega(W) - omega(x)")
            if x in S and y in T:
                check(dST <= L, "walk bound d(S,T) <= omega(W)")
        # eq:geo-triangle
        for (u, v) in arcs:
            check(phi[v] <= phi[u] + om[v], "eq:geo-triangle phi(v) <= phi(u) + omega(v)")
            check(psi[u] <= om[v] + psi[v], "eq:geo-triangle psi(u) <= omega(v) + psi(v)")

        def phi_tight(u, v):
            return phi[v] == phi[u] + om[v]

        def psi_tight(u, v):
            return psi[u] == om[v] + psi[v]

        # lem:shortest
        SP = [Q for Q in paths if Q[0] in S and Q[-1] in T and wlen(om, Q) == dST]
        st["shortest_paths"] += len(SP)
        for Q in SP:
            for k, x in enumerate(Q):
                check(phi[x] == wlen(om, Q[:k + 1]), "remark 6001: prefix of a shortest S-T-path is shortest")
                check(psi[x] == wlen(om, Q[k:]) - om[x], "remark 6001: suffix of a shortest S-T-path is shortest")
        for rep in range(4):
            if not SP:
                break
            chosen = SP if rep == 0 else rng.sample(SP, rng.randint(1, len(SP)))
            UV = set()
            UA = set()
            for Q in chosen:
                UV |= set(Q)
                UA |= set(zip(Q, Q[1:]))
            st["unions"] += 1
            for (u, v) in UA:
                check(phi_tight(u, v) and psi_tight(u, v), "lem:shortest (i) arcs of U are phi- and psi-tight")
            # (ii) every S-T-path in U is shortest
            uout = {v: [] for v in UV}
            for (u, v) in UA:
                uout[u].append(v)
            for Q in all_paths_sub(UV, uout):
                if Q[0] in S and Q[-1] in T:
                    st["union_paths"] += 1
                    check(wlen(om, Q) == dST, "lem:shortest (ii) every S-T-path in U is shortest", str((Q, chosen)))
        # lem:monotone
        Phi = [phi[v] + psi[v] for v in range(n)]
        for rep in range(4):
            TT = random_tight_linkage(rng, n, S, phi_tight, out, forward=True)
            VV = random_tight_linkage(rng, n, T, psi_tight, inn, forward=False)
            st["T_paths"] += len(TT)
            st["V_paths"] += len(VV)
            for Q in TT:
                check(Q[0] in S and all(phi_tight(a, b) for a, b in zip(Q, Q[1:])), "generator T")
                for a in range(len(Q)):
                    for b in range(a + 1, len(Q)):
                        check(Phi[Q[a]] <= Phi[Q[b]], "lem:monotone (i) Phi non-decreasing along T")
            for Q in VV:
                check(Q[-1] in T and all(psi_tight(a, b) for a, b in zip(Q, Q[1:])), "generator V")
                for a in range(len(Q)):
                    for b in range(a + 1, len(Q)):
                        check(Phi[Q[a]] >= Phi[Q[b]], "lem:monotone (i) Phi non-increasing along V")
            levels = set(Phi[v] for Q in TT + VV for v in Q if Phi[v] != INF)
            for c in levels:
                st["levels"] += 1
                segsT, segsV = [], []
                for fam, segs in ((TT, segsT), (VV, segsV)):
                    for Q in fam:
                        idx = [k for k, x in enumerate(Q) if Phi[x] == c]
                        if not idx:
                            continue
                        check(idx == list(range(idx[0], idx[-1] + 1)), "lem:monotone (ii) level is a subpath")
                        segs.append(Q[idx[0]:idx[-1] + 1])
                for segs in (segsT, segsV):
                    seen = set()
                    for Q in segs:
                        check(not (seen & set(Q)), "lem:monotone (ii) level segments form a linkage")
                        seen |= set(Q)
                UV2 = set()
                UA2 = set()
                for Q in segsT + segsV:
                    UV2 |= set(Q)
                    UA2 |= set(zip(Q, Q[1:]))
                for (u, v) in UA2:
                    check(phi[u] != INF and phi[v] != INF and phi[v] - phi[u] == om[v] > 0,
                          "lem:monotone (ii) phi(v) - phi(u) = omega(v) > 0 on the union")
                check(not has_cycle(UV2, UA2), "lem:monotone (ii) union of level segments is acyclic")
    print("  shortest S-T-paths: %d, unions U examined: %d (S-T-paths in them: %d)" %
          (st["shortest_paths"], st["unions"], st["union_paths"]))
    print("  phi-tight paths: %d, psi-tight paths: %d, levels c examined: %d" % (st["T_paths"], st["V_paths"], st["levels"]))
    print("  instances with S or T empty: %d, with S and T overlapping: %d (time %.0fs)" %
          (st["emptyS"], st["overlap"], time.time() - t0))
    print("  def:geo, walk bounds, eq:geo-triangle, lem:shortest (i), (ii), remark, lem:monotone (i), (ii): %s"
          % ("PASS" if not FAILS else "see FAILs"))


def all_paths_sub(V, out):
    res = []

    def rec(Q, seen):
        res.append(list(Q))
        for v in out[Q[-1]]:
            if v not in seen:
                Q.append(v)
                seen.add(v)
                rec(Q, seen)
                seen.discard(v)
                Q.pop()

    for s in sorted(V):
        rec([s], {s})
    return res


def main():
    rng = random.Random(20261221)
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    t0 = time.time()
    test(rng, count)
    print()
    print("checks: %d, failures: %d, time %.0fs" % (NCHECK[0], len(FAILS), time.time() - t0))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
