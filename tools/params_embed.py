#!/usr/bin/env python3
"""Constants of the embedding criterion and the counting steps of Stage 1 (main.tex, sec:embed and sec:stage1-core).

Checked claims:
  * lem:subcubic (lines 6224-6239): H_3 is a digraph with at most 3 k_H vertices and arcs, distinct added arcs
    have no common end, every vertex has total degree at most 3 -- by exhaustive enumeration of all digraphs H
    on at most 4 labelled vertices (with several assignments each) and random digraphs on 5 to 7 vertices;
  * cor_weight.edge_count (lines 6271-6272): for every arc a of H_3, fewer than 3 k_H arcs are non-incident
    to a; (3k_H - 1) d^2/(128 k_H) < 3 d^2/128 < d^2/(2e) = t |V_a| with t = d/(2e); |V_a| = d = 2 e t
    (the constant 3/128 versus 1/(2e)), checked symbolically for all real k_H >= 1, d > 0, with a rigorous
    rational enclosure of e;
  * thm:core part 1 (lines 6392-6396): 1 <= |J| <= 3 k_H <= n = 2^14 k_H, each index in at most three pairs,
    no pair (i, i); non-incident arcs give pairs on four distinct nodes;
  * thm:core part 3 (line 6424): ceil(g/|J|) >= g/n = d' for 1 <= |J| <= n and g = n d';
  * thm:core part 5 (line 6455): theta d'^2 <= d'^2/(128 k_H) for theta = 1/(4096 k_H);
  * lem:geosystem arithmetic (lines 6043-6045, 6068-6069): the weights 1/g give total load at most q/g = beta,
    and 1 <= beta |Z| with |Z| an integer gives |Z| >= ceil(g/q).
"""
import sys
import random
import itertools
from fractions import Fraction
from math import factorial, ceil

import sympy as sp

FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


print("=" * 78)
print("Embedding criterion constants and Stage 1 counting steps (main.tex 6224-6298, 6390-6456, 6025-6069)")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n-- rigorous rational enclosure of e")
S = sum(Fraction(1, factorial(j)) for j in range(0, 21))
tail = Fraction(1, factorial(20) * 20)  # sum_{j>20} 1/j! < 1/(20! * 20)
e_lo, e_hi = S, S + tail
print("     %.15f < e < %.15f" % (float(e_lo), float(e_hi)))
report("enclosure of e is consistent (e_lo < e_hi, width < 1e-18)", e_lo < e_hi and e_hi - e_lo < Fraction(1, 10**18))

print("\n-- cor_weight.edge_count (lines 6271-6272)")
# 3/128 < 1/(2e)  <=>  6 e < 128, using e < e_hi
report("3/128 < 1/(2e): 3/128 = %.6f, 1/(2e) > %.6f" % (3 / 128, float(1 / (2 * e_hi))),
       Fraction(3, 128) < 1 / (2 * e_hi))
print("     slack factor 1/(2e) / (3/128) > %.3f" % float((1 / (2 * e_hi)) / Fraction(3, 128)))
kH, d, E = sp.symbols("k_H d E", positive=True)
fewer = (3 * kH - 1) * d**2 / (128 * kH)       # at most 3k_H - 1 non-incident arcs, each <= d^2/(128 k_H)
gap1 = sp.simplify(3 * d**2 / 128 - fewer)
report("3 d^2/128 - (3k_H - 1) d^2/(128 k_H) = d^2/(128 k_H) > 0 for all k_H >= 1, d > 0",
       sp.simplify(gap1 - d**2 / (128 * kH)) == 0, str(gap1))
t = d / (2 * E)
report("t |V_a| = (d/(2e)) d = d^2/(2e) and |V_a| = d = 2 e t (so |V_a| >= 2et holds with equality)",
       sp.simplify(t * d - d**2 / (2 * E)) == 0 and sp.simplify(2 * E * t - d) == 0)
report("t |V_a| - 3 d^2/128 = d^2 (1/(2e) - 3/128) > 0 for every d > 0 (by the enclosure of e)",
       (1 / (2 * e_hi) - Fraction(3, 128)) > 0)
# the hypothesis d^2/(128 k_H) is a real number; k_H >= 1 since H has a vertex
print("NOTE  k_H = |V(H)| + |E(H)| >= 1 when H has a vertex, so d^2/(128 k_H) is defined (no check needed)")

# ---------------------------------------------------------------------------
print("\n-- lem:subcubic and the counts used by cor:weight and thm:core part 1")


def build_H3(nv, arcs, rng):
    """H_3 of lem:subcubic for H with vertices 0..nv-1 and arc list `arcs` (ordered pairs, no loops)."""
    deg = [0] * nv
    for (u, v) in arcs:
        deg[u] += 1
        deg[v] += 1
    cyc_arcs = []
    verts = []
    for v in range(nv):
        s = max(3, deg[v])
        verts += [(v, i) for i in range(s)]
        cyc_arcs += [((v, i), (v, (i + 1) % s)) for i in range(s)]
    # assign distinct vertices of Z_v to the arcs with end v, in a random way
    assign = {}
    for v in range(nv):
        s = max(3, deg[v])
        inc = [j for j, (a, b) in enumerate(arcs) if v in (a, b)]
        slots = rng.sample(range(s), len(inc))
        for j, sl in zip(inc, slots):
            assign[(j, v)] = (v, sl)
    added = [(assign[(j, u)], assign[(j, v)]) for j, (u, v) in enumerate(arcs)]
    return verts, cyc_arcs, added


def check_instance(nv, arcs, rng, stats):
    kH_ = nv + len(arcs)
    verts, cyc, added = build_H3(nv, arcs, rng)
    allarcs = cyc + added
    ok = True
    ok &= all(u != v for (u, v) in allarcs)                       # no loops
    ok &= len(set(allarcs)) == len(allarcs)                        # no parallel arcs
    ok &= len(verts) <= 3 * nv + 2 * len(arcs) <= 3 * kH_
    ok &= len(allarcs) == len(verts) + len(arcs) and len(allarcs) <= 3 * kH_
    tdeg = {v: 0 for v in verts}
    for (u, v) in allarcs:
        tdeg[u] += 1
        tdeg[v] += 1
    ok &= max(tdeg.values(), default=0) <= 3
    ends = [x for arc in added for x in arc]
    ok &= len(set(ends)) == len(ends)                              # added arcs have no common end
    if nv >= 1:
        ok &= len(allarcs) >= 3                                    # so |J| >= 1
    # non-incident arcs: no common end
    mx = 0
    for a_ in allarcs:
        cnt = sum(1 for b_ in allarcs if not (set(a_) & set(b_)))
        mx = max(mx, cnt)
    if kH_ >= 1:
        ok &= mx < 3 * kH_
        stats["max_ratio"] = max(stats["max_ratio"], Fraction(mx, 3 * kH_))
    # thm:core part 1: injection into [n], n = 2^14 k_H; pairs J
    if nv >= 1:
        n = 2**14 * kH_
        idx = rng.sample(range(1, n + 1), len(verts)) if len(verts) <= n else None
        ok &= idx is not None
        xp = dict(zip(verts, idx))
        J = [(xp[p], xp[q]) for (p, q) in allarcs]
        ok &= len(set(J)) == len(J) and 1 <= len(J) <= 3 * kH_ <= n
        occ = {}
        for (i, j) in J:
            occ[i] = occ.get(i, 0) + 1
            occ[j] = occ.get(j, 0) + 1
        ok &= max(occ.values()) <= 3 and all(i != j for (i, j) in J)
        for a_, b_ in itertools.combinations(allarcs, 2):
            if not (set(a_) & set(b_)):
                ok &= len({xp[a_[0]], xp[a_[1]], xp[b_[0]], xp[b_[1]]}) == 4
    stats["n"] += 1
    if not ok:
        stats["bad"].append((nv, arcs))
    return ok


rng = random.Random(20261221)
stats = {"n": 0, "bad": [], "max_ratio": Fraction(0)}
# vertexless H
check_instance(0, [], rng, stats)
for nv in range(1, 5):
    pairs = [(u, v) for u in range(nv) for v in range(nv) if u != v]
    for mask in range(1 << len(pairs)):
        arcs = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        for rep in range(2 if nv <= 3 else 1):
            check_instance(nv, arcs, rng, stats)
for nv in range(5, 8):
    pairs = [(u, v) for u in range(nv) for v in range(nv) if u != v]
    for rep in range(300):
        p = rng.random()
        arcs = [pr for pr in pairs if rng.random() < p]
        check_instance(nv, arcs, rng, stats)
report("lem:subcubic counts, degree <= 3, disjoint added arcs, < 3k_H non-incident arcs per arc, part 1 of thm:core",
       not stats["bad"], "%d instances (all digraphs on <= 4 vertices, 900 random on 5-7), "
                         "max (#non-incident arcs)/(3k_H) = %s" % (stats["n"], stats["max_ratio"]))
print("NOTE  for H = m isolated vertices, an arc of H_3 has 3m-3 non-incident arcs and 3k_H = 3m: the bound")
print("      'fewer than 3k_H' is asymptotically tight (ratio (m-1)/m), so the constant 3 in 3d^2/128 is needed.")
nv_ = 7
verts, cyc, added = build_H3(nv_, [], rng)
cnt_ = sum(1 for b_ in cyc if not (set(cyc[0]) & set(b_)))
report("H = 7 isolated vertices: 18 non-incident arcs, 3k_H = 21", cnt_ == 18)
# the equality case of |E(H_3)| <= 3 k_H: H without arcs
verts, cyc, added = build_H3(2, [], rng)
report("equality |E(H_3)| = 3 k_H occurs (H = two isolated vertices: 6 = 3*2); still < 3k_H non-incident arcs",
       len(cyc) + len(added) == 6)

# ---------------------------------------------------------------------------
print("\n-- thm:core part 3 (line 6424) and lem:geosystem (6043-6045, 6068-6069)")
ok = True
cnt = 0
for n in range(1, 41):
    for dp in range(1, 41):
        g = n * dp
        for qJ in range(1, n + 1):
            cnt += 1
            if not (ceil(Fraction(g, qJ)) >= Fraction(g, n) == dp):
                ok = False
report("ceil(g/|J|) >= g/n = d' for g = n d', 1 <= |J| <= n", ok, "%d triples, n, d' <= 40" % cnt)
ok = True
cnt = 0
for g in range(1, 61):
    for q in range(1, 61):
        beta = Fraction(q, g)
        # the uniform weights 1/g: load at most one path per commodity, q commodities
        ok &= q * Fraction(1, g) <= beta
        for Z in range(0, 200):
            if 1 <= beta * Z:
                cnt += 1
                ok &= Z >= ceil(Fraction(g, q))
report("load q/g = beta for the weights 1/g; 1 <= beta |Z| with |Z| integer implies |Z| >= ceil(g/q)",
       ok, "%d pairs (g, q) <= 60, %d values of |Z|" % (3600, cnt))

print("\n-- thm:core part 5 (line 6455)")
kk = sp.symbols("k", positive=True)
report("theta d'^2 = d'^2/(4096 k_H) <= d'^2/(128 k_H) for all k_H > 0 (ratio 1/32)",
       sp.simplify((d**2 / (4096 * kk)) / (d**2 / (128 * kk)) - sp.Rational(1, 32)) == 0)
print("NOTE  hence 'fewer than theta d'^2' pairs meet implies 'at most d'^2/(128 k_H)' (hypothesis of cor:weight)")

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), FAILS))
    sys.exit(1)
print("RESULT: PASS (all checks)")
