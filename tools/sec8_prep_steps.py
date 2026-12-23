#!/usr/bin/env python3
"""Numeric steps inside the proofs of Section 8 of paper/main.tex (the preparation):
sec:prep-ears (5548-5608), lem:prep-conn (5621-5632), lem:prep-open-system (5644-5688),
lem:prep-cycles (5699-5717) and lem:prep-closed (5728-5856).

Part A (symbolic, whole range: n >= 2, g, w, l >= 1 and the relations of tab:prep-params).
  Every counting inequality, expectation, union bound and the Local Lemma condition
  e p (d+1) <= 1 is certified as in the other scripts: the hypotheses are encoded by a
  substitution into nonnegative variables and all coefficients of the difference must be >= 0.
  Euler's number is bounded by an exact rational upper bound (partial sum of the series plus a
  tail bound).
Part B (bounded combinatorics, fixed seeds).
  B1 the graph Theta of 'The chosen segments' (5581-5586): random bad-relations with
     |Bad_i| <= K_1 - 1, and the extremal construction (disjoint cliques K_{2K_1-1}, each realized
     by a regular tournament), for the edge bound, the degeneracy bound 2K_1 - 2, the greedy
     independent set >= n_g/(2K_1 - 1), and > 4r for n_g = 8 r K_1;
  B2 the discard count of the ears (5599-5603) with integer counts < F/r;
  B3 the alteration in lem:prep-cycles (5704-5712): exact expectation over all choices of ears on
     small abstract instances with fewer than rho_0 F^2 meeting pairs per index pair;
  B4 the dependency counts of lem:prep-closed (5830-5835): all sets J for n <= 4 (each index in at
     most three pairs), random and extremal J up to n = 40; the events are listed explicitly;
  B5 the deletion count of lem:prep-closed (5844-5845) with integer counts < delta_0 m;
  B6 lem:prep-open-system step 5 (5671-5676): pairs containing an ear that meets Y.
Exit status: nonzero iff some check FAILs.
"""
import sys
import math
import random
import itertools
from fractions import Fraction

import sympy as sp

FAILS = []
NCHECK = [0]


def report(ok, label, detail=""):
    NCHECK[0] += 1
    print(f"[{'PASS' if ok else 'FAIL'}] {label}" + (f" -- {detail}" if detail else ""))
    if not ok:
        FAILS.append(label)


def certificate(expr, newvars, strict=False):
    expr = sp.together(sp.sympify(expr))
    num, den = sp.fraction(expr)
    num = sp.Poly(sp.expand(num), *newvars)
    den = sp.Poly(sp.expand(den), *newvars)
    for c in num.coeffs() + den.coeffs():
        if not c.is_Rational:
            return False, f"non-numeric coefficient {c}"
    if all(c <= 0 for c in den.coeffs()):
        num, den = -num, -den
    zero = (0,) * len(newvars)
    if any(c < 0 for c in den.coeffs()) or den.as_dict().get(zero, 0) <= 0:
        return False, "denominator not certified positive"
    neg = [(m, c) for m, c in num.as_dict().items() if c < 0]
    if neg:
        return False, f"{len(neg)} negative coefficient(s), e.g. {neg[:2]}"
    if num.is_zero:
        return (not strict), "identically 0"
    if strict and num.as_dict().get(zero, 0) <= 0:
        return False, "no positive constant term"
    return True, f"{len(num.terms())} monomial(s), all coefficients >= 0" + (
        ", constant term > 0" if strict else "")


def cert(label, expr, newvars, strict=False):
    ok, msg = certificate(expr, newvars, strict)
    report(ok, label, msg)


def ident(label, expr):
    d = sp.simplify(sp.together(expr))
    report(d == 0, label, "identity" if d == 0 else f"difference {d}")


two = sp.Integer(2)
np_, gp, wp, lp, R1, G1, Fp, k1, mu, t, NIp, zz, y_, phi, G0 = sp.symbols(
    "np gp wp lp R1 G1 Fp k1 mu t NIp zz y phi G0", nonnegative=True)
nS, gS, wS, LS = 2 + np_, 1 + gp, 1 + wp, 5 + lp

print("=" * 100)
print("Part A: numeric steps of Section 8, certified over the whole range")
print("=" * 100)

# ---------------------------------------------------------------------------------------------
print("\n-- sec_prep_ears.segments_blocks (5554-5558): N = n_g Sigma, Sigma = (K_1 + 2) * 2F --")
F, K1, r, NI, m, n, g, g0, g1 = sp.symbols("F K1 r N_I m n g gamma0 gamma1", positive=True)
ident("n_g groups of Sigma vertices use N = n_g Sigma vertices; Sigma = (K_1 + 2) blocks of 2F",
      2 * F * (K1 + 2) - (K1 + 2) * (2 * F))

print("\n-- sec_prep_ears.dense_hypotheses / few_heavy (5574-5578) --")
ident("1/delta_1 = 2r", 1 / (1 / (2 * r)) - 2 * r)
cert("c = 2F >= n_*(4w,delta_1) = F", 2 * (1 + Fp) - (1 + Fp), [Fp], strict=True)
ident("gamma_1 * 2F = K_1 (row R6: K_1 = 2 gamma_1 F)", g1 * 2 * F - 2 * g1 * F)
ident("delta_1 * 2F = F/r (row R4: delta_1 = 1/(2r))", (1 / (2 * r)) * 2 * F - F / r)
print("   light_block (5579): fewer than K_1 paths of Q*_i are heavy and Q*_i contains the K_1 inner")
print("   blocks, so some inner block is light (pigeonhole); bad_small (5580): the other segments are")
print("   paths of Q*_i, so fewer than K_1 of them are heavy.")

print("\n-- par_prep_select.theta_independent (5583-5586): n_g/(2K_1 - 1) > 4r for n_g = 8 r K_1 --")
K1S = 1 + k1
rS = 1 + R1
cert("8 r K_1/(2K_1 - 1) - 4r > 0 for K_1, r >= 1", 8 * rS * K1S / (2 * K1S - 1) - 4 * rS, [R1, k1], strict=True)
cert("edges <= (K_1 - 1)|V| gives average degree <= 2K_1 - 2, so a vertex of degree <= 2K_1 - 2;"
     " colours d + 1 = 2K_1 - 1 >= 1", (2 * K1S - 2 + 1) - 1, [k1])

print("\n-- sec_prep_ears.discard (5599-5603): r counts each < F/r sum to < F, so > F of 2F remain --")
print("   (integer form checked in B2; here: r * (F/r) = F and 2F - F = F)")
ident("r * (F/r) = F", r * (F / r) - F)

print("\n-- lem_prep_conn.step_2 (5628-5631): r/(4 q_0) = 2 N_I --")
q0 = n + g
ident("r/(4 q_0) = 8 q_0 N_I/(4 q_0) = 2 N_I", 8 * q0 * NI / (4 * q0) - 2 * NI)
print("   (a non-empty subgraph with average degree < 4q_0 has a vertex of degree <= 4q_0 - 1 since")
print("   degrees are integers; obs:greedy with d = 4q_0 - 1 gives >= r/(d+1) = r/(4q_0))")

print("\n-- lem_prep_open_system.step_1 / step_4 (5649, 5667-5669) --")
cert("|V(Xi')| >= q_0 + 1 = n + g + 1 > n", (nS + gS + 1) - nS, [np_, gp], strict=True)
# |Y| = g - 1 - y_ with y_ >= 0
cert("q_0 - (n - 2 + |Y|) > 0 for |Y| <= g - 1", (nS + gS) - (nS - 2 + (gS - 1 - y_)), [np_, gp, y_], strict=True)

print("\n-- lem_prep_open_system.step_5 (5671-5676): fewer than 2Fg pairs contain an ear meeting Y, 2Fg <= rho_0 F^2 --")
NIv = 1 + NIp
FS = 8 * gS * NIv + phi                                     # F >= 8 g N_I (eq:prep-thresholds)
cert("rho_0 F^2 - 2Fg >= 0 for rho_0 = 1/(4N_I), F >= 8 g N_I", FS**2 / (4 * NIv) - 2 * FS * gS, [gp, NIp, phi])
Yv = gS - 1 - y_                                            # |Y| <= g - 1
cert("2Fg - 2F|Y| > 0 for |Y| <= g - 1", 2 * FS * gS - 2 * FS * Yv, [gp, NIp, phi, y_], strict=True)
print("   (pairs containing an ear that meets Y: at most |Y| F + F |Y| <= 2F|Y|; checked exactly in B6)")

print("\n-- lem_prep_cycles.step_1/2 (5705-5712): expectation < C(2N_I,2) rho_0 = (2N_I - 1)/4 < N_I/2 --")
ident("C(2N_I, 2)/(4 N_I) = (2N_I - 1)/4", (2 * NI) * (2 * NI - 1) / 2 / (4 * NI) - (2 * NI - 1) / 4)
cert("N_I/2 - (2N_I - 1)/4 = 1/4 > 0", NIv / 2 - (2 * NIv - 1) / 4, [NIp], strict=True)
cert("after deleting one index per pair (< N_I/2 pairs): 2N_I - N_I/2 - N_I >= 0 remain beyond N_I",
     2 * NIv - NIv / 2 - NIv, [NIp], strict=True)

print("\n-- lem_prep_closed.step_5 (5754-5755): 2F >= m --")
mS = sp.symbols("mS", nonnegative=True)
cert("2F - m >= 0 given F >= m", 2 * (mS + phi) - mS, [mS, phi])

print("\n-- lem_prep_closed.step_7 (5810-5817): hypotheses of lem:dense-anchored at delta_0, c = m --")
ident("1/delta_0 = 2n", 1 / (1 / (2 * n)) - 2 * n)
print("   m >= n_*(4w,delta_0) is eq:prep-thresholds (sec8_prep_params.py), so |H_bc| < gamma_0 m.")

print("\n-- lem_prep_closed.step_8/9 (5821-5829): heavy events and collisions have probability <= 1/(128n) --")
g0S = 1 + G0
mmS = 1 + mu
NIdef = 128 * nS * g0S * mmS
Iprime = NIdef + t                                          # |I'| >= N_I
cert("1/(128n) - gamma_0 m/|I'| >= 0 given |I'| >= N_I = 128 n gamma_0 m", 1 / (128 * nS) - g0S * mmS / Iprime,
     [np_, G0, mu, t])
cert("1/(128n) - 1/|I'| >= 0 (collisions)", 1 / (128 * nS) - 1 / Iprime, [np_, G0, mu, t])
cert("1/(128n) <= 1 (so p is in [0,1], as prop:lll requires)", 1 - 1 / (128 * nS), [np_], strict=True)

print("\n-- lem_prep_closed.step_10/11 (5830-5833): each variable in < 6n events, each event shares a variable with <= 18n others --")
nn = sp.symbols("nn", nonnegative=True)
cert("6n - (n - 1 + 3(n - 2) + 3n/2) > 0 for n >= 0", 6 * nn - (nn - 1 + 3 * (nn - 2) + sp.Rational(3, 2) * nn), [nn],
     strict=True)
print("   2|J| <= 3n since each index occurs in at most three pairs (double counting; checked in B4).")
cert("18n - 3(6n - 2) >= 0: an event has <= 3 variables, each in <= 6n - 1 events, i.e. <= 6n - 2 others",
     18 * nS - 3 * (6 * nS - 2), [np_])

print("\n-- lem_prep_closed.step_12 (5835): Local Lemma condition e p (d + 1) <= 1, d = 18n, p = 1/(128n) --")
# exact rational upper bound on e: sum_{k<=N} 1/k! + 1/(N! N)  (tail sum_{k>N} 1/k! < 1/(N! N))
Nterm = 12
e_up = sum(Fraction(1, math.factorial(k)) for k in range(Nterm + 1)) + Fraction(1, math.factorial(Nterm) * Nterm)
e_lo = sum(Fraction(1, math.factorial(k)) for k in range(Nterm + 1))
# e_lo is a partial sum of the series (so e_lo < e); e_up adds the tail bound (so e < e_up)
report(e_lo < e_up and float(e_lo) < math.e < float(e_up),
       f"rational bounds e_lo < e < e_up with e_lo = {float(e_lo):.12f}, e_up = {float(e_up):.12f}")
cert("19/128 - (18n + 1)/(128 n) >= 0 for n >= 1", sp.Rational(19, 128) - (18 * (1 + np_) + 1) / (128 * (1 + np_)), [np_])
report(e_up * 19 / 128 < 1, "19 e/128 < 1", f"19 e/128 <= {float(e_up * 19 / 128):.6f}")
# also the full condition for each n, exactly
bad = [nv for nv in range(1, 10001) if not (e_up * Fraction(1, 128 * nv) * (18 * nv + 1) <= 1)]
report(not bad, "e p (d+1) = e (18n+1)/(128n) <= 1 exactly for every 1 <= n <= 10000", f"{bad[:3]}")

bad16 = [nv for nv in range(1, 50) if not (e_lo * Fraction(1, 16 * nv) * (18 * nv + 1) <= 1)]
report(len(bad16) == 49, "control rejected: with p = 1/(16n) instead of 1/(128n) the condition "
       "e p (d+1) <= 1 fails for every n (so the constant 128 in N_I = 128 n gamma_0 m matters)",
       f"fails for {len(bad16)}/49 values of n")
cmin = next(cv for cv in range(1, 200) if all(e_up * Fraction(18 * nv + 1, cv * nv) <= 1 for nv in range(1, 200)))
print(f"[INFO] slack: the least integer c with e(18n+1)/(c n) <= 1 for all n >= 1 is {cmin} (worst case n = 1, "
      f"c >= 19e); the paper's p = 1/(128n) has slack factor about {128 / (19 * math.e):.2f}")

print("\n-- lem_prep_closed.step_13 (5844-5845): (n - 2) delta_0 m < m/2 and m/2 >= g --")
cert("m/2 - (n - 2) m/(2n) = m/n > 0", mmS / 2 - (nS - 2) * mmS / (2 * nS), [np_, mu], strict=True)
cert("m/2 - g >= 0 given m >= 2g", (2 * gS + mu) / 2 - gS, [gp, mu])

# =============================================================================================
print("\n" + "=" * 100)
print("Part B: bounded combinatorics (fixed seeds)")
print("=" * 100)

# ---- B1: Theta -----------------------------------------------------------------------------
print("\n-- B1 par_prep_select (5581-5586): the graph Theta and its independent set --")


def theta_from_bad(bad):
    nv = len(bad)
    adj = [set() for _ in range(nv)]
    for i in range(nv):
        for j in bad[i]:
            adj[i].add(j)
            adj[j].add(i)
    return adj


def degeneracy_order(adj):
    nv = len(adj)
    deg = [len(a) for a in adj]
    alive = set(range(nv))
    order, maxmin = [], 0
    while alive:
        v = min(alive, key=lambda x: (deg[x], x))
        maxmin = max(maxmin, deg[v])
        order.append(v)
        alive.remove(v)
        for u in adj[v]:
            if u in alive:
                deg[u] -= 1
    return order, maxmin


def greedy_colour(adj, order):
    col = {}
    for v in reversed(order):
        used = {col[u] for u in adj[v] if u in col}
        c = 0
        while c in used:
            c += 1
        col[v] = c
    return col


rng = random.Random(11)
viol = []
ninst = 0
for trial in range(600):
    K1v = rng.choice([1, 2, 3, 4, 6])
    rv = rng.choice([1, 2, 3, 5])
    ng = 8 * rv * K1v if rng.random() < 0.5 else rng.randint(1, 120)
    bad = []
    for i in range(ng):
        others = [j for j in range(ng) if j != i]
        sz = min(len(others), K1v - 1 if rng.random() < 0.7 else rng.randint(0, K1v - 1))
        bad.append(set(rng.sample(others, sz)))
    adj = theta_from_bad(bad)
    ninst += 1
    # edge bound on random vertex subsets
    for _ in range(10):
        S = set(rng.sample(range(ng), rng.randint(1, ng)))
        e = sum(1 for i in S for j in adj[i] if j in S and i < j)
        if e > (K1v - 1) * len(S):
            viol.append(("edges > (K1-1)|S|", trial))
    order, dgn = degeneracy_order(adj)
    if dgn > 2 * K1v - 2:
        viol.append(("degeneracy > 2K1-2", trial))
    col = greedy_colour(adj, order)
    ncol = max(col.values()) + 1
    big = max(sum(1 for v in col if col[v] == c) for c in range(ncol))
    if ncol > 2 * K1v - 1 or big * (2 * K1v - 1) < ng:
        viol.append(("colouring/independent set bound", trial))
    if ng == 8 * rv * K1v and not big > 4 * rv:
        viol.append(("independent set <= 4r", trial))
    # the chosen class is independent: no chosen index is bad for another
    cls = [v for v in col if col[v] == 0]
    if any(j in bad[i] for i in cls for j in cls):
        viol.append(("colour class not independent", trial))
report(not viol, f"{ninst} random bad-relations (|Bad_i| <= K_1 - 1): every tested subgraph has <= "
       "(K_1-1)|S| edges, degeneracy <= 2K_1 - 2, greedy colouring with <= 2K_1 - 1 colours, a class of "
       ">= n_g/(2K_1-1) indices none bad for another, and > 4r when n_g = 8rK_1", f"{viol[:3]}")
# extremal construction: disjoint cliques of size 2K1-1, each a regular tournament (out-degree K1-1)
viol = []
for K1v in range(1, 9):
    sz = 2 * K1v - 1
    for q in range(1, 6):
        ng = sz * q
        bad = [set() for _ in range(ng)]
        for c in range(q):
            base = c * sz
            for i in range(sz):
                for s in range(1, K1v):                         # i -> i+1..i+K1-1 (mod sz)
                    bad[base + i].add(base + (i + s) % sz)
        if any(len(b) > K1v - 1 for b in bad):
            viol.append(("construction has |Bad_i| >= K1", K1v))
        adj = theta_from_bad(bad)
        if any(len(adj[v]) != sz - 1 for v in range(ng)):
            viol.append(("not a union of cliques", K1v, q))
        # the maximum independent set of a union of q cliques is q = ng/(2K1-1): the bound is attained
        alpha = q
        if Fraction(ng, 2 * K1v - 1) != alpha:
            viol.append(("bound not attained", K1v, q))
    for rv in range(1, 6):
        ng = 8 * rv * K1v
        alpha = -(-ng // sz)                                   # union of cliques covering ng vertices
        if not alpha > 4 * rv:
            viol.append(("tight case: alpha <= 4r", K1v, rv))
report(not viol, "extremal Theta (disjoint K_{2K_1-1}, realized with |Bad_i| = K_1 - 1, K_1 <= 8): the "
       "bound n_g/(2K_1-1) is attained exactly, and still > 4r for n_g = 8 r K_1", f"{viol[:3]}")

# ---- B2: discard count ------------------------------------------------------------------------
print("\n-- B2 sec_prep_ears.discard (5599-5603): integer counts < F/r --")
viol = []
for Fv in range(1, 301):
    for rv in range(1, 61):
        cmax = -(-Fv // rv) - 1                                # largest integer < F/r
        total = rv * cmax                                      # X_i and the r - 1 other segments
        if not (total < Fv and 2 * Fv - total > Fv):
            viol.append((Fv, rv))
report(not viol, "for all 1 <= F <= 300, 1 <= r <= 60: r counts, each an integer < F/r, sum to < F, so "
       "more than F of the 2F paths remain (at least F ears)", f"{viol[:3]}")

# ---- B3: alteration of lem:prep-cycles ---------------------------------------------------------
print("\n-- B3 lem_prep_cycles (5704-5712): random choice of ears and deletion --")
rng = random.Random(13)
viol = []
ninst = 0
for NIv_ in [1, 2, 3]:
    for Fv in [1, 2, 3, 4, 5, 6]:
        idx = 2 * NIv_
        if Fv ** idx > 50000:
            continue
        limit = Fraction(Fv * Fv, 4 * NIv_)                    # rho_0 F^2
        maxmeet = math.ceil(limit) - 1                         # fewer than rho_0 F^2 meeting pairs
        for trial in range(12):
            M = {}
            for i, j in itertools.combinations(range(idx), 2):
                allp = [(x, y) for x in range(Fv) for y in range(Fv)]
                k = maxmeet if trial % 2 == 0 else rng.randint(0, max(0, maxmeet))
                M[(i, j)] = set(rng.sample(allp, max(0, k)))
            ninst += 1
            tot, best = 0, None
            for ch in itertools.product(range(Fv), repeat=idx):
                conf = [(i, j) for (i, j) in M if (ch[i], ch[j]) in M[(i, j)]]
                tot += len(conf)
                if best is None or len(conf) < len(best[1]):
                    best = (ch, conf)
            E = Fraction(tot, Fv ** idx)
            if not (E < Fraction(2 * NIv_ - 1, 4) and E < Fraction(NIv_, 2)):
                viol.append(("expectation bound", NIv_, Fv, E))
            ch, conf = best
            if not len(conf) < Fraction(NIv_, 2):
                viol.append(("no choice with < N_I/2 conflicts", NIv_, Fv))
            # delete one index from each conflicting pair
            dele = set()
            for (i, j) in conf:
                if i not in dele and j not in dele:
                    dele.add(j)
            rem = [i for i in range(idx) if i not in dele]
            if len(rem) < NIv_ or any((ch[i], ch[j]) in M[(i, j)] for i, j in itertools.combinations(rem, 2)):
                viol.append(("deletion", NIv_, Fv))
report(not viol, f"{ninst} abstract instances (N_I <= 3, F <= 6, at most ceil(rho_0 F^2) - 1 meeting pairs "
       "per index pair, half of them extremal): exact expectation < (2N_I - 1)/4 < N_I/2, a choice with "
       "< N_I/2 conflicting pairs exists, and deleting one index per pair leaves >= N_I indices with "
       "pairwise disjoint ears", f"{viol[:3]}")

# ---- B4: dependency counts of lem:prep-closed ----------------------------------------------------
print("\n-- B4 lem_prep_closed.step_10/11 (5830-5833): explicit event lists --")


def event_counts(nv, J):
    events = []
    for i, j in itertools.combinations(range(nv), 2):
        events.append(frozenset((i, j)))                       # collision pi(i) = pi(j)
    for (i, j) in J:
        for k in range(nv):
            if k not in (i, j):
                events.append(frozenset((i, j, k)))            # heavy event for (i,j) in J, third index k
    per_var = [0] * nv
    inc = [[] for _ in range(nv)]
    for e_i, ev in enumerate(events):
        for v in ev:
            per_var[v] += 1
            inc[v].append(e_i)
    max_nb = 0
    for e_i, ev in enumerate(events):
        nb = set()
        for v in ev:
            nb.update(inc[v])
        nb.discard(e_i)
        max_nb = max(max_nb, len(nb))
    return max(per_var), max_nb, len(events)


def valid_J(nv, J):
    occ = [0] * nv
    for (i, j) in J:
        occ[i] += 1
        occ[j] += 1
    return max(occ) <= 3


viol = []
nJ = 0
worst = {}
for nv in range(2, 5):
    pairs = [(i, j) for i in range(nv) for j in range(nv) if i != j]
    for mask in range(1 << len(pairs)):
        J = [pairs[b] for b in range(len(pairs)) if mask >> b & 1]
        if not valid_J(nv, J):
            continue
        nJ += 1
        pv, nb, ne = event_counts(nv, J)
        if 2 * len(J) > 3 * nv:
            viol.append(("2|J| > 3n", nv, J))
        if not (pv <= nv - 1 + 3 * (nv - 2) + Fraction(3 * nv, 2) and pv < 6 * nv):
            viol.append(("variable count", nv, J, pv))
        if nb > 18 * nv:
            viol.append(("neighbour count", nv, J, nb))
        worst[nv] = max(worst.get(nv, (0, 0)), (pv, nb))
rng = random.Random(14)
for nv in list(range(5, 41)):
    pairs = [(i, j) for i in range(nv) for j in range(nv) if i != j]
    Js = []
    for _ in range(40):                                        # random maximal J
        rng.shuffle(pairs)
        J, occ = [], [0] * nv
        for (i, j) in pairs:
            if occ[i] < 3 and occ[j] < 3 and rng.random() < 0.9:
                J.append((i, j)); occ[i] += 1; occ[j] += 1
        Js.append(J)
    if nv % 2 == 0:                                            # every index in exactly 3 pairs
        Js.append([(i, (i + 1) % nv) for i in range(nv)] + [(i, i + nv // 2) for i in range(nv // 2)])
    Js.append([(i, (i + 1) % nv) for i in range(nv)] + [((i + 1) % nv, i) for i in range(0, nv - 1, 2)])
    for J in Js:
        if not valid_J(nv, J):
            continue
        nJ += 1
        pv, nb, ne = event_counts(nv, J)
        if 2 * len(J) > 3 * nv:
            viol.append(("2|J| > 3n", nv))
        if not (pv <= nv - 1 + 3 * (nv - 2) + Fraction(3 * nv, 2) and pv < 6 * nv):
            viol.append(("variable count", nv, pv))
        if nb > 18 * nv:
            viol.append(("neighbour count", nv, nb))
        worst[nv] = max(worst.get(nv, (0, 0)), (pv, nb))
report(not viol, f"{nJ} sets J (all J for n <= 4; random maximal and 3-regular J for 5 <= n <= 40): "
       "2|J| <= 3n, every variable lies in <= n-1+3(n-2)+3n/2 < 6n events, every event shares a "
       "variable with <= 18n other events", f"{viol[:3]}")
print("   worst observed (max events per variable, max dependent events) vs bounds (6n, 18n):")
for nv in [2, 3, 4, 5, 10, 20, 40]:
    if nv in worst:
        print(f"     n = {nv:2d}: {worst[nv]}  vs  ({6 * nv}, {18 * nv})")

# ---- B5: deletion count of lem:prep-closed ----------------------------------------------------
print("\n-- B5 lem_prep_closed.step_13 (5844-5845): integer counts < delta_0 m --")
viol = []
for nv in range(2, 61):
    for mv in range(1, 401):
        cmax = -(-mv // (2 * nv)) - 1                          # largest integer < m/(2n)
        deleted = (nv - 2) * cmax
        for gv in range(1, mv // 2 + 1):                       # m >= 2g
            if not (deleted <= (nv - 2) * Fraction(mv, 2 * nv) and (deleted < Fraction(mv, 2))
                    and mv - deleted >= gv):
                viol.append((nv, mv, gv))
                break
report(not viol, "for all 2 <= n <= 60, 1 <= m <= 400, 1 <= g <= m/2: n - 2 counts, each an integer "
       "< m/(2n), delete < m/2 paths, and at least g paths remain", f"{viol[:3]}")

# ---- B6: pairs containing an ear that meets Y ------------------------------------------------
print("\n-- B6 lem_prep_open_system.step_5 (5671-5676) --")
viol = []
for Fv in range(1, 9):
    for gv in range(1, 6):
        for y1 in range(0, min(gv - 1, Fv) + 1):               # ears of x_s meeting Y: <= |Y| <= g-1
            for y2 in range(0, min(gv - 1, Fv) + 1):
                cnt = sum(1 for e in range(Fv) for f in range(Fv) if e < y1 or f < y2)
                if not cnt < 2 * Fv * gv:
                    viol.append((Fv, gv, y1, y2))
report(not viol, "for F <= 8, g <= 5 and at most g - 1 ears meeting Y on each side: fewer than 2Fg "
       "pairs contain such an ear (exact count |Y_1| F + F |Y_2| - |Y_1||Y_2|)", f"{viol[:3]}")

print("\n" + "=" * 100)
print(f"{NCHECK[0]} checks, {len(FAILS)} FAIL")
if FAILS:
    for f_ in FAILS:
        print("  FAIL:", f_)
    sys.exit(1)
print("ALL PASS")
