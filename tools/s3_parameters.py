#!/usr/bin/env python3
"""Parameter arithmetic of Section 13 (Stage 3) of main.tex.

Every inequality between parameters is checked over its whole stated range by a
substitution argument: for a range x >= x0 we substitute x = x0 + a with a >= 0
(for several variables, one new variable each, e.g. w >= p >= 2 becomes
p = 2 + a, w = 2 + a + c) and check that the expanded difference is a
polynomial with nonnegative coefficients in the new variables (and, for a
strict inequality, a positive constant term).  Such a polynomial is
nonnegative (resp. positive) at all nonnegative real values of the new
variables, hence on the whole stated range.

The polynomials W and C of lem:anchored-grid have degrees 10 and 29, and w_3,
l_3 of eq:s3-thresholds have degrees 20 and 58: they are small and are expanded
here.  No polynomial of the main bound (Section 15) is touched.
"""
import sys
from fractions import Fraction
from math import factorial, comb

import sympy as sp

FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def nonneg_coeffs(expr, subs, strict=False):
    """Substitute and check that all coefficients are >= 0 (constant > 0 if strict)."""
    e = sp.expand(expr.subs(subs, simultaneous=True))
    gens = sorted(e.free_symbols, key=str)
    if not gens:
        val = sp.nsimplify(e)
        return (val > 0) if strict else (val >= 0), "constant %s" % val
    poly = sp.Poly(e, *gens)
    coeffs = poly.coeffs()
    ok = all(c >= 0 for c in coeffs)
    const = poly.coeff_monomial(1)
    if strict:
        ok = ok and const > 0
    neg = [c for c in coeffs if c < 0]
    return ok, "%d terms, min coeff %s, constant %s%s" % (
        len(coeffs), min(coeffs), const, (", negative: %s" % neg[:3]) if neg else "")


K, k, h, p, w, a, c, n0, L_ = sp.symbols("K k h p w a c n0 L", integer=True)

print("=" * 78)
print("Section 13 parameter arithmetic (main.tex lines 8072-8080, 8422-8442, 8598-8608,")
print("8639-8650, 9141-9171, 9302-9454, 9461-9624, 9774-9888)")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n-- lem:s3-assembly (lines 8640, 8649-8650): w_K=(K^2-1)^2+1, q_K=2K(K-1)")
wK = (K**2 - 1)**2 + 1
qK = 2 * K * (K - 1)
pw, pq = sp.Poly(wK, K), sp.Poly(qK, K)
report("C43 deg w_K = 4, LC 1", pw.degree() == 4 and pw.LC() == 1, "w_K = %s" % sp.expand(wK))
report("C43 deg q_K = 2, LC 2", pq.degree() == 2 and pq.LC() == 2, "q_K = %s" % sp.expand(qK))
ok, d = nonneg_coeffs(wK - K**2, {K: 2 + a})
report("C43 w_K >= K^2 for all K >= 2", ok, d)
ok, d = nonneg_coeffs(K**2 - 2 * K, {K: 2 + a})
report("C43 K^2 >= 2K for all K >= 2", ok, d)
report("C43 factorization w_K - K^2 = (K-1)(K+1)(K^2-2)",
       sp.expand(wK - K**2 - (K - 1) * (K + 1) * (K**2 - 2)) == 0)
# boundary: K = 1 gives w_K = 1 < 2K = 2, so the hypothesis K >= 2 is needed for w_K >= 2K
report("C43 boundary: K=1 violates w_K >= 2K (hypothesis K>=2 needed)",
       wK.subs(K, 1) < 2 and wK.subs(K, 2) == 10, "w_1=%s, w_2=%s" % (wK.subs(K, 1), wK.subs(K, 2)))

# ---------------------------------------------------------------------------
print("\n-- lem:s3-column (lines 8422-8442): P=(h-1)^2+1, b=(h-1)^4")
P = (h - 1)**2 + 1
b = (h - 1)**4
report("lem_s3_column.param_b: (P-1)^2 = b", sp.expand((P - 1)**2 - b) == 0)
report("lem_s3_column.param_rrst: 2P - h(h+1) = (h-1)(h-4)",
       sp.expand(2 * P - h * (h + 1) - (h - 1) * (h - 4)) == 0)
ok, d = nonneg_coeffs((h - 1) * (h - 4), {h: 4 + a})
report("lem_s3_column.param_rrst: (h-1)(h-4) >= 0 for all h >= 4", ok, d)
bad = [hh for hh in range(1, 12) if 2 * P.subs(h, hh) < hh * (hh + 1)]
report("lem_s3_column: P >= h(h+1)/2 fails exactly for h in {2,3} among h in [1,11]",
       bad == [2, 3], "fails at %s" % bad)
# the P-1 walks use clusters (c-1)(P-1) < g <= c(P-1), c in [P-1]; the last index is (P-1)^2 = b <= m
for hh in range(4, 9):
    PP = (hh - 1)**2 + 1
    bb = (hh - 1)**4
    blocks = [list(range((cc - 1) * (PP - 1) + 1, cc * (PP - 1) + 1)) for cc in range(1, PP)]
    flat = [g for blk in blocks for g in blk]
    ok = flat == list(range(1, bb + 1)) and all(len(blk) == PP - 1 for blk in blocks)
    report("lem_s3_column.step_walks h=%d: the P-1 blocks of P-1 clusters tile [1,b]" % hh, ok,
           "P=%d, b=%d" % (PP, bb))

# ---------------------------------------------------------------------------
print("\n-- lem:s3-clean-columns (lines 8598-8608): block intervals")
bS, mS, ellS = sp.symbols("b m ell", integer=True)
# alpha_nu = (nu-1)(b+1), beta_nu = alpha_nu + b - 1 (nu < m), beta_m = ell; ell+1 >= m(b+1)-1
nu = sp.symbols("nu", integer=True)
alpha = (nu - 1) * (bS + 1)
beta = alpha + bS - 1
report("lem_s3_clean_columns: alpha_{nu+1} = beta_nu + 2", sp.expand(alpha.subs(nu, nu + 1) - (beta + 2)) == 0)
report("lem_s3_clean_columns: alpha_1 = 0", alpha.subs(nu, 1) == 0)
# last block size: ell - alpha_m + 1 >= b when ell + 1 >= m(b+1) - 1; write ell = m(b+1) - 2 + e, e >= 0
e = sp.symbols("e", integer=True)
last = (mS * (bS + 1) - 2 + e) - alpha.subs(nu, mS) + 1
ok, d = nonneg_coeffs(last - bS, {e: e})
report("lem_s3_clean_columns: last block has >= b clusters (ell = m(b+1)-2+e, e >= 0)",
       sp.expand(last - bS - e) == 0, "last - b = %s" % sp.expand(last - bS))
# exhaustive index check for small b, m, ell
allok = True
for bb in range(1, 7):
    for mm in range(1, 7):
        for ell in range(mm * (bb + 1) - 2, mm * (bb + 1) + 4):
            if ell < 0:
                continue
            iv = [((v - 1) * (bb + 1), (v - 1) * (bb + 1) + bb - 1 if v < mm else ell) for v in range(1, mm + 1)]
            cover = set()
            for (x, y) in iv:
                if y - x + 1 < bb:
                    allok = False
                cover |= set(range(x, y + 1))
            joints = {y + 1 for (x, y) in iv[:-1]}
            if cover | joints != set(range(0, ell + 1)) or cover & joints:
                allok = False
            if any(iv[t + 1][0] != iv[t][1] + 2 for t in range(len(iv) - 1)):
                allok = False
report("lem_s3_clean_columns: blocks and joints partition [0,ell], blocks >= b (b,m<=6, 6 values of ell)", allok)

# ---------------------------------------------------------------------------
print("\n-- thm:s3-extraction (lines 9302-9454): N=4(4p-7)(w-1), T=4p-3, L=(12p+1)p^3, M=2Lp^2, Q=3+M(T+1)")
Nx = 4 * (4 * p - 7) * (w - 1)
Tx = 4 * p - 3
Lx = (12 * p + 1) * p**3
Mx = 2 * Lx * p**2
Qx = 3 + Mx * (Tx + 1)
rng = {p: 2 + a, w: 2 + a + c}   # w >= p >= 2
ok, d = nonneg_coeffs(Nx - 4 * (w - 1), rng)
report("thm_s3_extraction.step_N: N >= 4(w-1) for w >= p >= 2", ok, d)
ok, d = nonneg_coeffs(4 * (w - 1) - w, rng)
report("thm_s3_extraction.step_N: 4(w-1) >= w for w >= 2", ok, d)
ok, d = nonneg_coeffs(w - p, rng)
report("thm_s3_extraction.step_N: w >= p (range)", ok, d)
ok, d = nonneg_coeffs(4 * p - 7 - 1, rng)
report("thm_s3_extraction.step_N: 4p-7 >= 1 for p >= 2", ok, d)
ok, d = nonneg_coeffs(Lx - 2 * p**3, {p: 2 + a})
report("thm_s3_extraction.step_words_L: 2p^3 <= L for p >= 2", ok, d)
# layout: J_0={g+1}; round i adds one cluster and a block of T; J_M=[g+1, g+Q-2]
g = sp.symbols("g", integer=True)
report("thm_s3_extraction.step_layout: last index of J_M = g+1+M(T+1) = g+Q-2",
       sp.expand(g + 1 + Mx * (Tx + 1) - (g + Qx - 2)) == 0)
# exhaustive layout check for small M, T (the figure uses M=2, T=3, Q=11)
allok = True
fig_ok = None
for MM in range(1, 6):
    for TT in range(1, 8):
        QQ = 3 + MM * (TT + 1)
        for gg in (1, QQ + 1):
            J = [gg + 1]
            appended, blocks = [], []
            for i in range(1, MM + 1):
                nxt = J[-1] + 1
                appended.append(nxt)
                J.append(nxt)
                blk = list(range(J[-1] + 1, J[-1] + 1 + TT))
                blocks.append(blk)
                J.extend(blk)
            if J != list(range(gg + 1, gg + QQ - 1)):
                allok = False
            if MM == 2 and TT == 3:
                fig_ok = fig_ok if fig_ok is False else True
                if gg == 1:
                    fig_ok = fig_ok and appended == [3, 7] and blocks == [[4, 5, 6], [8, 9, 10]] and QQ == 11
                else:
                    fig_ok = fig_ok and appended == [14, 18] and blocks == [[15, 16, 17], [19, 20, 21]]
report("thm_s3_extraction.step_layout: J_M = [g+1, g+Q-2] for M<=5, T<=7, both halves", allok)
report("fig_s3_extraction: M=2, T=3 gives Q=11, appended clusters {3,7,14,18}, blocks {4-6,8-10,15-17,19-21},"
       " reserved {1,11,12,22}", bool(fig_ok))
# (1+1/(2L))^(2L) >= 2 by the binomial theorem; exact check for L <= 150 and the two-term argument
okb = all(Fraction(2 * LL + 1, 2 * LL)**(2 * LL) >= 2 for LL in range(1, 151))
report("thm_s3_extraction.step_binomial: (1+1/(2L))^(2L) >= 2, exact for L in [1,150]", okb)
report("thm_s3_extraction.step_binomial: first two binomial terms give 1 + 2L*(1/(2L)) = 2",
       sp.simplify(1 + 2 * L_ * (1 / (2 * L_))) == 2)
# 2^(p^2) > p^p >= p! : (2^p)^p > p^p since 2^p > p for p >= 1
ok1 = all(2**(pp * pp) > pp**pp >= factorial(pp) for pp in range(1, 301))
report("thm_s3_extraction.step_contradiction: 2^(p^2) > p^p >= p! for p in [1,300] (exact integers)", ok1)
report("thm_s3_extraction.step_contradiction: general argument 2^p > p (p>=1) and p^p >= p!",
       all(2**pp > pp for pp in range(1, 301)))
# m_M >= (1+1/(2L))^M with M = 2Lp^2 equals ((1+1/(2L))^(2L))^(p^2)
report("thm_s3_extraction.step_contradiction: M = 2L p^2 so (1+1/2L)^M = ((1+1/2L)^(2L))^(p^2)",
       sp.expand(Mx - 2 * Lx * p**2) == 0)
# exact check of the growth chain for small p with the true L: (1+1/(2L))^M > p!/2
for pp in (2, 3):
    LL = (12 * pp + 1) * pp**3
    MMv = 2 * LL * pp * pp
    val = Fraction(2 * LL + 1, 2 * LL)**MMv
    report("thm_s3_extraction.step_contradiction p=%d (L=%d, M=%d): (1+1/2L)^M > p!/2" % (pp, LL, MMv),
           val > Fraction(factorial(pp), 2), "value ~ %.4g" % float(val))

# ---------------------------------------------------------------------------
print("\n-- lem:s3-window (lines 9106-9134) with N >= 4(4p-7)(w-1), N = 4(4p-7)(w-1) + n0, n0 >= 0")
Nw = 4 * (4 * p - 7) * (w - 1) + n0
rngw = {p: 2 + a, w: 2 + a + c, n0: n0}
ok, d = nonneg_coeffs((Nw - 2 * w + 2) - (8 * p - 15) * (2 * w - 2), rngw)
report("lem_s3_window.step_segment_count: N-2w+2 >= (8p-15)(2w-2)", ok, d)
ok, d = nonneg_coeffs((8 * p - 15) * (2 * w - 2) - 1, rngw)
report("lem_s3_window.step_segment_count: (8p-15)(2w-2) >= 1", ok, d)
ok, d = nonneg_coeffs((Nw - 2 * w + 2) / 2 - (4 * p - 8) * (2 * w - 2), rngw, strict=True)
report("lem_s3_window.step_failing_segments: (4p-8)(2w-2) < (N-2w+2)/2 (strict)", ok, d)
# integer facts: count > |F|/2 with |F| >= 4p-3 gives count >= 2p-1; one direction >= p
okc = True
for pp in range(2, 40):
    for F in range(4 * pp - 3, 4 * pp + 10):
        cmin = F // 2 + 1  # least integer > F/2
        if cmin < 2 * pp - 1:
            okc = False
    if (2 * pp - 1 + 1) // 2 < pp:
        okc = False
report("lem_s3_window.step_averaging/step_direction: >|F|/2 with |F|>=4p-3 gives >=2p-1, pigeonhole >=p", okc)
# |Lambda| = 2(p-2) needs the two parts {1..p-2} and {N-p+3..N} to be disjoint: N-p+3 > p-2
ok, d = nonneg_coeffs((Nw - p + 3) - (p - 2) - 1, rngw)
report("lem_s3_window.step_missing_edges: Lambda's two parts are disjoint (N-p+3 > p-2), so 2|Lambda| = 4p-8",
       ok, d)
# fig:s3-window: N >= 4(4p-7)(w-1) = 108 for p=4, w=4
report("fig_s3_window: 4(4p-7)(w-1) = 108 for p = w = 4", 4 * (4 * 4 - 7) * (4 - 1) == 108)
report("thm_s3_extraction.step_case_no_long_pair: N=4(4p-7)(w-1) and |F_i|=T=4p-3 meet lem:s3-window's hypotheses",
       sp.expand(Tx - (4 * p - 3)) == 0)

# ---------------------------------------------------------------------------
print("\n-- lem:s3-short-words (lines 9141-9171): length bounds")
lv = sp.symbols("l", integer=True)
lmax = p * (p - 1) / 2
expr1 = lmax + 2 * p * (lmax + 1)
report("lem_s3_short_words.step_length: l + 2p(l+1) increasing in l, at l=p(p-1)/2 equals (2p+1)p(p-1)/2+2p",
       sp.expand(expr1 - ((2 * p + 1) * p * (p - 1) / 2 + 2 * p)) == 0
       and sp.expand(sp.diff(lv + 2 * p * (lv + 1), lv) - (1 + 2 * p)) == 0)
ok, d = nonneg_coeffs(p**3 + 2 * p - ((2 * p + 1) * p * (p - 1) / 2 + 2 * p), {p: 1 + a})
report("lem_s3_short_words.step_length: (2p+1)p(p-1)/2 + 2p <= p^3 + 2p (p >= 1)", ok, d)
ok, d = nonneg_coeffs(2 * p**3 - (p**3 + 2 * p), {p: 2 + a})
report("lem_s3_short_words.step_length: p^3 + 2p <= 2p^3 for p >= 2", ok, d)
report("lem_s3_short_words.step_length: p^3+2p <= 2p^3 fails at p=1 (p>=2 needed)", 1 + 2 > 2)
# N >= 2p-1 from p-1 <= u <= v-2 <= N-p ; label availability
okl = True
for pp in range(2, 9):
    for NN in range(1, 3 * pp + 6):
        for u in range(1, NN + 1):
            for v in range(u + 1, NN + 1):
                if not (pp - 1 <= u <= v - 2 <= NN - pp):
                    continue
                if NN < 2 * pp - 1:
                    okl = False
                for s in range(1, pp):
                    if not (u - 1 >= s - 1 and v - u - 1 >= 1 and NN - v >= pp - s - 1):
                        okl = False
report("lem_s3_short_words.step_N/step_select: N >= 2p-1 and the p+1 labels exist (p<=8, all N,u,v)", okl)

# ---------------------------------------------------------------------------
print("\n-- lem:anchored-grid (lines 9461-9479, table at 9484-9489)")
w_ = wK
q_ = qK
N_ = 4 * (4 * K - 7) * (w_ - 1)
T_ = 4 * K - 3
L_K = (12 * K + 1) * K**3
M_ = 2 * L_K * K**2
Q_ = 3 + M_ * (T_ + 1)
lA = (w_ - 1)**4
lB = 2 * Q_ * ((N_ - 1)**4 + 1) - 1
W_ = (N_ - 1)**2 + 1
C_ = (q_ + 1) * lB + q_ * lA + 2 * q_
table = [("w", w_, 4), ("q", q_, 2), ("N", N_, 5), ("L", L_K, 4), ("M", M_, 6), ("Q", Q_, 7),
         ("l_A", lA, 16), ("l_B", lB, 27), ("T", T_, 1)]
for name, ex, dg in table:
    pl = sp.Poly(sp.expand(ex), K)
    report("lem_anchored_grid table: deg_K %s = %d, LC > 0" % (name, dg),
           pl.degree() == dg and pl.LC() > 0, "deg %d, LC %s" % (pl.degree(), pl.LC()))
PW = sp.Poly(sp.expand(W_), K)
PC = sp.Poly(sp.expand(C_), K)
report("C079 lem_anchored_grid.degrees: deg W = 10", PW.degree() == 10, "LC %s" % PW.LC())
report("C079 lem_anchored_grid.degrees: deg C = 29", PC.degree() == 29, "LC %s" % PC.LC())
report("C079 leading coefficient of W is 256 = 16^2", PW.LC() == 256)
report("C079 leading coefficient of C is 2*2*96*16^4 = 25165824", PC.LC() == 25165824)
report("C080 W, C have integer coefficients (integer values at integers)",
       all(cc.is_integer for cc in PW.all_coeffs()) and all(cc.is_integer for cc in PC.all_coeffs()))
for name, ex in [("w", w_), ("q", q_), ("N", N_), ("T", T_), ("L", L_K), ("M", M_), ("Q", Q_), ("l_A", lA),
                 ("l_B", lB), ("W", W_), ("C", C_)]:
    ok, d = nonneg_coeffs(ex, {K: 2 + a}, strict=True)
    report("C080 %s(K) > 0 for all K >= 2" % name, ok, d)
ok, d = nonneg_coeffs(C_ - K, {K: 2 + a})
report("C081 C(K) >= K for all K >= 2", ok, d)
ok, d = nonneg_coeffs(C_ - 2 * q_, {K: 2 + a})
report("C081 C(K) >= 2q for all K >= 2", ok, d)
ok, d = nonneg_coeffs(2 * q_ - K, {K: 2 + a})
report("C081 2q >= K for all K >= 2", ok, d)
ok, d = nonneg_coeffs(w_ - 2 * K, {K: 2 + a})
report("lem_anchored_grid: w >= 2K for K >= 2", ok, d)
ok, d = nonneg_coeffs(2 * K - 4, {K: 2 + a})
report("lem_anchored_grid: 2K >= 4 for K >= 2", ok, d)
ok, d = nonneg_coeffs(Q_ - 3, {K: 2 + a})
report("lem_anchored_grid: Q >= 3 for K >= 2", ok, d)
ok, d = nonneg_coeffs(N_ - 4 * (w_ - 1), {K: 2 + a})
report("lem_anchored_grid: N >= 4(w-1) for K >= 2", ok, d)
ok, d = nonneg_coeffs(4 * (w_ - 1) - w_, {K: 2 + a})
report("lem_anchored_grid: 4(w-1) >= w for K >= 2", ok, d)
ok, d = nonneg_coeffs(4 * K - 7 - 1, {K: 2 + a})
report("lem_anchored_grid: 4K-7 >= 1 for K >= 2", ok, d)
ok, d = nonneg_coeffs(N_ - w_, {K: 2 + a})
report("C085 step_buffers: h = N >= w for K >= 2", ok, d)
ok, d = nonneg_coeffs(w_ - K**2, {K: 2 + a})
report("C085 step_buffers: w >= K^2 for K >= 2", ok, d)
ok, d = nonneg_coeffs(K**2 - 4, {K: 2 + a})
report("C085 step_buffers: K^2 >= 4 for K >= 2", ok, d)
ok, d = nonneg_coeffs(K**2 - K, {K: 2 + a})
report("C085 step_buffers: K^2 >= K >= 2 (thm:s3-extraction applies with p=K <= w)", ok, d)
# W(K) and l_B are the width and the cluster count of lem:s3-clean-columns for h=N, m=2Q
Pcc = (N_ - 1)**2 + 1
bcc = (N_ - 1)**4
report("C085 W(K) = P of lem:s3-clean-columns at h = N", sp.expand(Pcc - W_) == 0)
report("C085 l_B = m(b+1)-1 of lem:s3-clean-columns at h = N, m = 2Q",
       sp.expand(2 * Q_ * (bcc + 1) - 1 - lB) == 0)
# active blocks: lem:s3-column with h = w needs width (w-1)^2+1 <= W(K) and l_A = (w-1)^4 clusters
ok, d = nonneg_coeffs(W_ - ((w_ - 1)**2 + 1), {K: 2 + a})
report("C086 step_actives: (w-1)^2+1 <= W(K) (restriction possible)", ok, d)
report("C086 step_actives: l_A = b of lem:s3-column at h = w", sp.expand(lA - (w_ - 1)**4) == 0)
ok, d = nonneg_coeffs(w_ - 4, {K: 2 + a})
report("C086 step_actives: h = w >= 4", ok, d)
# block count: q+1 buffers, q actives, 2q joints
report("C084 step_partition: (q+1) buffers of l_B, q actives of l_A, 2q joints give C(K)",
       sp.expand((q_ + 1) * lB + q_ * lA + (2 * (q_ + 1) - 1 - 1) - C_) == 0)
# fig:s3-scales comment: l_A = (w-1)^4 < (N-1)^4
ok, d = nonneg_coeffs((N_ - 1) - (w_ - 1) - 1, {K: 2 + a})
report("fig_s3_scales: l_A = (w-1)^4 < (N-1)^4 (N > w)", ok, d)
report("fig_s3_scales: l_B = 2Q (N-1)^4 + (2Q-1): 2Q blocks of (N-1)^4 and 2Q-1 joints",
       sp.expand(lB - (2 * Q_ * (N_ - 1)**4 + 2 * Q_ - 1)) == 0)

# ---------------------------------------------------------------------------
print("\n-- thm:stage3 / eq:s3-thresholds (lines 8072-8080, 9871-9877)")
w3 = sp.expand(W_.subs(K, 11 * k**2))
l3 = sp.expand(C_.subs(K, 11 * k**2) + 1)
Pw3, Pl3 = sp.Poly(w3, k), sp.Poly(l3, k)
report("C2 thm_stage3.degrees: deg w_3 = 20", Pw3.degree() == 20, "LC %s" % Pw3.LC())
report("C2 thm_stage3.degrees: deg l_3 = 58", Pl3.degree() == 58, "LC %s" % Pl3.LC())
report("C2 LC(w_3) = 256*11^10", Pw3.LC() == 256 * 11**10)
report("C2 LC(l_3) = 25165824*11^29", Pl3.LC() == 25165824 * 11**29)
report("C2 w_3, l_3 have integer coefficients",
       all(cc.is_integer for cc in Pw3.all_coeffs()) and all(cc.is_integer for cc in Pl3.all_coeffs()))
report("C2 w_3, l_3 contain only even powers of k",
       all(m[0] % 2 == 0 for m in Pw3.monoms()) and all(m[0] % 2 == 0 for m in Pl3.monoms()))
ok, d = nonneg_coeffs(w3, {k: 2 + a}, strict=True)
report("C2 thm_stage3.values: w_3(k) > 0 for all k >= 2", ok, d)
ok, d = nonneg_coeffs(l3 - 2, {k: 2 + a})
report("C2 thm_stage3.values: l_3(k) >= 2 for all k >= 2", ok, d)
ok, d = nonneg_coeffs(l3 - (11 * k**2 + 1), {k: 2 + a})
report("C105 thm_stage3.step_params: l_3(k) = C(K)+1 >= K+1 for K = 11k^2, k >= 2", ok, d)
qq = 4 * k**2
ok, d = nonneg_coeffs(11 * k**2 - (2 * qq + k**2 + k), {k: 2 + a})
report("C105/C107 thm_stage3: K = 11k^2 >= 2q + k^2 + k with q = 4k^2 (k >= 2)", ok, d)
report("C105 thm_stage3: 11k^2 - (2q+k^2+k) = k(2k-1)", sp.expand(11 * k**2 - (2 * qq + k**2 + k) - k * (2 * k - 1)) == 0)
ok, d = nonneg_coeffs(11 * k**2 - 2, {k: 2 + a})
report("C105 thm_stage3: K = 11k^2 >= 2", ok, d)
# also at k = 1 (outside the range) the inequality holds; record the values at k = 2
report("thm_stage3: w_3(2), l_3(2) are integers > 0 (values computed, sizes only)",
       w3.subs(k, 2) > 0 and l3.subs(k, 2) >= 2,
       "w_3(2) has %d digits, l_3(2) has %d digits" % (len(str(w3.subs(k, 2))), len(str(l3.subs(k, 2)))))

# ---------------------------------------------------------------------------
print("\n-- lem:close-grid (lines 9774-9868): q=4k^2, K >= 2q+k^2+k; K = 2q+k^2+k+e, e >= 0")
ee = sp.symbols("ee", integer=True)
qc = 4 * k**2
Kc = 2 * qc + k**2 + k + ee
rc = {k: 2 + a, ee: ee}
ok, d = nonneg_coeffs(qc - (2 * k - 1)**2 - 1, rc)
report("C097 step_monotone_returns: q = 4k^2 > (2k-1)^2 (Erdos-Szekeres with r=r'=2k)", ok, d)
ok, d = nonneg_coeffs(qc - 2 * k, rc)
report("C097: q >= 2k (enough rows on each side)", ok, d)
ok, d = nonneg_coeffs((Kc - qc) - qc - 1, rc)
report("C097: q < K - q", ok, d)
ck = qc + k * (k + 1)
ok, d = nonneg_coeffs((Kc - qc) - ck, rc)
report("C099 step_params: c_k = q + k^2 + k <= K - q", ok, d)
yk1 = 2 * k + 1 + (k - 1) * (k + 1)
report("C099 step_params: y_{k-1} + k = k^2 + 3k", sp.expand(yk1 + k - (k**2 + 3 * k)) == 0)
ok, d = nonneg_coeffs(Kc - (k**2 + 3 * k), rc)
report("C099 step_params: k^2 + 3k <= K", ok, d)
# columns of jumps: first phase 2k+1-s in [1,2k] (s in [2k]); later phase i: y_i+k+1-s in [y_i+1, y_i+k]
okj = True
for kk in range(2, 30):
    y = [2 * kk + 1 + i * (kk + 1) for i in range(kk)]
    cols = [2 * kk + 1 - s for s in range(1, 2 * kk + 1)]
    for i in range(kk):
        cols += [y[i] + kk + 1 - s for s in range(1, kk + 1)]
        if not all(y[i] + 1 <= y[i] + kk + 1 - s <= y[i] + kk for s in range(1, kk + 1)):
            okj = False
    if len(set(cols)) != len(cols) or min(cols) < 1:
        okj = False
    if not all(y[i] + kk < y[i + 1] for i in range(kk - 1)):
        okj = False
    if not all(2 * kk + 1 - s <= kk < y[0] + 1 for s in range(kk + 1, 2 * kk + 1)):
        okj = False
report("C100 step_staircases: all jump columns distinct, phases separated (k in [2,29])", okj)
okr = True
for kk in range(2, 30):
    q0 = 4 * kk * kk
    cc_ = [q0 + i * (kk + 1) for i in range(kk + 1)]
    odd_rows = set()
    for i in range(kk):
        odd_rows |= set(range(cc_[i] + 1, cc_[i] + kk + 1))
    if odd_rows & set(cc_[1:]):
        okr = False
report("C102 step_crossing_paths: odd row ranges [c_i+1, c_i+k] avoid rows c_1..c_k (k in [2,29])", okr)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
    sys.exit(1)
print("RESULT: all checks PASS")
