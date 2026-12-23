#!/usr/bin/env python3
"""Parameter arithmetic of Section 12 (Stage 2) of main.tex.

Checks, symbolically and over the whole range w >= 1, ell >= 2:
  * def:closing-params (lines 6558-6574), with eq:dense-params / eq:gamma (lines 4832-4843)
    evaluated at (w_0, L, delta): resolution of the max in a, closed forms of n_*, gamma,
    r_2, w_2', h_0, P, g, and the shape (degrees, leading coefficients) of l_2';
  * the Theta claims of thm:closing (lines 6522-6526) with explicit absolute constants;
  * sec:stage2-params (line 6576), eq:stage2-reserves (6593), eq:stage2-more (6596-6601),
    eq:stage2-hole-reserves (6603-6607);
  * sec:stage2-check (7996-8059), eq:stage2-closed (8011), rem:closing-size (8021-8038),
    eq:stage2-ell2bound (8032);
  * the numeric steps in the proofs of lem:ordered-middle (7589-7630), lem:good-windows (7500-7506),
    thm:hole (7646-7845), clm:stage2-step1 (7916-7945), thm:closing (7912-7994), the index counts
    of lem:locate-cut (7188-7197), lem:slice-or-cycle (7204-7368) and lem:close-rows (7019-7049),
    and the range facts behind eq:stage2-layout (7405-7412).

Method.  A polynomial inequality F(w, ell, ...) >= 0 is certified on the whole range by the
substitution w = 1 + x, ell = 2 + y (so L = ell + 1 = 3 + y), and further free parameters
v = v_min + z, after which every coefficient of the expanded polynomial in x, y, z, ... must be
non-negative; for a strict inequality the constant term must in addition be positive.  Since
x, y, z >= 0 on the range, this is a proof (for all real values in the range, in particular all
integers).  Inequalities between rational expressions are first multiplied by positive
denominators.  Identities are checked by exact polynomial/rational simplification.
No bound polynomial of the main theorem is expanded or evaluated: the largest polynomial expanded
here is l_2' (degree 23 in w and 24 in ell).

A second, independent check evaluates every parameter from the raw definitions (with exact
fractions, including the max in a) on the grid 1 <= w <= 25, 2 <= ell <= 25 and tests every
closed form and inequality there.  The grid only cross-checks the symbolic computation.

Deterministic; exits with status 1 if any check fails.
"""

import sys
from fractions import Fraction

import sympy as sp

w, l = sp.symbols("w ell", positive=True, integer=True)
x, y = sp.symbols("x y", nonnegative=True)
L = l + 1

RESULTS = []


def report(ok, cid, lines, what, detail=""):
    RESULTS.append(ok)
    tag = "PASS" if ok else "FAIL"
    msg = f"[{tag}] {cid} (main.tex {lines}): {what}"
    if detail:
        msg += f"  -- {detail}"
    print(msg)


# ---------------------------------------------------------------------------------------------
# Positivity certificates
# ---------------------------------------------------------------------------------------------

def shifted_poly(expr, extra=None):
    """Substitute w = 1 + x, ell = 2 + y (and extra symbols v = v0 + z_v) and return a Poly."""
    gens = [x, y]
    e = sp.together(expr)
    if extra:
        # first the free parameters v = v_min + z, one after the other in the given order (v_min may
        # depend on w, ell and on parameters substituted later), then w and ell
        for sym, (z, v0) in extra.items():
            e = e.subs(sym, v0 + z)
        gens.extend(z for (z, v0) in extra.values())
    e = sp.expand(e.subs({w: 1 + x, l: 2 + y}, simultaneous=True))
    num, den = sp.fraction(sp.together(e))
    num = sp.expand(num)
    den = sp.expand(den)
    return sp.Poly(num, *gens), sp.Poly(den, *gens)


def certify(expr, strict, extra=None):
    """Certify expr >= 0 (or > 0) on w >= 1, ell >= 2 (and extra symbols >= their minimum).

    Returns (ok, detail).  The expression must be a polynomial, or a quotient whose denominator
    has non-negative coefficients and positive constant term after the shift.
    """
    num, den = shifted_poly(expr, extra)
    dcoeffs = den.coeffs()
    dconst = den.as_expr().subs({g: 0 for g in den.gens})
    if any(c < 0 for c in dcoeffs) or dconst <= 0:
        return False, "denominator not certified positive"
    terms = num.terms()
    neg = [(m, c) for m, c in terms if c < 0]
    const = num.as_expr().subs({g: 0 for g in num.gens})
    if neg:
        return False, f"{len(neg)} negative coefficients, e.g. {neg[:3]}"
    if strict and const <= 0:
        return False, f"constant term {const} not positive"
    return True, f"{len(terms)} monomials, all coefficients >= 0, constant term {const}"


def check_ineq(cid, lines, what, lhs, rhs, strict, extra=None):
    """Check lhs >= rhs (strict: lhs > rhs) on the whole range."""
    ok, detail = certify(lhs - rhs, strict, extra)
    report(ok, cid, lines, what, detail)
    return ok


def check_eq(cid, lines, what, lhs, rhs):
    d = sp.simplify(sp.expand(sp.together(lhs - rhs)))
    ok = d == 0
    report(ok, cid, lines, what, "exact identity" if ok else f"difference {d}")
    return ok


# ---------------------------------------------------------------------------------------------
# Raw definitions
# ---------------------------------------------------------------------------------------------

def dense_params(w0, LL, delta, a_value):
    """eq:dense-params and eq:gamma (lines 4832-4843) at (w0, L, delta), given the value of a."""
    a = a_value
    eps = 1 / a
    rho = sp.Rational(1, 8) / (w0 * LL)
    K = 2**9 * LL**2 * a
    nu = eps / K
    h1 = 2**11 * w0 * LL**2 / nu**2
    nstar = 16 * w0 * h1 / nu
    hM = 8 * w0 * nstar / nu
    gamma = 32 * K / nu
    return dict(a=a, eps=eps, rho=rho, K=K, nu=nu, h1=h1, nstar=nstar, hM=hM, gamma=gamma)


w0 = 3 * w
n1 = 3 * 2**12 * w**3 * L**2
delta = 1 / (4 * n1)
four_over_delta = sp.simplify(4 / delta)
a_alt = 2**11 * w0 * L

print("=" * 100)
print("Section 12 parameter arithmetic: def:closing-params and its consequences")
print("Range: all integers w >= 1, ell >= 2 (L = ell + 1); certificates by w = 1+x, ell = 2+y")
print("=" * 100)

print("\n--- def:closing-params (6558-6574): applicability of eq:dense-params and resolution of max ---")
check_ineq("def_closing_params.dense_applicable", "6559,8001-8003", "w_0 = 3w >= 1", w0, 1, False)
check_ineq("def_closing_params.dense_applicable", "6559,8002", "L = ell + 1 >= 3", L, 3, False)
check_eq("sec_stage2_check.dense_params_valid", "8003", "1/delta = 4 n_1 (a polynomial with integer coefficients)", 1 / delta, 4 * n1)
check_eq("sec_stage2_check.a_value", "8004", "4/delta = 16 n_1 = 3*2^16 w^3 L^2", four_over_delta, 3 * 2**16 * w**3 * L**2)
check_ineq("sec_stage2_check.a_value", "8004",
           "4/delta >= 2^11 w_0 L (so a = max(4/delta, 2^11 w_0 L) = 4/delta)", four_over_delta, a_alt, False)
check_eq("sec_stage2_check.a_value", "8004", "3*2^11 w L = 2^11 w_0 L", 3 * 2**11 * w * L, a_alt)
a = 3 * 2**16 * w**3 * L**2

# closed forms of eq:dense-params with a symbolic (lines 4834-4843)
asym = sp.symbols("a", positive=True)
w0s, Ls = sp.symbols("w0 L", positive=True)
dp = dense_params(w0s, Ls, None, asym)
print("\n--- eq:dense-params / eq:gamma closed forms used by Section 12 (4834-4843) ---")
check_eq("eq_dense_params.closed", "4835", "nu = eps/K = 1/(2^9 L^2 a^2)", dp["nu"], 1 / (2**9 * Ls**2 * asym**2))
check_eq("eq_dense_params.closed", "4835", "h_1 = 2^11 w_0 L^2/nu^2 = 2^29 w_0 L^6 a^4", dp["h1"], 2**29 * w0s * Ls**6 * asym**4)
check_eq("eq_dense_params.closed", "4836", "n_* = 16 w_0 h_1/nu = 2^42 w_0^2 L^8 a^6", dp["nstar"], 2**42 * w0s**2 * Ls**8 * asym**6)
check_eq("eq_dense_params.closed", "4836", "h_M = 8 w_0 n_*/nu = 2^54 w_0^3 L^10 a^8", dp["hM"], 2**54 * w0s**3 * Ls**10 * asym**8)
check_eq("eq_gamma.closed", "4841", "gamma = 32K/nu = 2^23 L^4 a^3", dp["gamma"], 2**23 * Ls**4 * asym**3)

P_ = dense_params(w0, L, delta, a)
nstar = sp.expand(P_["nstar"])
gamma = sp.expand(P_["gamma"])

print("\n--- sec:stage2-check (8005-8011): closed forms of n_*, gamma, r_2, w_2' ---")
check_eq("sec_stage2_check.nstar_gamma_closed", "8007",
         "n_* = 2^42 * 3^2 w^2 * L^8 * 3^6 2^96 w^18 L^12 (intermediate product)",
         nstar, 2**42 * 3**2 * w**2 * L**8 * 3**6 * 2**96 * w**18 * L**12)
check_eq("sec_stage2_check.nstar_gamma_closed", "8007", "n_* = 2^138 3^8 w^20 L^20", nstar, 2**138 * 3**8 * w**20 * L**20)
check_eq("sec_stage2_check.nstar_gamma_closed", "8008",
         "gamma = 2^23 L^4 * 3^3 2^48 w^9 L^6 (intermediate product)", gamma, 2**23 * L**4 * 3**3 * 2**48 * w**9 * L**6)
check_eq("sec_stage2_check.nstar_gamma_closed", "8008", "gamma = 2^71 3^3 w^9 L^10", gamma, 2**71 * 3**3 * w**9 * L**10)

r2 = 2 * nstar
w2 = 2 * gamma * r2
s = (2 * r2 + 1) * l + 4
h0 = n1 / (4 * w0)
K2 = 2**6 * w * L
m1 = 2**20 * w**5 * L**2
P = 4 * K2
b = 4 * r2 + 4 * m1
g = h0 * L
l2 = (P + 2) * (b * g + s)
r = r2
h = w2

check_eq("eq_stage2_closed", "8012", "r_2 = 2 n_* = 2^139 3^8 w^20 L^20", r2, 2**139 * 3**8 * w**20 * L**20)
check_eq("eq_stage2_closed", "8012", "w_2' = 2 gamma r_2 = 2^211 3^11 w^29 L^30", w2, 2**211 * 3**11 * w**29 * L**30)
check_eq("def_closing_params", "6571", "h_0 = n_1/(4 w_0) = 2^10 w^2 L^2 (exact division)", h0, 2**10 * w**2 * L**2)
check_eq("sec_stage2_check.P_g_closed", "8014", "P = 4 K_2 = 2^8 w L", P, 2**8 * w * L)
check_eq("sec_stage2_check.P_g_closed", "8014", "g = h_0 L = 2^10 w^2 L^3", g, 2**10 * w**2 * L**3)

print("\n--- sec:stage2-params (6576) and sec:stage2-check (8015-8017): polynomials, integrality, positivity ---")
named = dict(r_2=r2, w_2p=w2, l_2p=l2, s=s, h_0=h0, K_2=K2, m_1=m1, P=P, b=b, g=g, n_1=n1, n_star=nstar, gamma=gamma)
for nm, e in named.items():
    pl = sp.Poly(sp.expand(e), w, l)
    coeffs = pl.coeffs()
    integral = all(c.is_integer for c in coeffs)
    nonneg = all(c >= 0 for c in coeffs)
    ok_pos, det = certify(e - 1, False)  # value >= 1 on the whole range, hence a positive integer
    report(integral and nonneg and ok_pos, "sec_stage2_check.polynomial_positive", "6576,8015-8016",
           f"{nm} is a polynomial in w, ell with non-negative integer coefficients and value >= 1",
           f"{len(coeffs)} monomials in (w, ell); value - 1 after the shift: {det}")
check_ineq("sec_stage2_check.r2_le_w2", "6576,8017", "gamma >= 1", gamma, 1, False)
check_ineq("sec_stage2_check.r2_le_w2", "6576,8017", "r_2 <= w_2'", w2, r2, False)

print("\n--- shape of l_2' and the Theta claims of thm:closing (6522-6526), rem:closing-size (8021-8038) ---")
for nm, e, dw, dl, lc in [("r_2", r2, 20, 20, 2**139 * 3**8), ("w_2'", w2, 29, 30, 2**211 * 3**11),
                         ("l_2'", l2, 23, 24, 2**159 * 3**8)]:
    pl = sp.Poly(sp.expand(e), w, l)
    degw = pl.degree(w)
    degl = pl.degree(l)
    c = pl.coeff_monomial(w**dw * l**dl)
    ok = degw == dw and degl == dl and c == lc
    report(ok, "thm_closing.sizes", "6524", f"{nm}: degree {dw} in w, {dl} in ell, coefficient of w^{dw} ell^{dl} = {sp.factorint(lc)}",
           f"degrees ({degw},{degl}), coefficient {sp.factorint(c) if c else 0}")

# explicit absolute constants: c * w^a ell^b <= T <= C * w^a ell^b for all w >= 1, ell >= 2
# lower constants: L >= ell; upper constants: L <= (3/2) ell (valid for ell >= 2), and also L <= 2 ell as in the paper.
for nm, e, dw, dl, lo, up_paper in [
        ("r_2", r2, 20, 20, 2**139 * 3**8, 2**139 * 3**8 * 2**20),
        ("w_2'", w2, 29, 30, 2**211 * 3**11, 2**211 * 3**11 * 2**30),
        ("l_2'", l2, 23, 24, 2**159 * 3**8, 2**162 * 3**8 * 2**24)]:
    mono = w**dw * l**dl
    check_ineq("thm_closing.sizes", "6524,8024,8037", f"{nm} >= {sp.factorint(lo)} * w^{dw} ell^{dl}", e, lo * mono, False)
    check_ineq("thm_closing.sizes", "6524,8024,8037",
               f"{nm} <= {sp.factorint(up_paper)} * w^{dw} ell^{dl} (from L <= 2 ell)", up_paper * mono, e, False)
# sharper upper constant from L <= 3 ell / 2
up_r = sp.Rational(3, 2)**20 * 2**139 * 3**8
check_ineq("thm_closing.sizes", "6524", "r_2 <= (3/2)^20 2^139 3^8 w^20 ell^20 (tight at ell = 2)", up_r * w**20 * l**20, r2, False)

print("\n--- rem:closing-size (8021-8038) step by step ---")
check_ineq("rem_closing_size", "8024", "ell < L", L, l, True)
check_ineq("rem_closing_size", "8024", "L <= 2 ell", 2 * l, L, False)
check_ineq("rem_closing_size", "8025", "4 m_1 <= r_2", r2, 4 * m1, False)
check_ineq("rem_closing_size", "8025", "4 r_2 <= b", b, 4 * r2, False)
check_ineq("rem_closing_size", "8025", "b <= 5 r_2", 5 * r2, b, False)
check_ineq("rem_closing_size", "8025", "5 r_2 <= 8 r_2", 8 * r2, 5 * r2, False)
check_ineq("rem_closing_size", "8026", "P + 2 <= 2^9 w L", 2**9 * w * L, P + 2, False)
check_ineq("rem_closing_size", "8026", "s <= 4 r_2 L", 4 * r2 * L, s, False)
check_ineq("rem_closing_size", "8026", "4 r_2 L <= b g", b * g, 4 * r2 * L, False)
check_ineq("rem_closing_size", "8029", "l_2' >= P b g", l2, P * b * g, False)
check_ineq("rem_closing_size", "8029", "P b g >= 2^20 w^3 L^4 r_2", P * b * g, 2**20 * w**3 * L**4 * r2, False)
check_ineq("eq_stage2_ell2bound", "8032-8036", "l_2' = (P+2)(bg+s) <= 2^23 w^3 L^4 r_2", 2**23 * w**3 * L**4 * r2, l2, False)
check_eq("eq_stage2_ell2bound", "8035", "2^23 w^3 L^4 r_2 = 2^162 3^8 w^23 L^24", 2**23 * w**3 * L**4 * r2, 2**162 * 3**8 * w**23 * L**24)
check_ineq("rem_closing_size", "8029", "l_2' >= 2^159 3^8 w^23 L^24 (= 2^20 w^3 L^4 r_2)", l2, 2**159 * 3**8 * w**23 * L**24, False)
# the cross-reference used in the proof of thm:grid-main (9941-9942, eq:main-wl 9904)
check_ineq("eq_stage2_ell2bound (used at 9942)", "8032,9904,9942",
           "l_2'(w,ell) <= 2^162 3^8 w^23 (ell+1)^24 = l'(k) of eq:main-wl", 2**162 * 3**8 * w**23 * (l + 1)**24, l2, False)
check_eq("eq_stage2_closed (used at 9942)", "8012,9904,9942",
         "w_2'(w,ell) = 2^211 3^11 w^29 (ell+1)^30 = w'(k) of eq:main-wl", w2, 2**211 * 3**11 * w**29 * (l + 1)**30)

print("\n--- eq:stage2-reserves (6593) and its verification (8040-8043) ---")
wp, lp = sp.symbols("wprime lprime", positive=True)
zw, zl = sp.symbols("z_w z_l", nonnegative=True)
check_ineq("eq_stage2_reserves.r_ge_3w", "6594,8042", "3w <= r", r, 3 * w, False)
check_ineq("eq_stage2_reserves.r_lt_h", "6594,8042", "r < h", h, r, True)
check_ineq("eq_stage2_reserves.h_le_w'", "6594,8041", "h <= w' for every w' >= w_2' (hypothesis)", wp, h, False,
           extra={wp: (zw, w2)})
check_ineq("eq_stage2_reserves.nstar_ge", "6594", "n_* >= n_1 + 3w(P+2) + 36 w^2", nstar, n1 + 3 * w * (P + 2) + 36 * w**2, False)
check_ineq("eq_stage2_reserves.gamma_ge_2n1", "6594", "gamma >= 2 n_1", gamma, 2 * n1, False)
check_eq("sec_stage2_check.nstar_reserve", "8043", "n_*/3 = 2^138 3^7 w^20 L^20", nstar / 3, 2**138 * 3**7 * w**20 * L**20)
check_ineq("sec_stage2_check.nstar_reserve", "8043", "n_1 < n_*/3", nstar / 3, n1, True)
check_ineq("sec_stage2_check.nstar_reserve", "8043", "3w(P+2) <= 3*2^9 w^2 L", 3 * 2**9 * w**2 * L, 3 * w * (P + 2), False)
check_ineq("sec_stage2_check.nstar_reserve", "8043", "3*2^9 w^2 L < n_*/3", nstar / 3, 3 * 2**9 * w**2 * L, True)
check_ineq("sec_stage2_check.nstar_reserve", "8043", "36 w^2 < n_*/3", nstar / 3, 36 * w**2, True)
check_ineq("sec_stage2_check.nstar_reserve", "8043", "n_1 + 3w(P+2) + 36 w^2 < n_* (strict)", nstar,
           n1 + 3 * w * (P + 2) + 36 * w**2, True)
check_eq("sec_stage2_check.gamma_reserve", "8044", "3*2^13 w^3 L^2 = 2 n_1", 3 * 2**13 * w**3 * L**2, 2 * n1)
check_ineq("sec_stage2_check.gamma_reserve", "8044", "gamma >= 3*2^13 w^3 L^2", gamma, 3 * 2**13 * w**3 * L**2, False)
check_ineq("sec_stage2_check.gamma_reserve", "8044", "2 n_1 >= 4", 2 * n1, 4, False)

print("\n--- eq:stage2-more (6596-6601) and its verification (8044-8048) ---")
check_eq("sec_stage2_check.gamma_reserve", "8044", "h - 4r = (2 gamma - 4) r", h - 4 * r, (2 * gamma - 4) * r)
check_ineq("eq_stage2_more.h_sub", "6598,8044", "h - 4r >= gamma r", h - 4 * r, gamma * r, False)
check_ineq("eq_stage2_more.P_pos", "6598,8045", "P >= 1", P, 1, False)
check_ineq("eq_stage2_more.h0_ge", "6598,8045", "h_0 >= 6w", h0, 6 * w, False)
check_ineq("sec_stage2_check.more_small", "8045", "b g >= b", b * g, b, False)
check_ineq("sec_stage2_check.more_small", "8045", "b >= 4r", b, 4 * r, False)
check_ineq("eq_stage2_more.bg_ge", "6598,8045", "b g >= 2r", b * g, 2 * r, False)
check_eq("sec_stage2_check.ell2_strict", "8046", "l_2' = (P+2)bg + (P+1)s + s", l2, (P + 2) * b * g + (P + 1) * s + s)
check_ineq("sec_stage2_check.ell2_strict", "8046", "s > 0", s, 0, True)
check_ineq("eq_stage2_more.ell_layout", "6599,8046", "l_2' > (P+2)bg + (P+1)s", l2, (P + 2) * b * g + (P + 1) * s, True)
check_ineq("eq_stage2_more.ell_layout", "6599", "l' >= l_2' > (P+2)bg + (P+1)s for every l' >= l_2'", lp,
           (P + 2) * b * g + (P + 1) * s, True, extra={lp: (zl, l2)})
check_ineq("sec_stage2_check.ell_gt_2r", "8047", "(P+2) b g >= 2r", (P + 2) * b * g, 2 * r, False)
check_ineq("eq_stage2_more.ell_gt_2r", "6599,8047", "l' > 2r for every l' >= l_2'", lp, 2 * r, True, extra={lp: (zl, l2)})
check_ineq("sec_stage2_check.ell_gt_2r", "8047", "l' > (P+2) b g for every l' >= l_2'", lp, (P + 2) * b * g, True,
           extra={lp: (zl, l2)})

print("\n--- eq:stage2-hole-reserves (6603-6607) and its verification (8050-8059) ---")
check_eq("eq_stage2_hole_reserves", "6604,8050", "n_1 = 4 w_0 h_0", n1, 4 * w0 * h0)
ratio1 = (w0 - 1) * n1**2 / (m1 * h0)
check_eq("sec_stage2_check.hole_reserves", "8052", "(w_0-1) n_1^2/(m_1 h_0) = 9(3w-1)/(64 w)", ratio1, 9 * (3 * w - 1) / (64 * w))
check_ineq("sec_stage2_check.hole_reserves", "8052", "(w_0-1) n_1^2/(m_1 h_0) < 27/64  [as 27 m_1 h_0 - 64 (w_0-1) n_1^2 > 0]",
           27 * m1 * h0, 64 * (w0 - 1) * n1**2, True)
report(sp.Rational(27, 64) < sp.Rational(1, 2), "sec_stage2_check.hole_reserves", "8052", "27/64 < 1/2")
check_eq("sec_stage2_check.hole_reserves", "8053", "16 w_0 L / K_2 = 3/4", 16 * w0 * L / K2, sp.Rational(3, 4))
check_eq("sec_stage2_check.hole_reserves", "8054", "32 w_0^2 L^2 / h_0 = 9/32", 32 * w0**2 * L**2 / h0, sp.Rational(9, 32))
check_ineq("eq_stage2_hole_reserves", "6605", "m_1 > 2 (w_0-1) n_1^2 / h_0  [as m_1 h_0 > 2 (w_0-1) n_1^2]",
           m1 * h0, 2 * (w0 - 1) * n1**2, True)
check_eq("eq_stage2_hole_reserves", "6605", "m_1 h_0 - 2(w_0-1) n_1^2 = 2^25 w^6 L^4 (5w + 9)",
         m1 * h0 - 2 * (w0 - 1) * n1**2, 2**25 * w**6 * L**4 * (5 * w + 9))
check_ineq("eq_stage2_hole_reserves", "6606", "K_2 > 16 w_0 L", K2, 16 * w0 * L, True)
check_ineq("eq_stage2_hole_reserves", "6606", "h_0 > 32 w_0^2 L^2", h0, 32 * w0**2 * L**2, True)
check_ineq("eq_stage2_hole_reserves", "6605", "w_0 - 1 >= 2 (no truncation in N)", w0 - 1, 2, False)
# the margins of the three inequalities over the whole range (the ratios depend on w only)
check_eq("eq_stage2_hole_reserves (margin)", "6605", "m_1 h_0 / (2 (w_0-1) n_1^2) = 32w/(27w - 9), decreasing to 32/27 > 1",
         m1 * h0 / (2 * (w0 - 1) * n1**2), 32 * w / (27 * w - 9))
check_eq("eq_stage2_hole_reserves (margin)", "6606", "K_2 / (16 w_0 L) = 4/3 for all w, ell", K2 / (16 * w0 * L), sp.Rational(4, 3))
check_eq("eq_stage2_hole_reserves (margin)", "6606", "h_0 / (32 w_0^2 L^2) = 32/9 for all w, ell", h0 / (32 * w0**2 * L**2),
         sp.Rational(32, 9))

print("\n--- the layout ranges (def:layout 7388-7400, text 7402-7405, eq:stage2-layout 7407-7412) ---")
end_layout = (P + 2) * b * g + (P + 1) * s
check_ineq("sec_stage2_slab.layout_bounds", "7405", "(P+2)bg + (P+1)s < l_2' <= l'", l2, end_layout, True)
check_ineq("sec_stage2_slab.layout_bounds", "7405", "bg + 1 > 2r", b * g + 1, 2 * r, True)
check_ineq("eq_stage2_layout", "7409", "last index of the layout (P+2)bg+(P+1)s <= l'-1 for l' >= l_2'", lp - 1, end_layout, False,
           extra={lp: (zl, l2)})
check_ineq("eq_stage2_layout", "7410", "first spacer index bg + 1 >= 2r", b * g + 1, 2 * r, False)
check_eq("eq_stage2_layout", "7410", "last spacer index max J_P = (P+1)(bg+s) = end of layout - bg", (P + 1) * (b * g + s), end_layout - b * g)
check_ineq("eq_stage2_layout", "7410", "max J_P <= l' - 1", lp - 1, (P + 1) * (b * g + s), False, extra={lp: (zl, l2)})
check_ineq("eq_stage2_layout", "7407", "s >= 3 (so a slice index m_t in J_t with m_t <= max J_t - 2 exists)", s, 3, False)
check_ineq("def_layout", "7390", "L = ell + 1 >= 2 (each block has a band and one unused index)", L, 2, False)

print("\n--- lem:good-windows (7496-7506) and the windows W_0, W° (7508-7510) ---")
check_eq("lem_good_windows.step_count", "7505", "b - 4r = 4 m_1", b - 4 * r, 4 * m1)
check_ineq("sec_stage2_slab.fix_end_windows", "7508", "4 m_1 >= 1", 4 * m1, 1, False)
check_ineq("sec_stage2_slab.bands_exist", "7510", "h_0 >= 6w (first 6w bands exist)", h0, 6 * w, False)

print("\n--- lem:ordered-middle (7567-7630) ---")
P_s = sp.symbols("Psym", positive=True)
check_eq("lem_ordered_middle.om_rows", "7595", "(P+1) slices + 12w bands + 1 slab = P + 12w + 2 events",
         (P_s + 1) + 12 * w + 1, P_s + 12 * w + 2)
check_ineq("lem_ordered_middle.om_rows", "7597-7599", "(P + 12w + 2)(w_0 - 1) < 3w(P+2) + 36w^2 (actual P)",
           3 * w * (P + 2) + 36 * w**2, (P + 12 * w + 2) * (w0 - 1), True)
Pz = sp.symbols("Pz", nonnegative=True)
check_ineq("lem_ordered_middle.om_rows", "7597-7599", "(P + 12w + 2)(w_0 - 1) < 3w(P+2) + 36w^2 for every P >= 0",
           3 * w * (P_s + 2) + 36 * w**2, (P_s + 12 * w + 2) * (3 * w - 1), True, extra={P_s: (Pz, 0)})
check_eq("lem_ordered_middle.om_rows", "7597-7599", "difference = P + 12w + 2 (so the inequality is strict by exactly that)",
         3 * w * (P_s + 2) + 36 * w**2 - (P_s + 12 * w + 2) * (3 * w - 1), P_s + 12 * w + 2)
check_ineq("lem_ordered_middle.om_linkages", "7584,7629", "h - 4r >= gamma r", h - 4 * r, gamma * r, False)

print("\n--- clm:stage2-step1 (7916-7945) ---")
notgood = 3 * w * (P + 2) + 36 * w**2
check_eq("clm_stage2_step1", "7921", "r = 2 n_*", r, 2 * nstar)
check_ineq("clm_stage2_step1", "7923", "r - (3w(P+2) + 36w^2) >= n_* + n_1", r - notgood, nstar + n1, False)
check_ineq("clm_stage2_step1", "7924", "gamma r >= 2 n_1", gamma * r, 2 * n1, False)
check_eq("clm_stage2_step1", "7927", "n_1 delta = 1/4", n1 * delta, sp.Rational(1, 4))
Vs, zV = sp.symbols("Vsize z_V", nonnegative=True)
check_ineq("clm_stage2_step1", "7928", "for |V| >= 2 n_1: |V| - |V|/4 >= n_1 (n_1 paths of V avoid the subpaths)",
           Vs - Vs / 4, n1, False, extra={Vs: (zV, 2 * n1)})
Cs, zC = sp.symbols("Csize z_C", nonnegative=True)
check_ineq("clm_stage2_step1", "7931", "|C| >= n_* + n_1 + 1 and at most n_1 - 1 bad rows leave >= n_* good rows",
           Cs - (n1 - 1), nstar, False, extra={Cs: (zC, nstar + n1 + 1)})
check_ineq("clm_stage2_step1", "7931", "n_1 >= 1 (the case split is meaningful)", n1, 1, False)
check_eq("clm_stage2_step1", "7938", "L - 2 = ell - 1 (length of the path of cor:timed-dense)", L - 2, l - 1)

print("\n--- thm:hole (7639-7845) ---")
check_eq("thm_hole", "7649", "the two families have order n_1 = 4 w_0 h_0", n1, 4 * w0 * h0)
check_ineq("thm_hole", "7657", "h_0 <= n_1 (distinct F_1^+,...,F_{h_0}^+ in L exist)", n1, h0, False)
check_ineq("thm_hole", "7657", "P >= 1 middle stretch; 4 m_1 good windows chosen in each (b - 4r = 4 m_1 >= 4 m_1)", b - 4 * r, 4 * m1, False)
check_eq("thm_hole", "7702", "4 m_1 sweeps, 2 types: pigeonhole gives ceil(4 m_1 / 2) = 2 m_1 of one type", sp.ceiling(4 * m1 / 2), 2 * m1)
check_eq("thm_hole", "7704", "P = 4 K_2 stretches, 2 types: ceil(P/2) = 2 K_2 of one type", sp.ceiling(P / 2), 2 * K2)
check_eq("thm_hole", "7707", "|Z*| = n_1 = (4 h_0) * w_0 (partition into 4h_0 groups of w_0)", n1, 4 * h0 * w0)
# generic double-counting steps, for arbitrary positive integers m_1, h_0, K_2 (symbols M, H, Kk)
M, H, Kk = sp.symbols("M H Kk", positive=True, integer=True)
zM, zH, zK = sp.symbols("zM zH zK", nonnegative=True)
gen = {M: (zM, 1), H: (zH, 1), Kk: (zK, 1)}
check_ineq("thm_hole.groups", "7708-7710",
           "generic: 2h_0 groups each meeting >= m_1+1 kept sweeps give 2h_0(m_1+1) > 2 m_1 h_0 pairs",
           2 * H * (M + 1), 2 * M * H, True, extra=gen)
check_ineq("thm_hole.groups", "7710",
           "generic: 2m_1 sweeps meeting <= h_0-1 groups each give at most 2m_1(h_0-1) < 2m_1 h_0 pairs (contradiction)",
           2 * M * H, 2 * M * (H - 1), True, extra=gen)
check_ineq("thm_hole.groups", "7711", "generic: 4h_0 - (2h_0 - 1) = 2h_0 + 1 > 2h_0 groups avoided by >= m_1 sweeps",
           4 * H - (2 * H - 1), 2 * H, True, extra=gen)
check_ineq("thm_hole.groups", "7712",
           "generic double counting: 2K_2 (2h_0+1) pairs > 4h_0 K_2 (so some group is avoided in >= K_2+1 stretches)",
           2 * Kk * (2 * H + 1), 4 * H * Kk, True, extra=gen)
check_eq("thm_hole.groups", "7713", "2 m_1 - m_1 = m_1 sweeps avoid the group in each kept stretch", 2 * M - M, M)
check_ineq("thm_hole.prune", "7829-7831", "(w_0 - 1) n_1^2 < (m_1 h_0)/2 (less than half of the m_1 h_0 pairs are removed)",
           m1 * h0 / 2, (w0 - 1) * n1**2, True)
check_ineq("thm_hole.prune", "7829-7831", "m_1 h_0 - (w_0-1) n_1^2 > m_1 (h_0/2): averaging over m_1 crossers gives a chain > h_0/2",
           m1 * h0 - (w0 - 1) * n1**2, m1 * h0 / 2, True)
lhs1 = K2 * h0 / 2
check_ineq("thm_hole.levels", "7836", "K_2 h_0/2 > 2 L n_1", lhs1, 2 * L * n1, True)
check_ineq("thm_hole.levels", "7836", "(K_2 h_0/2)^2 > 2 w_0 L^2 n_1 K_2^2", lhs1**2, 2 * w0 * L**2 * n1 * K2**2, True)
check_eq("thm_hole.levels", "7836", "K_2 h_0/2 > 2 L n_1 is equivalent to K_2 > 16 w_0 L (ratio of the two sides)",
         sp.simplify(lhs1 / (2 * L * n1)), sp.simplify(K2 / (16 * w0 * L)))
check_eq("thm_hole.levels", "7836", "(K_2 h_0/2)^2 > 2 w_0 L^2 n_1 K_2^2 is equivalent to h_0 > 32 w_0^2 L^2 (ratio)",
         sp.simplify(lhs1**2 / (2 * w0 * L**2 * n1 * K2**2)), sp.simplify(h0 / (32 * w0**2 * L**2)))
Sg, zS = sp.symbols("Sigma z_S", nonnegative=True)
check_ineq("thm_hole.levels", "7833,7838", "every Sigma >= K_2 h_0/2 satisfies Sigma >= 2 L y' (y' = n_1) of lem:levels",
           Sg, 2 * L * n1, False, extra={Sg: (zS, lhs1)})
check_ineq("thm_hole.levels", "7833,7838", "every Sigma >= K_2 h_0/2 satisfies Sigma^2 > 2 w_0 L^2 y' M^2 (M = K_2) of lem:levels",
           Sg**2, 2 * w0 * L**2 * n1 * K2**2, True, extra={Sg: (zS, lhs1)})
check_eq("thm_hole", "7838-7839", "lem:seqpath: L + 1 states give length L - 2 = ell - 1", L - 2, l - 1)

print("\n--- proof of thm:closing, part 2 (7947-7994), lem:close-congestion (6938-6957) ---")
check_eq("thm_closing.part2", "7960", "2 w_0 = 6w", 2 * w0, 6 * w)
check_ineq("thm_closing.part2", "7960", "the bands B_1,...,B_{2w_0} exist: h_0 >= 2 w_0", h0, 2 * w0, False)
check_ineq("thm_closing.part2", "7970", "w_0 <= w' (lem:spaced-routing with q = w_0) for every w' >= w_2'", wp, w0, False,
           extra={wp: (zw, w2)})
check_ineq("thm_closing.part2", "7970", "q = w_0 >= 1", w0, 1, False)
check_eq("lem_close_congestion", "6948-6949", "a separator meets all 3w paths, each vertex on <= 3: size >= 3w/3 = w",
         w0 / 3, w)
check_ineq("thm_closing.good", "6537", "w' >= w_2' >= r_2 (a K of order r_2 exists in the last assertion)", w2, r2, False)

print("\n--- index counts of lem:locate-cut (7183-7197), lem:slice-or-cycle (7199-7368), lem:close-rows (7005-7049) ---")
q, rr, ll = sp.symbols("q rr ll", integer=True)
zq, zr, zl2 = sp.symbols("zq zr zl2", nonnegative=True)
gen2 = {q: (zq, 0), rr: (zr, 1), ll: (zl2, 2)}
sJ = (2 * rr + 1) * ll + 4
maxJ = q + sJ - 1
qp = maxJ - 2
check_eq("lem_slice_or_cycle.step_q", "7206", "q' = max J - 2 = q + (2r+1) ell + 1 when |J| = s = (2r+1) ell + 4", qp,
         q + (2 * rr + 1) * ll + 1)
check_eq("lem_slice_or_cycle.step_case2_Y", "7218", "[q+2, q'] has (2r+1) ell indices", qp - (q + 2) + 1, (2 * rr + 1) * ll)
check_ineq("lem_slice_or_cycle.step_q", "7208", "q' >= 2r when q = min J >= 2r", qp, 2 * rr, False,
           extra={q: (zq, 2 * rr), rr: (zr, 1), ll: (zl2, 2)})
check_ineq("lem_slice_or_cycle.step_case2_Y", "7223", "Y = [m-ell+1, m] inside [q+2, q'] has m >= q (so m in J)",
           (q + 2 + ll - 1), q, False, extra=gen2)
check_ineq("lem_slice_or_cycle.step_case2_Y", "7223", "Y inside [q+2, q'] has min Y = m - ell + 1 >= 1 when q >= 0",
           q + 2, 1, False, extra=gen2)
check_ineq("lem_slice_or_cycle.step_q", "7208", "S_0,...,S_{2r} exist since l' > 2r, and 2r+1 > 2r (full cut fails (S1) at q')",
           2 * rr + 1, 2 * rr, True, extra=gen2)
check_ineq("lem_slice_or_cycle.step_case1", "7212-7213", "case 1: m < q' gives m <= max J - 3 <= max J - 2", maxJ - 2, qp - 1, True,
           extra=gen2)
check_eq("lem_locate_cut.step_choose", "7191",
         "keeping the 1st, 3rd, ..., (2r+1)-th of 2r+1 sorted vertices keeps (2r+2)/2 = r+1 of them",
         (2 * rr + 2) / 2, rr + 1)
check_ineq("lem_locate_cut.step_route", "7192", "max f(U) <= m+1 and min f(U') >= m+3 give f(x) <= f(y) - 2", (q + 3) - 2, q + 1,
           False, extra=gen2)
check_ineq("lem_locate_cut.step_route", "7192", "r + 1 <= w' (since r < h <= w')", wp, r + 1, False, extra={wp: (zw, w2)})
check_ineq("lem_locate_cut.step_route", "7193", "r + 1 disjoint paths and |X(Omega)| <= r: one path avoids X", rr + 1, rr, True,
           extra=gen2)
check_ineq("lem_slice_or_cycle.step_splice_slice", "7328-7330", "|X(Omega^m)| <= |X(Omega_{i-1})| + |X(Omega_i)| <= r + r = 2r",
           2 * rr, rr + rr, False, extra=gen2)
check_ineq("lem_close_rows", "7011", "I of ell >= 2 integers: y_1 < y_2 = y_1 + ell - 1", ll - 1, 1, False, extra=gen2)
check_eq("lem_close_rows", "7027", "the part from S_{y_1} to S_{y_2} has ell clusters, length ell - 1", (q + ll - 1) - q, ll - 1)
check_ineq("lem_close_rows", "7011", "w_0 <= w' (auxiliary linkages of order w_0)", wp, w0, False, extra={wp: (zw, w2)})

# ---------------------------------------------------------------------------------------------
# Independent grid evaluation from the raw definitions (exact integers / fractions)
# ---------------------------------------------------------------------------------------------
print("\n--- cross-check: exact evaluation from the raw definitions on 1 <= w <= 25, 2 <= ell <= 25 ---")


def raw(wv, lv):
    LL = lv + 1
    W0 = 3 * wv
    N1 = 3 * 2**12 * wv**3 * LL**2
    dlt = Fraction(1, 4 * N1)
    A = max(4 / dlt, Fraction(2**11 * W0 * LL))           # eq:dense-params: a = max(4/delta, 2^11 w_0 L)
    eps = 1 / A
    KK = 2**9 * LL**2 * A
    nu = eps / KK
    h1 = 2**11 * W0 * LL**2 / nu**2
    NS = 16 * W0 * h1 / nu
    GM = 32 * KK / nu
    R2 = 2 * NS
    W2 = 2 * GM * R2
    S = (2 * R2 + 1) * lv + 4
    H0 = Fraction(N1, 4 * W0)
    KK2 = 2**6 * wv * LL
    M1 = 2**20 * wv**5 * LL**2
    PP = 4 * KK2
    B = 4 * R2 + 4 * M1
    G = H0 * LL
    L2 = (PP + 2) * (B * G + S)
    return dict(L=LL, w0=W0, n1=N1, delta=dlt, a=A, nstar=NS, gamma=GM, r2=R2, w2=W2, s=S, h0=H0, K2=KK2, m1=M1,
                P=PP, b=B, g=G, l2=L2)


grid_fail = []
n_checks = 0
min_slack = {}


def gchk(name, cond, slack=None):
    global n_checks
    n_checks += 1
    if not cond:
        grid_fail.append(name)
    if slack is not None:
        min_slack[name] = min(min_slack.get(name, slack), slack)


for wv in range(1, 26):
    for lv in range(2, 26):
        p = raw(wv, lv)
        LL = p["L"]
        R = p["r2"]
        Hh = p["w2"]
        for k in ("a", "nstar", "gamma", "r2", "w2", "s", "h0", "K2", "m1", "P", "b", "g", "l2"):
            gchk(f"{k} is a positive integer", Fraction(p[k]).denominator == 1 and p[k] >= 1)
        gchk("a = 3*2^16 w^3 L^2", p["a"] == 3 * 2**16 * wv**3 * LL**2)
        gchk("n_* closed form", p["nstar"] == 2**138 * 3**8 * wv**20 * LL**20)
        gchk("gamma closed form", p["gamma"] == 2**71 * 3**3 * wv**9 * LL**10)
        gchk("r_2 closed form", R == 2**139 * 3**8 * wv**20 * LL**20)
        gchk("w_2' closed form", Hh == 2**211 * 3**11 * wv**29 * LL**30)
        gchk("3w <= r", 3 * wv <= R)
        gchk("r < h", R < Hh)
        gchk("n_* >= n_1 + 3w(P+2) + 36w^2", p["nstar"] >= p["n1"] + 3 * wv * (p["P"] + 2) + 36 * wv**2)
        gchk("gamma >= 2 n_1", p["gamma"] >= 2 * p["n1"])
        gchk("h - 4r >= gamma r", Hh - 4 * R >= p["gamma"] * R)
        gchk("P >= 1", p["P"] >= 1)
        gchk("h_0 >= 6w", p["h0"] >= 6 * wv)
        gchk("bg >= 2r", p["b"] * p["g"] >= 2 * R)
        lay = (p["P"] + 2) * p["b"] * p["g"] + (p["P"] + 1) * p["s"]
        gchk("l_2' > (P+2)bg + (P+1)s", p["l2"] > lay)
        gchk("l_2' > 2r", p["l2"] > 2 * R)
        gchk("n_1 = 4 w_0 h_0", p["n1"] == 4 * p["w0"] * p["h0"])
        gchk("m_1 > 2(w_0-1)n_1^2/h_0", p["m1"] > Fraction(2 * (p["w0"] - 1) * p["n1"]**2) / p["h0"],
             slack=float(p["m1"] / (Fraction(2 * (p["w0"] - 1) * p["n1"]**2) / p["h0"])))
        gchk("K_2 > 16 w_0 L", p["K2"] > 16 * p["w0"] * LL, slack=float(Fraction(p["K2"], 16 * p["w0"] * LL)))
        gchk("h_0 > 32 w_0^2 L^2", p["h0"] > 32 * p["w0"]**2 * LL**2,
             slack=float(p["h0"] / (32 * p["w0"]**2 * LL**2)))
        gchk("(P+12w+2)(w_0-1) < 3w(P+2)+36w^2", (p["P"] + 12 * wv + 2) * (p["w0"] - 1) < 3 * wv * (p["P"] + 2) + 36 * wv**2)
        gchk("r - (3w(P+2)+36w^2) >= n_* + n_1", R - (3 * wv * (p["P"] + 2) + 36 * wv**2) >= p["nstar"] + p["n1"])
        gchk("b - 4r = 4 m_1", p["b"] - 4 * R == 4 * p["m1"])
        gchk("rem:closing-size bounds", 4 * R <= p["b"] <= 5 * R and p["P"] + 2 <= 2**9 * wv * LL
             and p["s"] <= 4 * R * LL <= p["b"] * p["g"])
        gchk("2^20 w^3 L^4 r_2 <= P b g <= l_2' <= 2^23 w^3 L^4 r_2",
             2**20 * wv**3 * LL**4 * R <= p["P"] * p["b"] * p["g"] <= p["l2"] <= 2**23 * wv**3 * LL**4 * R)
        gchk("K_2 h_0/2 > 2 L n_1 and (K_2 h_0/2)^2 > 2 w_0 L^2 n_1 K_2^2",
             p["K2"] * p["h0"] / 2 > 2 * LL * p["n1"] and (p["K2"] * p["h0"] / 2)**2 > 2 * p["w0"] * LL**2 * p["n1"] * p["K2"]**2)
        gchk("Theta constants", 2**139 * 3**8 * wv**20 * lv**20 <= R <= 2**159 * 3**8 * wv**20 * lv**20
             and 2**211 * 3**11 * wv**29 * lv**30 <= Hh <= 2**241 * 3**11 * wv**29 * lv**30
             and 2**159 * 3**8 * wv**23 * lv**24 <= p["l2"] <= 2**186 * 3**8 * wv**23 * lv**24)

ok = not grid_fail
report(ok, "grid cross-check", "6558-8059", f"{n_checks} exact checks on 600 grid points",
       "all hold" if ok else f"failures: {sorted(set(grid_fail))}")
print("    smallest ratio lhs/rhs on the grid for the three inequalities of eq:stage2-hole-reserves:")
for k, v in sorted(min_slack.items()):
    print(f"      {k}: {v:.6f}")

print("\n" + "=" * 100)
n_fail = RESULTS.count(False)
print(f"SUMMARY: {len(RESULTS)} checks, {len(RESULTS) - n_fail} PASS, {n_fail} FAIL")
sys.exit(1 if n_fail else 0)
