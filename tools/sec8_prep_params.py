#!/usr/bin/env python3
"""Parameters of the preparation (Section 8 of paper/main.tex): tab:prep-params (5506-5524),
eq:prep-density-identity (5499-5502), lem:prep-size (5528-5540) with eq:prep-thresholds and
eq:prep-size, and its proof in sec:prep-check (5869-5899).

Part A (symbolic, whole range n >= 2, g, w, l >= 1, L = l + 4).
  * eq:prep-density-identity as an identity of rational functions (first forms of
    eq:dense-params and eq:gamma at width 4w, arbitrary a).
  * integrality: every row is a polynomial with positive integer coefficients in the inputs and
    the earlier rows (and a maximum of two integers), and 1/delta_0, 1/rho_0, 1/delta_1 are
    positive integers.
  * every inequality of lem:prep-size and of its proof, as positivity certificates: variables are
    shifted to nonnegative ones (n = 2 + n', g = 1 + g', w = 1 + w', L = 5 + l', ...), each
    maximum is handled either by a lower bound of the form max(x, y) = x + s (s >= 0 free, which
    covers both branches) or by an exact case split, and every coefficient of the difference must
    be >= 0.  Chains x >= y >= z are certified link by link.
  * eq:prep-size: N_p as an exact polynomial in (w, L, r), its leading coefficient and degree,
    and the slack against 2^263 w^6 L^32 r^25.
  * the polynomial bound (step_9): an explicit polynomial R(n, g, w, l) >= r, certified, and the
    total degree of the resulting bound on N_p, computed from degrees only (no expansion of the
    25th power).
  * the "Depends on" column of tab:prep-params: each row lists exactly the free inputs and the
    earlier rows that its definitions use directly.
Part B (exact evaluation).  All rows are computed with exact integers and fractions from the
FIRST forms of eq:dense-params (independently of the closed forms) on a grid that includes the
smallest inputs and both branches of each maximum: a(4w, delta_0) = max(8n, 2^13 w L) switches at
n = 2^10 w L, and m = max(2g, w^2 gamma_0^2) switches at 2g = w^2 gamma_0^2.  These are evaluations
of the table's parameters at particular inputs (integers of up to about 10^5 bits), not of the
main bound polynomial.
Exit status: nonzero iff some check FAILs.
"""
import sys
import time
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
        f", constant term > 0" if strict else "")


def cert(label, expr, newvars, strict=False):
    ok, msg = certificate(expr, newvars, strict)
    report(ok, label, msg)


def ident(label, expr):
    d = sp.simplify(sp.together(expr))
    report(d == 0, label, "identity" if d == 0 else f"difference {d}")


two = sp.Integer(2)
print("=" * 100)
print("Section 8 parameters: tab:prep-params (5506-5524), eq:prep-density-identity (5499-5502),")
print("lem:prep-size (5528-5540), sec:prep-check (5869-5899)")
print("=" * 100)

# ---------------------------------------------------------------------------------------------
print("\n-- A1. eq:prep-density-identity (5499-5502): n_*(4w,delta) = w^2 gamma(4w,delta)^2 --")
a, Ls, w = sp.symbols("a Ls w", positive=True)


def density_first_forms(w0, L, a):
    eps = 1 / a
    K = two**9 * L**2 * a
    nu = eps / K
    h1 = two**11 * w0 * L**2 / nu**2
    nstar = 16 * w0 * h1 / nu
    gamma = 32 * K / nu
    return nstar, gamma


nst4, gam4 = density_first_forms(4 * w, Ls, a)
ident("n_*(4w,delta) - w^2 gamma(4w,delta)^2 = 0 for every a > 0, L > 0 (first forms)",
      nst4 - w**2 * gam4**2)
ident("gamma(4w,delta) = 2^23 L^4 a^3 (closed form, independent of w except through a)",
      gam4 - two**23 * Ls**4 * a**3)

# ---------------------------------------------------------------------------------------------
print("\n-- A2. integrality and positivity (lem_prep_size.step_1, 5874-5876) --")
n, g, L, a0, a1, g0, mm, NI, q0, r, g1, F, K1 = sp.symbols(
    "n g L a0 a1 gamma0 m N_I q0 r gamma1 F K1", positive=True)
rows = [
    ("1/delta_0 = 2n", 2 * n, (n,)),
    ("gamma_0 = 2^23 L^4 a(4w,delta_0)^3", two**23 * L**4 * a0**3, (L, a0)),
    ("N_I = 128 n gamma_0 m", 128 * n * g0 * mm, (n, g0, mm)),
    ("1/rho_0 = 4 N_I", 4 * NI, (NI,)),
    ("q_0 = n + g", n + g, (n, g)),
    ("r = 8 q_0 N_I", 8 * q0 * NI, (q0, NI)),
    ("1/delta_1 = 2r", 2 * r, (r,)),
    ("gamma_1 = 2^23 L^4 a(4w,delta_1)^3", two**23 * L**4 * a1**3, (L, a1)),
    ("F = w^2 gamma_1^2", w**2 * g1**2, (w, g1)),
    ("K_1 = 2 gamma_1 F", 2 * g1 * F, (g1, F)),
    ("n_g = 8 r K_1", 8 * r * K1, (r, K1)),
    ("Sigma = 2F(K_1 + 2)", 2 * F * (K1 + 2), (F, K1)),
]
for lab, e, gens in rows:
    pol = sp.Poly(sp.expand(e), *gens, domain="ZZ")
    ok = all(c > 0 for c in pol.coeffs())
    report(ok, f"{lab}: polynomial with positive integer coefficients in positive integers", str(pol.as_expr()))
print("   a(4w,delta_0) = max(4/delta_0, 2^13 w L) = max(8n, 2^13 w L), a(4w,delta_1) = max(8r, 2^13 w L),")
print("   m = max(2g, w^2 gamma_0^2) and N_p = n_g Sigma are maxima/products of positive integers.")

# ---------------------------------------------------------------------------------------------
# shifted variables (all >= 0)
np_, gp, wp, lp, al, mu, G0, R1, G1, Fp, k1, t = sp.symbols(
    "np gp wp lp alpha mu G0 R1 G1 Fp k1 t", nonnegative=True)
nS, gS, wS, LS = 2 + np_, 1 + gp, 1 + wp, 5 + lp          # n >= 2, g >= 1, w >= 1, L = l + 4 >= 5
a0_low = two**13 * wS * LS + al                          # a(4w,delta_0) >= 2^13 w L (both branches)
g0S = two**23 * LS**4 * a0_low**3
m_low = 2 * gS + mu                                      # m >= 2g (both branches)

print("\n-- A3. N_p >= 4 (lem_prep_size.step_2, 5877): K_1 = 2 gamma_1 F >= 2 --")
g1S, FS = 1 + G1, 1 + Fp
K1S = 2 * g1S * FS
cert("K_1 - 2 >= 0 for gamma_1, F >= 1", K1S - 2, [G1, Fp])
rS = 1 + R1
cert("N_p - 4 = 8 r K_1 * 2F(K_1 + 2) - 4 > 0 for r, gamma_1, F >= 1", 8 * rS * K1S * 2 * FS * (K1S + 2) - 4,
     [R1, G1, Fp], strict=True)

print("\n-- A4. r >= gamma_0 >= a(4w,delta_0) >= 2^13 w L (lem_prep_size.step_3, 5880) --")
g0v = 1 + G0
rr_g0 = 8 * (nS + gS) * 128 * nS * g0v * m_low           # r as a function of gamma_0 >= 1, m >= 2g
cert("r - gamma_0 > 0 (r = 8(n+g) 128 n gamma_0 m, m >= 2g)", rr_g0 - g0v, [np_, gp, G0, mu], strict=True)
cert("gamma_0 - a_0 > 0 (gamma_0 = 2^23 L^4 a_0^3, a_0 >= 2^13 w L)", g0S - a0_low, [wp, lp, al], strict=True)
cert("a_0 - 2^13 w L >= 0", a0_low - two**13 * wS * LS, [wp, lp, al])
cert("a_0 - 8n >= 0 (also a_0 >= 4/delta_0 = 8n)", (8 * nS + al) - 8 * nS, [np_, al])

print("\n-- A5. a(4w,delta_1) = 8r and gamma_1 = 2^32 L^4 r^3 (lem_prep_size.step_4, 5881-5884) --")
report(True if certificate(8 * (two**13 * wS * LS + t) - two**13 * wS * LS, [wp, lp, t])[0] else False,
       "8r - 2^13 w L >= 0 given r >= 2^13 w L (chain A4), so max(8r, 2^13 w L) = 8r",
       certificate(8 * (two**13 * wS * LS + t) - two**13 * wS * LS, [wp, lp, t])[1])
ident("4/delta_1 = 8r for delta_1 = 1/(2r)", 4 / (1 / (2 * r)) - 8 * r)
ident("gamma_1 = 2^23 L^4 (8r)^3 = 2^32 L^4 r^3", two**23 * L**4 * (8 * r)**3 - two**32 * L**4 * r**3)

print("\n-- A6. F = w^2 gamma_1^2 >= gamma_1 >= r (lem_prep_size.step_5, 5885) --")
g1r = two**32 * LS**4 * rS**3
cert("F - gamma_1 = w^2 gamma_1^2 - gamma_1 >= 0", wS**2 * g1r**2 - g1r, [wp, lp, R1])
cert("gamma_1 - r = 2^32 L^4 r^3 - r > 0 (r >= 1)", g1r - rS, [lp, R1], strict=True)

print("\n-- A7. eq:prep-thresholds (5531-5534) and lem_prep_size.step_6/7 (5886-5888) --")
print("   m = max(2g, w^2 gamma_0^2) = max(2g, n_*(4w,delta_0)) by A1, so m >= max(2g, n_*(4w,delta_0))"
      " (with equality); F = w^2 gamma_1^2 = n_*(4w,delta_1) by A1.")
ident("F - n_*(4w,delta_1) = 0 (F = w^2 gamma_1^2, identity A1 at a = a(4w,delta_1))",
      w**2 * gam4**2 - nst4)
NIv = 128 * nS * g0v * m_low
rv = 8 * (nS + gS) * NIv
cert("r - 8 g N_I = 8 n N_I >= 0", rv - 8 * gS * NIv, [np_, gp, G0, mu])
cert("8 g N_I - N_I >= 0", 8 * gS * NIv - NIv, [np_, gp, G0, mu])
cert("N_I - m = 128 n gamma_0 m - m > 0", NIv - m_low, [np_, gp, G0, mu], strict=True)
print("   F >= r (A6) and r >= 8 g N_I give F >= 8 g N_I >= N_I >= m.")

print("\n-- A8. eq:prep-size (5536-5538) and lem_prep_size.step_8 (5890-5896) --")
k1v = 2 + k1                                              # K_1 >= 2 (A3)
cert("2K_1 - (K_1 + 2) >= 0 for K_1 >= 2", 2 * k1v - (k1v + 2), [k1])
cert("32 r F K_1^2 - n_g Sigma = 16 r F K_1 (K_1 - 2) >= 0", 32 * rS * FS * k1v**2 - 8 * rS * k1v * 2 * FS * (k1v + 2),
     [R1, Fp, k1])
Fw = w**2 * g1**2
K1w = 2 * g1 * Fw
ident("32 r F K_1^2 = 2^7 r w^6 gamma_1^8 (K_1 = 2 gamma_1 F, F = w^2 gamma_1^2)",
      32 * r * Fw * K1w**2 - two**7 * r * w**6 * g1**8)
ident("2^7 r w^6 (2^32 L^4 r^3)^8 = 2^263 w^6 L^32 r^25", two**7 * r * w**6 * (two**32 * L**4 * r**3)**8
      - two**263 * w**6 * L**32 * r**25)
# exact N_p in (w, L, r)
g1e = two**32 * L**4 * r**3
Fe = w**2 * g1e**2
K1e = 2 * g1e * Fe
Np_exact = sp.expand(8 * r * K1e * 2 * Fe * (K1e + 2))
Np_poly = sp.Poly(Np_exact, w, L, r)
lead = two**262 * w**6 * L**32 * r**25
report(sp.expand(Np_exact - lead - two**166 * w**4 * L**20 * r**16) == 0,
       "exact: N_p = 2^262 w^6 L^32 r^25 + 2^166 w^4 L^20 r^16 (as a polynomial in w, L, r)",
       f"total degree {Np_poly.total_degree()}, leading coefficient 2^262")
cert("2^263 w^6 L^32 r^25 - N_p >= 0 for w, r >= 1, L >= 5 (slack: factor 2 in the leading term)",
     (two**263 * w**6 * L**32 * r**25 - Np_exact).subs({w: wS, L: LS, r: rS}), [wp, lp, R1])

ok_c, msg_c = certificate((two**262 * w**6 * L**32 * r**25 - Np_exact).subs({w: wS, L: LS, r: rS}), [wp, lp, R1])
report(not ok_c and Np_exact.subs({w: 1, L: 5, r: 1}) > two**262 * 5**32,
       "control rejected: the bound with 2^262 in place of 2^263 is false (N_p exceeds it by "
       "2^166 w^4 L^20 r^16), and the certificate detects it", msg_c)

print("\n-- A9. polynomial bound (lem_prep_size.step_9, 5897-5898) --")
ell = sp.symbols("ell", positive=True)
Lell = ell + 4
nn, gg, ww = sp.symbols("nn gg ww", positive=True)
A0bound = 8 * nn + two**13 * ww * Lell                     # max(x, y) <= x + y
G0bound = two**23 * Lell**4 * A0bound**3
Mbound = 2 * gg + ww**2 * G0bound**2
Rbound = 8 * (nn + gg) * 128 * nn * G0bound * Mbound
# max(x,y) <= x + y in both branches: certified via the case split max = x (y = x/(1+s)) / max = y
s_ = sp.symbols("s_", nonnegative=True)
X_, Y_ = sp.symbols("X_ Y_", nonnegative=True)
cert("x + y - max(x, y) >= 0, branch max = x", (X_ + Y_) - X_, [X_, Y_])
cert("x + y - max(x, y) >= 0, branch max = y", (X_ + Y_) - Y_, [X_, Y_])
# r is a polynomial with nonnegative coefficients in (n, g, gamma_0, m), gamma_0 in a_0, so r is
# nondecreasing in a_0 and m; hence r <= Rbound.
pr = sp.Poly(sp.expand(8 * (n + g) * 128 * n * g0 * mm), n, g, g0, mm)
pg = sp.Poly(sp.expand(two**23 * L**4 * a0**3), L, a0)
report(all(c > 0 for c in pr.coeffs()) and all(c > 0 for c in pg.coeffs()),
       "r has positive coefficients in (n, g, gamma_0, m) and gamma_0 in (L, a_0): r <= R(n,g,w,l) := "
       "1024 n (n+g) G (2g + w^2 G^2), G = 2^23 L^4 (8n + 2^13 w L)^3")
degR = sp.Poly(sp.expand(Rbound), nn, gg, ww, ell).total_degree()
report(degR == 34, "total degree of R(n,g,w,l) in (n,g,w,l) is 34", f"computed {degR}")
deg_Np = 6 + 32 + 25 * degR
print(f"[INFO] hence N_p <= 2^263 w^6 (l+4)^32 R^25, a polynomial of total degree 6 + 32 + 25*{degR} = "
      f"{deg_Np} in (n, g, w, l) (degree arithmetic only; the product is not expanded)")
deg_n = sp.Poly(sp.expand(Rbound), nn).degree()
deg_g = sp.Poly(sp.expand(Rbound), gg).degree()
print(f"[INFO] degree of R in n alone: {deg_n}, in g alone: {deg_g}")

print("\n-- A10. 'Depends on' column of tab:prep-params: each row lists exactly its direct dependencies --")
# The "Definition" column, symbolically; gamma(4w, delta) is evaluated at L = l + 4, so it brings in
# w and l.  Direct dependencies of a row: the free inputs and the earlier rows whose symbols occur in
# its definitions (its own symbols excluded).
ni, gi, wi, li = sp.symbols("n g w ell", positive=True)
s_d0, s_g0, s_m, s_NI, s_rho0, s_q0, s_r, s_d1, s_g1, s_F, s_K1, s_ng, s_Sig, s_Np = sp.symbols(
    "delta_0 gamma_0 m N_I rho_0 q_0 r delta_1 gamma_1 F K_1 n_g Sigma N_p", positive=True)
gam = sp.Function("gamma")
dep_rows = [
    ("R1", {s_d0: 1 / (2 * ni), s_g0: gam(4 * wi, li + 4, s_d0), s_m: sp.Max(2 * gi, wi**2 * s_g0**2)}),
    ("R2", {s_NI: 128 * ni * s_g0 * s_m, s_rho0: 1 / (4 * s_NI)}),
    ("R3", {s_q0: ni + gi, s_r: 8 * s_q0 * s_NI}),
    ("R4", {s_d1: 1 / (2 * s_r), s_g1: gam(4 * wi, li + 4, s_d1)}),
    ("R5", {s_F: wi**2 * s_g1**2}),
    ("R6", {s_K1: 2 * s_g1 * s_F, s_ng: 8 * s_r * s_K1, s_Sig: 2 * s_F * (s_K1 + 2), s_Np: s_ng * s_Sig}),
]
# the "Depends on" column of the revised paper (main.tex 5514-5519); "(R3)--(R5)" is R3, R4, R5
dep_column = {"R1": {"n", "g", "w", "ell"}, "R2": {"n", "R1"}, "R3": {"n", "g", "R2"},
              "R4": {"R3", "w", "ell"}, "R5": {"R4", "w"}, "R6": {"R3", "R4", "R5"}}
row_of = {s: name for name, defs in dep_rows for s in defs}
inputs = {ni: "n", gi: "g", wi: "w", li: "ell"}
for name, defs in dep_rows:
    used = set()
    for e in defs.values():
        for s in e.free_symbols:
            if s in inputs:
                used.add(inputs[s])
            elif row_of[s] != name:
                used.add(row_of[s])
    report(used == dep_column[name], f"({name}) 'Depends on' = {', '.join(sorted(dep_column[name]))}",
           f"direct dependencies of the definitions: {', '.join(sorted(used))}")
    if name == "R2":
        used_R2 = used
report(used_R2 != {"R1"}, "control: the previous column of (R2), '(R1)' only, is rejected by this check",
       "N_I = 128 n gamma_0 m uses the input n directly; the revised column lists 'n, (R1)'")

# =============================================================================================
print("\n" + "=" * 100)
print("Part B: exact evaluation of the table on a grid (first forms, Fractions)")
print("=" * 100)


def dens(w0, L, delta):
    """eq:dense-params / eq:gamma at (w0, L, delta), from the first forms."""
    a_v = max(Fraction(4) / delta, Fraction(2**11 * w0 * L))
    eps = 1 / a_v
    K = 2**9 * L**2 * a_v
    nu = eps / K
    h1 = 2**11 * w0 * L**2 / nu**2
    nstar = 16 * w0 * h1 / nu
    gamma = 32 * K / nu
    return a_v, nstar, gamma


def table(n, g, w, l):
    L = l + 4
    T = {}
    T["delta0"] = Fraction(1, 2 * n)
    T["a0"], T["nstar0"], T["gamma0"] = dens(4 * w, L, T["delta0"])
    T["m"] = max(Fraction(2 * g), w**2 * T["gamma0"]**2)
    T["N_I"] = 128 * n * T["gamma0"] * T["m"]
    T["rho0"] = 1 / (4 * T["N_I"])
    T["q0"] = Fraction(n + g)
    T["r"] = 8 * T["q0"] * T["N_I"]
    T["delta1"] = 1 / (2 * T["r"])
    T["a1"], T["nstar1"], T["gamma1"] = dens(4 * w, L, T["delta1"])
    T["F"] = w**2 * T["gamma1"]**2
    T["K1"] = 2 * T["gamma1"] * T["F"]
    T["n_g"] = 8 * T["r"] * T["K1"]
    T["Sigma"] = 2 * T["F"] * (T["K1"] + 2)
    T["N_p"] = T["n_g"] * T["Sigma"]
    return T


def isint(x):
    return x.denominator == 1


def check_point(n, g, w, l):
    L = l + 4
    T = table(n, g, w, l)
    ints = ["gamma0", "m", "N_I", "q0", "r", "gamma1", "F", "K1", "n_g", "Sigma", "N_p"]
    c = {}
    c["1/delta_0, 1/rho_0, 1/delta_1 positive integers"] = all(
        isint(1 / T[x]) and 1 / T[x] > 0 for x in ["delta0", "rho0", "delta1"])
    c["all other numbers positive integers"] = all(isint(T[x]) and T[x] > 0 for x in ints)
    c["N_p >= 4"] = T["N_p"] >= 4
    c["K_1 >= 2"] = T["K1"] >= 2
    c["identity n_*(4w,d0) = w^2 gamma0^2"] = T["nstar0"] == w**2 * T["gamma0"]**2
    c["identity n_*(4w,d1) = w^2 gamma1^2"] = T["nstar1"] == w**2 * T["gamma1"]**2
    c["m >= max(2g, n_*(4w,d0))"] = T["m"] >= max(2 * g, T["nstar0"])
    c["F = n_*(4w,d1)"] = T["F"] == T["nstar1"]
    c["F >= 8 g N_I"] = T["F"] >= 8 * g * T["N_I"]
    c["8 g N_I >= m"] = 8 * g * T["N_I"] >= T["m"]
    c["N_p <= 2^263 w^6 L^32 r^25"] = T["N_p"] <= 2**263 * w**6 * L**32 * T["r"]**25
    c["r >= gamma0 >= a0 >= 2^13 w L"] = T["r"] >= T["gamma0"] >= T["a0"] >= 2**13 * w * L
    c["a(4w,d1) = 8r"] = T["a1"] == 8 * T["r"]
    c["gamma1 = 2^32 L^4 r^3"] = T["gamma1"] == 2**32 * L**4 * T["r"]**3
    c["F >= gamma1 >= r"] = T["F"] >= T["gamma1"] >= T["r"]
    c["r = 8 q0 N_I >= 8 g N_I >= N_I >= m"] = T["r"] == 8 * T["q0"] * T["N_I"] >= 8 * g * T["N_I"] >= T["N_I"] >= T["m"]
    c["n_g Sigma <= 32 r F K1^2 = 2^7 r w^6 gamma1^8 = 2^263 w^6 L^32 r^25"] = (
        T["N_p"] <= 32 * T["r"] * T["F"] * T["K1"]**2 == 2**7 * T["r"] * w**6 * T["gamma1"]**8
        == 2**263 * w**6 * L**32 * T["r"]**25)
    c["N_p exact = 2^262 w^6 L^32 r^25 + 2^166 w^4 L^20 r^16"] = (
        T["N_p"] == 2**262 * w**6 * L**32 * T["r"]**25 + 2**166 * w**4 * L**20 * T["r"]**16)
    G = 2**23 * L**4 * (8 * n + 2**13 * w * L)**3
    Rb = 1024 * n * (n + g) * G * (2 * g + w**2 * G**2)
    c["r <= R(n,g,w,l)"] = T["r"] <= Rb
    branch = ("a0=8n" if T["a0"] == 8 * n else "a0=2^13wL") + "," + ("m=2g" if T["m"] == 2 * g else "m=w^2g0^2")
    return c, branch, T


t0 = time.time()
fails = []
branches = {}
npts = 0
for w in [1, 2, 3, 5]:
    for l in [1, 2, 3, 6]:
        L = l + 4
        sw = 2**10 * w * L                              # 8n = 2^13 w L  <=>  n = 2^10 w L
        for n in sorted({2, 3, 4, 5, 7, 16, 100, sw - 1, sw, sw + 1, 3 * sw + 1}):
            a0v = max(8 * n, 2**13 * w * L)
            g0v_ = 2**23 * L**4 * a0v**3
            gs = (w**2 * g0v_**2) // 2                  # 2g = w^2 gamma_0^2 at g = gs (even)
            for g in sorted({1, 2, 3, 7, 100, gs - 1, gs, gs + 1, 5 * gs}):
                if g < 1:
                    continue
                c, br, _ = check_point(n, g, w, l)
                branches[br] = branches.get(br, 0) + 1
                npts += 1
                for k_, v_ in c.items():
                    if not v_:
                        fails.append((n, g, w, l, k_))
report(not fails, f"all 20 claims of lem:prep-size / sec:prep-check at {npts} grid points "
       "(w in {1,2,3,5}, l in {1,2,3,6}, n around the switch 2^10 w L of a_0, g around the switch "
       "of m)", f"failures {fails[:4]}" if fails else f"branches covered: {branches}")
report(len(branches) == 4, "all four branch combinations of the two maxima were exercised", str(sorted(branches)))
# smallest inputs, printed
_, _, T = check_point(2, 1, 1, 1)
print(f"   smallest inputs n=2, g=1, w=1, l=1: gamma_0 = {T['gamma0']}, m has {T['m'].numerator.bit_length()} bits, "
      f"r has {T['r'].numerator.bit_length()} bits, N_p has {T['N_p'].numerator.bit_length()} bits")
print(f"   (grid evaluated in {time.time() - t0:.1f} s)")

print("\n" + "=" * 100)
print(f"{NCHECK[0]} checks, {len(FAILS)} FAIL")
if FAILS:
    for f_ in FAILS:
        print("  FAIL:", f_)
    sys.exit(1)
print("ALL PASS")
