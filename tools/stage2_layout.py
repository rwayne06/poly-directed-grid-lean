#!/usr/bin/env python3
"""Layout, good windows and slices of Section 12 (Stage 2) of main.tex, on small analogues.

The statements tested here are combinatorial statements about integer intervals and about nested
families of vertex sets, in which the parameters (ell, h_0, b, s, P, r, m_1) enter only through the
relations that the paper imposes on them.  They are therefore tested on small values of these
parameters, chosen with the paper's relations b = 4r + 4m_1 and s = (2r+1) ell + 4 where the proofs use
them (the actual values of Section 12 are far too large to enumerate, and are not needed).

Part A  def:layout (7388-7400) and the text after it (7402-7418): stretches, spacers, windows,
        blocks, bands, unused indices; sec_stage2_slab.layout_cover, windows_disjoint,
        window_vs_spacer (7402-7404); eq:stage2-layout (7407-7412); eq:stage2-bands (7414-7417) and
        its tightness; bands_spaced (7418).  Exhaustive over small parameters, plus symbolic identities
        for general parameters.
Part B  lem:good-windows (7496-7506), its first step (7501-7502), good_window_sides (7493),
        lem:ordered-middle (iii) (7573-7575): random and adversarial nested families of sets Bef(Omega^(t))
        that have (S1) and (S2) of def:slice (7138-7145) at indices m_t in J_t with m_t <= max J_t - 2.
Part C  lem:locate-cut (7183-7197), index part: every-other selection and separation (exhaustive).
Part D  lem:slice-or-cycle (7199-7368), index part: the construction of the proof on abstract chains of
        nested sets of copies (Bef and X as in def:cuts, 4198-4208) whose members have the property
        proved in lem:locate-cut.  Checks q', the choice of i, both cases, the interval Y, the splice,
        its properties (7315-7351), and the nesting of the slices (7353-7369).
        Also the monotonicity remark after def:slice (7150-7151).

Deterministic (fixed seeds); exits with status 1 if any check fails.
"""

import itertools
import random
import sys

import sympy as sp

RESULTS = []


def report(ok, cid, lines, what, detail=""):
    RESULTS.append(ok)
    tag = "PASS" if ok else "FAIL"
    msg = f"[{tag}] {cid} (main.tex {lines}): {what}"
    if detail:
        msg += f"  -- {detail}"
    print(msg)


# =============================================================================================
# Part A: the layout
# =============================================================================================

def make_layout(ell, h0, b, s, P):
    """def:layout: intervals are pairs (lo, hi) of integers, inclusive."""
    L = ell + 1
    g = h0 * L
    bg = b * g
    T = [(t * (bg + s) + 1, t * (bg + s) + bg) for t in range(P + 2)]
    J = [(t * (bg + s) + bg + 1, (t + 1) * (bg + s)) for t in range(P + 1)]
    windows = []      # windows[t][j] = (lo, hi)
    bands = []        # bands[t][j][p] = (lo, hi), p = 0..h0-1 (the (p+1)-th band)
    unused = []       # unused[t][j][p] = index
    for t in range(P + 2):
        wt, bt, ut = [], [], []
        for j in range(b):
            lo = T[t][0] + j * g
            wt.append((lo, lo + g - 1))
            bj, uj = [], []
            for p in range(h0):
                blo = lo + p * L
                bj.append((blo, blo + ell - 1))
                uj.append(blo + L - 1)
            bt.append(bj)
            ut.append(uj)
        windows.append(wt)
        bands.append(bt)
        unused.append(ut)
    return dict(L=L, g=g, bg=bg, T=T, J=J, windows=windows, bands=bands, unused=unused,
                end=(P + 2) * bg + (P + 1) * s)


def rng_set(iv):
    return set(range(iv[0], iv[1] + 1))


def part_a():
    print("\n--- Part A: def:layout and the facts stated after it ---")
    n_layouts = 0
    bad = {k: [] for k in ("cover", "stretch_windows", "disjoint", "below_above", "blocks", "bands", "bands_tight",
                           "spaced", "spacer_start", "eq_layout")}
    for ell in (2, 3, 4, 5):
        for h0 in (1, 2, 3, 4):
            for b in (1, 2, 3):
                for s in range(1, 8):
                    for P in (0, 1, 2, 3):
                        lay = make_layout(ell, h0, b, s, P)
                        n_layouts += 1
                        key = (ell, h0, b, s, P)
                        L, g, bg = lay["L"], lay["g"], lay["bg"]
                        # layout_cover: T_0, J_0, ..., T_P, J_P, T_{P+1} consecutive from 1
                        seq = []
                        for t in range(P + 1):
                            seq += [lay["T"][t], lay["J"][t]]
                        seq.append(lay["T"][P + 1])
                        cur = 1
                        ok = True
                        for k, iv in enumerate(seq):
                            size = bg if k % 2 == 0 else s
                            if iv[0] != cur or iv[1] - iv[0] + 1 != size:
                                ok = False
                            cur = iv[1] + 1
                        if not ok or cur - 1 != lay["end"]:
                            bad["cover"].append(key)
                        # each stretch is partitioned consecutively into b windows of g indices
                        for t in range(P + 2):
                            ws = lay["windows"][t]
                            if ws[0][0] != lay["T"][t][0] or ws[-1][1] != lay["T"][t][1] or any(
                                    ws[j][1] + 1 != ws[j + 1][0] for j in range(b - 1)) or any(
                                    hi - lo + 1 != g for lo, hi in ws):
                                bad["stretch_windows"].append(key)
                        # windows pairwise disjoint
                        allw = [iv for t in range(P + 2) for iv in lay["windows"][t]]
                        seen = set()
                        for iv in allw:
                            st = rng_set(iv)
                            if seen & st:
                                bad["disjoint"].append(key)
                            seen |= st
                        # below / above: window of T_{t'} below J_t iff t' <= t, above iff t' >= t+1
                        for t in range(P + 1):
                            Jt = lay["J"][t]
                            for tp in range(P + 2):
                                for (lo, hi) in lay["windows"][tp]:
                                    below = hi < Jt[0]
                                    above = lo > Jt[1]
                                    if below != (tp <= t) or above != (tp >= t + 1):
                                        bad["below_above"].append(key)
                        # blocks: h0 blocks of L indices; band = first ell, unused = last index
                        for t in range(P + 2):
                            for j in range(b):
                                lo, hi = lay["windows"][t][j]
                                cover = []
                                for p in range(h0):
                                    blo, bhi = lay["bands"][t][j][p]
                                    u = lay["unused"][t][j][p]
                                    cover += list(range(blo, bhi + 1)) + [u]
                                    if bhi - blo + 1 != ell or u != bhi + 1:
                                        bad["blocks"].append(key)
                                if cover != list(range(lo, hi + 1)):
                                    bad["blocks"].append(key)
                                # eq:stage2-bands: f(u) <= f(v) - 2 for u in band p, v in band p' > p
                                for p in range(h0):
                                    for pp in range(p + 1, h0):
                                        if not lay["bands"][t][j][p][1] <= lay["bands"][t][j][pp][0] - 2:
                                            bad["bands"].append(key)
                                    if p + 1 < h0 and lay["bands"][t][j][p][1] != lay["bands"][t][j][p + 1][0] - 2:
                                        bad["bands_tight"].append(key)
                        # bands_spaced: one vertex index from each of distinct bands of one window
                        if h0 <= 3 and ell <= 3 and b == 1 and s <= 2 and P <= 1:
                            t = P  # some window
                            bl = lay["bands"][t][0]
                            for k in range(1, h0 + 1):
                                for sub in itertools.combinations(range(h0), k):
                                    for choice in itertools.product(*[range(bl[p][0], bl[p][1] + 1) for p in sub]):
                                        if any(abs(a1 - a2) < 2 for a1, a2 in itertools.combinations(choice, 2)):
                                            bad["spaced"].append(key)
                        # every spacer starts at or after bg + 1
                        if any(Jt[0] < bg + 1 for Jt in lay["J"]):
                            bad["spacer_start"].append(key)
                        # eq:stage2-layout at the boundary: l' = end + 1 (smallest l' with end < l') and
                        # the largest r with bg >= 2r
                        lprime = lay["end"] + 1
                        r = bg // 2
                        okl = True
                        for t in range(P + 2):
                            for j in range(b):
                                for (blo, bhi) in lay["bands"][t][j]:
                                    if not (1 <= blo and bhi <= lprime - 1 and bhi - blo + 1 == ell):
                                        okl = False
                        for Jt in lay["J"]:
                            if not (2 * r <= Jt[0] and Jt[1] <= lprime - 1 and Jt[1] - Jt[0] + 1 == s):
                                okl = False
                        if not okl:
                            bad["eq_layout"].append(key)
    names = {
        "cover": ("sec_stage2_slab.layout_cover", "7402", "P+2 stretches of bg and P+1 spacers of s indices cover [1,(P+2)bg+(P+1)s]"),
        "stretch_windows": ("def_layout", "7398", "each stretch is partitioned consecutively into b windows of g = h_0 L indices"),
        "disjoint": ("sec_stage2_slab.windows_disjoint", "7403", "the windows are pairwise disjoint"),
        "below_above": ("sec_stage2_slab.window_vs_spacer", "7404", "a window of T_t' lies below J_t iff t' <= t, above iff t' >= t+1"),
        "blocks": ("def_layout", "7389-7391", "a window = h_0 blocks of L; band = first ell indices, unused = last index"),
        "bands": ("eq_stage2_bands", "7414-7417", "u in band p, v in band p' > p of one window: f(u) <= f(v) - 2"),
        "bands_tight": ("eq_stage2_bands", "7417", "the gap 2 is attained for consecutive bands (the bound is exact)"),
        "spaced": ("sec_stage2_slab.bands_spaced", "7418", "vertices in pairwise distinct bands of one window form a spaced set"),
        "spacer_start": ("sec_stage2_slab.layout_bounds", "7405", "every spacer starts at or after index bg + 1"),
        "eq_layout": ("eq_stage2_layout", "7407-7412",
                      "with (P+2)bg+(P+1)s < l' and bg >= 2r (boundary values): bands in [1,l'-1], spacers in [2r,l'-1]"),
    }
    for k, (cid, lines, what) in names.items():
        report(not bad[k], cid, lines, what + f" [{n_layouts} layouts, ell<=5, h_0<=4, b<=3, s<=7, P<=3]",
               "all hold" if not bad[k] else f"counterexamples (ell,h_0,b,s,P): {bad[k][:5]}")

    # symbolic identities for general parameters
    ell, h0, b, s, t, j, p, pp = sp.symbols("ell h0 b s t j p pp", integer=True, positive=True)
    L = ell + 1
    g = h0 * L
    bg = b * g
    Tlo = t * (bg + s) + 1
    Thi = t * (bg + s) + bg
    Jlo = t * (bg + s) + bg + 1
    Jhi = (t + 1) * (bg + s)
    Tlo_next = (t + 1) * (bg + s) + 1
    wlo = Tlo + (j - 1) * g          # j-th window, j = 1..b
    whi = Tlo + j * g - 1
    band_lo = wlo + (p - 1) * L       # p-th band, p = 1..h0
    band_hi = band_lo + ell - 1
    unused_ix = wlo + p * L - 1
    band2_lo = wlo + (pp - 1) * L
    checks = [
        ("def_layout", "7395-7397", "max T_t + 1 = min J_t", Thi + 1 - Jlo),
        ("def_layout", "7395-7397", "max J_t + 1 = min T_{t+1}", Jhi + 1 - Tlo_next),
        ("def_layout", "7398", "the b-th window ends at max T_t", whi.subs(j, b) - Thi),
        ("def_layout", "7391", "the unused index of block p is the index after band p", unused_ix - (band_hi + 1)),
        ("def_layout", "7390", "the h_0-th block ends at the end of the window", (wlo + h0 * L - 1) - whi.subs(j, j)),
        ("sec_stage2_slab.layout_cover", "7402", "max T_{P+1} = (P+2)bg + (P+1)s",
         Thi.subs(t, sp.Symbol("P") + 1) - ((sp.Symbol("P") + 2) * bg + (sp.Symbol("P") + 1) * s)),
    ]
    for cid, lines, what, expr in checks:
        e = sp.expand(expr)
        # the h_0-th block check: replace the window end by its expression in h0 (g = h0 L)
        report(e == 0, cid, lines, what + " (general parameters, symbolic)", "exact identity" if e == 0 else f"difference {e}")
    gap = sp.expand(band2_lo - band_hi)
    gap_min = sp.expand(gap.subs(pp, p + 1))
    ok = gap_min == 2 and sp.expand(gap - gap_min) == sp.expand((pp - p - 1) * L)
    report(ok, "eq_stage2_bands", "7414-7417",
           "min(band p') - max(band p) = (p'-p) L - ell + 1 >= 2 for p' >= p+1 (general parameters, symbolic)",
           f"gap = {sp.factor(gap)}; at p' = p+1: {gap_min}")


# =============================================================================================
# Bef sets, slice conditions
# =============================================================================================

def s1_count(bef, ncl, m):
    """number of clusters S_i with i <= m that contain a vertex of Bef (vertices are (i, k))."""
    return sum(1 for i in range(0, min(m, ncl - 1) + 1) if any((i, k) in bef for k in (0, 1)))


def s2_count(bef, ncl, m):
    """number of clusters S_i with i >= m+3 that contain a vertex outside Bef."""
    return sum(1 for i in range(max(m + 3, 0), ncl) if any((i, k) not in bef for k in (0, 1)))


def has_s1(bef, ncl, m, r):
    return s1_count(bef, ncl, m) <= 2 * r


def has_s2(bef, ncl, m, r):
    return s2_count(bef, ncl, m) <= 2 * r


# =============================================================================================
# Part B: lem:good-windows and lem:ordered-middle (iii)
# =============================================================================================

def part_b():
    print("\n--- Part B: lem:good-windows, good windows on the expected sides, lem:ordered-middle (iii) ---")
    rnd = random.Random(20261221)
    # first step of the proof: windows of a stretch are entirely <= m_t or entirely >= m_t + 3
    bad_step = []
    for ell in (2, 3):
        for h0 in (1, 2):
            for b in (1, 2, 3):
                for s in (3, 4, 5, 6):
                    for P in (1, 2):
                        lay = make_layout(ell, h0, b, s, P)
                        for t in range(P + 1):
                            Jt = lay["J"][t]
                            for m in range(Jt[0], Jt[1] - 2 + 1):
                                for tp in (t, t + 1):
                                    for (lo, hi) in lay["windows"][tp]:
                                        if not (hi <= m or lo >= m + 3):
                                            bad_step.append((ell, h0, b, s, P, t, m))
    report(not bad_step, "lem_good_windows.step_sides", "7501-7502",
           "for m_t in J_t with m_t <= max J_t - 2, each window of an adjacent stretch is entirely <= m_t or >= m_t+3",
           "all hold (exhaustive over small layouts and all admissible m_t)" if not bad_step else f"{bad_step[:5]}")
    # negative control: with m_t = max J_t - 1 the step can fail (so the condition m_t <= max J_t - 2 matters)
    lay = make_layout(2, 1, 1, 4, 1)
    Jt = lay["J"][0]
    m = Jt[1] - 1
    fails = any(not (hi <= m or lo >= m + 3) for (lo, hi) in lay["windows"][1])
    report(fails, "lem_good_windows.step_sides (control)", "7476",
           "control: m_t = max J_t - 1 would violate the step, so the condition m_t <= max J_t - 2 is used", f"J_0 = {Jt}, m = {m}")

    n_inst = 0
    worst = {}
    bad_lemma, bad_sides, bad_om = [], [], []
    tight_mid, tight_end = 0, 0
    for r in (1, 2):
        for m1 in (1, 2):
            b = 4 * r + 4 * m1
            for ell in (2, 3):
                for h0 in (1, 2):
                    s = (2 * r + 1) * ell + 4
                    for P in (1, 2, 3):
                        lay = make_layout(ell, h0, b, s, P)
                        for trial in range(30):
                            adversarial = trial % 2 == 0
                            lprime = lay["end"] + 1 + rnd.randint(0, 3)
                            ncl = lprime + 1          # clusters S_0, ..., S_{l'}
                            ms = [rnd.randint(Jt[0], Jt[1] - 2) for Jt in lay["J"]]
                            # level of a vertex: largest t with the vertex in Bef(Omega^(t)), -1 if none;
                            # Bef(Omega^(t)) = {v : level(v) >= t} is then nested decreasing in t.
                            level = {}
                            for i in range(ncl):
                                nat = max([t for t in range(P + 1) if ms[t] < i], default=-1)
                                for k in (0, 1):
                                    lv = nat
                                    # clusters m_t+1, m_t+2 are free (no condition at m_t)
                                    for t in range(P + 1):
                                        if i in (ms[t] + 1, ms[t] + 2) and rnd.random() < 0.5:
                                            lv = t - 1
                                    level[(i, k)] = lv

                            def befs():
                                return [{v for v, lv in level.items() if lv >= t} for t in range(P + 1)]

                            def ok_slices(bs):
                                return all(has_s1(bs[t], ncl, ms[t], r) and has_s2(bs[t], ncl, ms[t], r)
                                           for t in range(P + 1))

                            # exceptions: for each slice t, up to 2r (S1) clusters of T_t meeting Bef(Omega^(t)) and
                            # up to 2r (S2) clusters of T_{t+1} not contained in it; adversarially in distinct windows
                            for t in range(P + 1):
                                for kind in ("S1", "S2"):
                                    tp = t if kind == "S1" else t + 1
                                    wins = list(range(b))
                                    rnd.shuffle(wins)
                                    nexc = 2 * r if adversarial else rnd.randint(0, 2 * r)
                                    for jj in wins[:nexc]:
                                        lo, hi = lay["windows"][tp][jj]
                                        i = rnd.randint(lo, hi)
                                        verts = [(i, 0), (i, 1)] if rnd.random() < 0.5 else [(i, rnd.randint(0, 1))]
                                        old = {v: level[v] for v in verts}
                                        for v in verts:
                                            level[v] = t if kind == "S1" else t - 1
                                        if not ok_slices(befs()):
                                            level.update(old)
                            # random noise anywhere, kept only if all slices keep (S1) and (S2)
                            for _ in range(rnd.randint(0, 6)):
                                v = (rnd.randint(0, ncl - 1), rnd.randint(0, 1))
                                old = level[v]
                                level[v] = rnd.randint(-1, P)
                                if not ok_slices(befs()):
                                    level[v] = old
                            bs = befs()
                            if not ok_slices(bs):
                                bad_lemma.append(("generator", r, m1, ell, h0, P))
                                continue
                            n_inst += 1
                            # good windows (def:good-window)
                            for j in range(P + 2):
                                ngood = 0
                                for (lo, hi) in lay["windows"][j]:
                                    W = {(i, k) for i in range(lo, hi + 1) for k in (0, 1)}
                                    good = True
                                    if j >= 1 and not W <= bs[j - 1]:
                                        good = False
                                    if j <= P and W & bs[j]:
                                        good = False
                                    if good:
                                        ngood += 1
                                        # good_window_sides: inside Bef(Omega^(t)) for spacers below, outside for above
                                        for t in range(P + 1):
                                            if t < j and not W <= bs[t]:
                                                bad_sides.append((r, m1, ell, h0, P, j, t))
                                            if t >= j and W & bs[t]:
                                                bad_sides.append((r, m1, ell, h0, P, j, t))
                                        # lem:ordered-middle (iii)
                                        slab = bs[0] - bs[P]
                                        if 1 <= j <= P and not W <= slab:
                                            bad_om.append((r, m1, ell, h0, P, j, "middle"))
                                        if j == 0 and W & bs[0]:
                                            bad_om.append((r, m1, ell, h0, P, j, "W_0"))
                                        if j == P + 1 and not W <= bs[P]:
                                            bad_om.append((r, m1, ell, h0, P, j, "W_circ"))
                                if ngood < b - 4 * r:
                                    bad_lemma.append((r, m1, ell, h0, P, j, ngood))
                                key = "middle" if 1 <= j <= P else "end"
                                worst[key] = min(worst.get(key, 10**9), ngood - (b - 4 * r))
                                if key == "middle" and ngood == b - 4 * r:
                                    tight_mid += 1
                                if key == "end" and ngood == b - 2 * r:
                                    tight_end += 1
    report(not bad_lemma, "lem_good_windows", "7496-7506",
           f"every stretch has at least b - 4r = 4m_1 good windows [{n_inst} instances, r,m_1 in {{1,2}}, b = 4r+4m_1]",
           ("all hold; min over instances of (#good - 4m_1): middle stretches "
            f"{worst.get('middle')}, end stretches {worst.get('end')}; bound attained exactly in {tight_mid} middle stretches "
            f"(end stretches reach b - 2r in {tight_end} cases)") if not bad_lemma else f"counterexamples: {bad_lemma[:5]}")
    report(not bad_sides, "sec_stage2_slab.good_window_sides", "7493",
           "a good window lies in Bef(Omega^(t)) for every spacer J_t below it and outside it for every spacer above it",
           "all hold" if not bad_sides else f"{bad_sides[:5]}")
    report(not bad_om, "lem_ordered_middle.om_slab", "7573-7575",
           "good windows of middle stretches lie in Slab; W_0 misses Bef(Omega*); W_circ lies in Bef(Omega_circ)",
           "all hold" if not bad_om else f"{bad_om[:5]}")


# =============================================================================================
# Part C: lem:locate-cut, index part
# =============================================================================================

def part_c():
    print("\n--- Part C: lem:locate-cut, every-other selection (exhaustive) ---")
    bad = []
    ncases = 0
    for r in (1, 2, 3):
        for m in range(2 * r - 1, 2 * r + 4):
            lowpool = range(0, m + 2)              # indices <= m+1
            highpool = range(m + 3, m + 3 + 2 * r + 3)   # indices >= m+3 (a finite window is enough)
            for low in itertools.combinations(lowpool, 2 * r + 1):
                U = sorted(low)[0::2]
                if len(U) != r + 1 or any(U[k + 1] - U[k] < 2 for k in range(len(U) - 1)):
                    bad.append(("U", r, m, low))
                for high in itertools.combinations(highpool, 2 * r + 1):
                    ncases += 1
                    Up = sorted(high)[0::2]
                    if len(Up) != r + 1 or any(Up[k + 1] - Up[k] < 2 for k in range(len(Up) - 1)):
                        bad.append(("U'", r, m, high))
                    if not max(U) <= min(Up) - 2:
                        bad.append(("sep", r, m, low, high))
    report(not bad, "lem_locate_cut.step_choose", "7190-7192",
           "2r+1 distinct indices <= m+1 (>= m+3): every other one gives a spaced set of size r+1; f(x) <= f(y)-2",
           f"{ncases} pairs of index sets, r <= 3: all hold" if not bad else f"{bad[:5]}")
    # control: with indices >= m+2 instead of >= m+3 the separation can fail
    fails = not (m + 1 <= (m + 2) - 2)
    report(fails, "lem_locate_cut.step_route (control)", "7143,7191",
           "control: if (S2) counted clusters from m+2 on, a vertex at m+1 and one at m+2 would violate f(x) <= f(y)-2")


# =============================================================================================
# Part D: lem:slice-or-cycle, the construction on abstract chains
# =============================================================================================

def bef_of(omega):
    return {v for (v, c) in omega if c == "+"}


def x_of(omega, verts):
    return {v for v in verts if (v, "-") in omega and (v, "+") not in omega}


def locate_cut_property(bef, ncl, r):
    """conclusion of lem:locate-cut for all m: not (S1) at m+1 implies (S2) at m."""
    for m in range(-3, ncl + 1):
        if not has_s1(bef, ncl, m + 1, r) and not has_s2(bef, ncl, m, r):
            return False
    return True


def part_d():
    print("\n--- Part D: lem:slice-or-cycle on abstract chains of nested sets ---")
    rnd = random.Random(424242)
    # remark after def:slice: (S1) at m implies (S1) at m' <= m; (S2) at m implies (S2) at m' >= m
    bad_mono = []
    for _ in range(3000):
        ncl = rnd.randint(3, 25)
        r = rnd.randint(1, 3)
        bef = {(i, k) for i in range(ncl) for k in (0, 1) if rnd.random() < rnd.random()}
        for m in range(-2, ncl + 2):
            if has_s1(bef, ncl, m, r) and not all(has_s1(bef, ncl, mp, r) for mp in range(-3, m + 1)):
                bad_mono.append(("S1", ncl, r, m))
            if has_s2(bef, ncl, m, r) and not all(has_s2(bef, ncl, mp, r) for mp in range(m, ncl + 3)):
                bad_mono.append(("S2", ncl, r, m))
    report(not bad_mono, "def_slice.monotone", "7150-7151",
           "(S1) at m gives (S1) at every m' <= m, and (S2) at m gives (S2) at every m' >= m [3000 random sets]",
           "all hold" if not bad_mono else f"{bad_mono[:5]}")

    stats = dict(chains=0, rejected=0, intervals=0, case1=0, case2=0, multiY=0)
    trans = {}
    bad = {k: [] for k in ("ends", "i", "case1", "case2_S2", "Y", "splice_sandwich", "splice_X", "splice_slice",
                           "m_range", "nesting", "i_monotone", "sandwich_t")}
    for trial in range(4000):
        r = rnd.choice((1, 1, 2))
        ell = rnd.choice((2, 2, 3))
        s = (2 * r + 1) * ell + 4
        d = rnd.choice((0, 1, 2, 3))
        # intervals J_0 < ... < J_d of s integers inside [2r, l'-1]
        starts = []
        cur = 2 * r + rnd.randint(0, 3)
        for t in range(d + 1):
            starts.append(cur)
            cur += s + rnd.randint(0, 4)
        lprime = cur + rnd.randint(0, 3)
        Js = [(st, st + s - 1) for st in starts]
        assert Js[-1][1] <= lprime - 1 and Js[0][0] >= 2 * r
        ncl = lprime + 1
        verts = [(i, k) for i in range(ncl) for k in (0, 1)]
        copies = [(v, c) for v in verts for c in ("-", "+")]
        # a chain of nested sets: each copy enters at a time; a front moving from high to low indices,
        # with noise; the + copy never enters before the - copy
        # front positions phi_1 > ... > phi_M = 0: the cut Omega_j contains (up to noise) the copies of the
        # vertices of index >= phi_j.  Few cuts give large jumps of the front, which produce the splice case.
        if rnd.random() < 0.5:
            M = rnd.randint(1, 4)
        else:
            M = rnd.randint(3, 2 * ncl)
        phis = sorted(rnd.sample(range(1, ncl + M), M - 1), reverse=True) + [0]
        noise = rnd.choice((0.0, 0.0, 0.02, 0.05, 0.15, 0.3))
        jitter = rnd.choice((0.0, 0.0, 0.1, 0.3))
        xdelay = rnd.choice((0.0, 0.05, 0.2, 0.5))
        enter = {}
        for (i, k) in verts:
            base = 1 + min(j for j in range(M) if phis[j] <= i)
            if rnd.random() < noise:
                base = rnd.randint(1, M)
            if rnd.random() < jitter:
                base += rnd.choice((-1, 1))
            tm = min(M, max(1, base))
            enter[((i, k), "-")] = tm
            # the + copy may enter later than the - copy (the vertex is then in X for a while)
            enter[((i, k), "+")] = min(M, tm + (rnd.choice((1, 2)) if rnd.random() < xdelay else 0))
        chain = [frozenset(c for c in copies if enter[c] <= i) for i in range(M + 1)]
        assert chain[0] == frozenset() and chain[M] == frozenset(copies)
        befs = [bef_of(om) for om in chain]
        if not all(locate_cut_property(bf, ncl, r) for bf in befs):
            stats["rejected"] += 1
            continue
        stats["chains"] += 1
        slices, its, ms, kinds = [], [], [], []
        for (qlo, qhi) in Js:
            stats["intervals"] += 1
            q, qp = qlo, qhi - 2
            if not (qp == q + (2 * r + 1) * ell + 1 and qp >= 2 * r and has_s1(befs[0], ncl, qp, r)
                    and not has_s1(befs[M], ncl, qp, r)):
                bad["ends"].append((trial, q))
                continue
            i = min(ii for ii in range(M + 1) if not has_s1(befs[ii], ncl, qp, r))
            if i < 1:
                bad["i"].append((trial, q))
                continue
            if has_s1(befs[i], ncl, q, r):
                stats["case1"] += 1
                m = max(mm for mm in range(q, qp + 1) if has_s1(befs[i], ncl, mm, r))
                if not (m < qp and not has_s1(befs[i], ncl, m + 1, r) and has_s2(befs[i], ncl, m, r)):
                    bad["case1"].append((trial, q, m))
                slc = chain[i]
                kinds.append("cut")
            else:
                stats["case2"] += 1
                if not has_s2(befs[i], ncl, q - 1, r):
                    bad["case2_S2"].append((trial, q))
                # partition [q+2, q'] into 2r+1 intervals of ell indices
                parts = [(q + 2 + k * ell, q + 2 + (k + 1) * ell - 1) for k in range(2 * r + 1)]
                assert parts[-1][1] == qp
                goodY = [Y for Y in parts if all((ii, kk) in befs[i] for ii in range(Y[0], Y[1] + 1) for kk in (0, 1))]
                if not goodY:
                    bad["Y"].append((trial, q))
                    continue
                if len(goodY) > 1:
                    stats["multiY"] += 1
                Y = rnd.choice(goodY)
                m = Y[1]
                if not (1 <= Y[0] and Y[1] <= lprime - 1 and qlo <= m <= qhi - 2 and Y[1] - Y[0] + 1 == ell):
                    bad["Y"].append((trial, q, Y))
                Hm = {(v, c) for (v, c) in copies if v[0] > m}
                slc = frozenset(chain[i - 1] | (chain[i] & Hm))
                if not (chain[i - 1] <= slc <= chain[i]):
                    bad["splice_sandwich"].append((trial, q))
                if not x_of(slc, verts) <= x_of(chain[i - 1], verts) | x_of(chain[i], verts):
                    bad["splice_X"].append((trial, q))
                bs = bef_of(slc)
                if not (has_s1(bs, ncl, m, r) and has_s2(bs, ncl, m, r)):
                    bad["splice_slice"].append((trial, q, m))
                kinds.append("splice")
            if not (qlo <= m <= qhi - 2):
                bad["m_range"].append((trial, q, m))
            if not (chain[i - 1] <= slc <= chain[i]):
                bad["sandwich_t"].append((trial, q))
            slices.append(slc)
            its.append(i)
            ms.append(m)
        if len(slices) == len(Js):
            if any(its[t] < its[t + 1] for t in range(len(its) - 1)):
                bad["i_monotone"].append((trial, its))
            if any(not slices[t + 1] <= slices[t] for t in range(len(slices) - 1)):
                bad["nesting"].append((trial, its, ms, kinds))
            for t in range(len(slices) - 1):
                if its[t] > its[t + 1]:
                    key = "i_t > i_t+1"
                else:
                    key = f"i_t = i_t+1, {kinds[t]}/{kinds[t + 1]}"
                trans[key] = trans.get(key, 0) + 1
    print(f"    {stats['chains']} chains accepted ({stats['rejected']} generated chains rejected because a member lacks the"
          f" property of lem:locate-cut); {stats['intervals']} intervals; case (S1 at q) {stats['case1']},"
          f" splice case {stats['case2']} (several admissible Y in {stats['multiY']})")
    names = {
        "ends": ("lem_slice_or_cycle.step_q", "7206-7209",
                 "q' = q+(2r+1)ell+1 >= 2r; the empty cut has (S1) at q' and the full cut fails it"),
        "i": ("lem_slice_or_cycle.step_q", "7209", "the first index i failing (S1) at q' satisfies i >= 1"),
        "case1": ("lem_slice_or_cycle.step_case1", "7211-7214",
                  "case 1: the largest m in [q,q'] with (S1) has m < q', fails (S1) at m+1, has (S2) at m"),
        "case2_S2": ("lem_slice_or_cycle.step_case2_Y", "7217", "case 2: Omega_i has (S2) at q-1"),
        "Y": ("lem_slice_or_cycle.step_case2_Y", "7218-7223",
              "one of the 2r+1 intervals of ell indices of [q+2,q'] lies in Bef(Omega_i); Y in [1,l'-1], m in J, m <= max J - 2"),
        "splice_sandwich": ("lem_slice_or_cycle.step_splice_def", "7321-7324", "Omega_{i-1} <= Omega^m <= Omega_i"),
        "splice_X": ("lem_slice_or_cycle.step_splice_slice", "7328-7330", "X(Omega^m) <= X(Omega_{i-1}) u X(Omega_i)"),
        "splice_slice": ("lem_slice_or_cycle.step_splice_slice", "7332-7334", "the splice has (S1) and (S2) at m"),
        "m_range": ("lem_slice_or_cycle", "7201", "m_t in J_t and m_t <= max J_t - 2"),
        "sandwich_t": ("lem_slice_or_cycle.step_nesting", "7356", "Omega_{i_t - 1} <= Omega^(t) <= Omega_{i_t}"),
        "i_monotone": ("lem_slice_or_cycle.step_nesting", "7357", "i_t is non-increasing in t"),
        "nesting": ("lem_slice_or_cycle.step_nesting", "7358-7369", "Omega^(0) >= Omega^(1) >= ... >= Omega^(d)"),
    }
    for k, (cid, lines, what) in names.items():
        report(not bad[k], cid, lines, what, "all hold" if not bad[k] else f"{len(bad[k])} failures, e.g. {bad[k][:3]}")
    print(f"    consecutive pairs of slices by the case of the nesting proof: {dict(sorted(trans.items()))}")
    # with i_t = i_{t+1} = i, Omega_i fails (S1) at max J_t - 2 < min J_{t+1}, so the slice for J_{t+1} is
    # always a splice (7364-7365): the pairs cut/cut and splice/cut cannot occur with i_t = i_{t+1}.
    report(all(trans.get(k, 0) > 0 for k in ("i_t > i_t+1", "i_t = i_t+1, cut/splice", "i_t = i_t+1, splice/splice"))
           and trans.get("i_t = i_t+1, splice/cut", 0) == 0 and trans.get("i_t = i_t+1, cut/cut", 0) == 0,
           "lem_slice_or_cycle.step_nesting (coverage)", "7358-7369",
           "the cases i_t > i_t+1, and i_t = i_t+1 with Omega^(t) = Omega_i or a splice, all occur; with i_t = i_t+1 the slice"
           " for J_t+1 is always a splice",
           f"{dict(sorted(trans.items()))}")
    report(stats["case1"] > 0 and stats["case2"] > 0 and stats["multiY"] > 0, "lem_slice_or_cycle (coverage)", "7211-7224",
           "both cases of the proof and several admissible Y occur in the sample",
           f"case 1: {stats['case1']}, case 2: {stats['case2']}, several Y: {stats['multiY']}")


if __name__ == "__main__":
    print("=" * 100)
    print("Section 12: layout, good windows, slices (small analogues of the parameters)")
    print("=" * 100)
    part_a()
    part_b()
    part_c()
    part_d()
    print("\n" + "=" * 100)
    n_fail = RESULTS.count(False)
    print(f"SUMMARY: {len(RESULTS)} checks, {len(RESULTS) - n_fail} PASS, {n_fail} FAIL")
    sys.exit(1 if n_fail else 0)
