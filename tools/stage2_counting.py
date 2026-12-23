#!/usr/bin/env python3
"""Counting steps in the proofs of thm:hole, clm:stage2-step1 and thm:closing (Section 12 of main.tex).

The steps tested here are pigeonhole and double-counting arguments whose parameters enter only
through the relations that the paper imposes on them (n_1 = 4 w_0 h_0, |Z*| = n_1, 4 m_1 sweeps per
stretch, P = 4 K_2 stretches, delta = 1/(4 n_1), w_0 = 3w walks of congestion 3).  They are tested at the
level of incidence structures, on small values of the parameters, both extremally (exact optima by
dynamic programming over multisets, which uses no counting argument of the paper) and on random and
adversarial instances.

Part A  Sweeps (7656-7669): the sweep exists, exactly one family reaches h_0 paths at its last vertex,
        the other family is met fewer than h_0 times.
Part B  The selection in the proof of thm:hole (7701-7714): majority type of sweeps (4m_1 -> 2m_1),
        majority type of stretches (4K_2 -> 2K_2), the 4h_0 groups of w_0 paths, "fewer than 2h_0
        groups meet more than m_1 kept sweeps", "more than 2h_0 groups are avoided by at least m_1 kept
        sweeps", the double counting giving a group Z avoided in more than K_2 stretches, and the m_1 h_0
        pairs per web window (7829).  Extremal versions of the two counting claims (exact optima).
Part C  clm:stage2-step1 (7920-7931): the case distinction between a hole and the dense case.
Part D  lem:close-congestion (6947-6950), used in the proof of thm:closing (7989-7993): 3w walks of
        vertex congestion at most 3 between disjoint sets of starts and ends contain w disjoint paths;
        the bound w is attained.

Deterministic (fixed seeds); exits with status 1 if any check fails.
"""

import itertools
import random
import sys

import networkx as nx

RESULTS = []


def report(ok, cid, lines, what, detail=""):
    RESULTS.append(ok)
    tag = "PASS" if ok else "FAIL"
    msg = f"[{tag}] {cid} (main.tex {lines}): {what}"
    if detail:
        msg += f"  -- {detail}"
    print(msg)


# =============================================================================================
# Part A: sweeps
# =============================================================================================

def sweep(seq, h0):
    """seq: list of labels along Q_W, each None, ('L', i) or ('R', j) (a vertex lies on at most one
    path of the two families).  Returns (end position, family reaching h0, #L met, #R met) or None."""
    metL, metR = set(), set()
    for pos, lab in enumerate(seq):
        if lab is not None:
            (metL if lab[0] == "L" else metR).add(lab[1])
        if len(metL) >= h0 or len(metR) >= h0:
            fam = "L" if len(metL) >= h0 else "R"
            both = len(metL) >= h0 and len(metR) >= h0
            return pos, fam, len(metL), len(metR), both
    return None


def part_a():
    print("\n--- Part A: sweeps (thm:hole, 7656-7669) ---")
    rnd = random.Random(7)
    bad = []
    n = 0
    types = {"L": 0, "R": 0}
    for _ in range(20000):
        h0 = rnd.randint(1, 5)
        nL = rnd.randint(h0, 3 * h0 + 2)
        nR = rnd.randint(0, 3 * h0 + 2)
        # Q_W passes through u_p on F_p^+ (p = 1..h0) in this order, with arbitrary other vertices between
        seq = []
        for p in range(h0):
            for _ in range(rnd.randint(0, 4)):
                x = rnd.random()
                if x < 0.4:
                    seq.append(("R", rnd.randrange(nR)) if nR else None)
                elif x < 0.7:
                    seq.append(("L", rnd.randrange(nL)))
                else:
                    seq.append(None)
            seq.append(("L", p))
        for _ in range(rnd.randint(0, 5)):
            seq.append(("R", rnd.randrange(nR)) if nR and rnd.random() < 0.5 else None)
        n += 1
        res = sweep(seq, h0)
        if res is None:
            bad.append(("no end", h0, seq))
            continue
        pos, fam, a, b_, both = res
        types[fam] += 1
        other = b_ if fam == "L" else a
        if both or other >= h0 or (a if fam == "L" else b_) != h0:
            bad.append((h0, seq))
    report(not bad, "thm_hole.sweep", "7660-7663",
           "the sweep ends at the first vertex where one family has h_0 paths; exactly h_0 of that family, < h_0 of the other",
           f"{n} random paths Q_W, h_0 <= 5; forward type {types['L']}, row type {types['R']}: all hold" if not bad
           else f"{bad[:2]}")


# =============================================================================================
# Part B: the selection in the proof of thm:hole
# =============================================================================================

def max_groups_meeting_many(m1, h0):
    """Exact maximum, over all incidence structures between 2m_1 sweeps and 4h_0 groups in which every
    sweep meets at most h_0 - 1 groups, of the number of groups met by at least m_1 + 1 sweeps.

    Dynamic programming over the groups; the state is the multiset of the remaining capacities of the
    sweeps (a sweep has capacity h_0 - 1 at the start).  A group may be met by any set of sweeps of
    positive remaining capacity; by symmetry only the number taken from each capacity class matters.
    This uses no counting argument of the paper."""
    from functools import lru_cache
    S, G = 2 * m1, 4 * h0

    @lru_cache(maxsize=None)
    def best(g, caps):
        if g == 0:
            return 0
        classes = sorted(set(c for c in caps if c >= 1))
        counts = [caps.count(c) for c in classes]
        res = 0
        for take in itertools.product(*[range(k + 1) for k in counts]):
            new = list(caps)
            for c, t in zip(classes, take):
                for _ in range(t):
                    new.remove(c)
                    new.append(c - 1)
            k = sum(take)
            val = (1 if k >= m1 + 1 else 0) + best(g - 1, tuple(sorted(new)))
            res = max(res, val)
        return res

    return best(G, tuple([h0 - 1] * S))


def min_max_group_frequency(K2, h0):
    """Exact minimum, over all families of 2K_2 sets, each of at least 2h_0 + 1 of the 4h_0 groups, of the
    largest number of sets that contain one group.

    For each z, dynamic programming over the sets decides whether all frequencies can stay <= z; the
    state is the multiset of the frequencies.  A set of more than 2h_0 + 1 groups contains one of exactly
    2h_0 + 1 groups, whose frequencies are not larger, so sets of exactly 2h_0 + 1 groups suffice.
    This uses no counting argument of the paper."""
    from functools import lru_cache
    G, need = 4 * h0, 2 * h0 + 1

    def feasible(z):
        @lru_cache(maxsize=None)
        def ok(k, freqs):
            if k == 0:
                return True
            classes = sorted(set(f for f in freqs if f < z))
            counts = [freqs.count(f) for f in classes]
            for take in itertools.product(*[range(c + 1) for c in counts]):
                if sum(take) != need:
                    continue
                new = list(freqs)
                for f, t in zip(classes, take):
                    for _ in range(t):
                        new.remove(f)
                        new.append(f + 1)
                if ok(k - 1, tuple(sorted(new))):
                    return True
            return False
        return ok(2 * K2, tuple([0] * G))

    z = 0
    while not feasible(z):
        z += 1
    return z


def part_b():
    print("\n--- Part B: the selection of stretches, sweeps and the group Z (thm:hole, 7701-7714, 7829) ---")
    # extremal versions of the two counting claims
    bad1, rows1 = [], []
    for m1 in range(1, 6):
        for h0 in range(1, 6):
            val = max_groups_meeting_many(m1, h0)
            rows1.append((m1, h0, val))
            if not val < 2 * h0:
                bad1.append((m1, h0, val))
    report(not bad1, "thm_hole.groups", "7708-7710",
           "extremal: 2m_1 sweeps meeting <= h_0-1 groups each: fewer than 2h_0 of the 4h_0 groups meet > m_1 of them",
           "exact maximum (dynamic programming) < 2h_0 for all 1 <= m_1, h_0 <= 5; e.g. (m_1,h_0,max) = "
           + ", ".join(str(t) for t in rows1 if t[0] in (1, 5) and t[1] in (1, 5)) if not bad1 else f"{bad1}")
    bad2, rows2 = [], []
    for K2 in range(1, 6):
        for h0 in range(1, 5):
            val = min_max_group_frequency(K2, h0)
            rows2.append((K2, h0, val))
            if not val >= K2 + 1:
                bad2.append((K2, h0, val))
    report(not bad2, "thm_hole.groups", "7712",
           "extremal: 2K_2 sets of >= 2h_0+1 of the 4h_0 groups: some group lies in more than K_2 of them",
           "exact minimum (dynamic programming) of the largest frequency is >= K_2+1 for all 1 <= K_2 <= 5, 1 <= h_0 <= 4; e.g. (K_2,h_0,min) = "
           + ", ".join(str(t) for t in rows2 if t[1] in (1, 4) and t[0] in (1, 5)) if not bad2 else f"{bad2}")

    # end-to-end selection on random and adversarial incidence structures
    rnd = random.Random(99)
    bad = {k: [] for k in ("sweep_major", "stretch_major", "kept_counts", "groups_many", "groups_avoided", "Z", "keep",
                           "pairs")}
    n = 0
    for trial in range(1500):
        w0 = rnd.choice((1, 2, 3, 6))
        h0 = rnd.randint(1, 4)
        m1 = rnd.randint(1, 4)
        K2 = rnd.randint(1, 4)
        n1 = 4 * w0 * h0
        P = 4 * K2
        adversarial = trial % 3 == 0
        stretches = []
        for t in range(P):
            sws = []
            stype_bias = rnd.random()
            for _ in range(4 * m1):
                typ = "F" if rnd.random() < stype_bias else "R"
                # a forward-type sweep meets exactly h0 paths of L and < h0 paths of R_2^-, and vice versa
                own = rnd.sample(range(n1), h0)
                k = h0 - 1 if adversarial else rnd.randint(0, h0 - 1)
                if adversarial:
                    # spread the meetings of the other family over few groups, to make many groups "met often"
                    pool = list(range(min(n1, (2 * h0) * w0)))
                    oth = rnd.sample(pool, min(k, len(pool)))
                else:
                    oth = rnd.sample(range(n1), k)
                if typ == "F":
                    sws.append(dict(type="F", L=set(own), R=set(oth)))
                else:
                    sws.append(dict(type="R", L=set(oth), R=set(own)))
            stretches.append(sws)
        n += 1
        # (1) in each stretch, keep 2m1 sweeps of a majority type
        kept = []
        for sws in stretches:
            cF = sum(1 for s in sws if s["type"] == "F")
            typ = "F" if cF >= 2 * m1 else "R"
            same = [s for s in sws if s["type"] == typ]
            if len(same) < 2 * m1:
                bad["sweep_major"].append(trial)
                continue
            kept.append((typ, rnd.sample(same, 2 * m1)))
        # (2) keep 2K2 stretches of a common type
        cF = sum(1 for typ, _ in kept if typ == "F")
        ctype = "F" if cF >= 2 * K2 else "R"
        same = [k for k in kept if k[0] == ctype]
        if len(same) < 2 * K2:
            bad["stretch_major"].append(trial)
            continue
        keptS = [k[1] for k in rnd.sample(same, 2 * K2)]
        Lp, Zs = ("L", "R") if ctype == "F" else ("R", "L")
        for sws in keptS:
            for s in sws:
                if len(s[Lp]) != h0 or len(s[Zs]) >= h0:
                    bad["kept_counts"].append(trial)
        # (3) partition Z* into 4h0 groups of w0 paths
        perm = list(range(n1))
        rnd.shuffle(perm)
        groups = [set(perm[g * w0:(g + 1) * w0]) for g in range(4 * h0)]
        assert sum(len(g) for g in groups) == n1
        avoided_in = [[] for _ in range(4 * h0)]
        for k, sws in enumerate(keptS):
            meetcount = [sum(1 for s in sws if s[Zs] & groups[g]) for g in range(4 * h0)]
            many = sum(1 for c in meetcount if c > m1)
            if not many < 2 * h0:
                bad["groups_many"].append((trial, many))
            avoided = [g for g in range(4 * h0) if 2 * m1 - meetcount[g] >= m1]
            if not len(avoided) > 2 * h0:
                bad["groups_avoided"].append((trial, len(avoided)))
            for g in avoided:
                avoided_in[g].append(k)
        # (4) a group avoided in more than K2 kept stretches
        best = max(range(4 * h0), key=lambda g: len(avoided_in[g]))
        if not len(avoided_in[best]) > K2:
            bad["Z"].append((trial, len(avoided_in[best]), K2))
            continue
        # (5) keep K2 of these stretches and m1 sweeps avoiding Z in each; m1 h0 pairs per web window
        Z = groups[best]
        for k in avoided_in[best][:K2]:
            av = [s for s in keptS[k] if not (s[Zs] & Z)]
            if len(av) < m1:
                bad["keep"].append(trial)
            Qk = av[:m1]
            if sum(len(s[Lp]) for s in Qk) != m1 * h0:
                bad["pairs"].append(trial)
    names = {
        "sweep_major": ("thm_hole", "7702-7703", "each stretch has 2m_1 sweeps of one type among its 4m_1"),
        "stretch_major": ("thm_hole", "7704", "2K_2 of the 4K_2 middle stretches have the same type"),
        "kept_counts": ("thm_hole", "7706", "kept sweeps meet h_0 paths of L' and fewer than h_0 paths of Z*"),
        "groups_many": ("thm_hole.groups", "7708-7710", "in each kept stretch fewer than 2h_0 groups meet more than m_1 kept sweeps"),
        "groups_avoided": ("thm_hole.groups", "7711", "in each kept stretch more than 2h_0 groups are avoided by >= m_1 kept sweeps"),
        "Z": ("thm_hole.groups", "7712", "some group Z is avoided in this way in more than K_2 kept stretches"),
        "keep": ("thm_hole.groups", "7713", "K_2 such stretches with m_1 sweeps avoiding Z each can be kept"),
        "pairs": ("thm_hole.prune", "7829", "each web window has exactly m_1 h_0 pairs of a crosser and a line it meets"),
    }
    for k, (cid, lines, what) in names.items():
        report(not bad[k], cid, lines, what + f" [{n} random/adversarial instances, w_0 in {{1,2,3,6}}, h_0,m_1,K_2 <= 4]",
               "all hold" if not bad[k] else f"{len(bad[k])} failures, e.g. {bad[k][:3]}")


# =============================================================================================
# Part C: clm:stage2-step1
# =============================================================================================

def part_c():
    print("\n--- Part C: clm:stage2-step1, the case distinction (7920-7931) ---")
    rnd = random.Random(5)
    bad = []
    cases = {"hole": 0, "dense": 0}
    n = 0
    for trial in range(20000):
        n1 = rnd.randint(1, 4)
        nstar = rnd.randint(1, 6)
        C = nstar + n1 + 1                    # |C| > r - (...) >= n_* + n_1, the smallest admissible value
        V = rnd.randint(2 * n1, 2 * n1 + 12)  # |V| >= gamma r >= 2 n_1
        thr = V / (4 * n1)                     # delta |V| with delta = 1/(4 n_1)
        # each good row meets a set of paths of V; degrees around the threshold, adversarially
        nbrs = []
        for _ in range(C):
            if rnd.random() < 0.5:
                dmax = max(0, -(-V // (4 * n1)) - 1)   # largest degree < delta|V|
                d = rnd.randint(0, dmax) if rnd.random() < 0.5 else dmax
            else:
                d = rnd.randint(int(-(-V // (4 * n1))), V)
            d = min(d, V)
            if d < thr:
                pool = list(range(min(V, rnd.randint(d, V))))  # possibly concentrated
                nb = set(rnd.sample(pool, d)) if d <= len(pool) else set(rnd.sample(range(V), d))
            else:
                nb = set(rnd.sample(range(V), d))
            nbrs.append(nb)
        n += 1
        few = [i for i in range(C) if len(nbrs[i]) < thr]
        if len(few) >= n1:
            cases["hole"] += 1
            for sub in itertools.islice(itertools.combinations(few, n1), 50):
                U = set().union(*(nbrs[i] for i in sub))
                if not (len(U) < V / 4 and V - len(U) >= n1):
                    bad.append(("hole", n1, V, [len(nbrs[i]) for i in sub], len(U)))
        else:
            cases["dense"] += 1
            many = [i for i in range(C) if len(nbrs[i]) >= thr]
            if len(many) < nstar:
                bad.append(("dense-count", n1, nstar, len(many)))
            T = many[:nstar]
            pairs = sum(len(nbrs[i]) for i in T)
            if pairs * 4 * n1 < len(T) * V:     # pairs >= delta |T| |V|
                bad.append(("dense-pairs", n1, nstar, pairs))
    report(not bad, "clm_stage2_step1", "7926-7938",
           "either n_1 good rows meet < delta|V| paths each (they meet < |V|/4 paths, >= n_1 paths of V avoid them), "
           "or n_* good rows meet >= delta|V| each (>= delta|T||V| meeting pairs)",
           f"{n} random incidence structures with |C| = n_*+n_1+1, |V| >= 2n_1; cases hole {cases['hole']}, dense {cases['dense']}"
           if not bad else f"{bad[:3]}")


# =============================================================================================
# Part D: lem:close-congestion
# =============================================================================================

def max_disjoint_paths(walks, starts, ends):
    """maximum number of vertex-disjoint starts-ends paths in the union of the walks (vertex splitting)."""
    G = nx.DiGraph()
    for wk in walks:
        for v in wk:
            G.add_edge(("in", v), ("out", v), capacity=1)
        for u, v in zip(wk, wk[1:]):
            if u != v:
                G.add_edge(("out", u), ("in", v), capacity=1)
    for v in starts:
        G.add_edge("SRC", ("in", v), capacity=1)
    for v in ends:
        G.add_edge(("out", v), "SNK", capacity=1)
    return nx.maximum_flow_value(G, "SRC", "SNK")


def part_d():
    print("\n--- Part D: lem:close-congestion (6947-6950) and the return walks of thm:closing (7989-7993) ---")
    rnd = random.Random(11)
    bad = []
    tight = 0
    n = 0
    for trial in range(3000):
        w = rnd.randint(1, 4)
        k = 3 * w                               # w_0 = 3w walks
        starts = [("s", j) for j in range(k)]
        ends = [("t", j) for j in range(k)]
        perm = list(range(k))
        rnd.shuffle(perm)
        inner_pool = [("v", j) for j in range(rnd.randint(1, 3 * k))]
        load = {v: 0 for v in inner_pool}
        hubs = []
        if trial % 2 == 0:
            # adversarial: w hubs, each traversed by 3 walks (a separator of size w)
            hubs = [("h", j) for j in range(w)]
            for hb in hubs:
                load[hb] = 0
        walks = []
        for j in range(k):
            wk = [starts[j]]
            if hubs:
                hb = hubs[j // 3]
                mid = [hb]
            else:
                mid = []
            for _ in range(rnd.randint(0, 6)):
                cand = [v for v in inner_pool if load[v] < 3 or v in mid]
                if not cand:
                    break
                v = rnd.choice(cand)
                mid.insert(rnd.randint(0, len(mid)), v)
            # walks may repeat vertices; congestion counts walks, not visits
            for v in set(mid):
                load[v] = load.get(v, 0) + 1
            wk += mid + [ends[perm[j]]]
            walks.append(wk)
        if max(load.values(), default=0) > 3:
            # discard instances that exceed the congestion bound (the generator may overshoot through repeats)
            continue
        n += 1
        f = max_disjoint_paths(walks, starts, ends)
        if f < w:
            bad.append((w, walks))
        if hubs and f == w:
            tight += 1
    report(not bad, "lem_close_congestion", "6947-6950",
           "3w walks of vertex congestion <= 3 from distinct starts to distinct ends contain w disjoint start-end paths",
           f"{n} random instances, w <= 4: all hold; the bound w is attained in {tight} adversarial instances" if not bad
           else f"{len(bad)} failures, e.g. {bad[:1]}")
    report(tight > 0, "lem_close_congestion (tightness)", "6949-6950",
           "with w hubs each traversed by 3 walks, the maximum is exactly w (the count 3w/3 = w cannot be improved)",
           f"{tight} instances")


if __name__ == "__main__":
    print("=" * 100)
    print("Section 12: counting steps of thm:hole, clm:stage2-step1 and the closing walks")
    print("=" * 100)
    part_a()
    part_b()
    part_c()
    part_d()
    print("\n" + "=" * 100)
    n_fail = RESULTS.count(False)
    print(f"SUMMARY: {len(RESULTS)} checks, {len(RESULTS) - n_fail} PASS, {n_fail} FAIL")
    sys.exit(1 if n_fail else 0)
