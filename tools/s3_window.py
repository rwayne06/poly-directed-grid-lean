#!/usr/bin/env python3
"""Local orders without long pairs: def:s3-long-pair (lines 8991-8997), the path of an order (line 9014),
lem:s3-window and its proof (lines 9106-9134), fig:s3-window (b) (lines 9019-9104).

Model.  An interval F of clusters is given by its local orders <_i (permutations of the
labels [N]); the bijections realized by one cluster are taken to be only those given by
(OS) (lines 8866-8872), and a bijection is realized in F if it is a composite of such
cluster bijections along F, one per cluster (lem:s3-join-pairings (ii), (iii)).  Every
path of well-linked sets realizes at least these bijections, so a lemma that holds here
holds for every digraph with these local orders.

For each tested (p, w, N, |F|) with N >= 4(4p-7)(w-1) and |F| >= 4p-3, we draw local
orders for which (F, j) has no long pair: uniformly structured random ones, and
adversarial ones in which the at most 4p-8 missing edges are spread to break as many
segments as possible, in as many clusters as possible.  We check:
  - (F,j) has no long pair (the generator is checked against the definition);
  - C039: every edge of the path of <_j' between non-consecutive labels touches Lambda,
    so at most 4p-8 edges of the path of <_j are missing from the path of <_j';
  - C040-C042: there are N-2w+2 segments, each local order breaks at most (4p-8)(2w-2)
    of them, and some segment is a subpath of more than |F|/2 local orders;
  - C043: one direction occurs in at least p of them;
  - C044-C045: the token moves of the proof are (OS) moves in the selected clusters,
    and their composite is the bijection lambda_{i_e} -> lambda_{o_e};
  - the conclusion of lem:s3-window, independently of the proof: for the labels found,
    every required bijection is realized in F, by exhaustive reachability over all
    composites of (OS) moves along F (for the smaller cases).
"""
import itertools
import random
import sys

SEED = 99173
rng = random.Random(SEED)
FAILS = []
COUNTS = {}


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def tally(key, ok):
    c = COUNTS.setdefault(key, [0, 0])
    c[0 if ok else 1] += 1


def path_edges(order):
    return {frozenset((order[c], order[c + 1])) for c in range(len(order) - 1)}


def has_long_pair(orders, j, p, N):
    posj = {x: c + 1 for c, x in enumerate(orders[j])}
    for o in orders:
        for c in range(N - 1):
            a, b = sorted((posj[o[c]], posj[o[c + 1]]))
            if p - 1 <= a <= b - 2 <= N - p:
                return True
    return False


def gen_order(N, p, lab_at, rng, adversarial_cuts=None):
    """A local order without long pair w.r.t. <_j (lab_at[c] = label at position c of <_j)."""
    Lam = list(range(1, p - 1)) + list(range(N - p + 3, N + 1))
    mid_lo, mid_hi = p - 1, N - p + 2
    nruns_max = len(Lam) + 1
    if adversarial_cuts is not None:
        cuts = sorted(adversarial_cuts)[:nruns_max - 1]
    else:
        t = rng.randint(1, nruns_max)
        cuts = sorted(rng.sample(range(mid_lo, mid_hi), min(t - 1, mid_hi - mid_lo)))
    bounds = [mid_lo] + [c + 1 for c in cuts] + [mid_hi + 1]
    runs = []
    for a, b in zip(bounds, bounds[1:]):
        if a < b:
            r = list(range(a, b))
            if rng.random() < 0.5:
                r.reverse()
            runs.append(r)
    rng.shuffle(runs)
    lam = Lam[:]
    rng.shuffle(lam)
    # place runs into the len(lam)+1 gaps of lam, at most one run per gap
    gaps = rng.sample(range(len(lam) + 1), len(runs))
    seq = []
    gi = {g: r for g, r in zip(gaps, runs)}
    for g in range(len(lam) + 1):
        if g in gi:
            seq += gi[g]
        if g < len(lam):
            seq.append(lam[g])
    return [lab_at[c] for c in seq]


def is_move(psi, pos):
    moved = [x for x in psi if psi[x] != x]
    if not moved:
        return True
    if len(moved) > 1:
        return False
    x0 = moved[0]
    y0 = psi[x0]
    if pos[x0] > pos[y0]:
        return False
    return all(pos[x] < pos[x0] or pos[x] > pos[y0] for x in psi if x != x0)


def reachable(orders, src):
    """All label tuples reachable from the tuple src by composites of (OS) moves along the clusters."""
    states = {tuple(src)}
    for o in orders:
        pos = {x: c for c, x in enumerate(o)}
        N = len(o)
        new = set(states)
        for st in states:
            occ = set(st)
            for t, x0 in enumerate(st):
                c = pos[x0] + 1
                # forward targets until the next token in this local order
                while c < N and o[c] not in occ:
                    ns = list(st)
                    ns[t] = o[c]
                    new.add(tuple(ns))
                    c += 1
        states = new
    return states


def proof_construction(orders, j, p, w, N, lab_at):
    """Steps of the proof; returns (lambdas, clusters j_1..j_p) and step flags."""
    posj = {lab_at[c]: c for c in range(1, N + 1)}
    Lam = set(range(1, p - 1)) | set(range(N - p + 3, N + 1))
    flags = {}
    jpath = {frozenset((lab_at[c], lab_at[c + 1])) for c in range(1, N)}
    ok39 = True
    for o in orders:
        noncons = [e for e in path_edges(o) if abs(posj[min(e, key=lambda x: posj[x])] -
                                                   posj[max(e, key=lambda x: posj[x])]) != 1]
        ok39 &= all(any(posj[x] in Lam for x in e) for e in noncons)
        ok39 &= len(noncons) <= 4 * p - 8
        ok39 &= len(jpath - path_edges(o)) <= 4 * p - 8
    flags["C039"] = ok39
    nseg = N - 2 * w + 2
    segs = [list(range(c, c + 2 * w - 1)) for c in range(1, nseg + 1)]
    flags["C040"] = nseg >= (8 * p - 15) * (2 * w - 2) >= 1 and len(segs) == nseg
    # which segments are subpaths of each local order (consecutive, either direction)
    good = []
    ok41 = True
    for o in orders:
        pos = {x: c for c, x in enumerate(o)}
        gs = set()
        for si, sg in enumerate(segs):
            labs = [lab_at[c] for c in sg]
            ps = [pos[x] for x in labs]
            if all(ps[t + 1] - ps[t] == 1 for t in range(len(ps) - 1)) or \
                    all(ps[t + 1] - ps[t] == -1 for t in range(len(ps) - 1)):
                gs.add(si)
        ok41 &= nseg - len(gs) <= (4 * p - 8) * (2 * w - 2) < nseg / 2
        good.append(gs)
    flags["C041"] = ok41
    cnt = [sum(1 for gs in good if si in gs) for si in range(nseg)]
    best = max(range(nseg), key=lambda si: cnt[si])
    flags["C042"] = 2 * cnt[best] > len(orders) and cnt[best] >= 2 * p - 1
    labs = [lab_at[c] for c in segs[best]]
    fwd, bwd = [], []
    for idx, o in enumerate(orders):
        if best in good[idx]:
            pos = {x: c for c, x in enumerate(o)}
            (fwd if pos[labs[0]] < pos[labs[-1]] else bwd).append(idx)
    if len(fwd) >= p:
        lams, cl = labs, fwd[:p]
    else:
        lams, cl = list(reversed(labs)), bwd[:p]
    flags["C043"] = len(cl) == p
    return lams, cl, flags


def check_instance(orders, j, p, w, N, lab_at, independent):
    lams, cl, flags = proof_construction(orders, j, p, w, N, lab_at)
    for key, ok in flags.items():
        tally(key, ok)
    if len(cl) < p:
        return
    # C044-C045: the moves of the proof
    ok44 = True
    for r in range(0, p + 1):
        for I in itertools.combinations(range(1, w + 1), r):
            for O in itertools.combinations(range(w, 2 * w), r):
                cur = {lams[i - 1]: lams[i - 1] for i in I}  # source label -> current label
                state = {lams[i - 1] for i in I}
                for step, e in enumerate(range(r, 0, -1)):
                    o = orders[cl[step]]
                    pos = {x: c for c, x in enumerate(o)}
                    x0 = lams[I[e - 1] - 1]
                    y0 = lams[O[e - 1] - 1]
                    psi = {x: x for x in state}
                    psi[x0] = y0
                    ok44 &= is_move(psi, pos) and (y0 == x0 or y0 not in state)
                    state = (state - {x0}) | {y0}
                    for src in cur:
                        if cur[src] == x0:
                            cur[src] = y0
                ok44 &= all(cur[lams[I[e] - 1]] == lams[O[e] - 1] for e in range(r))
                # the selected clusters are increasing along F (moves follow the order of F)
                ok44 &= cl == sorted(cl)
    tally("C044-C045 proof moves are (OS) moves in j_1 < ... < j_p and compose to lambda_i -> lambda_o", ok44)
    if independent:
        ok = True
        for r in range(1, p + 1):
            for I in itertools.combinations(range(1, w + 1), r):
                reach = reachable(orders, [lams[i - 1] for i in I])
                for O in itertools.combinations(range(w, 2 * w), r):
                    ok &= tuple(lams[o - 1] for o in O) in reach
        tally("lem:s3-window conclusion by exhaustive reachability over all composites of (OS) moves", ok)


def adversarial_cuts(N, p, w, k, rng):
    """Cut positions (run boundaries) that break many segments: spread cuts at spacing ~ 2w-1."""
    lo, hi = p - 1, N - p + 2
    ncut = 2 * (p - 2)
    step = max(1, (hi - lo) // (ncut + 1))
    base = [lo + step * (t + 1) for t in range(ncut)]
    shift = (k * 7) % max(1, step)
    return [min(hi - 1, max(lo, b + shift - step // 2)) for b in base]


def greedy_orders(N, p, w, Fsize, j, lab_at, rng):
    """Adversary: each new local order puts its run boundaries (cuts) inside the segments that are
    currently intact in the largest number of local orders."""
    lo, hi = p - 1, N - p + 2
    nseg = N - 2 * w + 2
    count = [0] * (nseg + 1)  # count[c] for segment starting at position c
    orders = []
    for i in range(Fsize):
        if i == j:
            o = [lab_at[c] for c in range(1, N + 1)]
        else:
            cuts = []
            for _ in range(2 * (p - 2)):
                # a cut between positions x and x+1 breaks segments c with c <= x < c + 2w - 2
                best = None
                for x in range(lo, hi):
                    if x in cuts:
                        continue
                    val = sum(count[c] for c in range(max(1, x - 2 * w + 3), min(nseg, x) + 1)
                              if not any(c <= y < c + 2 * w - 2 for y in cuts))
                    if best is None or val > best[0] or (val == best[0] and rng.random() < 0.3):
                        best = (val, x)
                if best is not None:
                    cuts.append(best[1])
            o = gen_order(N, p, lab_at, rng, cuts)
        orders.append(o)
        pos = {x: c for c, x in enumerate(o)}
        for c in range(1, nseg + 1):
            ps = [pos[lab_at[t]] for t in range(c, c + 2 * w - 1)]
            if all(ps[t + 1] - ps[t] == 1 for t in range(len(ps) - 1)) or \
                    all(ps[t + 1] - ps[t] == -1 for t in range(len(ps) - 1)):
                count[c] += 1
    return orders


def main():
    print("lem:s3-window in the (OS) model (seed %d)" % SEED)
    # fig:s3-window (b)
    N, p, w = 16, 4, 4
    lab_at = [None] + list(range(1, 17))
    oj = list(range(1, 17))
    ojp = list(range(3, 13)) + [2, 1, 16, 13, 14, 15]
    Lam = {1, 2, 15, 16}
    pe = path_edges(ojp)
    je = path_edges(oj)
    cons = [e for e in pe if max(e) - min(e) == 1]
    noncons = [e for e in pe if max(e) - min(e) != 1]
    missing = je - pe
    seg = list(range(5, 12))
    pos = {x: c for c, x in enumerate(ojp)}
    okb = len(cons) == 12 and len(noncons) == 3 and all(e & Lam for e in noncons) and \
        sorted(sorted(e) for e in missing) == [[2, 3], [12, 13], [15, 16]] and 4 * p - 8 == 8 and \
        all(pos[seg[t + 1]] - pos[seg[t]] == 1 for t in range(6)) and not has_long_pair([oj, ojp], 0, p, N) and \
        Lam == set(range(1, p - 1)) | set(range(N - p + 3, N + 1)) and len(seg) == 2 * w - 1
    report("fig:s3-window (b): path of <_j' = 3..12,2,1,16,13,14,15 has 12 edges of the path of <_j and 3 "
           "others, each touching Lambda={1,2,15,16}; missing edges {2,3},{12,13},{15,16} (<= 4p-8 = 8); "
           "5..11 consecutive in <_j'; no long pair", okb)
    # (a) the long pair 6,9 is consecutive in another sample order: 8,12,6,9,4 restricted
    report("fig:s3-window (a): 6 and 9 form a long pair (p-1 <= 6 <= 9-2 <= N-p)", 3 <= 6 <= 7 <= 12)

    cases = [
        # (p, w, N, |F|, trials, independent check)
        (2, 2, 4, 5, 600, True), (2, 2, 5, 6, 300, True), (2, 3, 8, 5, 400, True), (2, 4, 12, 5, 300, True),
        (2, 5, 16, 7, 150, True),
        (3, 3, 40, 9, 120, True), (3, 3, 41, 10, 30, True), (3, 4, 60, 9, 30, False),
        (4, 4, 108, 13, 15, False),
        (5, 5, 208, 17, 6, False),
    ]
    for (p, w, N, Fsize, trials, indep) in cases:
        assert N >= 4 * (4 * p - 7) * (w - 1) and Fsize >= 4 * p - 3 and w >= p >= 2
        okgen = True
        for t in range(trials):
            labs = list(range(1, N + 1))
            rng.shuffle(labs)
            lab_at = [None] + labs
            j = rng.randrange(Fsize)
            mode = t % 3
            orders = []
            if mode == 2:
                orders = greedy_orders(N, p, w, Fsize, j, lab_at, rng)
            else:
                for i in range(Fsize):
                    if i == j:
                        orders.append(labs[:])
                    else:
                        cuts = adversarial_cuts(N, p, w, i + t, rng) if mode == 1 else None
                        orders.append(gen_order(N, p, lab_at, rng, cuts))
            okgen &= not has_long_pair(orders, j, p, N) and all(sorted(o) == list(range(1, N + 1)) for o in orders)
            check_instance(orders, j, p, w, N, lab_at, indep and (p == 2 or t < 12))
        report("generator: (F,j) has no long pair, local orders are permutations (p=%d, w=%d, N=%d, |F|=%d, %d "
               "instances)" % (p, w, N, Fsize, trials), okgen)
    print()
    for key, (good, bad) in COUNTS.items():
        report(key, bad == 0, "%d instances, %d failures" % (good + bad, bad))
    # every local order without long pair is produced by the run construction: exhaustive check for small N
    okall = True
    for (N, p) in [(6, 3), (7, 3), (8, 3), (8, 4)]:
        lab_at = [None] + list(range(1, N + 1))
        Lam = set(range(1, p - 1)) | set(range(N - p + 3, N + 1))
        for o in itertools.permutations(range(1, N + 1)):
            if has_long_pair([list(range(1, N + 1)), list(o)], 0, p, N):
                continue
            # structure: removing Lambda leaves maximal runs of consecutive labels, at most |Lambda|+1 runs
            rest = [x for x in o if x not in Lam]
            runs = 1
            for a, b in zip(rest, rest[1:]):
                if abs(a - b) != 1:
                    runs += 1
            ne = sum(1 for e in path_edges(list(o)) if max(e) - min(e) != 1)
            okall &= runs <= len(Lam) + 1 and ne <= 2 * len(Lam)
    report("structure of orders without long pair (all permutations, N<=8): middle labels form <= |Lambda|+1 runs, "
           "<= 2|Lambda| non-consecutive edges", okall)
    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        sys.exit(1)
    print("RESULT: all checks PASS")


if __name__ == "__main__":
    main()
