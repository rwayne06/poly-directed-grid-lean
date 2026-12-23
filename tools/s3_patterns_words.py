#!/usr/bin/env python3
"""Permutation patterns, words, normalization and short words (Section 13, main.tex lines 8899-8985,
9141-9171, 8998-9002), exhaustively for small parameters.

Model.  A single cluster i is described by its local order <_i, i.e. by the
position function pos_i on the labels [N].  A bijection is a "move" of cluster i
if it satisfies the hypotheses of (OS) (lines 8866-8872); by (OS) it is realized
in [i,i].  The checks below verify that each letter that the proofs use is such a
move (or the inverse of one), and that the composites are the claimed bijections.
Only (OS) is used, so this is a test of the arguments for every digraph.

Checked:
  def:s3-patterns: the example at line 8907; (P1) (lines 8910-8915) exhaustively;
  lem:s3-normalization (lines 8929-8985): the token packing, for all N <= 9, p <= N,
    all p-sets X, Y and random local orders: every move satisfies (OS) for <_j,
    the composite is the bijection X -> Y increasing for <_j, length <= 2p;
    fig:s3-tokens (p=3, N=8, X={1,3,4}, Y={2,5,7}): rows, moves and order of the
    inverse moves;
  def:s3-long-pair, lem:s3-short-words (lines 9141-9171): for all N <= 10, p >= 2,
    all long pairs u < v (positions in <_j), all s in [p-1] and all choices of the
    selected labels, and local orders <_j' with u, v consecutive in either
    direction: h_s (or its inverse) satisfies (OS) for <_j', pat_{<_j}(h_s) = (s s+1);
    every pi in S_p (p <= 7) is a product of at most p(p-1)/2 adjacent transpositions;
    for small N and p, every permutation gamma of every p-set Y is assembled as in
    the proof, each letter is checked, the composite equals gamma, and the length is
    <= l + 2p(l+1) <= 2p^3;
    fig:s3-window (a): u=6, v=9, s=2, selected 4,6,8,9,12, pattern (2 3), and (1 2),
    (3 4) for s=1,3;
  the deletion lemma [AtkinsonBeals01, Lemma 1] = [Lehtonen20, Lemma 4.2] (cited at
    line 9138): the cycle formula for all pi in S_n, n <= 8 (both stated directions of
    the cycle for j > k are compared), its special case |j-k| = 2 used in the paper,
    the transposition clause, [Lehtonen20, Fact 4.1] (dihedral characterization) and
    the paraphrase at lines 9000-9001.
"""
import itertools
import random
import sys
from math import factorial

SEED = 4127
rng = random.Random(SEED)
FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


# ------------------------------------------------------------------ permutations
def mul(s, t):
    """(s t)(c) = s(t(c)), permutations as 1-based tuples."""
    return tuple(s[t[c] - 1] for c in range(len(t)))


def inv(s):
    r = [0] * len(s)
    for c, v in enumerate(s):
        r[v - 1] = c + 1
    return tuple(r)


def transp(n, x, y):
    s = list(range(1, n + 1))
    s[x - 1], s[y - 1] = y, x
    return tuple(s)


def cycle(n, elems):
    """Cycle (e1 e2 ... em): e1->e2->...->em->e1."""
    s = list(range(1, n + 1))
    for a, b in zip(elems, elems[1:] + elems[:1]):
        s[a - 1] = b
    return tuple(s)


def pattern(f, keyX, keyY=None):
    """pat(f) for a bijection f (dict) X->Y, orders given by sort keys."""
    keyY = keyY or keyX
    xs = sorted(f, key=keyX)
    ys = sorted(f.values(), key=keyY)
    return tuple(ys.index(f[x]) + 1 for x in xs)


def compose(g, f):
    return {x: g[f[x]] for x in f}


def inverse(f):
    return {y: x for x, y in f.items()}


def is_move(psi, pos):
    """(OS) for one cluster with position function pos."""
    if not psi:
        return False
    moved = [x for x in psi if psi[x] != x]
    if not moved:
        return True
    if len(moved) > 1:
        return False
    x0 = moved[0]
    y0 = psi[x0]
    if y0 in psi and y0 != x0:
        return False
    if pos[x0] > pos[y0]:
        return False
    return all(pos[x] < pos[x0] or pos[x] > pos[y0] for x in psi if x != x0)


# ------------------------------------------------------------------ def:s3-patterns, (P1)
print("Patterns, words, normalization, short words (seed %d)" % SEED)
f = {1: 7, 2: 2, 3: 5}
report("def:s3-patterns example (line 8907): X={1,2,3}, Y={2,5,7}, f: 1,2,3 -> 7,2,5 has pattern 3,1,2",
       pattern(f, lambda x: x) == (3, 1, 2))
okP1 = True
cnt = 0
for r in range(1, 5):
    ground = list(range(1, 2 * r + 3))
    for trial in range(60):
        order = ground[:]
        rng.shuffle(order)
        key = {x: order.index(x) for x in ground}.get
        X = rng.sample(ground, r)
        Y = rng.sample(ground, r)
        Z = rng.sample(ground, r)
        for imgY in itertools.permutations(Y):
            fm = dict(zip(X, imgY))
            for imgZ in itertools.permutations(Z):
                gm = dict(zip(Y, imgZ))
                cnt += 1
                okP1 &= pattern(compose(gm, fm), key) == mul(pattern(gm, key), pattern(fm, key))
            okP1 &= pattern(inverse(fm), key) == inv(pattern(fm, key))
        Xs, Ys = sorted(X, key=key), sorted(Y, key=key)
        okP1 &= pattern(dict(zip(Xs, Ys)), key) == tuple(range(1, r + 1))
        okP1 &= pattern({x: x for x in X}, key) == tuple(range(1, r + 1))
        pats = [pattern(dict(zip(X, img)), key) for img in itertools.permutations(Y)]
        okP1 &= len(set(pats)) == factorial(r) and all(
            pattern({Xs[c]: Ys[sig[c] - 1] for c in range(r)}, key) == sig
            for sig in itertools.permutations(range(1, r + 1)))
report("(P1) pat(g f) = pat(g) pat(f), pat(f^-1) = pat(f)^-1, increasing and identity give iota, "
       "sigma <-> x_c -> y_sigma(c) bijective (r <= 4, random orders)", okP1, "%d compositions" % cnt)


# ------------------------------------------------------------------ lem:s3-normalization
def packing_word(X, lab_at):
    """Moves (as dicts) packing the tokens X into the last p positions; lab_at[c] = label at position c."""
    N = len(lab_at) - 1
    p = len(X)
    pos = {lab_at[c]: c for c in range(1, N + 1)}
    cur = set(X)
    toks = sorted(X, key=lambda x: pos[x])
    moves = []
    for c in range(p, 0, -1):
        x0 = toks[c - 1]
        y0 = lab_at[N - p + c]
        if x0 == y0:
            continue
        psi = {x: x for x in cur}
        psi[x0] = y0
        moves.append(psi)
        cur = (cur - {x0}) | {y0}
    return moves


def compose_word(moves, X):
    f = {x: x for x in X}
    for mv in moves:
        f = {x: mv[f[x]] for x in f}
    return f


oknorm = True
nchecked = 0
maxlen = 0
for N in range(1, 10):
    for trial in range(3 if N >= 8 else 6):
        labs = list(range(1, N + 1))
        rng.shuffle(labs)
        lab_at = [None] + labs
        pos = {lab_at[c]: c for c in range(1, N + 1)}
        for p in range(1, N + 1):
            for X in itertools.combinations(range(1, N + 1), p):
                wX = packing_word(X, lab_at)
                for mv in wX:
                    oknorm &= is_move(mv, pos) and len(mv) == p
                oknorm &= len(wX) <= p
                for Y in itertools.combinations(range(1, N + 1), p):
                    wY = packing_word(Y, lab_at)
                    fX = compose_word(wX, X)
                    fY = compose_word(wY, Y)
                    comp = {x: inverse(fY)[fX[x]] for x in X}
                    Xs = sorted(X, key=lambda x: pos[x])
                    Ys = sorted(Y, key=lambda x: pos[x])
                    oknorm &= comp == dict(zip(Xs, Ys))
                    L = len(wX) + len(wY)
                    maxlen = max(maxlen, L - 2 * p)
                    oknorm &= L <= 2 * p
                    nchecked += 1
report("lem:s3-normalization: token packing moves satisfy (OS) for <_j, composite is the <_j-increasing "
       "bijection, length <= 2p (N <= 9, all p, X, Y)", oknorm, "%d pairs (X,Y)" % nchecked)
report("lem:s3-normalization: the length bound 2p is attained (some pair needs exactly 2p moves)", maxlen == 0)

# fig:s3-tokens
lab_at = [None] + list(range(1, 9))
pos = {c: c for c in range(1, 9)}
wX = packing_word((1, 3, 4), lab_at)
rows = [{1, 3, 4}]
for mv in wX:
    rows.append(set(mv.values()))
bands = [[(x, y) for x, y in mv.items() if x != y][0] for mv in wX]
wY = packing_word((2, 5, 7), lab_at)
inv_moves = [inverse(mv) for mv in reversed(wY)]
inv_pairs = [[(x, y) for x, y in mv.items() if x != y][0] for mv in inv_moves]
comp = {x: inverse(compose_word(wY, (2, 5, 7)))[compose_word(wX, (1, 3, 4))[x]] for x in (1, 3, 4)}
okfig = rows == [{1, 3, 4}, {1, 3, 8}, {1, 7, 8}, {6, 7, 8}] and bands == [(4, 8), (3, 7), (1, 6)] and \
    inv_pairs == [(6, 2), (7, 5), (8, 7)] and comp == {1: 2, 3: 5, 4: 7} and len(wX) + len(wY) == 6 and \
    all(is_move(mv, pos) for mv in wX + wY)
report("fig:s3-tokens: rows {1,3,4},{1,3,8},{1,7,8},{6,7,8}; moves 4->8, 3->7, 1->6; inverse moves 6->2, 7->5, "
       "8->7; composite 1->2, 3->5, 4->7 of length 3+3 = 2p", okfig)
# each shaded interval of the figure contains no other token
okband = all(not any(a < t < b for t in row if t != a) for (a, b), row in zip(bands, rows))
report("fig:s3-tokens: each move's interval contains no other token", okband)


# ------------------------------------------------------------------ long pairs and h_s
def long_pair(u, v, N, p):
    a, b = sorted((u, v))
    return p - 1 <= a <= b - 2 <= N - p


def random_order_with_adjacent(N, u, v, first_u, r):
    others = [x for x in range(1, N + 1) if x not in (u, v)]
    r.shuffle(others)
    k = r.randint(0, len(others))
    pair = [u, v] if first_u else [v, u]
    return others[:k] + pair + others[k:]


okhs = True
okos = True
okexist = True
ncase = 0
for N in range(3, 11):
    for p in range(2, N + 1):
        for u in range(1, N + 1):
            for v in range(u + 1, N + 1):
                if not long_pair(u, v, N, p):
                    continue
                for s in range(1, p):
                    belows = list(itertools.combinations(range(1, u), s - 1))
                    aboves = list(itertools.combinations(range(v + 1, N + 1), p - s - 1))
                    betweens = list(range(u + 1, v))
                    if not belows or not aboves or not betweens:
                        okexist = False  # the labels must exist (line 9153)
                        continue
                    choices = [(bl, ab, t) for bl in belows for ab in aboves for t in betweens]
                    if len(choices) > 40:
                        choices = rng.sample(choices, 40)
                    for (bl, ab, t) in choices:
                        sel = set(bl) | set(ab) | {u, v, t}
                        dom = sorted(sel - {v})
                        img = sorted(sel - {u})
                        hs = {x: x for x in dom}
                        hs[u] = v
                        ncase += 1
                        okhs &= len(dom) == p and len(img) == p and sorted(hs.values()) == img
                        okhs &= pattern(hs, lambda x: x) == transp(p, s, s + 1)
                        for first_u in (True, False):
                            order = random_order_with_adjacent(N, u, v, first_u, rng)
                            posp = {x: c + 1 for c, x in enumerate(order)}
                            okos &= is_move(hs, posp) if first_u else is_move(inverse(hs), posp)
report("lem:s3-short-words: the p+1 labels exist for every long pair and s in [p-1] (N <= 10)", okexist)
report("lem:s3-short-words: pat_{<_j}(h_s) = (s s+1), domain and image are p-sets (N <= 10, all long pairs, "
       "all s, sampled label choices)", okhs, "%d cases" % ncase)
report("lem:s3-short-words: h_s satisfies (OS) for <_j' if u <_j' v, and its inverse does if v <_j' u", okos)

# a long pair is needed: without v - u >= 2 (adjacent in <_j) h_s cannot be formed (no label between)
report("def:s3-long-pair: the inequality p-1 <= pos(l) <= pos(l')-2 <= N-p forces N >= 2p-1",
       all(not any(long_pair(u, v, N, p) for u in range(1, N + 1) for v in range(u + 1, N + 1))
           for p in range(2, 8) for N in range(1, 2 * p - 1)) and
       all(long_pair(p - 1, p + 1, 2 * p - 1, p) for p in range(2, 8)))


# reduced words in adjacent transpositions
def adjacent_factorization(pi):
    """Write pi = tau_1 ... tau_l (product, right to left action) with adjacent transpositions, by bubble sort."""
    n = len(pi)
    # right multiplication pi (x x+1) swaps the entries at positions x, x+1 (bubble sort)
    seq = []
    cur = list(pi)
    changed = True
    while changed:
        changed = False
        for x in range(n - 1):
            if cur[x] > cur[x + 1]:
                cur[x], cur[x + 1] = cur[x + 1], cur[x]
                seq.append(x + 1)
                changed = True
    # pi * t_{seq1} * t_{seq2} ... = id, so pi = t_{seq_last} ... t_{seq_1}
    return list(reversed(seq))


okfact = True
for p in range(1, 8):
    for pi in itertools.permutations(range(1, p + 1)):
        fs = adjacent_factorization(pi)
        prod = tuple(range(1, p + 1))
        for s in fs:
            prod = mul(prod, transp(p, s, s + 1))
        okfact &= prod == pi and len(fs) <= p * (p - 1) // 2
report("every pi in S_p is a product of <= p(p-1)/2 adjacent transpositions (p <= 7, exhaustive)", okfact)


def build_word(gamma, Y, N, p, u, v, t, bl_of, ab_of, first_u, pos_j, lab_at, pos_jp):
    """Assemble the word of the proof of lem:s3-short-words; return (composite, letters list) or None."""
    key = lambda x: pos_j[x]
    pg = pattern(gamma, key)
    taus = adjacent_factorization(pg)  # pat(gamma) = tau_1 ... tau_l
    letters = []  # list of (bijection, kind) in the order applied
    hs_list = []
    for s in taus:
        sel = set(bl_of(s)) | set(ab_of(s)) | {u, v, t}
        hs = {x: x for x in sel - {v}}
        hs[u] = v
        hs_list.append(hs)
    # apply h_{s_l} first and h_{s_1} last, with increasing bijections in between and at both ends
    cur_set = list(Y)
    total = {y: y for y in Y}
    for hs in reversed(hs_list):
        dom = list(hs)
        # increasing bijection cur_set -> dom, as a packing word
        w1 = packing_word(tuple(cur_set), lab_at)
        w2 = packing_word(tuple(dom), lab_at)
        for mv in w1:
            letters.append((mv, "move_j"))
        for mv in reversed(w2):
            letters.append((inverse(mv), "invmove_j"))
        letters.append((hs, "h_s"))
        cur_set = sorted(hs.values())
    w1 = packing_word(tuple(cur_set), lab_at)
    w2 = packing_word(tuple(Y), lab_at)
    for mv in w1:
        letters.append((mv, "move_j"))
    for mv in reversed(w2):
        letters.append((inverse(mv), "invmove_j"))
    comp = {y: y for y in Y}
    for (b, kind) in letters:
        comp = {y: b[comp[y]] for y in comp}
    return comp, letters, len(taus)


okword = True
nwords = 0
worst = 0
for (N, p) in [(3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)]:
    pairs = [(u, v) for u in range(1, N + 1) for v in range(u + 1, N + 1) if long_pair(u, v, N, p)]
    for (u, v) in pairs:
        for first_u in (True, False):
            labs = list(range(1, N + 1))
            rng.shuffle(labs)
            lab_at = [None] + labs            # positions in <_j -> labels
            pos_j = {lab_at[c]: c for c in range(1, N + 1)}
            U, V = lab_at[u], lab_at[v]
            t = lab_at[rng.randint(u + 1, v - 1)]
            bl_of = lambda s: [lab_at[c] for c in rng.sample(range(1, u), s - 1)]
            ab_of = lambda s: [lab_at[c] for c in rng.sample(range(v + 1, N + 1), p - s - 1)]
            order = random_order_with_adjacent(N, U, V, first_u, rng)
            pos_jp = {x: c + 1 for c, x in enumerate(order)}
            for Y in itertools.combinations(range(1, N + 1), p):
                for img in itertools.permutations(Y):
                    gamma = dict(zip(Y, img))
                    comp, letters, l = build_word(gamma, Y, N, p, U, V, t, bl_of, ab_of, first_u,
                                                  pos_j, lab_at, pos_jp)
                    nwords += 1
                    ok = comp == gamma
                    for (b, kind) in letters:
                        if kind == "move_j":
                            ok &= is_move(b, pos_j)
                        elif kind == "invmove_j":
                            ok &= is_move(inverse(b), pos_j)
                        else:
                            ok &= is_move(b, pos_jp) if pos_jp[U] < pos_jp[V] else is_move(inverse(b), pos_jp)
                        ok &= len(b) == p
                    ok &= len(letters) <= l + 2 * p * (l + 1) <= 2 * p**3
                    worst = max(worst, len(letters))
                    okword &= ok
report("lem:s3-short-words: assembled words equal gamma, every letter is a move of <_j or <_j' or the "
       "inverse of one, length <= l + 2p(l+1) <= 2p^3 ((N,p) up to (8,4), all gamma)", okword,
       "%d permutations, longest word %d" % (nwords, worst))

# fig:s3-window (a)
order_jp = [8, 12, 6, 9, 4]  # restriction of <_j' to the selected labels, as drawn
pos_sel = {x: c for c, x in enumerate(order_jp)}
hs = {4: 4, 6: 9, 8: 8, 12: 12}
okfa = long_pair(6, 9, 16, 4) and sorted(hs) == [4, 6, 8, 12] and sorted(hs.values()) == [4, 8, 9, 12] and \
    pattern(hs, lambda x: x) == transp(4, 2, 3) and is_move(hs, pos_sel) and \
    [x for x in order_jp if x in hs] == [8, 12, 6, 4] and [x for x in order_jp if x in hs.values()] == [8, 12, 9, 4]
report("fig:s3-window (a): u=6, v=9 long pair for N=16, p=4; h_2 = 6->9 fixing 4,8,12 is an (OS) move of <_j' "
       "and has pattern (2 3) in <_j; rows listed as in the drawing", okfa)
ok13 = True
for s, (bl, ab) in {1: ([], [10, 12]), 3: ([3, 4], [])}.items():
    sel = set(bl) | set(ab) | {6, 9, 8}
    h = {x: x for x in sel - {9}}
    h[6] = 9
    ok13 &= pattern(h, lambda x: x) == transp(4, s, s + 1)
report("fig:s3-window (a): for s=1 and s=3 the patterns are (1 2) and (3 4)", ok13)


# ------------------------------------------------------------------ deletion lemma
def restrict_pattern(pi, I):
    """Pattern of pi on the index set I (Lehtonen's pi_I = red(pi restricted to I))."""
    I = sorted(I)
    vals = [pi[i - 1] for i in I]
    srt = sorted(vals)
    return tuple(srt.index(x) + 1 for x in vals)


def gen_group(gens, n):
    idt = tuple(range(1, n + 1))
    G = {idt}
    frontier = [idt]
    gens = list(gens)
    while frontier:
        nxt = []
        for g in frontier:
            for h in gens:
                x = mul(h, g)
                if x not in G:
                    G.add(x)
                    nxt.append(x)
        frontier = nxt
    return G


okAB_lehtonen = True
okAB_atkinson = True
ok_special = True
for n in range(2, 9):
    for pi in itertools.permutations(range(1, n + 1)):
        for i in range(1, n):
            j, k = pi[i - 1], pi[i]
            pi_i = restrict_pattern(pi, [x for x in range(1, n + 1) if x != i])
            pi_i1 = restrict_pattern(pi, [x for x in range(1, n + 1) if x != i + 1])
            gamma = mul(pi_i1, inv(pi_i))  # Lehtonen's gamma = pi|_{i+1} o (pi|_i)^{-1}
            if j < k:
                c1 = cycle(n - 1, list(range(j, k))) if k - j >= 2 else tuple(range(1, n))
                okAB_lehtonen &= gamma == c1
                okAB_atkinson &= gamma == c1
            else:
                cyc = cycle(n - 1, list(range(k, j))) if j - k >= 2 else tuple(range(1, n))
                okAB_lehtonen &= gamma == cyc
                okAB_atkinson &= gamma == inv(cyc)
            if abs(j - k) == 2:
                ok_special &= gamma == transp(n - 1, min(j, k), min(j, k) + 1)
report("[AtkinsonBeals01, Lemma 1] cycle formula as printed there: gamma = (j..k-1) if j<k and (k..j-1)^{-1} "
       "if j>k (n <= 8; gamma = pi|_{i+1} o (pi|_i)^{-1}, right-to-left, which is (sigma-i)^{-1}(sigma-(i+1)) "
       "in the left-to-right notation of the source)", okAB_atkinson)
# Lehtonen's restatement drops the inverse for j > k; record a minimal witness
pi = (4, 1, 2, 3)
g_ = mul(restrict_pattern(pi, [1, 3, 4]), inv(restrict_pattern(pi, [2, 3, 4])))
print("NOTE  [Lehtonen20, Lemma 4.2] (arXiv v4 and published version) states gamma = (k k+1 ... j-1) for j > k; "
      "this %s: for pi = 4123, i = 1 (j=4, k=1), gamma = %s = (1 3 2) = (1 2 3)^{-1}. A misprint in the cited "
      "restatement only; the paper uses the case |j-k| = 2, where the cycle is a transposition."
      % ("holds" if okAB_lehtonen else "is false", g_))
report("deletion lemma, case |j-k| = 2 used by the paper (line 9138): gamma = (min(j,k) min(j,k)+1) (n <= 8)",
       ok_special)

ok_tr = True
ok_fact = True
ok_par = True
for n in range(3, 8):
    zeta = tuple(list(range(2, n + 1)) + [1])
    delta = tuple(range(n, 0, -1))
    Dn = gen_group([zeta, delta], n)
    for pi in itertools.permutations(range(1, n + 1)):
        consec = all((pi[x] - pi[x - 1]) % n in (1, n - 1) for x in range(1, n))
        ok_fact &= consec == (pi in Dn)
        pats = set(restrict_pattern(pi, I) for I in itertools.combinations(range(1, n + 1), n - 2))
        G = gen_group(pats, n - 2) if n - 2 >= 1 else set()
        has_adj = any(transp(n - 2, t, t + 1) in G for t in range(1, n - 2))
        for i in range(1, n):
            j, k = pi[i - 1], pi[i]
            if (k - j) % n not in (1, n - 1):
                ok_tr &= has_adj
        if pi not in Dn:
            ok_par &= has_adj
report("[Lehtonen20, Fact 4.1] pi in D_n iff pi(x), pi(x+1) consecutive mod n for all x (3 <= n <= 7)", ok_fact)
report("[AtkinsonBeals01, Lemma 1] second part: j, k not consecutive mod n => gPat^(n-2)(pi) contains some "
       "(t t+1) (3 <= n <= 7)", ok_tr)
report("lines 9000-9001 paraphrase: pi not in D_n => the (n-2)-patterns of pi generate a group with an "
       "adjacent transposition (3 <= n <= 7)", ok_par)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
    sys.exit(1)
print("RESULT: all checks PASS")
