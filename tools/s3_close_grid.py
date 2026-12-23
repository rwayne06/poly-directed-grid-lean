#!/usr/bin/env python3
"""lem:close-grid (main.tex lines 9774-9868), its figures fig:s3-staircase (9640-9678) and fig:s3-cycles
(9680-9772), and the use of Erdos-Szekeres in it.

Part A (normalization, lines 9781-9800).  Random acyclic grids (def:s3-grid) are generated in
the general form allowed by the definition: every U_x cap Z_y is a path of 1-3 vertices,
rows and columns have private gaps of 0-2 vertices between consecutive crossings, and
private tails of 0-2 vertices; a return linkage of order q joins the ends of the last q
rows to the starts of the first q rows (random pairing, 0-2 inner vertices per path).
The normalization of the proof is carried out literally with butterfly contractions
(def:butterfly), checking the degree condition of every contracted arc, and the result is
compared arc by arc with the ordinary K x K grid with return arcs of the same pairing.

Part B (construction, lines 9801-9868).  On ordinary grids with return arcs, for
k = 2..6, K from 2q+k^2+k (q = 4k^2) upwards and random pairings (both monotone cases):
Erdos-Szekeres selection of 2k return arcs (q = 4k^2 > (2k-1)^2 terms), the staircases Q_s
(paths, disjoint, correct ends, jump columns), the crossing paths P_j (disjoint,
the displayed intersections, Q_s with s > k misses them, rows avoid return-arc ends), the
cycles C_s (increasing: Q_s u R_s; decreasing: Q_s u R_s u Q_{2k+1-s} u R_{2k+1-s}), and
finally: the union of the C_s and P_j is a subdivision of G_k (def:cyl-grid); its
degree-(1,1) vertices are suppressed by butterfly contractions and the result is checked
to be G_k with the vertex v_{i,j} = C_i cap P_j.

Part C: the whole lemma end to end for k = 2 on random acyclic grids of size K = 38 and 40:
normalization, selection, and G_k as a butterfly minor of the union of Delta_0 and the
return paths.

Part D: the data of fig:s3-staircase and fig:s3-cycles, including the claim that the drawn
return routes cross only in the gray region.
"""
import itertools
import random
import sys
from bisect import bisect_left

import networkx as nx

SEED = 2718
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


# ------------------------------------------------------------------ butterfly contraction
class ContractionError(Exception):
    pass


def bcontract(G, u, v, keep):
    """Butterfly contract the arc uv of G (in place); the merged vertex is named keep (u or v)."""
    if not G.has_edge(u, v):
        raise ContractionError("no arc %r -> %r" % (u, v))
    if not (G.out_degree(u) == 1 or G.in_degree(v) == 1):
        raise ContractionError("degree condition fails for %r -> %r" % (u, v))
    other = v if keep == u else u
    G.remove_edge(u, v)
    for w in list(G.predecessors(other)):
        if w != keep:
            G.add_edge(w, keep)
    for w in list(G.successors(other)):
        if w != keep:
            G.add_edge(keep, w)
    G.remove_node(other)


def suppress_all(G, protected):
    """Suppress every unprotected vertex with in- and out-degree one (contract its entering arc)."""
    changed = True
    while changed:
        changed = False
        for z in list(G.nodes()):
            if z in protected or z not in G:
                continue
            if G.in_degree(z) == 1 and G.out_degree(z) == 1:
                w = next(iter(G.predecessors(z)))
                if w == z:
                    continue
                bcontract(G, w, z, keep=w)
                changed = True


# ------------------------------------------------------------------ Part A: random acyclic grids
def random_acyclic_grid(K, q, r):
    """Return (G, rows, cols, cross, pairing): G = union of rows, columns and return paths."""
    G = nx.DiGraph()
    cnt = itertools.count()
    newv = lambda tag: (tag, next(cnt))
    cross = {}
    for x in range(1, K + 1):
        for y in range(1, K + 1):
            cross[(x, y)] = [newv("c%d_%d" % (x, y)) for _ in range(r.randint(1, 3))]
    rows, cols = {}, {}
    for x in range(1, K + 1):
        seq = [newv("rt") for _ in range(r.randint(0, 2))]
        for y in range(1, K + 1):
            seq += cross[(x, y)]
            if y < K:
                seq += [newv("rg") for _ in range(r.randint(0, 2))]
        seq += [newv("rt") for _ in range(r.randint(0, 2))]
        rows[x] = seq
    for y in range(1, K + 1):
        seq = [newv("ct") for _ in range(r.randint(0, 2))]
        for x in range(1, K + 1):
            seq += cross[(x, y)]
            if x < K:
                seq += [newv("cg") for _ in range(r.randint(0, 2))]
        seq += [newv("ct") for _ in range(r.randint(0, 2))]
        cols[y] = seq
    for P in list(rows.values()) + list(cols.values()):
        nx.add_path(G, P)
        if len(P) == 1:
            G.add_node(P[0])
    targets = list(range(1, q + 1))
    r.shuffle(targets)
    pairing = {}
    for t, x in enumerate(range(K - q + 1, K + 1)):
        pairing[x] = targets[t]
        path = [rows[x][-1]] + [newv("rp") for _ in range(r.randint(0, 2))] + [rows[targets[t]][0]]
        nx.add_path(G, path)
    return G, rows, cols, cross, pairing


def check_grid_definition(rows, cols, K):
    """(W1)-(W3) of def:s3-grid for the generated rows and columns."""
    ok = True
    allr = [v for P in rows.values() for v in P]
    allc = [v for P in cols.values() for v in P]
    ok &= len(allr) == len(set(allr)) and len(allc) == len(set(allc))
    for x in range(1, K + 1):
        Ux = rows[x]
        posU = {v: i for i, v in enumerate(Ux)}
        arcsU = set(zip(Ux, Ux[1:]))
        for y in range(1, K + 1):
            Zy = cols[y]
            arcsZ = set(zip(Zy, Zy[1:]))
            common = [v for v in Ux if v in set(Zy)]
            carcs = arcsU & arcsZ
            # a path: non-empty, consecutive on U_x, and all consecutive pairs joined by common arcs
            okp = bool(common) and all(posU[b] - posU[a] == 1 for a, b in zip(common, common[1:])) and \
                carcs == set(zip(common, common[1:]))
            ok &= okp
    # W2 and W3: order of meetings
    for x in range(1, K + 1):
        Ux = rows[x]
        posU = {v: i for i, v in enumerate(Ux)}
        spans = []
        for y in range(1, K + 1):
            ps = [posU[v] for v in cols[y] if v in posU]
            spans.append((min(ps), max(ps)))
        ok &= all(spans[i][1] < spans[i + 1][0] for i in range(K - 1))
    for y in range(1, K + 1):
        Zy = cols[y]
        posZ = {v: i for i, v in enumerate(Zy)}
        spans = []
        for x in range(1, K + 1):
            ps = [posZ[v] for v in rows[x] if v in posZ]
            spans.append((min(ps), max(ps)))
        ok &= all(spans[i][1] < spans[i + 1][0] for i in range(K - 1))
    return ok


def normalize(G, rows, cols, cross, K):
    """The normalization of the proof; returns the digraph with crossings named ('v', r, h)."""
    G = G.copy()
    # 1. delete the column parts before the first and after the last meeting with a row
    for y in range(1, K + 1):
        Z = cols[y]
        first = Z.index(cross[(1, y)][0])
        last = Z.index(cross[(K, y)][-1])
        for v in Z[:first] + Z[last + 1:]:
            G.remove_node(v)
    # 2. contract the common paths, after checking the two claimed degree facts
    for (x, y), P in cross.items():
        name = ("v", x, y)
        for a, b in zip(P, P[1:]):
            if not (G.out_degree(a) == 1 and G.in_degree(b) == 1):
                raise ContractionError("common path arc without the claimed degrees")
        nx.relabel_nodes(G, {P[0]: name}, copy=False)
        for b in P[1:]:
            bcontract(G, name, b, keep=name)
    # 3. contract the row parts before the first and after the last crossing
    for x in range(1, K + 1):
        U = rows[x]
        i1 = U.index(cross[(x, 1)][0])
        iK = U.index(cross[(x, K)][-1])
        pre, post = U[:i1], U[iK + 1:]
        cur = ("v", x, 1)
        for t in reversed(pre):
            if G.out_degree(t) != 1:
                raise ContractionError("row start tail vertex with out-degree != 1")
            bcontract(G, t, cur, keep=cur)
        cur = ("v", x, K)
        for t in post:
            if G.in_degree(t) != 1:
                raise ContractionError("row end tail vertex with in-degree != 1")
            bcontract(G, cur, t, keep=cur)
    # 4. suppress the inner vertices of the remaining segments
    protected = {("v", x, y) for x in range(1, K + 1) for y in range(1, K + 1)}
    for z in G.nodes():
        if z not in protected and not (G.in_degree(z) == 1 and G.out_degree(z) == 1):
            raise ContractionError("segment vertex %r with degrees (%d,%d)" % (z, G.in_degree(z), G.out_degree(z)))
    suppress_all(G, protected)
    return G


def expected_grid(K, pairing):
    arcs = set()
    for r in range(1, K + 1):
        for h in range(1, K + 1):
            if h < K:
                arcs.add((("v", r, h), ("v", r, h + 1)))
            if r < K:
                arcs.add((("v", r, h), ("v", r + 1, h)))
    for x, t in pairing.items():
        arcs.add((("v", x, K), ("v", t, 1)))
    return arcs


# ------------------------------------------------------------------ Part B: the construction
def monotone_subseq(seq, length, increasing):
    """Indices of a strictly monotone subsequence of the given length, or None."""
    s = seq if increasing else [-x for x in seq]
    tails, tails_idx, prev = [], [], [None] * len(s)
    for i, x in enumerate(s):
        j = bisect_left(tails, x)
        if j == len(tails):
            tails.append(x)
            tails_idx.append(i)
        else:
            tails[j] = x
            tails_idx[j] = i
        prev[i] = tails_idx[j - 1] if j > 0 else None
    if len(tails) < length:
        return None
    i = tails_idx[len(tails) - 1]
    out = []
    while i is not None:
        out.append(i)
        i = prev[i]
    out.reverse()
    return out[:length]


def construction(K, k, pairing, case):
    """Coordinates of the construction; pairing: leaving row -> entering row.  Returns a dict."""
    q = 4 * k * k
    leave = sorted(pairing)
    enter = [pairing[x] for x in leave]
    idx = monotone_subseq(enter, 2 * k, case == "increasing")
    if idx is None:
        return None
    xp = [leave[i] for i in idx]                 # x'_1 < ... < x'_2k
    xs = sorted(pairing[x] for x in xp)          # x_1 < ... < x_2k
    if case == "increasing":
        R = {s: (xp[s - 1], xs[s - 1]) for s in range(1, 2 * k + 1)}
    else:
        R = {s: (xp[s - 1], xs[2 * k - s]) for s in range(1, 2 * k + 1)}
    assert all(pairing[a] == b for (a, b) in R.values())
    c = [q + i * (k + 1) for i in range(k + 1)]
    y = [2 * k + 1 + i * (k + 1) for i in range(k)]

    def staircase(rowseq, jumps):
        walk = []
        col = 1
        for t, rw in enumerate(rowseq):
            end = jumps[t] if t < len(jumps) else K
            for h in range(col, end + 1):
                walk.append((rw, h))
            if t < len(jumps):
                for rr in range(rw + 1, rowseq[t + 1]):
                    walk.append((rr, end))
                col = end
        return walk

    Q = {}
    for s in range(1, 2 * k + 1):
        if s > k:
            Q[s] = staircase([xs[s - 1], xp[s - 1]], [2 * k + 1 - s])
        else:
            rws = [xs[s - 1]] + [c[i] + s for i in range(k)] + [xp[s - 1]]
            jps = [2 * k + 1 - s] + [y[i] + k + 1 - s for i in range(k)]
            Q[s] = staircase(rws, jps)
    P = {}
    for i in range(k):
        P[2 * i + 1] = [(r, y[i]) for r in range(c[i] + 1, c[i] + k + 1)]
        P[2 * i + 2] = [(c[i + 1], h) for h in range(y[i] + 1, y[i] + k + 1)]
    return dict(q=q, xs=xs, xp=xp, R=R, c=c, y=y, Q=Q, P=P)


def grid_arc(u, v, K, pairing):
    (r1, h1), (r2, h2) = u, v
    if r1 == r2 and h2 == h1 + 1 and h2 <= K:
        return True
    if h1 == h2 and r2 == r1 + 1 and r2 <= K:
        return True
    return h1 == K and h2 == 1 and pairing.get(r1) == r2


def check_construction(K, k, pairing, case):
    con = construction(K, k, pairing, case)
    if con is None:
        return None
    q, xs, xp, R, c, y, Q, P = (con[t] for t in ("q", "xs", "xp", "R", "c", "y", "Q", "P"))
    ok_idx = xs[-1] <= q < K - q < xp[0] and xs == sorted(set(xs)) and xp == sorted(set(xp))
    tally("C097 indices x_1<...<x_2k <= q < K-q < x'_1<...<x'_2k and the pairing of R_s", ok_idx)
    ok_rows = c[k] <= K - q and y[k - 1] + k <= K
    tally("C099 rows and columns used exist (c_k <= K-q, y_{k-1}+k <= K)", ok_rows)
    # staircases: paths in the grid, correct ends, coordinates non-decreasing
    okQ = True
    for s, W in Q.items():
        okQ &= len(W) == len(set(W)) and all(grid_arc(a, b, K, {}) for a, b in zip(W, W[1:]))
        okQ &= W[0] == (xs[s - 1], 1) and W[-1] == (xp[s - 1], K)
        okQ &= all(b[0] >= a[0] and b[1] >= a[1] for a, b in zip(W, W[1:]))
    tally("C098/C100 every Q_s is a staircase path from v_{x_s,1} to v_{x'_s,K}", okQ)
    okD = True
    allv = [v for W in Q.values() for v in W]
    okD &= len(allv) == len(set(allv))
    tally("C101 the staircases Q_1..Q_2k are pairwise disjoint", okD)
    # jump columns distinct, phases ordered
    jumpcols = []
    for s, W in Q.items():
        jumpcols += [a[1] for a, b in zip(W, W[1:]) if b[0] > a[0] and (a[1] == b[1]) and
                     (W.index(a) == 0 or W[W.index(a) - 1][0] == a[0])]
    okJ = len(jumpcols) == len(set(jumpcols))
    tally("C100 all jump columns are distinct", okJ)
    # crossing paths
    okP = True
    Pv = [v for W in P.values() for v in W]
    okP &= len(Pv) == len(set(Pv))
    okP &= all(all(grid_arc(a, b, K, {}) for a, b in zip(W, W[1:])) for W in P.values())
    for i in range(k):
        for s in range(1, k + 1):
            okP &= set(P[2 * i + 1]) & set(Q[s]) == {(c[i] + s, y[i])}
            okP &= set(P[2 * i + 2]) & set(Q[s]) == {(c[i + 1], y[i] + k + 1 - s)}
        for s in range(k + 1, 2 * k + 1):
            okP &= not (set(P[2 * i + 1]) | set(P[2 * i + 2])) & set(Q[s])
    okP &= all(q < r <= K - q for (r, h) in Pv)
    tally("C102 P_j disjoint paths, V(P_2i+1) cap V(Q_s) = {v_{c_i+s,y_i}}, V(P_2i+2) cap V(Q_s) = "
          "{v_{c_{i+1},y_i+k+1-s}} (s<=k), Q_s misses P_j (s>k), P_j avoids return-arc ends", okP)
    # cycles
    cyc = {}
    for s in range(1, k + 1):
        if case == "increasing":
            seq = Q[s]
            okc = R[s][1] == xs[s - 1]
        else:
            t = 2 * k + 1 - s
            seq = Q[s] + Q[t]
            okc = R[s] == (xp[s - 1], xs[t - 1]) and R[t] == (xp[t - 1], xs[s - 1])
        tally("C103 return arcs close the staircases into cycles", okc)
        cyc[s] = seq
    okcyc = True
    for s, seq in cyc.items():
        okcyc &= len(seq) == len(set(seq))
        okcyc &= all(grid_arc(a, b, K, pairing) for a, b in zip(seq, seq[1:] + seq[:1]))
    allc = [v for seq in cyc.values() for v in seq]
    okcyc &= len(allc) == len(set(allc))
    tally("C103 C_1..C_k are pairwise disjoint cycles of the grid with return arcs", okcyc)
    # orders of meetings
    okord = True
    for j in range(1, 2 * k + 1):
        W = P[j]
        hits = [next(s for s in cyc if v in set(cyc[s])) for v in W if any(v in set(cyc[s]) for s in cyc)]
        okord &= hits == (list(range(1, k + 1)) if j % 2 == 1 else list(range(k, 0, -1)))
        okord &= any(W[0] in set(cyc[s]) for s in cyc) and any(W[-1] in set(cyc[s]) for s in cyc)
    for s, seq in cyc.items():
        start = seq.index((xs[s - 1], 1))
        rot = seq[start:] + seq[:start]
        hits = [j for v in rot for j in P if v in set(P[j])]
        okord &= hits == list(range(1, 2 * k + 1))
    tally("C103 odd P_j meet C_1..C_k in order, even ones in reverse; ends of P_j are meeting vertices; "
          "each C_s meets P_1..P_2k in this cyclic order", okord)
    # subdivision of G_k via butterfly contractions
    H = nx.DiGraph()
    for seq in cyc.values():
        nx.add_cycle(H, seq)
    for W in P.values():
        nx.add_path(H, W)
    meet = {}
    for s, seq in cyc.items():
        for j, W in P.items():
            inter = set(seq) & set(W)
            if len(inter) != 1:
                tally("C104 subdivision of G_k", False)
                return con
            meet[next(iter(inter))] = (s, j)
    okdeg = all(H.in_degree(z) == 1 and H.out_degree(z) == 1 for z in H if z not in meet)
    try:
        suppress_all(H, set(meet))
        nx.relabel_nodes(H, meet, copy=False)
        Gk = set()
        for i in range(1, k + 1):
            for j in range(1, 2 * k + 1):
                Gk.add(((i, j), (i, j % (2 * k) + 1)))
                if i < k:
                    Gk.add(((i, j), (i + 1, j)) if j % 2 == 1 else ((i + 1, j), (i, j)))
        oksub = okdeg and set(H.edges()) == Gk and set(H.nodes()) == {(i, j) for i in range(1, k + 1)
                                                                       for j in range(1, 2 * k + 1)}
    except ContractionError:
        oksub = False
    tally("C104 union of the C_s and P_j: other vertices have degrees (1,1); suppressing them by butterfly "
          "contractions gives G_k with v_{i,j} = C_i cap P_j", oksub)
    return con


def random_pairing(K, q, case_bias, r):
    leave = list(range(K - q + 1, K + 1))
    targets = list(range(1, q + 1))
    if case_bias == "inc":
        targets = sorted(targets)
        for _ in range(r.randint(0, q)):
            a, b = r.randrange(q), r.randrange(q)
            targets[a], targets[b] = targets[b], targets[a]
    elif case_bias == "dec":
        targets = sorted(targets, reverse=True)
        for _ in range(r.randint(0, q)):
            a, b = r.randrange(q), r.randrange(q)
            targets[a], targets[b] = targets[b], targets[a]
    else:
        r.shuffle(targets)
    return dict(zip(leave, targets))


# ------------------------------------------------------------------ Part D: figures
def seg_intersect(p1, p2, p3, p4):
    def orient(a, b, c):
        v = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        return 0 if abs(v) < 1e-12 else (1 if v > 0 else -1)

    def on(a, b, c):
        return min(a[0], b[0]) - 1e-12 <= c[0] <= max(a[0], b[0]) + 1e-12 and \
            min(a[1], b[1]) - 1e-12 <= c[1] <= max(a[1], b[1]) + 1e-12
    o1, o2, o3, o4 = orient(p1, p2, p3), orient(p1, p2, p4), orient(p3, p4, p1), orient(p3, p4, p2)
    if o1 != o2 and o3 != o4:
        return True
    return (o1 == 0 and on(p1, p2, p3)) or (o2 == 0 and on(p1, p2, p4)) or \
        (o3 == 0 and on(p3, p4, p1)) or (o4 == 0 and on(p3, p4, p2))


def intersection_points(p1, p2, p3, p4):
    """A sample point of the intersection of two segments (assumed to intersect)."""
    (x1, y1), (x2, y2), (x3, y3), (x4, y4) = p1, p2, p3, p4
    den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
    if abs(den) < 1e-12:
        for p in (p1, p2, p3, p4):
            return [p for p in (p1, p2, p3, p4)]
    t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
    return [(x1 + t * (x2 - x1), y1 + t * (y2 - y1))]


def figure_checks():
    # fig:s3-cycles routes, transcribed from the macro \scRet of main.tex (lines 9718-9731)
    scK, scBa = 12, -11.6
    routes = {}
    for (s, t, l1, l2, l3, l4) in [(1, 4, 2, 3, 4, 4), (2, 3, 1, 1, 2, 3), (3, 2, 4, 4, 3, 2), (4, 1, 3, 2, 1, 1)]:
        X = lambda sl: 12.9 + 0.45 * (sl - 1)
        pts = [(scK, scBa - (s - 1)), (X(s), scBa - (s - 1)), (X(s), -8.9), (X(l1), -7.8), (X(l2), -6.7),
               (X(l3), -5.6), (X(l4), -4.5), (X(t), 3.2 + 0.42 * (t - 1)),
               (0.58 - 0.19 * (t - 1), 3.2 + 0.42 * (t - 1)), (0.58 - 0.19 * (t - 1), -(t - 1)), (1, -(t - 1))]
        routes[s] = (t, pts)
    ok_wire = all(routes[s][1][6][0] == 12.9 + 0.45 * (routes[s][0] - 1) for s in routes)
    # crossings only inside the gray rectangle [12.65,14.5] x [-9.25,-4.15]
    ok_cross = True
    for s1, s2 in itertools.combinations(routes, 2):
        P1, P2 = routes[s1][1], routes[s2][1]
        for a, b in zip(P1, P1[1:]):
            for c_, d in zip(P2, P2[1:]):
                if seg_intersect(a, b, c_, d):
                    for (px, py) in intersection_points(a, b, c_, d):
                        if not (12.65 - 1e-9 <= px <= 14.5 + 1e-9 and -9.25 - 1e-9 <= py <= -4.15 + 1e-9):
                            ok_cross = False
    report("fig:s3-cycles: the wiring diagram routes R_s to the slot of x_{5-s}, and the drawn return routes "
           "cross only in the gray region", ok_wire and ok_cross)
    # the construction data of fig:s3-cycles: k = 2, decreasing case
    k, q = 2, 16
    K = 2 * q + k * k + k
    xs_rows = [1, 5, 9, 13]
    xp_rows = [K - 3, K - 2, K - 1, K]
    pairing = {xp_rows[s - 1]: xs_rows[2 * k - s] for s in range(1, 2 * k + 1)}
    for x in range(K - q + 1, K + 1):
        if x not in pairing:
            free = sorted(set(range(1, q + 1)) - set(pairing.values()))
            pairing[x] = free[0]
    con = construction(K, k, pairing, "decreasing")
    okf = con is not None and con["c"] == [q, q + 3, q + 6] and con["y"] == [5, 8]
    if okf:
        Q, P = con["Q"], con["P"]
        def jumps(W):
            return [a[1] for i, (a, b) in enumerate(zip(W, W[1:])) if b[0] > a[0] and (i == 0 or W[i - 1][0] == a[0])]
        okf &= jumps(Q[1]) == [4, 7, 10] and jumps(Q[2]) == [3, 6, 9] and jumps(Q[3]) == [2] and jumps(Q[4]) == [1]
        rows_of = lambda W: sorted(set(r for (r, h) in W if any(rr == r and hh != h for (rr, hh) in W)))
        okf &= [r for r in rows_of(Q[1]) if q < r <= q + 6] == [q + 1, q + 4]
        okf &= [r for r in rows_of(Q[2]) if q < r <= q + 6] == [q + 2, q + 5]
        okf &= P[1] == [(q + 1, 5), (q + 2, 5)] and P[2] == [(q + 3, 6), (q + 3, 7)] and \
            P[3] == [(q + 4, 8), (q + 5, 8)] and P[4] == [(q + 6, 9), (q + 6, 10)]
    report("fig:s3-cycles: k=2, q=16, c_0=q, c_1=q+3, c_2=q+6, y_0=5, y_1=8; jumps of Q_1 at 4,7,10, of Q_2 at "
           "3,6,9, of Q_3 at 2, of Q_4 at 1; P_1..P_4 as drawn", okf)
    # fig:s3-staircase: k = 3, one later phase
    k = 3
    q = 4 * k * k
    K = 2 * q + k * k + k
    pairing = {x: t for x, t in zip(range(K - q + 1, K + 1), range(1, q + 1))}
    con = construction(K, k, pairing, "increasing")
    oks = con is not None
    if oks:
        for i in range(k):
            Q, P, c, y = con["Q"], con["P"], con["c"], con["y"]
            order_jumps = sorted(range(1, k + 1), key=lambda s: y[i] + k + 1 - s)
            oks &= order_jumps == [3, 2, 1] and [y[i] + k + 1 - s for s in (3, 2, 1)] == [y[i] + 1, y[i] + 2, y[i] + 3]
            hits1 = [s for v in P[2 * i + 1] for s in Q if s <= k and v in set(Q[s])]
            hits2 = [s for v in P[2 * i + 2] for s in Q if s <= k and v in set(Q[s])]
            oks &= hits1 == [1, 2, 3] and hits2 == [3, 2, 1]
            # "the row U_{c_{i+1}}, which no path Q_s uses": no Q_s has a horizontal arc on this row
            oks &= not any(a[0] == b[0] == c[i + 1] for s in Q for a, b in zip(Q[s], Q[s][1:]))
            # and the staircases Q_s with s <= k cross this row exactly once, at their phase-i jump
            oks &= all([v for v in Q[s] if v[0] == c[i + 1]] == [(c[i + 1], y[i] + k + 1 - s)]
                       for s in range(1, k + 1))
    report("fig:s3-staircase: k=3, each later phase jumps Q_3,Q_2,Q_1 at y_i+1,y_i+2,y_i+3; P_2i+1 meets "
           "Q_1,Q_2,Q_3, P_2i+2 meets Q_3,Q_2,Q_1; no Q_s has a horizontal piece on the row c_{i+1}", oks)


# ------------------------------------------------------------------ main
def main():
    print("lem:close-grid (seed %d)" % SEED)
    # Part A
    okdef = True
    oknorm = True
    nA = 0
    for t in range(400):
        K = rng.randint(2, 10)
        q = rng.randint(1, K // 2)
        G, rows, cols, cross, pairing = random_acyclic_grid(K, q, rng)
        okdef &= check_grid_definition(rows, cols, K)
        try:
            H = normalize(G, rows, cols, cross, K)
            oknorm &= set(H.edges()) == expected_grid(K, pairing) and H.number_of_nodes() == K * K
        except ContractionError as e:
            oknorm = False
            print("  contraction error: %s" % e)
        nA += 1
    report("generator: random grids satisfy (W1)-(W3) of def:s3-grid", okdef, "%d grids, 2 <= K <= 10" % nA)
    report("C093-C096 normalization: every contraction meets the butterfly condition, and the result is the "
           "ordinary K x K grid with the return arcs of the same pairing", oknorm, "%d grids" % nA)
    # Part B
    nB = 0
    for k in range(2, 7):
        q = 4 * k * k
        K0 = 2 * q + k * k + k
        for K in (K0, K0 + 1, K0 + 7):
            trials = {2: 60, 3: 40, 4: 20, 5: 10, 6: 6}[k]
            for t in range(trials):
                bias = ("inc", "dec", "rand")[t % 3]
                pairing = random_pairing(K, q, bias, rng)
                found = False
                for case in ("increasing", "decreasing"):
                    con = check_construction(K, k, pairing, case)
                    if con is not None:
                        found = True
                        nB += 1
                tally("C097 Erdos-Szekeres gives a monotone choice of 2k return arcs", found)
    for key, (good, bad) in COUNTS.items():
        report(key, bad == 0, "%d instances, %d failures" % (good + bad, bad))
    print("INFO  part B: %d constructions checked (k = 2..6, K in {K0, K0+1, K0+7})" % nB)
    # below the threshold the construction runs out of rows: K = 2q+k^2+k-1 gives c_k > K-q
    okthr = all(4 * k * k + k * k + k > (2 * 4 * k * k + k * k + k - 1) - 4 * k * k for k in range(2, 30))
    report("boundary: for K = 2q+k^2+k-1 the row c_k = q+k^2+k exceeds K-q (the bound on K is what the "
           "construction needs)", okthr)
    COUNTS.clear()
    # Part C: end to end for k = 2
    okC = True
    for t in range(10):
        k = 2
        q = 16
        K = 38 if t < 6 else 40
        G, rows, cols, cross, pairing = random_acyclic_grid(K, q, rng)
        H = normalize(G, rows, cols, cross, K)
        okC &= set(H.edges()) == expected_grid(K, pairing)
        pr = {x: pairing[x] for x in pairing}
        for case in ("increasing", "decreasing"):
            con = construction(K, k, pr, case)
            if con is None:
                continue
            # subgraph of H: cycles and crossing paths, then suppression
            S = nx.DiGraph()
            Q, P, R = con["Q"], con["P"], con["R"]
            used = []
            for s in range(1, k + 1):
                seqs = [s] if case == "increasing" else [s, 2 * k + 1 - s]
                cycle_seq = []
                for s2 in seqs:
                    cycle_seq += Q[s2]
                used.append(cycle_seq)
                nx.add_cycle(S, [("v",) + v for v in cycle_seq])
            for W in P.values():
                nx.add_path(S, [("v",) + v for v in W])
            okC &= all(H.has_edge(a, b) for a, b in S.edges())
            meet = {}
            for s, seq in enumerate(used, start=1):
                for j, W in P.items():
                    inter = set(seq) & set(W)
                    okC &= len(inter) == 1
                    meet[("v",) + next(iter(inter))] = (s, j)
            suppress_all(S, set(meet))
            nx.relabel_nodes(S, meet, copy=False)
            Gk = nx.DiGraph()
            for i in range(1, k + 1):
                for j in range(1, 2 * k + 1):
                    Gk.add_edge((i, j), (i, j % (2 * k) + 1))
                    if i < k:
                        if j % 2 == 1:
                            Gk.add_edge((i, j), (i + 1, j))
                        else:
                            Gk.add_edge((i + 1, j), (i, j))
            okC &= set(S.edges()) == set(Gk.edges()) and nx.is_isomorphic(S, Gk)
    report("lem:close-grid end to end, k = 2, K in {38, 40}: random acyclic grid with return paths -> "
           "normalization -> staircases -> G_2 as a butterfly minor", okC)
    figure_checks()
    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        sys.exit(1)
    print("RESULT: all checks PASS")


if __name__ == "__main__":
    main()
