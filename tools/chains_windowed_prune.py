#!/usr/bin/env python3
"""Computational tests for Section 5.1-5.2 (sec:chains, sec:chains-def) of paper/main.tex.

Claims tested (line numbers refer to paper/main.tex):
  def:windowed (4513-4517)           a validator of the definition, tested on valid webs and on
                                     mutated webs that violate one condition each
  sec_chains.shared_remark (4521)    a line may share vertices and arcs with crossers (witness)
  sec_chains.meet_in_window (4522)   if q in Q_k meets a, all common vertices lie on a[k], a[k] non-empty
  sec_chains.first_vertices_distinct (4526)
  sec_chains.line_order (4527)       "q sees a before b" is a strict linear order on the lines met by q
  fig:windowed (4530-4576)           every assertion of the caption (4568-4574), encoded from the TikZ code
  def:chain (4582-4591)              chains, states, Low/Up, legal transitions, sequences
  fig:transition (4595-4622)         every assertion of the caption (4616-4620)
  sec_chains_def.windows_increase (4624)  windows strictly increase along a sequence
  sec_chains_def.chain_subset (4625) subsets of the set of a chain give chains
  lem:prune (4631-4649)              (k,q,Y^-(q)) is a chain, and the sum bound, with the steps of the
                                     proof (4643-4648); exhaustive on abstract windows (every first-
                                     contact order of every crosser) with at most 3 lines and 4
                                     crossers or 4 lines and 3 crossers, random abstract windows, and
                                     random concrete windowed webs
  summary of lem:prune (4496-4497)   informative: the lines deleted for one crosser can number
                                     |Y(q)| - 1 ("some lines"); only the total over the crossers of a
                                     window is bounded ("the total number of lines deleted over all
                                     crossers of a window is bounded independently of the number of
                                     these crossers"); the largest total over all windows with m
                                     crossers, for every m up to 8 (2 lines) and 7 (3 lines)
  fig:levels (4705-4745)             the sample data of the caption (4735-4743)

The section fixes integers w0 >= 1 and L >= 3 (line 4503); all values w0 >= 1 are tested.
Exits with status 1 on a FAIL.
"""
import itertools
import random
import sys

FAILS = []
COUNTS = {}


def count(key, k=1):
    COUNTS[key] = COUNTS.get(key, 0) + k


def check(cond, label, detail=""):
    if not cond:
        if callable(detail):
            detail = detail()
        FAILS.append((label, detail))
        if len(FAILS) <= 20:
            print("FAIL", label, detail)
    return cond


def path_arcs(p):
    return [(p[i], p[i + 1]) for i in range(len(p) - 1)]


# ----------------------------------------------------------------------------------------------
# windowed webs
# ----------------------------------------------------------------------------------------------

class Web:
    """A windowed web: lines (paths), windows I_1..I_K (vertex sets), crossers Q_k (paths).
    D is the union of the lines and the crossers (any further arcs of D play no role)."""

    def __init__(self, lines, windows, crossers):
        self.lines = [tuple(a) for a in lines]
        self.windows = [set(I) for I in windows]          # windows[k-1] = I_k
        self.crossers = [[tuple(q) for q in Q] for Q in crossers]
        self.K = len(self.windows)
        self.E = set()
        for p in self.lines + [q for Q in self.crossers for q in Q]:
            self.E |= set(path_arcs(p))

    def piece(self, a, k):
        """a[k]: the vertices of line a in I_k, in the order of a."""
        return tuple(v for v in a if v in self.windows[k - 1])


def is_path_in(p, E):
    return len(p) >= 1 and len(set(p)) == len(p) and all(x in E for x in path_arcs(p))


def is_linkage(paths, E):
    vs = [v for p in paths for v in p]
    return all(is_path_in(p, E) for p in paths) and len(vs) == len(set(vs))


def is_windowed(W, E=None):
    """def:windowed (4513-4517).  E = arc set of D (default: the union of the paths)."""
    E = W.E if E is None else E
    if not is_linkage(W.lines, E):
        return False
    for i in range(W.K):
        for j in range(i + 1, W.K):
            if W.windows[i] & W.windows[j]:
                return False
    for k in range(1, W.K + 1):
        Q = W.crossers[k - 1]
        if not is_linkage(Q, E):
            return False
        if any(v not in W.windows[k - 1] for q in Q for v in q):
            return False
    for a in W.lines:
        prev_last = -1
        for k in range(1, W.K + 1):
            pos = [i for i, v in enumerate(a) if v in W.windows[k - 1]]
            if pos:
                if pos != list(range(pos[0], pos[-1] + 1)):
                    return False          # not a subpath of a
                if pos[0] <= prev_last:
                    return False          # some vertex of an earlier piece does not precede it
                prev_last = pos[-1]
    return True


def first_on(q, a):
    sa = set(a)
    for i, v in enumerate(q):
        if v in sa:
            return i
    return None


def meets(q, a):
    return bool(set(q) & set(a))


def sees(q, a, b):
    """q sees a before b (4525): q meets a and b and its first vertex on a precedes its first
    vertex on b on q."""
    fa, fb = first_on(q, a), first_on(q, b)
    return fa is not None and fb is not None and fa < fb


def ordered(q, Y):
    """The set Y of lines met by q, ordered by the first vertices of q on its lines (4527)."""
    return sorted(Y, key=lambda a: first_on(q, a))


def nsee(W, k, a, b):
    return sum(1 for q in W.crossers[k - 1] if sees(q, a, b))


def is_chain(W, k, q, Y, w0):
    """def:chain: q in Q_k, Y a set of lines met by q, every ordered pair of lines of Y seen by q is
    seen by at least w0 crossers of Q_k."""
    if q not in W.crossers[k - 1]:
        return False
    if any(not meets(q, a) for a in Y):
        return False
    for a in Y:
        for b in Y:
            if sees(q, a, b) and nsee(W, k, a, b) < w0:
                return False
    return True


def low(W, c, x):
    k, q, Y = c
    return set(ordered(q, Y)[:x])


def up(W, c, x):
    return set(c[2]) - low(W, c, x)


def legal(W, s1, s2, w0):
    (c, x), (d, y) = s1, s2
    return c[0] < d[0] and len(up(W, c, x) & low(W, d, y)) >= w0


# ----------------------------------------------------------------------------------------------
# lem:prune on abstract data: for each crosser the ordered list of lines it meets (first contact)
# ----------------------------------------------------------------------------------------------

def prune_abstract(patterns, Ycal, w0, tag):
    """patterns: list (one per crosser of Q_k) of tuples of distinct lines in the order in which the
    crosser first meets them.  Checks lem:prune and its steps."""
    Ycal = set(Ycal)
    pos = [{a: i for i, a in enumerate(p)} for p in patterns]
    see = lambda j, a, b: a in pos[j] and b in pos[j] and pos[j][a] < pos[j][b]
    cnt = {}
    for a in Ycal:
        for b in Ycal:
            cnt[(a, b)] = sum(1 for j in range(len(patterns)) if see(j, a, b))
    rare = {pr for pr, c in cnt.items() if c < w0}
    total = 0
    incid = 0
    for j, p in enumerate(patterns):
        Yq = {a for a in p if a in Ycal}
        deleted = {a for (a, b) in rare if see(j, a, b)}
        Ym = Yq - deleted
        # step 4643: Y^-(q) is a subset of Y(q)
        # step 4644-4645: (k,q,Y^-(q)) is a chain
        chain = all(cnt[(a, b)] >= w0 for a in Ym for b in Ym if see(j, a, b))
        check(chain, "lem:prune (4638): (k,q,Y^-(q)) is a chain", lambda: "%s q#%d" % (tag, j))
        # step 4646: q sees at least |Y(q)\Y^-(q)| rare pairs
        rs = sum(1 for (a, b) in rare if see(j, a, b))
        check(len(Yq - Ym) <= rs, "lem:prune step (4646): injection", tag)
        total += len(Yq - Ym)
        incid += rs
    # step 4647-4648
    check(total <= incid <= (w0 - 1) * len(rare) <= (w0 - 1) * len(Ycal) ** 2,
          "lem:prune (4639) and steps (4647-4648): sum <= (w0-1)|Ycal|^2",
          lambda: "%s total=%d incid=%d rare=%d" % (tag, total, incid, len(rare)))
    count("lem:prune evaluations")
    if total > 0 and total == (w0 - 1) * len(Ycal) * max(len(Ycal) - 1, 0):
        count("INFO lem:prune: sum equals (w0-1)|Ycal|(|Ycal|-1)")
    # a crosser never sees a pair (a,a), so even (w0-1)|Ycal|(|Ycal|-1) bounds the sum (not claimed)
    check(total <= (w0 - 1) * len(Ycal) * max(len(Ycal) - 1, 0), "lem:prune, stronger bound (w0-1)|Y|(|Y|-1)", tag)
    return total


def patterns_of(W, k):
    """Abstract data of window k: for each crosser, the lines it meets in first-contact order."""
    out = []
    for q in W.crossers[k - 1]:
        met = [a for a in W.lines if meets(q, a)]
        out.append(tuple(W.lines.index(a) for a in ordered(q, met)))
    return out


def prune_concrete(W, k, Ycal, w0, tag):
    """lem:prune on a concrete windowed web, with the definitions of the paper applied directly."""
    rare = {(a, b) for a in Ycal for b in Ycal if nsee(W, k, a, b) < w0}
    total = 0
    for q in W.crossers[k - 1]:
        Yq = [a for a in Ycal if meets(q, a)]
        deleted = {a for (a, b) in rare if sees(q, a, b)}
        Ym = [a for a in Yq if a not in deleted]
        check(is_chain(W, k, q, Ym, w0), "lem:prune (4638) concrete: (k,q,Y^-(q)) is a chain", tag)
        total += len(Yq) - len(Ym)
        # chain_subset (4625)
        if len(Ym) <= 5:
            for m in range(len(Ym) + 1):
                for sub in itertools.combinations(Ym, m):
                    check(is_chain(W, k, q, list(sub), w0), "sec_chains_def.chain_subset (4625)", tag)
    check(total <= (w0 - 1) * len(Ycal) ** 2, "lem:prune (4639) concrete: sum bound", tag)
    count("lem:prune concrete evaluations")
    # the abstract evaluation gives the same total
    pats = patterns_of(W, k)
    idx = {W.lines.index(a) for a in Ycal}
    t2 = prune_abstract(pats, idx, w0, tag + " (abstract)")
    check(t2 == total, "abstract and concrete pruning agree", tag)


# ----------------------------------------------------------------------------------------------
# random windowed webs
# ----------------------------------------------------------------------------------------------

def random_web(rng, nlines, K, maxpiece, ncross):
    lines, windows = [], [set() for _ in range(K)]
    pieces = {}
    for i in range(nlines):
        a = []
        if rng.random() < 0.7:
            a.append(("a", i, "start"))
        for k in range(1, K + 1):
            ln = rng.choice([0] + list(range(1, maxpiece + 1)) * 2)
            pc = [("a", i, k, j) for j in range(ln)]
            pieces[(i, k)] = pc
            a += pc
            windows[k - 1] |= set(pc)
            if rng.random() < 0.6:
                a.append(("a", i, "gap", k))
        if not a:
            a.append(("a", i, "only"))
        lines.append(tuple(a))
    crossers = []
    for k in range(1, K + 1):
        used = set()
        Q = []
        base = list(range(nlines))
        rng.shuffle(base)
        for c in range(rng.randint(0, ncross)):
            # a crosser visits pieces in an order close to a common order of the window
            order = base[:]
            for _ in range(rng.randint(0, 2)):
                x, y = rng.randrange(nlines), rng.randrange(nlines)
                order[x], order[y] = order[y], order[x]
            q = []
            if rng.random() < 0.5:
                v = ("w", k, c, "s")
                q.append(v)
                windows[k - 1].add(v)
            for i in order:
                if rng.random() < 0.3:
                    continue
                free = [j for j, v in enumerate(pieces[(i, k)]) if v not in used and v not in q]
                if not free:
                    continue
                j = rng.choice(free)
                q.append(pieces[(i, k)][j])
                # sometimes follow an arc of the line (shared arc), or revisit the line later
                if j + 1 < len(pieces[(i, k)]) and pieces[(i, k)][j + 1] not in used and rng.random() < 0.3:
                    q.append(pieces[(i, k)][j + 1])
                if rng.random() < 0.3:
                    v = ("w", k, c, len(q))
                    q.append(v)
                    windows[k - 1].add(v)
            if rng.random() < 0.3 and q:
                # revisit a line already met (meets it twice)
                i = rng.randrange(nlines)
                free = [v for v in pieces[(i, k)] if v not in used and v not in q]
                if free:
                    q.append(rng.choice(free))
            if not q:
                v = ("w", k, c, "t")
                q.append(v)
                windows[k - 1].add(v)
            used |= set(q)
            Q.append(tuple(q))
        crossers.append(Q)
    return Web(lines, windows, crossers)


def mutate_invalid(rng, W):
    """Return a copy of W violating one condition of def:windowed, and a description."""
    kind = rng.randrange(5)
    lines = [list(a) for a in W.lines]
    windows = [set(I) for I in W.windows]
    crossers = [list(Q) for Q in W.crossers]
    if kind == 0 and len(lines) >= 2 and lines[1]:
        lines[0] = lines[0] + [lines[1][0]]
        return Web(lines, windows, crossers), "lines not disjoint"
    if kind == 1 and W.K >= 2:
        for a in lines:
            p1 = [v for v in a if v in windows[0]]
            p2 = [v for v in a if v in windows[1]]
            if p1 and len(p2) >= 2:
                # put the last vertex of a[2] into I_1: a then meets I_1 in a non-contiguous set
                v = p2[-1]
                windows[1].discard(v)
                windows[0].add(v)
                return Web(lines, windows, crossers), "piece not a subpath or order of windows violated"
    if kind == 2:
        for a in lines:
            out = [v for v in a if not any(v in I for I in windows)]
            ins = [i for i, v in enumerate(a) if v in windows[0]]
            if out and ins and a.index(out[0]) > ins[-1] + 1:
                windows[0].add(out[0])
                return Web(lines, windows, crossers), "a meets I_1 in a non-contiguous set"
    if kind == 3:
        for k in range(W.K):
            if len(crossers[k]) >= 2:
                q0, q1 = crossers[k][0], crossers[k][1]
                crossers[k][1] = tuple(q1) + (q0[0],) if q0[0] not in q1 else q1
                if q0[0] not in W.crossers[k][1]:
                    return Web(lines, windows, crossers), "crossers of one window not disjoint"
    if kind == 4:
        for k in range(W.K):
            if crossers[k]:
                v = ("outside", k)
                crossers[k][0] = tuple(crossers[k][0]) + (v,)
                return Web(lines, windows, crossers), "crosser not inside its window"
    return None, None


# ----------------------------------------------------------------------------------------------
# figures
# ----------------------------------------------------------------------------------------------

def report(items, label):
    for what, good in items:
        print("  %-86s %s" % (what, "PASS" if good else "FAIL"))
        check(good, label, what)


def test_fig_windowed():
    print("fig:windowed (lines 4530-4576, caption 4568-4574), encoded from the TikZ coordinates")
    Y = {1: 2.0, 2: 1.1, 3: 0.2}
    xs = {1: [0, 1.7, 2.7, 5.25, 5.85, 6.5, 8.8, 9.8, 11.2],
          2: [0, 1.7, 2.7, 5.25, 5.85, 6.5, 8.8, 9.8, 11.2],
          3: [0, 1.7, 2.7, 5.25, 8.8, 9.8, 11.2]}
    lines = [tuple((x, Y[i]) for x in xs[i]) for i in (1, 2, 3)]
    a1, a2, a3 = lines
    win = [(1.2, 3.2), (4.75, 6.75), (8.3, 10.3)]
    down = lambda x: ((x, 2.3), (x, 2.0), (x, 1.1), (x, 0.2), (x, -0.15))
    right2 = ((5.85, 2.3), (5.85, 2.0), (5.85, 1.1), (6.5, 1.1), (6.5, 2.0), (6.5, 2.3))
    q = ((8.8, -0.15), (8.8, 0.2), (8.8, 1.1), (8.8, 2.0), (8.8, 2.3))
    crossers = [[down(1.7), down(2.7)], [down(5.25), right2], [q, down(9.8)]]
    allv = set(v for p in lines for v in p) | set(v for Q in crossers for c in Q for v in c)
    windows = [{v for v in allv if lo <= v[0] <= hi and -0.3 <= v[1] <= 2.45} for (lo, hi) in win]
    W = Web(lines, windows, crossers)
    c22 = right2
    others = [c for Q in crossers for c in Q if c != q and meets(c, a1) and meets(c, a3)]
    lastpos = lambda c, a: max(i for i, v in enumerate(c) if v in set(a))
    items = [
        ("three lines, three windows, each window with two crossers",
         len(lines) == 3 and W.K == 3 and all(len(Q) == 2 for Q in crossers)),
        ("the data form a windowed web (def:windowed)", is_windowed(W)),
        ("lines directed left to right", all(all(p[i][0] < p[i + 1][0] for i in range(len(p) - 1)) for p in lines)),
        ("each line meets each window in a non-empty subpath", all(W.piece(a, k) for a in lines for k in (1, 2, 3))),
        ("a3[1] is the subpath drawn thick (its vertices lie in [1.2,3.2] on y=0.2)",
         W.piece(a3, 1) == ((1.7, 0.2), (2.7, 0.2))),
        ("the crossers stay inside their windows", all(set(c) <= windows[k] for k in range(3) for c in crossers[k])),
        ("the right crosser of I_2 misses a3", not meets(c22, a3)),
        ("it meets a1 twice", len(set(c22) & set(a1)) == 2),
        ("it shares an arc with a2 (line 4521: lines may share arcs with crossers)",
         bool(set(path_arcs(c22)) & set(path_arcs(a2)))),
        ("it sees a1 before a2 (first vertices, white dots)", sees(c22, a1, a2)
         and c22[first_on(c22, a1)] == (5.85, 2.0) and c22[first_on(c22, a2)] == (5.85, 1.1)),
        ("its last vertex on a2 precedes its last vertex on a1 (red dots)",
         lastpos(c22, a2) < lastpos(c22, a1) and c22[lastpos(c22, a2)] == (6.5, 1.1)
         and c22[lastpos(c22, a1)] == (6.5, 2.0)),
        ("q of I_3 is directed upward and sees a3 before a1", q[0][1] < q[-1][1] and sees(q, a3, a1)),
        ("the other crossers meeting a1 and a3 (four of them) see a1 before a3",
         len(others) == 4 and all(sees(c, a1, a3) for c in others)),
    ]
    report(items, "fig:windowed")
    return W


def test_fig_transition():
    print("fig:transition (lines 4595-4622, caption 4616-4620)")
    w0 = 2
    Yc = ["a1", "a2", "a3", "a4", "a5"]
    Yd = ["a3", "a4", "a6", "a7", "a8"]
    lowc, upc = set(Yc[:2]), set(Yc[2:])
    lowd, upd = set(Yd[:2]), set(Yd[2:])
    items = [("Up(c,2) = {a3,a4,a5}, Low(c,2) = {a1,a2}", upc == {"a3", "a4", "a5"} and lowc == {"a1", "a2"}),
             ("Low(c',2) = {a3,a4}, Up(c',2) = {a6,a7,a8}", lowd == {"a3", "a4"} and upd == {"a6", "a7", "a8"}),
             ("Up(c,2) and Low(c',2) share exactly the two lines a3 and a4", upc & lowd == {"a3", "a4"}),
             ("with k < k' and w0 = 2 the transition is legal", len(upc & lowd) >= w0)]
    report(items, "fig:transition")


def test_fig_levels():
    print("fig:levels (lines 4705-4745, caption 4735-4743)")
    w0, j = 2, 2
    c = ["a1", "a2", "a3", "a4", "a5", "a6"]
    lc = [1, 1, 2, 2, 2, 3]
    d = ["a7", "a8", "a3", "a5", "a4", "a9"]
    ld = [3, 1, 2, 2, 2, 3]
    levc = dict(zip(c, lc))
    levd = dict(zip(d, ld))
    Ystar = {a for a in c if a in levd and levc[a] == j and levd[a] == j}
    first_c = min(Ystar, key=c.index)
    last_d = max(Ystar, key=d.index)
    xc = c.index(first_c)          # the state immediately before the first line of Y* in c
    xd = d.index(last_d)
    upc = set(c[xc:])
    lowd = set(d[:xd])
    # lambda at a state (chain, x) = level of the line at position x+1
    lam_c = lc[xc]
    lam_d = ld[xd]
    items = [("Y* = {a3,a4,a5}: the common lines with level 2 in both chains, |Y*| = w0+1",
              Ystar == {"a3", "a4", "a5"} and len(Ystar) == w0 + 1),
             ("first line of Y* in c is a3, state (c,2); last line of Y* in c' is a4, state (c',4)",
              first_c == "a3" and xc == 2 and last_d == "a4" and xd == 4),
             ("Up(c,2) contains Y*", Ystar <= upc),
             ("Up(c,2) and Low(c',4) share exactly the w0 lines a3 and a5", upc & lowd == {"a3", "a5"}),
             ("Low(c',4) contains w0 lines of Y*", len(lowd & Ystar) == w0),
             ("the transition (c,2) -> (c',4) is legal (k_c < k_c')", len(upc & lowd) >= w0),
             ("lambda(c,2) = lev_c(a3) = 2 and lambda(c',4) = lev_c'(a4) = 2",
              lam_c == levc["a3"] == 2 and lam_d == levd["a4"] == 2)]
    report(items, "fig:levels")


# ----------------------------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------------------------

def state_sequences(W, chains, w0, maxlen):
    """All sequences (lists of states with legal transitions) of length up to maxlen, by DFS."""
    states = [(c, x) for c in chains for x in range(len(c[2]) + 1)]
    succ = {s: [t for t in states if legal(W, s, t, w0)] for s in states}
    out = []

    def rec(seq):
        out.append(list(seq))
        if len(seq) == maxlen or len(out) > 3000:
            return
        for t in succ[seq[-1]]:
            seq.append(t)
            rec(seq)
            seq.pop()

    for s in states:
        rec([s])
    return out


def main():
    print("tools/%s: %s" % (__file__.split("/")[-1], __doc__.strip().splitlines()[0]))
    print("(deterministic: fixed seeds; the saved output was produced with pypy3)")
    print()
    rng = random.Random(4510)
    Wfig = test_fig_windowed()
    test_fig_transition()
    test_fig_levels()

    print("INFO (lines 4496-4497, the summary of lem:prune: a chain after the deletion of 'some lines' for every")
    print("  crosser; 'the total number of lines deleted over all crossers of a window is bounded independently")
    print("  of the number of these crossers'): lem:prune bounds the total over the crossers, not the number")
    print("  deleted for one crosser, which can be |Y(q)| - 1.  Two crossers meeting lines 0..n-1 in opposite")
    print("  orders, w0 = 2:")
    for n in (3, 5, 8):
        P = [tuple(range(n)), tuple(reversed(range(n)))]
        pos = [{a: i for i, a in enumerate(p)} for p in P]
        rare = {(a, b) for a in range(n) for b in range(n)
                if sum(1 for j in range(2) if pos[j][a] < pos[j][b]) < 2}
        dels = [len({a for (a, b) in rare if pos[j][a] < pos[j][b]}) for j in range(2)]
        print("    n = %d lines: deleted per crosser %s (|Y(q)| = %d); total %d <= (w0-1)|Ycal|^2 = %d"
              % (n, dels, n, sum(dels), n * n))
        check(dels == [n - 1, n - 1], "INFO example lines 4496-4497")
        prune_abstract(P, set(range(n)), 2, "info")
    print("INFO (lines 4496-4497, 'bounded independently of the number of these crossers'): the largest total")
    print("  sum_q |Y(q) \\ Y^-(q)| over all windows with m crossers (every multiset of m first-contact orders of")
    print("  subsets of the n lines, Ycal = all n lines), for m = 0, 1, 2, ...; lem:prune bounds it by")
    print("  (w0-1)|Ycal|^2 for every m (and the proof even by (w0-1)|Ycal|(|Ycal|-1)):")
    before = COUNTS.get("lem:prune evaluations", 0)
    for n, mmax in ((2, 8), (3, 7)):
        orders = [o for r in range(n + 1) for S in itertools.combinations(range(n), r)
                  for o in itertools.permutations(S)]
        for w0 in (1, 2, 3):
            row = []
            for m in range(mmax + 1):
                row.append(max(prune_abstract(list(P), set(range(n)), w0, ("sweep", n, P, w0))
                               for P in itertools.combinations_with_replacement(orders, m)))
            check(all(t <= (w0 - 1) * n * n for t in row), "lem:prune (4639): sum <= (w0-1)|Ycal|^2, sweep over m",
                  "n=%d w0=%d" % (n, w0))
            print("    n = %d lines, w0 = %d: largest total for m = 0..%d: %s (bound %d)"
                  % (n, w0, mmax, row, (w0 - 1) * n * n))
    print("  (%d evaluations of lem:prune in this sweep, counted below)" % (COUNTS.get("lem:prune evaluations", 0) - before))

    print("lem:prune on the web of fig:windowed, every window, every set of lines, w0 = 1..4")
    for k in (1, 2, 3):
        for m in range(4):
            for Yc in itertools.combinations(Wfig.lines, m):
                for w0 in range(1, 5):
                    prune_concrete(Wfig, k, list(Yc), w0, "fig:windowed k=%d" % k)

    print("lem:prune exhaustive on abstract windows: at most 3 lines with at most 4 crossers, and 4 lines")
    print("  with at most 3 crossers; every first-contact order of every crosser; w0 = 1..5 (1..4 for")
    print("  4 lines); every set Ycal for at most 3 lines, Ycal = all lines for 4 lines (a smaller Ycal")
    print("  is the case of fewer lines, since lines outside Ycal play no role)")
    for n in range(0, 5):
        lines = list(range(n))
        pats = []
        for m in range(n + 1):
            for sub in itertools.permutations(lines, m):
                pats.append(sub)
        maxcr = 4 if n <= 3 else 3
        ycals = [{a for a in lines if ym >> a & 1} for ym in range(1 << n)] if n <= 3 else [set(lines)]
        w0s = range(1, 6) if n <= 3 else range(1, 5)
        for ncr in range(0, maxcr + 1):
            for P in itertools.product(pats, repeat=ncr):
                for Ycal in ycals:
                    for w0 in w0s:
                        prune_abstract(list(P), Ycal, w0, ("abstract", n, P, w0))
        print("  n=%d: evaluations so far %d, failures so far %d" % (n, COUNTS.get("lem:prune evaluations", 0), len(FAILS)))

    print("lem:prune on random abstract windows: 4 to 8 lines, up to 10 crossers, w0 = 1..6")
    for it in range(20000):
        n = rng.randint(4, 8)
        P = []
        base = list(range(n))
        rng.shuffle(base)
        for _ in range(rng.randint(0, 10)):
            o = base[:]
            for _ in range(rng.randint(0, 3)):
                x, y = rng.randrange(n), rng.randrange(n)
                o[x], o[y] = o[y], o[x]
            P.append(tuple(a for a in o if rng.random() < 0.8))
        Ycal = {a for a in range(n) if rng.random() < 0.8}
        prune_abstract(P, Ycal, rng.randint(1, 6), "random abstract #%d" % it)

    print("Random concrete windowed webs: def:windowed and the claims after it, chains, sequences,")
    print("  lem:prune (concrete and abstract agree)")
    nvalid = ninvalid = 0
    for it in range(2000):
        W = random_web(rng, rng.randint(1, 6), rng.randint(1, 5), 4, 5)
        tag = "web#%d" % it
        check(is_windowed(W), "random web satisfies def:windowed", tag)
        nvalid += 1
        Wb, what = mutate_invalid(rng, W)
        if Wb is not None:
            check(not is_windowed(Wb), "validator rejects a web with: " + what, tag)
            ninvalid += 1
        for k in range(1, W.K + 1):
            for q in W.crossers[k - 1]:
                met = [a for a in W.lines if meets(q, a)]
                for a in met:
                    common = set(q) & set(a)
                    check(W.piece(a, k) and common <= set(W.piece(a, k)), "sec_chains.meet_in_window (4522)", tag)
                firsts = [q[first_on(q, a)] for a in met]
                check(len(set(firsts)) == len(firsts), "sec_chains.first_vertices_distinct (4526)", tag)
                # strict linear order
                ok = True
                for a in met:
                    ok &= not sees(q, a, a)
                    for b in met:
                        if a != b:
                            ok &= sees(q, a, b) != sees(q, b, a)
                        for c in met:
                            if sees(q, a, b) and sees(q, b, c):
                                ok &= sees(q, a, c)
                o = ordered(q, met)
                ok &= all(sees(q, o[i], o[j]) for i in range(len(o)) for j in range(i + 1, len(o)))
                check(ok, "sec_chains.line_order (4527): strict linear order", tag)
                for a in W.lines:
                    if not meets(q, a):
                        check(not any(sees(q, a, b) or sees(q, b, a) for b in W.lines), "sees requires meeting", tag)
        for w0 in (1, 2, 3):
            chains = []
            for k in range(1, W.K + 1):
                Ycal = [a for a in W.lines if rng.random() < 0.85]
                prune_concrete(W, k, Ycal, w0, tag + " k=%d w0=%d" % (k, w0))
                rare = {(a, b) for a in Ycal for b in Ycal if nsee(W, k, a, b) < w0}
                for q in W.crossers[k - 1]:
                    Ym = [a for a in Ycal if meets(q, a) and not any(sees(q, a, b) for (x, b) in rare if x == a)]
                    chains.append((k, q, tuple(Ym)))
            chains = chains[:8]
            for seq in state_sequences(W, chains, w0, 4):
                ks = [s[0][0] for s in seq]
                check(all(ks[i] < ks[j] for i in range(len(ks)) for j in range(i + 1, len(ks))),
                      "sec_chains_def.windows_increase (4624)", tag)
                for (c, x) in seq:
                    check(0 <= x <= len(c[2]) and low(W, c, x) | up(W, c, x) == set(c[2])
                          and not (low(W, c, x) & up(W, c, x)) and len(low(W, c, x)) == x, "def:chain Low/Up", tag)
                count("sequences checked")
    count("random webs (valid)", nvalid)
    count("mutated invalid webs rejected (validator test)", ninvalid)

    print()
    print("Counts:")
    for k in sorted(COUNTS):
        print("  %-66s %d" % (k, COUNTS[k]))
    print()
    groups = [("def:windowed (4513-4517): validator accepts valid webs and rejects mutated ones", ("random web", "validator")),
              ("sec_chains claims (4521-4527): meet_in_window, first vertices, line order", ("sec_chains.", "sees requires")),
              ("def:chain (4582-4591), windows increase (4624), chain subsets (4625)", ("def:chain", "sec_chains_def")),
              ("lem:prune (4631-4649) with the steps of its proof", ("lem:prune", "abstract and concrete")),
              ("figures fig:windowed, fig:transition, fig:levels", ("fig:",))]
    for name, prefixes in groups:
        bad = [f for f in FAILS if f[0].startswith(prefixes)]
        print("%-90s %s" % (name, "PASS" if not bad else "FAIL (%d)" % len(bad)))
    if FAILS:
        print("RESULT: FAIL (%d failures)" % len(FAILS))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
