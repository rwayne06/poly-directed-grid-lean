#!/usr/bin/env python3
"""Computational tests for Section 5.4 (sec:chains-clusters) of paper/main.tex.

Claims tested (line numbers refer to paper/main.tex):
  sec_chains_clusters.windows_increase (4758)   k_0 < ... < k_L
  sec_chains_clusters.choose_U (4759)           U_i with |U_i| = w0 exists (legal transitions)
  sec_chains_clusters.U_disjoint_ordered (4760-4761)
                                                U_i, U_{i+1} disjoint; lines of U_i precede lines of
                                                U_{i+1} in the order of c_i
  sec_chains_clusters.pieces_nonempty (4762)    a[k_i] non-empty for a in U_i u U_{i+1}
  sec_chains_clusters.construction (4763-4765)  S_i, A(S_i), B(S_i), P_i (well defined)
  lem:seqpath (4768-4810)                       the clusters and linkages form a path of well-linked
                                                sets of width w0 and length L-2 (def:wl-path, lines
                                                3487-3497, checked by brute force: disjointness,
                                                interfaces, well-linkedness of A(S_i) to B(S_i) in S_i
                                                for all subsets of equal size via maximum flows,
                                                linkages, internal disjointness), in the union of the
                                                lines and the crossers, and items (i) and (ii)
    step_wl_crossers (4788-4790)                for a in U_i, b in U_{i+1}: at least w0 crossers of
                                                Q_{k_i} see (a,b), and they lie in S_i

Method: seeded random windowed webs (lines through 4 to 8 windows, crossers inside the windows
that meet the lines mostly in a common order, sometimes revisiting a line or sharing an arc with
it), chains from lem:prune, sequences of L+1 states found in the state digraph, and every choice
(or up to 12 random choices) of the sets U_i.  L = 3, 4, 5 (the section fixes L >= 3) and also L = 2
(outside the stated range: a path of length 0); w0 = 1, 2, 3.  Exits with status 1 on a FAIL.
"""
import itertools
import random
import sys
from collections import deque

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


def is_path_in(p, E):
    return len(p) >= 1 and len(set(p)) == len(p) and all(x in E for x in path_arcs(p))


def max_disjoint_paths(V, E, X, Y):
    S, T = ("S",), ("T",)
    cap = {}

    def add(a, b):
        cap.setdefault(a, {})
        cap.setdefault(b, {})
        cap[a][b] = cap[a].get(b, 0) + 1
        cap[b].setdefault(a, 0)

    for v in V:
        add((v, 0), (v, 1))
    for (a, b) in E:
        if a in V and b in V:
            add((a, 1), (b, 0))
    for x in X:
        if x in V:
            add(S, (x, 0))
    for y in Y:
        if y in V:
            add((y, 1), T)
    if S not in cap or T not in cap:
        return 0
    flow = 0
    while True:
        par = {S: None}
        dq = deque([S])
        while dq and T not in par:
            x = dq.popleft()
            for y, c in cap[x].items():
                if c > 0 and y not in par:
                    par[y] = x
                    dq.append(y)
        if T not in par:
            return flow
        y = T
        while par[y] is not None:
            x = par[y]
            cap[x][y] -= 1
            cap[y][x] += 1
            y = x
        flow += 1


# ----------------------------------------------------------------------------------------------
# windowed webs, sees, chains (def:windowed, def:chain)
# ----------------------------------------------------------------------------------------------

class Web:
    def __init__(self, lines, windows, crossers):
        self.lines = [tuple(a) for a in lines]
        self.windows = [set(I) for I in windows]
        self.crossers = [[tuple(q) for q in Q] for Q in crossers]
        self.K = len(self.windows)
        self.E = set()
        for p in self.lines + [q for Q in self.crossers for q in Q]:
            self.E |= set(path_arcs(p))
        self.pos = [{v: i for i, v in enumerate(a)} for a in self.lines]

    def piece(self, ai, k):
        return tuple(v for v in self.lines[ai] if v in self.windows[k - 1])


def is_windowed(W):
    allv = [v for a in W.lines for v in a]
    if len(allv) != len(set(allv)) or not all(is_path_in(a, W.E) for a in W.lines):
        return False
    for i in range(W.K):
        for j in range(i + 1, W.K):
            if W.windows[i] & W.windows[j]:
                return False
    for k in range(W.K):
        cv = [v for q in W.crossers[k] for v in q]
        if len(cv) != len(set(cv)) or not set(cv) <= W.windows[k]:
            return False
    for a in W.lines:
        last = -1
        for k in range(W.K):
            pos = [i for i, v in enumerate(a) if v in W.windows[k]]
            if pos:
                if pos != list(range(pos[0], pos[-1] + 1)) or pos[0] <= last:
                    return False
                last = pos[-1]
    return True


def first_on(q, line):
    s = set(line)
    for i, v in enumerate(q):
        if v in s:
            return i
    return None


def sees(W, q, ai, bi):
    fa, fb = first_on(q, W.lines[ai]), first_on(q, W.lines[bi])
    return fa is not None and fb is not None and fa < fb


def nsee(W, k, ai, bi):
    return sum(1 for q in W.crossers[k - 1] if sees(W, q, ai, bi))


def ordered(W, q, Y):
    return sorted(Y, key=lambda ai: first_on(q, W.lines[ai]))


def is_chain(W, k, q, Y, w0):
    if q not in W.crossers[k - 1] or any(first_on(q, W.lines[a]) is None for a in Y):
        return False
    return all(nsee(W, k, a, b) >= w0 for a in Y for b in Y if sees(W, q, a, b))


def pruned_chains(W, k, w0):
    """lem:prune with Ycal = all lines: the chains (k, q, Y^-(q)) of window k."""
    n = len(W.lines)
    rare = {(a, b) for a in range(n) for b in range(n) if nsee(W, k, a, b) < w0}
    out = []
    for q in W.crossers[k - 1]:
        Yq = [a for a in range(n) if first_on(q, W.lines[a]) is not None]
        Ym = [a for a in Yq if not any(sees(W, q, a, b) for (x, b) in rare if x == a)]
        out.append((k, q, tuple(ordered(W, q, Ym))))
    return out


# ----------------------------------------------------------------------------------------------
# random webs
# ----------------------------------------------------------------------------------------------

def random_web(rng, n, K, w0):
    pieces = {}
    windows = [set() for _ in range(K)]
    lines = []
    for i in range(n):
        a = []
        if rng.random() < 0.5:
            a.append(("a", i, "s"))
        for k in range(1, K + 1):
            ln = 0 if rng.random() < 0.06 else rng.randint(w0 + 2, 2 * (w0 + 6))
            pc = [("a", i, k, j) for j in range(ln)]
            pieces[(i, k)] = pc
            a += pc
            windows[k - 1] |= set(pc)
            if rng.random() < 0.7:
                a.append(("a", i, "g", k))
        if not a:
            a.append(("a", i, "o"))
        lines.append(a)
    crossers = []
    for k in range(1, K + 1):
        base = list(range(n))
        mode = rng.random()
        if mode < 0.15:
            base.reverse()
        elif mode < 0.45:
            rng.shuffle(base)
        used = set()
        Q = []
        for c in range(rng.randint(w0, w0 + 5)):
            order = base[:]
            for _ in range(rng.choice([0, 0, 0, 1, 2])):
                x, y = rng.randrange(n), rng.randrange(n)
                order[x], order[y] = order[y], order[x]
            q = []
            if rng.random() < 0.4:
                v = ("w", k, c, "s")
                q.append(v)
                windows[k - 1].add(v)
            for i in order:
                if rng.random() < 0.1:
                    continue
                pc = pieces[(i, k)]
                free = [j for j, v in enumerate(pc) if v not in used and v not in q]
                if not free:
                    continue
                j = rng.choice(free)
                q.append(pc[j])
                if j + 1 < len(pc) and pc[j + 1] not in used and pc[j + 1] not in q and rng.random() < 0.25:
                    q.append(pc[j + 1])          # shares the arc of the line
                if rng.random() < 0.2:
                    v = ("w", k, c, len(q))
                    q.append(v)
                    windows[k - 1].add(v)
            if q and rng.random() < 0.2:
                i = rng.randrange(n)
                free = [v for v in pieces[(i, k)] if v not in used and v not in q]
                if free:
                    q.append(rng.choice(free))   # meets a line a second time
            if not q:
                v = ("w", k, c, "t")
                q.append(v)
                windows[k - 1].add(v)
            used |= set(q)
            Q.append(q)
        crossers.append(Q)
    return Web(lines, windows, crossers)


# ----------------------------------------------------------------------------------------------
# sequences and the construction of sec:chains-clusters
# ----------------------------------------------------------------------------------------------

def low(W, c, x):
    return set(c[2][:x])


def up(W, c, x):
    return set(c[2][x:])


def legal(W, s, t, w0):
    (c, x), (d, y) = s, t
    return c[0] < d[0] and len(up(W, c, x) & low(W, d, y)) >= w0


def find_sequences(rng, W, chains, w0, length, limit):
    states = [(c, x) for c in chains for x in range(len(c[2]) + 1)]
    succ = {s: [t for t in states if legal(W, s, t, w0)] for s in states}
    # longest path ending at each state, to prune the search
    far = {}
    for s in sorted(states, key=lambda s: -s[0][0]):
        far[s] = 1 + max([far[t] for t in succ[s]] + [0])
    out = []
    starts = [s for s in states if far[s] >= length]
    rng.shuffle(starts)
    for s0 in starts:
        seq = [s0]
        while len(seq) < length:
            cand = [t for t in succ[seq[-1]] if far[t] >= length - len(seq)]
            seq.append(rng.choice(cand))
        out.append(seq)
        if len(out) >= limit:
            break
    return out


def build_and_check(W, seq, U, w0, L, tag):
    """The construction (4756-4765) and lem:seqpath (4768-4810) for the sequence seq = (c_i, x_i),
    0 <= i <= L, and the sets U_1..U_L (U[i] for 1 <= i <= L)."""
    k = [c[0] for (c, x) in seq]
    Y = [set(c[2]) for (c, x) in seq]
    check(all(k[i] < k[i + 1] for i in range(L)), "windows increase (4758)", tag)
    for i in range(1, L + 1):
        (c0, x0), (c1, x1) = seq[i - 1], seq[i]
        check(len(U[i]) == w0 and U[i] <= up(W, c0, x0) & low(W, c1, x1), "choice of U_i (4759)", tag)
    S, A, B, P = {}, {}, {}, {}
    for i in range(1, L):
        (c, x) = seq[i]
        q = c[1]
        check(not (U[i] & U[i + 1]), "U_i, U_{i+1} disjoint (4760)", tag)
        check(all(sees(W, q, a, b) for a in U[i] for b in U[i + 1]),
              "lines of U_i precede lines of U_{i+1} in the order of c_i (4761)", tag)
        for a in U[i] | U[i + 1]:
            check(len(W.piece(a, k[i])) > 0, "pieces a[k_i] non-empty (4762)", tag)
        Vs, Es = set(), set()
        for a in U[i] | U[i + 1]:
            pc = W.piece(a, k[i])
            Vs |= set(pc)
            Es |= set(path_arcs(pc))
        Vpieces = set(Vs)
        for qq in W.crossers[k[i] - 1]:
            if set(qq) & Vpieces:
                Vs |= set(qq)
                Es |= set(path_arcs(qq))
        S[i] = (Vs, Es)
        A[i] = {W.piece(a, k[i])[0] for a in U[i]}
        B[i] = {W.piece(b, k[i])[-1] for b in U[i + 1]}
        # step_wl_crossers (4788-4790)
        for a in U[i]:
            for b in U[i + 1]:
                cr = [qq for qq in W.crossers[k[i] - 1] if sees(W, qq, a, b)]
                check(len(cr) >= w0 and all(set(qq) <= Vs for qq in cr),
                      "at least w0 crossers see (a,b) and lie in S_i (4788-4790)", tag)
    for i in range(1, L - 1):
        P[i] = []
        for b in sorted(U[i + 1]):
            line = W.lines[b]
            s_, t_ = W.piece(b, k[i])[-1], W.piece(b, k[i + 1])[0]
            ps, pt = W.pos[b][s_], W.pos[b][t_]
            check(ps < pt, "gap well defined: en(b[k_i]) precedes st(b[k_{i+1}]) (4765)", tag)
            P[i].append(tuple(line[ps:pt + 1]))
    # ---- def:wl-path (3487-3497), clusters S_1..S_{L-1}, linkages P_1..P_{L-2}
    ok = True
    cl = list(range(1, L))
    for i in cl:
        for j in cl:
            if i < j and S[i][0] & S[j][0]:
                ok = False
    check(ok, "def:wl-path: clusters pairwise disjoint (4782)", tag)
    for i in cl:
        Vs, Es = S[i]
        check(all(a in Vs and b in Vs for (a, b) in Es) and Es <= W.E, "cluster is a subgraph of D", tag)
        check(A[i] <= Vs and B[i] <= Vs and not (A[i] & B[i]) and len(A[i]) == w0 and len(B[i]) == w0,
              "def:wl-path: interfaces disjoint, of size w0, in V(S_i) (4782)", tag)
        # well-linkedness (def:linked, 3462-3464): for all A' <= A, B' <= B with |A'| = |B'|
        wl = True
        Al, Bl = sorted(A[i]), sorted(B[i])
        for m in range(1, w0 + 1):
            for Ap in itertools.combinations(Al, m):
                for Bp in itertools.combinations(Bl, m):
                    if max_disjoint_paths(Vs, Es, set(Ap), set(Bp)) < m:
                        wl = False
        check(wl, "lem:seqpath: A(S_i) well-linked to B(S_i) in S_i (4784-4795)", tag)
        check(Vs <= W.windows[k[i] - 1], "lem:seqpath (i) (4772): V(S_i) inside I_{k_i}", tag)
    allP = []
    for i in range(1, L - 1):
        Pi = P[i]
        vs = [v for p in Pi for v in p]
        lk = (len(Pi) == w0 and len(vs) == len(set(vs)) and all(is_path_in(p, W.E) for p in Pi)
              and {p[0] for p in Pi} <= B[i] and {p[-1] for p in Pi} <= A[i + 1])
        check(lk, "def:wl-path: P_i is a B(S_i)-A(S_{i+1})-linkage of order w0 (4797)", tag)
        for p in Pi:
            inner = set(p[1:-1])
            check(not (inner & (S[i][0] | S[i + 1][0])), "def:wl-path: P_i internally disjoint from S_i, S_{i+1} (4799)", tag)
            others = set()
            for j in cl:
                if j not in (i, i + 1):
                    others |= S[j][0]
            check(not (set(p) & others), "def:wl-path: P_i disjoint from the other clusters (4799)", tag)
            check(set(p) & (S[i][0] | S[i + 1][0]) == {p[0], p[-1]}, "gaps meet the clusters only at their ends (4799)", tag)
        allP.append(set(vs))
    check(all(not (allP[x] & allP[y]) for x in range(len(allP)) for y in range(x + 1, len(allP))),
          "def:wl-path: the linkages P_i are pairwise disjoint (4800-4802)", tag)
    # union of the lines and the crossers
    unionE = set()
    for a in W.lines:
        unionE |= set(path_arcs(a))
    for Q in W.crossers:
        for qq in Q:
            unionE |= set(path_arcs(qq))
    check(all(S[i][1] <= unionE for i in cl) and all(set(path_arcs(p)) <= unionE for i in P for p in P[i]),
          "lem:seqpath: the path lies in the union of the lines and the crossers (4770)", tag)
    # (ii)
    Vunion = set()
    for i in cl:
        Vunion |= S[i][0]
    for i in P:
        for p in P[i]:
            Vunion |= set(p)
    ok2 = True
    for a in U[1]:
        line = W.lines[a]
        st = W.piece(a, k[1])[0]
        ok2 &= (A[1] & set(line)) == {st}
        ok2 &= not (set(line[:W.pos[a][st]]) & Vunion)
    for b in U[L]:
        line = W.lines[b]
        en = W.piece(b, k[L - 1])[-1]
        ok2 &= (B[L - 1] & set(line)) == {en}
        ok2 &= not (set(line[W.pos[b][en] + 1:]) & Vunion)
    check(ok2, "lem:seqpath (ii) (4773-4774)", tag)
    count("paths of well-linked sets checked (L=%d, w0=%d)" % (L, w0))


def main():
    print("tools/%s: %s" % (__file__.split("/")[-1], __doc__.strip().splitlines()[0]))
    print("(deterministic: fixed seeds; the saved output was produced with pypy3)")
    print()
    rng = random.Random(4765)
    for (L, w0, webs) in [(3, 1, 300), (3, 2, 300), (3, 3, 200), (4, 1, 250), (4, 2, 250), (4, 3, 150),
                          (5, 1, 150), (5, 2, 150), (2, 1, 100), (2, 2, 100), (2, 3, 60)]:
        print("L=%d, w0=%d%s" % (L, w0, "  (outside the stated range L >= 3)" if L < 3 else ""))
        found = 0
        for it in range(webs):
            n = rng.randint(2 * w0 + 1, 3 * w0 + 6)
            K = rng.randint(L + 1, L + 3)
            W = random_web(rng, n, K, w0)
            tag = "L=%d w0=%d web#%d" % (L, w0, it)
            check(is_windowed(W), "random web satisfies def:windowed", tag)
            chains = []
            for k in range(1, K + 1):
                for c in pruned_chains(W, k, w0):
                    check(is_chain(W, c[0], c[1], c[2], w0), "lem:prune gives chains", tag)
                    chains.append(c)
            seqs = find_sequences(rng, W, chains, w0, L + 1, 4)
            for seq in seqs:
                found += 1
                cand = {}
                for i in range(1, L + 1):
                    (c0, x0), (c1, x1) = seq[i - 1], seq[i]
                    cand[i] = sorted(up(W, c0, x0) & low(W, c1, x1))
                    check(len(cand[i]) >= w0, "legal transition gives w0 common lines (4759)", tag)
                combos = [list(itertools.combinations(cand[i], w0)) for i in range(1, L + 1)]
                total = 1
                for cmb in combos:
                    total *= len(cmb)
                if total <= 12:
                    choices = itertools.product(*combos)
                else:
                    choices = [tuple(rng.choice(cmb) for cmb in combos) for _ in range(12)]
                for ch in choices:
                    U = {i: set(ch[i - 1]) for i in range(1, L + 1)}
                    build_and_check(W, seq, U, w0, L, tag)
        print("  webs %d, sequences of L+1 states found %d, failures so far %d" % (webs, found, len(FAILS)))

    print()
    print("Counts:")
    for kk in sorted(COUNTS):
        print("  %-60s %d" % (kk, COUNTS[kk]))
    print()
    groups = [("construction claims (4758-4765)", ("windows increase", "choice of U_i", "U_i", "lines of U_i", "pieces", "gap well", "legal transition")),
              ("lem:seqpath: path of well-linked sets of width w0 and length L-2 (def:wl-path)", ("def:wl-path", "lem:seqpath: A(S_i)", "cluster is", "gaps meet", "at least w0")),
              ("lem:seqpath: in the union of lines and crossers; (i); (ii)", ("lem:seqpath: the path", "lem:seqpath (i)", "lem:seqpath (ii)")),
              ("inputs: random webs are windowed webs, lem:prune gives chains", ("random web", "lem:prune"))]
    for name, prefixes in groups:
        bad = [f for f in FAILS if f[0].startswith(prefixes)]
        print("%-90s %s" % (name, "PASS" if not bad else "FAIL (%d)" % len(bad)))
    if FAILS:
        print("RESULT: FAIL (%d failures)" % len(FAILS))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
