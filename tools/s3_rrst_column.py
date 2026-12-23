#!/usr/bin/env python3
"""prop:rrst-column (main.tex lines 8411-8420), cited from [ReedRST96, (4.6)], on small acyclic digraphs.

  Let r >= 1, p = r(r+1)/2.  Let F be an acyclic digraph and U_1..U_p disjoint paths in F.
  If some path in F meets all of U_1..U_p, then there is a path Z in F such that Z cap U_c
  is a path for at least r indices c in [p].

Here Z cap U_c is the subgraph intersection (common vertices and common arcs); since it is
a subgraph of the path U_c, it is a path exactly when its vertices form a non-empty interval
of U_c all of whose arcs are arcs of Z.  For each instance, every path Z of F is enumerated
(exhaustive), and the best count is compared with r.  Instances:
  - random DAGs containing p disjoint paths and a path Q meeting all of them;
  - "minimal" instances in which F is exactly the union of U_1..U_p and Q, with Q meeting each
    U_c in a random set of vertices (so Q cap U_c is typically not a path), interleaved in a
    random order compatible with acyclicity;
  - the use in lem:s3-column (lines 8436-8438): with h(h+1)/2 references and a path meeting
    all of them, h of them are met in paths by one path Z (r = h).
r = 1, 2, 3 (p = 1, 3, 6); also r = 4 (p = 10) on a few minimal instances.
"""
import random
import sys

SEED = 8806
rng = random.Random(SEED)
FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def count_clean(Z, paths, arcsZ=None):
    """Number of c with Z cap U_c a path."""
    posZ = {v: i for i, v in enumerate(Z)}
    cnt = 0
    for U in paths:
        idx = [i for i, v in enumerate(U) if v in posZ]
        if not idx:
            continue
        if idx[-1] - idx[0] != len(idx) - 1:
            continue
        ok = True
        for i in idx[:-1]:
            a, b = U[i], U[i + 1]
            if posZ[b] != posZ[a] + 1:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def best_path(n, adj, paths, target):
    """Max over all paths Z of F of count_clean (stops early at target)."""
    best = 0
    for s in range(n):
        stack = [(s, [s])]
        while stack:
            u, Z = stack.pop()
            c = count_clean(Z, paths)
            if c > best:
                best = c
                if best >= target:
                    return best
            for v in adj[u]:
                stack.append((v, Z + [v]))  # acyclic: no repeated vertex possible
    return best


def is_acyclic(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    st = [u for u in range(n) if indeg[u] == 0]
    seen = 0
    while st:
        u = st.pop()
        seen += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                st.append(v)
    return seen == n


def meets_all(Q, paths):
    s = set(Q)
    return all(s & set(U) for U in paths)


def random_instance(r, extra_density):
    p = r * (r + 1) // 2
    # vertices are numbered in a topological order
    lens = [rng.randint(1, 4) for _ in range(p)]
    n_path = sum(lens)
    n = n_path + rng.randint(0, 4)
    order = list(range(n))
    labels = rng.sample(order, n_path)
    paths = []
    t = 0
    for L in lens:
        paths.append(sorted(labels[t:t + L]))
        t += L
    arcs = set()
    for U in paths:
        arcs |= set(zip(U, U[1:]))
    # a path Q meeting all U_c: pick one vertex of each U_c, sorted, plus random extra vertices
    used = set(v for U in paths for v in U)
    picks = [rng.choice(U) for U in paths]
    extra = [v for v in range(n) if v not in used and rng.random() < 0.5]
    Q = sorted(set(picks) | set(extra) | set(rng.sample(sorted(used), min(len(used), rng.randint(0, 4)))))
    arcs |= set(zip(Q, Q[1:]))
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < extra_density:
                arcs.add((u, v))
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    return n, adj, paths, Q


def minimal_instance(r):
    """F = union of U_1..U_p and Q; Q meets each U_c in a random set of its vertices."""
    p = r * (r + 1) // 2
    lens = [rng.randint(1, 5) for _ in range(p)]
    # Q visits, in increasing position order, a random interleaving of chosen vertices of the U_c
    # positions: assign each U_c vertex a real time, increasing along U_c; Q visits a subset in time order
    times = {}
    vid = 0
    paths = []
    for c, L in enumerate(lens):
        ts = sorted(rng.random() for _ in range(L))
        U = []
        for t in ts:
            times[vid] = t
            U.append(vid)
            vid += 1
        paths.append(U)
    chosen = []
    for U in paths:
        k = rng.randint(1, len(U))
        chosen += rng.sample(U, k)
    for _ in range(rng.randint(0, 4)):
        times[vid] = rng.random()
        chosen.append(vid)
        vid += 1
    Q = sorted(chosen, key=lambda v: times[v])
    n = vid
    arcs = set()
    for U in paths:
        arcs |= set(zip(U, U[1:]))
    arcs |= set(zip(Q, Q[1:]))
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        if u != v:
            adj[u].append(v)
    return n, adj, paths, Q


def main():
    print("prop:rrst-column on small acyclic digraphs (seed %d)" % SEED)
    for (r, nrand, nmin) in [(1, 500, 500), (2, 20000, 20000), (3, 6000, 6000), (4, 400, 600)]:
        p = r * (r + 1) // 2
        ok = True
        nvalid = 0
        hist = {}
        for t in range(nrand):
            n, adj, paths, Q = random_instance(r, rng.choice([0.0, 0.05, 0.1, 0.2]))
            if not is_acyclic(n, adj) or not meets_all(Q, paths):
                ok = False
                continue
            nvalid += 1
            b = best_path(n, adj, paths, r)
            hist[b] = hist.get(b, 0) + 1
            ok &= b >= r
        if nrand:
            report("r=%d, p=%d: random DAGs, some path Z meets >= r of the U_c in a path" % (r, p), ok,
                   "%d instances" % nvalid)
        ok = True
        nvalid = 0
        hard = 0
        for t in range(nmin):
            n, adj, paths, Q = minimal_instance(r)
            if not is_acyclic(n, adj) or not meets_all(Q, paths):
                ok = False
                continue
            nvalid += 1
            # how many U_c does Q itself meet in a path?  (instances where Q alone does not suffice are the
            # informative ones)
            if count_clean(Q, paths) < r:
                hard += 1
            b = best_path(n, adj, paths, r)
            ok &= b >= r
        report("r=%d, p=%d: F = union of the U_c and Q, Q meeting the U_c in random vertex sets" % (r, p), ok,
               "%d instances, %d where Q itself meets fewer than r of the U_c in a path" % (nvalid, hard))
    # semantics of "Z cap U_c is a path" (subgraph intersection, arcs included)
    U = [10, 11, 12]
    sem = count_clean([10, 20, 11], [U]) == 0 and count_clean([10, 11], [U]) == 1 and \
        count_clean([11], [U]) == 1 and count_clean([10, 11, 20, 12], [U]) == 0 and \
        count_clean([20, 10, 11, 12, 21], [U]) == 1 and count_clean([20, 21], [U]) == 0
    report("intersection semantics: common vertices not joined by a common arc do not form a path; an empty "
           "intersection is not a path", sem)
    # edge case: the hypothesis that some path meets all U_c is needed (r = 2, p = 3, three isolated
    # single-vertex paths: every path Z meets at most one of them)
    n, adj, paths = 3, [[], [], []], [[0], [1], [2]]
    report("hypothesis needed: without a path meeting all U_c the conclusion can fail (r=2, three isolated "
           "vertices)", best_path(n, adj, paths, 2) == 1)
    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        sys.exit(1)
    print("RESULT: all checks PASS")


if __name__ == "__main__":
    main()
