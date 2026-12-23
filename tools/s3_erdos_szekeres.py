#!/usr/bin/env python3
"""lem:erdos-szekeres (main.tex lines 8221-8227), two-parameter form.

  Let r, r' >= 1.  Every sequence of more than (r-1)(r'-1) distinct real numbers
  has an increasing subsequence of length r or a decreasing subsequence of
  length r' (strict monotonicity, line 8222).

A sequence of n distinct reals is order-isomorphic to a permutation of [n], so it
suffices to check all permutations.  For a permutation with longest increasing
subsequence I and longest decreasing subsequence D, the statement for all r, r'
is equivalent to n <= I * D (take r = I + 1, r' = D + 1).  We check:
  (1) n <= I * D for every permutation of length n <= NMAX (exhaustive);
  (2) the statement directly for every pair (r, r') and every n with
      (r-1)(r'-1) < n <= NMAX;
  (3) sharpness: for every r, r' >= 1 with (r-1)(r'-1) <= NMAX there is a
      permutation of length (r-1)(r'-1) with I <= r-1 and D <= r'-1
      (exhaustive search and the explicit block construction);
  (4) the distinctness hypothesis is needed: sequences with repeated values;
  (5) random real-valued sequences (floats), as a check of the order-isomorphism step;
  (6) the use in the proof of lem:close-grid (lines 9804-9810): a sequence of
      q = 4k^2 distinct terms has a monotone subsequence of length 2k, while
      (2k-1)^2 terms do not suffice.
"""
import itertools
import random
import sys
from bisect import bisect_left

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 11
random.seed(20261221)
FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def lis(seq):
    tails = []
    for x in seq:
        i = bisect_left(tails, x)
        if i == len(tails):
            tails.append(x)
        else:
            tails[i] = x
    return len(tails)


def lds(seq):
    return lis([-x for x in seq])


def lis_brute(seq, strict_inc=True):
    """Longest strictly increasing (or strictly decreasing) subsequence by DP (for repeated values)."""
    n = len(seq)
    best = [1] * n
    for j in range(n):
        for i in range(j):
            if (seq[i] < seq[j]) if strict_inc else (seq[i] > seq[j]):
                best[j] = max(best[j], best[i] + 1)
    return max(best) if n else 0


print("lem:erdos-szekeres, main.tex lines 8224-8227; exhaustive over permutations of length n <= %d" % NMAX)

# (1)/(2): exhaustive
pairs_seen = {}
for n in range(0, NMAX + 1):
    minprod = None
    viol = None
    counts = {}
    for perm in itertools.permutations(range(n)):
        I, D = lis(perm), lds(perm)
        counts[(I, D)] = counts.get((I, D), 0) + 1
        if n and (minprod is None or I * D < minprod):
            minprod = I * D
        if n > I * D and viol is None:
            viol = perm
    pairs_seen[n] = counts
    report("n=%d: every permutation has n <= LIS*LDS" % n, viol is None,
           "min LIS*LDS = %s over %d (LIS,LDS) classes" % (minprod, len(counts)))

# direct form for each (r, r') with (r-1)(r'-1) < n <= NMAX
ok = True
checked = 0
for r in range(1, NMAX + 2):
    for rp in range(1, NMAX + 2):
        for n in range((r - 1) * (rp - 1) + 1, NMAX + 1):
            for (I, D) in pairs_seen[n]:
                checked += 1
                if not (I >= r or D >= rp):
                    ok = False
report("direct statement for all r, r' >= 1 and (r-1)(r'-1) < n <= %d" % NMAX, ok,
       "%d (r, r', n, class) combinations" % checked)

# edge cases r = 1 or r' = 1: any non-empty sequence; the empty sequence is excluded by 0 > 0 being false
report("edge r=1: (r-1)(r'-1)=0, every non-empty sequence has an increasing subsequence of length 1",
       all(lis(p) >= 1 for n in range(1, 6) for p in itertools.permutations(range(n))))
report("edge n=0: the empty sequence has no monotone subsequence of length 1, and 0 > (r-1)(r'-1) fails",
       lis(()) == 0 and lds(()) == 0)

# (3) sharpness
ok_ex = True
ok_con = True
for r in range(1, NMAX + 2):
    for rp in range(1, NMAX + 2):
        n = (r - 1) * (rp - 1)
        if n > NMAX:
            continue
        found = any(I <= r - 1 and D <= rp - 1 for (I, D) in pairs_seen[n]) if n > 0 else True
        ok_ex = ok_ex and found
        # explicit: r'-1 increasing blocks... use r-1 decreasing runs?  Take (r'-1) blocks of (r-1)
        # increasing values, blocks in decreasing order: LIS = r-1, LDS = r'-1.
        seq = []
        for blk in range(rp - 1):
            base = (rp - 2 - blk) * (r - 1)
            seq.extend(base + t for t in range(r - 1))
        ok_con = ok_con and len(seq) == n and (n == 0 or (lis(seq) <= r - 1 and lds(seq) <= rp - 1))
report("sharpness, exhaustive: (r-1)(r'-1) terms do not suffice, all r, r' with (r-1)(r'-1) <= %d" % NMAX, ok_ex)
report("sharpness, block construction: (r-1)(r'-1) terms do not suffice (same range)", ok_con)
okbig = True
for r in range(2, 25):
    for rp in range(2, 25):
        seq = []
        for blk in range(rp - 1):
            base = (rp - 2 - blk) * (r - 1)
            seq.extend(base + t for t in range(r - 1))
        okbig = okbig and lis(seq) == r - 1 and lds(seq) == rp - 1
report("sharpness, block construction for 2 <= r, r' <= 24", okbig)

# (4) distinctness is needed
seq = [0, 0]
report("distinctness needed: (0,0) has no strict monotone subsequence of length 2, though 2 > (2-1)(2-1)",
       lis_brute(seq, True) == 1 and lis_brute(seq, False) == 1)
okrep = True
for n in range(1, 8):
    for s in itertools.product(range(3), repeat=n):
        if len(set(s)) == n:
            if n > (lis_brute(s, True)) * (lis_brute(s, False)):
                okrep = False
report("brute-force DP agrees with the theorem on all sequences over {0,1,2} with distinct terms (n<=3)", okrep)

# (5) random real sequences
okr = True
for t in range(20000):
    n = random.randint(1, 40)
    s = [random.random() for _ in range(n)]
    I, D = lis(s), lds(s)
    if n > I * D:
        okr = False
    if t < 300 and (I != lis_brute(s, True) or D != lis_brute(s, False)):
        okr = False
report("20000 random sequences of distinct floats, n <= 40: n <= LIS*LDS", okr)

# (6) use in lem:close-grid
okc = True
for k in range(2, 6):
    q = 4 * k * k
    for t in range(3000):
        perm = list(range(q))
        random.shuffle(perm)
        if not (lis(perm) >= 2 * k or lds(perm) >= 2 * k):
            okc = False
    m = (2 * k - 1)**2
    seq = []
    for blk in range(2 * k - 1):
        base = (2 * k - 2 - blk) * (2 * k - 1)
        seq.extend(base + t for t in range(2 * k - 1))
    okc = okc and len(seq) == m and lis(seq) < 2 * k and lds(seq) < 2 * k and q > m
report("lem:close-grid use: q=4k^2 random sequences give a monotone subsequence of length 2k "
       "(k=2..5, 3000 each); (2k-1)^2 terms do not suffice", okc)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
    sys.exit(1)
print("RESULT: all checks PASS")
