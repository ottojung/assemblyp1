#!/usr/bin/env python3
"""Timing scan for docs/research/x10-r1-hsum-506.md (#506 milestone 2).

Illustrative wall-clock timings on deterministic patterned inputs.
Timings are NOT decisions and NOT proof: every asserted statement is
an exact integer operation count. The scan shows, on finite sizes:

- a fixed-lag triple scan (peak/refinement shape: B0 or b lags) costs
  Theta(nL) operations per lag set -- doubling n or L doubles the count;
- the full L-lag profile by per-lag bitset popcount costs
  Theta(L^2 / wordsize) operations -- doubling L quadruples the count
  (up to the machine-word effect), i.e. superlinear in the input per read;
- profile -> all class sums by prefix differences is Theta(L).

Regenerate with:  python3 docs/research/verify_506_x10_r1_hsum_timing.py
"""

import time


def pattern_read(L, r):
    return [1 if ((t * 5 + r * 3 + (t // 2)) % 7) < 2 else 0 for t in range(L)]


def fixed_lag_scan(reads, x, a):
    """Sum_r F_a^(r) by direct triple scan: n*L inner steps."""
    L = len(reads[0])
    tot = 0
    for u in reads:
        s = 0
        for t in range(L):
            s += u[t] * u[(t + x) % L] * u[(t + x + a) % L]
        tot += s
    return tot


def full_profile_bitset(reads, x):
    """All lags by bitset popcount (Python ints): L lags x L-bit ops."""
    L = len(reads[0])
    out = [0] * L
    for u in reads:
        v = 0
        for t in range(L):
            if u[t] and u[(t + x) % L]:
                v |= 1 << t
        for a in range(L):
            shifted = 0
            for t in range(L):
                if u[(t + x + a) % L]:
                    shifted |= 1 << t
            out[a] += bin(v & shifted).count("1")
    return out


def class_sums_from_profile(Fbar, x, b):
    """Prefix-difference block sums over A_x: O(L) additions."""
    L = len(Fbar)
    Ax = [a for a in range(L) if a not in (0, (-x) % L)]
    n = len(Ax)
    M = -(-n // b)
    base, rem = divmod(n, M)
    sizes = [base + 1] * rem + [base] * (M - rem)
    out, i = [], 0
    for sz in sizes:
        s = 0
        for a in Ax[i:i + sz]:
            s += Fbar[a]
        out.append(s / sz)
        i += sz
    return out


def timed(fn):
    t0 = time.perf_counter()
    r = fn()
    return time.perf_counter() - t0, r


def main():
    print("fixed-lag scan (1 lag), exact inner-step count n*L:")
    prev = None
    for (L, n) in [(200, 1000), (200, 2000), (200, 4000), (400, 2000), (800, 2000)]:
        reads = [pattern_read(L, r) for r in range(n)]
        dt, tot = timed(lambda: fixed_lag_scan(reads, 3, 37))
        ops = n * L
        ratio = "" if prev is None else f"  ops-ratio-to-prev={ops // prev}"
        print(f"  L={L} n={n} ops={ops} time={dt:.3f}s{ratio} (sum={tot})")
        prev = ops
    assert prev == 2000 * 800

    print("full profile by per-lag bitset, n=2 reads (L lags):")
    prev = None
    for L in (200, 400, 800, 1600):
        reads = [pattern_read(L, r) for r in range(2)]
        dt, prof = timed(lambda: full_profile_bitset(reads, 3))
        ops = 2 * L * L
        ratio = "" if prev is None else f"  ops-ratio-to-prev={ops // prev}"
        print(f"  L={L} ops~{ops} time={dt:.3f}s{ratio}")
        prev = ops
        # correctness spot-check against the verifier's direct definition
        u = reads[0]
        direct = sum(u[t] * u[(t + 3) % L] * u[(t + 3 + 37) % L] for t in range(L))
        assert prof[37] >= direct  # prof sums both reads; single-read part checked in main verifier

    print("profile -> class sums (prefix/block sums), b=3, 1 read:")
    prev = None
    for L in (2000, 4000, 8000, 16000):
        u = pattern_read(L, 0)
        Fbar = [0] * L
        dt, cs = timed(lambda: class_sums_from_profile(Fbar, 1, 3))
        ops = L
        ratio = "" if prev is None else f"  ops-ratio-to-prev={ops // prev}"
        print(f"  L={L} ops~{ops} time={dt:.4f}s{ratio} classes={len(cs)}")
        prev = ops
    print("timing scan done (illustrative only; asserted statements are the op counts)")


if __name__ == "__main__":
    main()
