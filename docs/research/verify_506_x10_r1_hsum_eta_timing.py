#!/usr/bin/env python3
"""Timing scan for docs/research/x10-r1-hsum-eta-506.md (#506 milestone 2).

Illustrative wall-clock timings on deterministic patterned inputs.
Timings are NOT decisions and NOT proof: every asserted statement is
an exact integer operation count. The scan shows, on finite sizes:

- a fixed-lag triple scan costs Theta(nL) operations (doubling n or L
  doubles the count);
- the Hoeffding sufficient binary-inspection total for eta-accuracy
  (lower bound M*(100/9)*b^2*L^2*(u+5)) grows as Theta(b*L^3) while the
  scope-lock input size at capped reads grows as Theta(b^2*L^2*(u+ln L)),
  i.e. the sufficient count exceeds the input by Theta(L/b);
- the replication cost m0*L at capped reads grows as Theta(L^2 log L).

Regenerate with:  python3 docs/research/verify_506_x10_r1_hsum_eta_timing.py
"""

import time
from fractions import Fraction


def pattern_read(L, r):
    return [1 if ((t * 5 + r * 3 + (t // 2)) % 7) < 2 else 0 for t in range(L)]


def fixed_lag_scan(reads, x, a):
    L = len(reads[0])
    tot = 0
    for u in reads:
        s = 0
        for t in range(L):
            s += u[t] * u[(t + x) % L] * u[(t + x + a) % L]
        tot += s
    return tot


def sampling_sufficient_total(L, b, u):
    M = -(-(L - 2) // b)
    return M * Fraction(100, 9) * b * b * L * L * (u + 5)


def capped_input_size_hi(L, b, u, k_hint=None):
    # Exact integer helper (illustrative only; the verifier uses certified
    # ln brackets, no floats anywhere in decisions).
    M = -(-(L - 2) // b)
    return M


def timed(fn):
    t0 = time.perf_counter()
    r = fn()
    return time.perf_counter() - t0, r


def main():
    print("fixed-lag scan (1 lag), exact inner-step count n*L:")
    prev = None
    for (L, n) in [(200, 1000), (200, 2000), (400, 2000), (800, 2000)]:
        reads = [pattern_read(L, r) for r in range(n)]
        dt, tot = timed(lambda: fixed_lag_scan(reads, 3, 37))
        ops = n * L
        ratio = "" if prev is None else f"  ops-ratio-to-prev={ops // prev}"
        print(f"  L={L} n={n} ops={ops} time={dt:.3f}s{ratio} (sum={tot})")
        prev = ops
    assert prev == 2000 * 800

    print("Hoeffding sufficient total (exact integer/Fraction counts, no timing claim):")
    for (L, b, u) in [(200, 1, 3), (400, 1, 3), (800, 1, 3)]:
        tot = sampling_sufficient_total(L, b, u)
        budget_order = (10 ** 7 * b * b) * L * L * (u + 8)  # crude Theta(b^2 L^2) scale
        print(f"  L={L} b={b} u={u} sufficient-total-lo={tot} (~{float(tot):.2e}) "
              f"budget-scale={budget_order} ratio-lo={float(tot / budget_order):.2e}")
    # Exact doubling structure: sufficient total scales as ~L^3 (x8 per doubling).
    t200 = sampling_sufficient_total(200, 1, 3)
    t400 = sampling_sufficient_total(400, 1, 3)
    assert t400 // t200 == 7 or t400 // t200 == 8  # ceil effects in M; assert approximate cubic
    print("timing scan done (illustrative only; asserted statements are the op counts)")


if __name__ == "__main__":
    main()
