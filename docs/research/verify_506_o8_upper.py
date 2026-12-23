#!/usr/bin/env python3
"""Exact checks for o8-upper-506.md (O8 / X5(5) proxy packet).

Standard library only; exact ``Fraction`` arithmetic throughout, with
certified rational enclosures of ``ln`` (atanh series with a rigorous
remainder).  No floating point in any decision, no randomness, no
substring tests, own code.

Blocks (each check is exact):

  [A] junction: ``15000 L (s + ln L) <= 912 (L+1)^4 s / L`` for
      ``L = 2..300``, ``s = 3..10``, with certified ``ln`` bounds; the
      rational tail for ``L >= 8``; the values ``f(2)..f(7)``; the failure
      at ``A_+ = 911``; the pinned minimum ``912``.
  [B] proxy algebra: ``N_low <= N_high``, ``N_mid <= K N_low`` with
      ``K = 3/2 x 10^12``, the ``B = L`` comparisons against the audited
      ``X5(3)`` constants, the ``s/t`` conversion, and the equivalence
      ``N_mid >= C B^4 t/L  <=>  C <= 912 t/s`` on a grid.
  [C] ``B_hat``: the closed form of Lemma 3 against a brute-force search
      over ``B`` on a grid of ``(n,L,s,K')`` (cases none / ``B_hat = L`` /
      ``B_hat > L``) and the exact integer fourth root.
  [D] (``--mutate`` only) semantic mutations: each wrong variant is
      recomputed and must fail.

Run: python3 docs/research/verify_506_o8_upper.py
     python3 docs/research/verify_506_o8_upper.py --mutate
"""

import sys
from fractions import Fraction as F

COUNT = 0


def check(cond, msg=""):
    global COUNT
    COUNT += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


# --------------------------------------------------------------- constants
C_B = F(1, 52500)          # X5(2) bookkeeping constant
C_EQ = F(1, 10 ** 8)       # X5(3) lower constant
A_EQ = 15000              # X5(3) upper constant / N~ at B = L
A_PLUS = 912              # N~ at B > L (least integer, block [A])
K_MID = F(3, 2) * 10 ** 12  # N~ <= K_MID N*


# ------------------------------------------------------- certified ln bounds
_LN_CACHE = {}
_LN2 = None


def _atanh_bounds(z, terms):
    """Bounds for atanh(z) = sum z^(2j+1)/(2j+1), 0 <= z < 1."""
    acc = F(0)
    zp = z
    z2 = z * z
    for j in range(terms):
        acc += zp / (2 * j + 1)
        zp *= z2
    rem = zp / ((2 * terms + 1) * (1 - z2))
    return acc, acc + rem


def ln2_bounds():
    global _LN2
    if _LN2 is None:
        lo, hi = _atanh_bounds(F(1, 3), 60)
        _LN2 = (2 * lo, 2 * hi)
    return _LN2


def ln_bounds(x):
    """Certified [lo, hi] with lo <= ln x <= hi for an integer x >= 1."""
    if x in _LN_CACHE:
        return _LN_CACHE[x]
    if x == 1:
        out = (F(0), F(0))
    else:
        k = x.bit_length() - 1
        y = F(x, 2 ** k)          # y in [1, 2)
        z = (y - 1) / (y + 1)     # z in [0, 1/3]
        lo, hi = _atanh_bounds(z, 60)
        l2lo, l2hi = ln2_bounds()
        out = (2 * lo + k * l2lo, 2 * hi + k * l2hi)
    _LN_CACHE[x] = out
    return out


def ceil_log2_inv(d):
    """s = ceil(log2(1/d)) for an exact rational 0 < d <= 1."""
    s = 0
    while F(1, 2 ** s) > d:
        s += 1
    return s


def ceil_frac(t):
    """Exact ceiling of a nonnegative Fraction."""
    return -((-t.numerator) // t.denominator)


# ------------------------------------------------------------------ [A]
def block_a():
    global COUNT
    start = COUNT
    # ln2 enclosure sanity: 0.693147 < ln 2 < 0.693148
    l2lo, l2hi = ln2_bounds()
    check(F(693147, 10 ** 6) < l2lo < l2hi < F(693148, 10 ** 6), "ln2 enclosure")

    # junction over L = 2..300, s = 3..10 (ln upper bound on the left)
    for L in range(2, 301):
        lo, hi = ln_bounds(L)
        for s in range(3, 11):
            check(F(15000) * L * (s + hi) <= F(912) * (L + 1) ** 4 * s / L,
                  "junction fails at L=%d s=%d" % (L, s))

    # rational tail: for L >= 8, f(L) <= (L+2)/(3 L^2) <= 10/192 < 38/625
    for L in (8, 9, 100, 10 ** 6):
        check(F(L + 2, 3 * L * L) <= F(10, 192), "tail bound fails at L=%d" % L)
    check(F(10, 192) < F(38, 625), "tail constant")

    # the seven small values, each below 38/625, and the max is at L = 2
    vals = []
    for L in range(2, 8):
        lo, hi = ln_bounds(L)
        fhi = (1 + hi / 3) * F(L * L, (L + 1) ** 4)
        flo = (1 + lo / 3) * F(L * L, (L + 1) ** 4)
        vals.append((flo, fhi))
        check(fhi < F(38, 625), "f(%d) >= 38/625" % L)
    check(vals[0][0] > vals[1][1], "f(2) is not the maximum")

    # 911 fails at L = 2, s = 3 (a lower bound on ln 2 is enough)
    lo, hi = ln_bounds(2)
    check(F(15000) * 2 * (3 + lo) > F(911) * 81 * 3 / 2, "911 unexpectedly works")

    # pinned minimum: 15000 f(2) in (911, 912]
    check(15000 * (1 + lo / 3) * F(4, 81) > 911, "minimum is below 912")
    check(15000 * (1 + hi / 3) * F(4, 81) <= 912, "minimum exceeds 912")
    return COUNT - start


# ------------------------------------------------------------------ [B]
def block_b():
    global COUNT
    start = COUNT
    lengths = (2, 3, 5, 10, 40, 200)
    for L in lengths:
        lo, hi = ln_bounds(L)
        for s in (3, 4, 7, 12):
            # ---- B = L ----
            # N_low <= N_high
            check(C_EQ * L * (s - 1 + lo) <= 15000 * L * (s + hi),
                  "N_low > N_high at B=L, L=%d s=%d" % (L, s))
            # N_mid <= K_MID N*(delta_s) via the exact constant identity
            check(A_EQ == K_MID * C_EQ, "A_= != K c_=")
            check(A_EQ * L * (s + hi) <= K_MID * C_EQ * L * (s + hi),
                  "N_mid > K N* at B=L")
            # N* <= N_mid uses t <= s; N_low uses s-1 < t
            for t in (F(3), F(7, 2), F(31, 10), F(4), F(17, 3)):
                if t < 3:
                    continue
                s_t = ceil_frac(t)
                check(s_t - 1 < t <= s_t, "ceiling bracket at t=%s" % t)
                check(s_t <= F(4, 3) * t, "s <= 4t/3 at t=%s" % t)
                check(F(15000) * L * (t + lo) <= F(15000) * L * (s_t + lo),
                      "X5(3) upper with t <= s at %s" % t)
                check(C_EQ * L * (t + lo) >= C_EQ * L * (s_t - 1 + lo),
                      "X5(3) lower with s-1 < t at %s" % t)
                # N_mid >= C B^4 t/L  <=>  C <= 912 s/t
                for C in (1, 912, 1216, 10 ** 6):
                    check((F(912) * s_t >= C * t) == (C <= F(912) * s_t / t),
                          "equivalence at C=%s t=%s" % (C, t))
                check(F(912) * s_t <= F(1216) * t, "912 s <= 1216 t at t=%s" % t)
            # dyadic delta: s = ceil(log2 1/delta) is exactly the exponent
            for t_int in range(3, 9):
                check(ceil_log2_inv(F(1, 2 ** t_int)) == t_int,
                      "dyadic ceiling at t=%d" % t_int)
            # ---- B > L ----
            for B in (L + 1, 2 * L, 5 * L, 40 * L):
                # N_low <= N_high
                check(C_B * B ** 4 * (s - 1) / L <= 4 * B ** 4 * (B + s),
                      "N_low > N_high at %s" % ((B, L, s),))
                # N_mid <= K_MID N* via X5(2)
                check(F(912) <= K_MID * C_B, "912 > K c_B")
                # envelope ratio <= 210000 L B for B >= 3
                ratio = 4 * (B + s) * L / (C_B * (s - 1))
                if B >= 3:
                    check(ratio <= 210000 * L * B,
                          "envelope ratio at %s" % ((B, L, s),))
    # Theorem 2 constant at the worst point h = 2, s = 3:
    # C = 2 gives lambda^2 h s >= h ln4 + s ln2, C = 1 does not.
    lam2 = F(196, 225)
    l2hi = ln2_bounds()[1]
    check(lam2 * 2 * 3 >= 7 * l2hi, "Theorem 2 constant fails at (2,3)")
    check(lam2 * 2 * 3 / 2 < 7 * l2hi, "C = 1 unexpectedly suffices at (2,3)")
    return COUNT - start


# ------------------------------------------------------------------ [C]
def floor4(y):
    """Largest r >= 0 with r^4 <= y (y a nonnegative Fraction)."""
    if y <= 0:
        return 0
    hi = 1
    while hi ** 4 <= y:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 4 <= y:
            lo = mid
        else:
            hi = mid
    return lo


def b_hat_closed(n, L, s, Kp, ln_hi):
    """Lemma 3's closed form; returns None, L, or an integer >= L+1."""
    if n >= F(Kp * A_PLUS * (L + 1) ** 4 * s, L):
        bmax = floor4(F(n * L, Kp * A_PLUS * s))
        check(bmax >= L + 1, "closed form: B_max < L+1 in the first branch")
        return bmax
    if n >= Kp * A_EQ * L * (s + ln_hi):
        return L
    return None


def block_c():
    global COUNT
    start = COUNT
    seen = {"none": 0, "L": 0, "big": 0}
    for L in (2, 3, 5, 9, 20):
        lo, hi = ln_bounds(L)
        for s in (3, 4, 7):
            for Kp in (1, 3):
                bmax = 12 * L + 2
                ns = {Kp * A_EQ * L * (s + hi) + 1,
                      Kp * A_EQ * L * (s + lo) - 1}
                for B0 in (L, L + 1, 3 * L, 8 * L):
                    n0 = F(Kp * A_PLUS * B0 ** 4 * s, L)
                    if n0.denominator == 1:
                        ns.update((int(n0) - 1, int(n0), int(n0) + 1))
                for n in sorted(ns):
                    if n <= 0:
                        continue
                    # the test points are outside the ln ambiguity window
                    check(not (Kp * A_EQ * L * (s + lo) < n <
                               Kp * A_EQ * L * (s + hi)),
                          "ambiguous test point %s" % ((n, L, s, Kp),))
                    got = b_hat_closed(n, L, s, Kp, hi)
                    best = None
                    for B in range(L, bmax + 1):
                        if B == L:
                            ok = n >= Kp * A_EQ * L * (s + hi)
                        else:
                            ok = F(Kp * A_PLUS * B ** 4 * s, L) <= n
                        if ok:
                            best = B
                    check(got == best, "B_hat mismatch %s (closed %s brute %s)"
                          % ((n, L, s, Kp), got, best))
                    if best is None:
                        seen["none"] += 1
                    elif best == L:
                        seen["L"] += 1
                    else:
                        seen["big"] += 1
    check(seen["none"] > 0 and seen["L"] > 0 and seen["big"] > 0,
          "B_hat cases not covered: %s" % seen)
    # exact fourth root on powers and neighbours
    for r in (0, 1, 2, 3, 5, 10, 37, 100):
        for y in (F(r ** 4), F(r ** 4 + 1)):
            got = floor4(y)
            check(got ** 4 <= y < (got + 1) ** 4, "floor4 at %s" % y)
        if r > 0:
            y = F(r ** 4 - 1)
            got = floor4(y)
            check(got ** 4 <= y < (got + 1) ** 4, "floor4 below %s" % y)
            check(got == r - 1, "floor4 below a power")
    # runtime: O(log(nL)) binary-search steps are O(nL) for n >= 1
    for n in (1, 2, 3, 10, 1000):
        for L in (2, 3, 16, 500):
            check((n * L + 2).bit_length() <= n * L + 2, "log(nL) <= nL")
    return COUNT - start


# ------------------------------------------------------------------ [D]
def block_d():
    global COUNT
    start = COUNT
    caught = 0
    total = 0

    def mutation(cond_should_fail, msg):
        nonlocal caught, total
        total += 1
        check(not cond_should_fail, "mutation survived: " + msg)
        caught += 1

    # M1: A_+ = 911 fails the junction at L = 2, s = 3
    lo, hi = ln_bounds(2)
    mutation(F(15000) * 2 * (3 + lo) <= F(911) * 81 * 3 / 2, "A_+ = 911")
    # M2: s = floor(t) at t = 7/2 violates t <= s
    t = F(7, 2)
    mutation(t <= 3, "s = floor(t)")
    # M3: K = 1.4e12 is too small for the B = L comparison
    mutation(F(15000) <= F(14, 10) * 10 ** 12 * C_EQ, "K = 1.4e12")
    # M4: c_B = 1/50000 is not justified by X5(2)
    mutation(F(1, 50000) <= C_B, "c_B = 1/50000")
    # M5: c_= = 1e-7 is not justified by X5(3)
    mutation(F(1, 10 ** 7) <= C_EQ, "c_= = 1e-7")
    # M6: rounding the fourth root up
    y = F(82)  # 3^4 = 81 < 82 < 256 = 4^4
    mutation((floor4(y) + 1) ** 4 <= y, "rounded fourth root")
    # M7: B_hat ignoring the L test (qual_L false, floor4 = L)
    L, s, Kp = 5, 3, 1
    lo, hi = ln_bounds(L)
    n = Kp * A_EQ * L * (s + hi) - 1
    check(floor4(F(n * L, Kp * A_PLUS * s)) == L, "M7 setup")
    mutation(b_hat_closed(n, L, s, Kp, hi) is not None, "B_hat without qual_L")
    # M8: A_= = 14999 is below the audited X5(3) upper constant
    mutation(A_EQ - 1 >= 15000, "A_= = 14999")
    check(total == caught, "mutation accounting")
    return COUNT - start


def main():
    counts = (block_a(), block_b(), block_c())
    if counts != (2408, 1586, 1019):
        raise SystemExit("FAIL: block counts changed: %s" % (counts,))
    if "--mutate" in sys.argv[1:]:
        if block_d() != 10:
            raise SystemExit("FAIL: mutation block count changed")
    print("OK: %d exact checks passed" % COUNT)


if __name__ == "__main__":
    main()
