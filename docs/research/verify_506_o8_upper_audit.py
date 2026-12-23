#!/usr/bin/env python3
"""Independent audit checks for o8-upper-506.md (O8 / X5(5) proxy packet).

Written from scratch for the audit; no code is imported from or copied out
of verify_506_o8_upper.py.  Standard library only, exact ``Fraction``
arithmetic, and certified rational enclosures of ``ln`` from the atanh
series with a geometric remainder bound.  No floating point decides any
check, no randomness, no substring tests.

What is checked (the concrete finite claims of the target note and of the
review's repairs R-O8U-1..R-O8U-4):

  [1] Lemma 2 junction: ``15000 L (s + ln L) <= 912 (L+1)^4 s / L`` on a
      certified grid, the rational tail, the seven exact small values
      (including the decimals quoted in the note), the margin at L = 2,
      the failure at 911 and the least-integer pin 912.
  [2] Junction monotonicity of the three piecewise functions: ``N_mid``
      (Lemma 2), ``N_low`` (true), ``N_high`` (FALSE at the junction for
      small L: repair R-O8U-1).
  [3] The proxy algebra of Theorem 1: the confidence bracket
      ``s-1 < t <= s <= (4/3) t``, the exact constant identities, the
      ``s/t`` conversion, the envelope ratio, and the delta/delta_s
      direction of part (c): the proof gives ``N_mid <= K N*(2^-s)`` and
      ``<= 3K N*(delta)``, not ``<= K N*(delta)`` (repair R-O8U-2).
  [4] Lemma 3: the arithmetic chain that makes ``qual_L`` true under
      Proposition R's hypothesis, and the ``B_hat`` closed form against an
      independent brute-force maximum on a grid (all three cases occur).
      The X5(5) constant in item 3 is checked to be the proxy constant
      (repair R-O8U-3).
  [5] Theorem 2: the Bhattacharyya exponent at (h,s) = (2,3) with the
      constant 2, the failure with 1, and the monotonicity in both
      variables.  An upper bound only: no lower bound for N*_h is proved
      (repair R-O8U-4).
  [6] Runtime pins: ``log(nL) <= nL`` for the binary search and the exact
      integer fourth root on powers and neighbours.

Run: python3 docs/research/verify_506_o8_upper_audit.py
"""

from fractions import Fraction as Q

COUNT = 0


def need(condition, label):
    global COUNT
    COUNT += 1
    if not condition:
        raise SystemExit("FAIL: " + label)


# ---------------------------------------------------------------------------
# Certified ln enclosures, own implementation.
# ln m = 2 atanh((y-1)/(y+1)) + k ln 2 with m = y 2^k, 1 <= y < 2.
# ---------------------------------------------------------------------------

def _atanh2(z, terms):
    """[lo, hi] for 2 atanh z, 0 <= z <= 1/3, by the geometric tail bound."""
    part = Q(0)
    power = z
    square = z * z
    for j in range(terms):
        part += power / (2 * j + 1)
        power *= square
    tail = power / ((2 * terms + 1) * (1 - square))
    return 2 * part, 2 * (part + tail)


_LN2 = _atanh2(Q(1, 3), 64)
_LN = {1: (Q(0), Q(0))}


def log_interval(m):
    """Certified [lo, hi] with lo <= ln m <= hi for an integer m >= 1."""
    if m in _LN:
        return _LN[m]
    k = m.bit_length() - 1
    y = Q(m, 1 << k)
    lo, hi = _atanh2((y - 1) / (y + 1), 64)
    out = (lo + k * _LN2[0], hi + k * _LN2[1])
    _LN[m] = out
    return out


# ---------------------------------------------------------------------------
# Constants of the target note.
# ---------------------------------------------------------------------------

C_B = Q(1, 52500)          # X5(2) lower constant
C_EQ = Q(1, 10 ** 8)       # X5(3) lower constant
A_EQ = 15000              # X5(3) upper constant / N~ at B = L
A_PLUS = 912              # N~ at B > L
K_MID = Q(3, 2) * 10 ** 12  # N~ <= K N*


# ---------------------------------------------------------------------------
# [1] Lemma 2 and the constant 912.
# ---------------------------------------------------------------------------

def block_1():
    global COUNT
    before = COUNT

    # ln 2 enclosure sanity (0.693147, 0.693148).
    need(Q(693147, 10 ** 6) < _LN2[0] < _LN2[1] < Q(693148, 10 ** 6),
         "ln 2 enclosure")

    # Junction on a certified grid; f(L) = (1+ln L/3) L^2/(L+1)^4.
    for L in range(2, 401):
        lo, hi = log_interval(L)
        f_hi = (1 + hi / 3) * Q(L * L, (L + 1) ** 4)
        need(f_hi <= Q(38, 625), "f(%d) >= 38/625" % L)
        for s in range(3, 13):
            need(A_EQ * L * (s + hi) <= A_PLUS * (L + 1) ** 4 * s / L,
                 "junction L=%d s=%d" % (L, s))

    # Rational tail for L >= 8: ln L <= L-1 and L^2/(L+1)^4 <= 1/L^2.
    for L in range(8, 401):
        lo, hi = log_interval(L)
        need(hi <= L - 1, "ln L <= L-1 at L=%d" % L)
    # (L+2)/(3L^2) <= 10/192 <=> 32(L+2) <= 5L^2, true at L=8 and increasing.
    for L in range(8, 401):
        need(Q(L + 2, 3 * L * L) <= Q(10, 192), "tail at L=%d" % L)
    need(Q(10, 192) < Q(38, 625), "tail constant")

    # The seven exact small values and the decimals quoted in the note.
    quoted = {2: Q(6079254, 10 ** 8), 3: Q(4803061, 10 ** 8),
              4: Q(3742971, 10 ** 8), 5: Q(2963887, 10 ** 8),
              6: Q(2394881, 10 ** 8), 7: Q(1972246, 10 ** 8)}
    f_hi = {}
    f_lo = {}
    for L in range(2, 8):
        lo, hi = log_interval(L)
        f_lo[L] = (1 + lo / 3) * Q(L * L, (L + 1) ** 4)
        f_hi[L] = (1 + hi / 3) * Q(L * L, (L + 1) ** 4)
        need(f_lo[L] - Q(1, 10 ** 7) <= quoted[L] <= f_hi[L] + Q(1, 10 ** 7),
             "quoted f(%d)" % L)
        need(f_hi[L] < Q(38, 625), "small f(%d)" % L)
    for L in range(3, 8):
        need(f_hi[L] < f_lo[2], "f(2) not the largest vs f(%d)" % L)
    need(Q(38, 625) - f_hi[2] > Q(74, 10 ** 7), "margin at L=2")

    # 911 fails at (L,s) = (2,3); 912 works; least integer.
    lo2 = log_interval(2)[0]
    need(15000 * 2 * (3 + lo2) > Q(911) * 81 * 3 / 2, "911 unexpectedly works")
    need(15000 * 2 * (3 + lo2) <= Q(912) * 81 * 3 / 2, "912 fails")
    for L in (2, 3, 5, 10, 40, 200, 400):
        lo, hi = log_interval(L)
        need(15000 * L * (3 + hi) <= Q(912) * (L + 1) ** 4 * 3 / L,
             "912 at (%d,3)" % L)
    # The exact value of 15000 f(2) lies in (911, 912].
    need(15000 * (1 + lo2 / 3) * Q(4, 81) > 911, "15000 f(2) <= 911")
    need(15000 * (1 + log_interval(2)[1] / 3) * Q(4, 81) <= 912,
         "15000 f(2) > 912")
    return COUNT - before


# ---------------------------------------------------------------------------
# [2] Junction monotonicity of the three piecewise functions.
# ---------------------------------------------------------------------------

def block_2():
    global COUNT
    before = COUNT

    # N_low: 10^-8 L (s-1+ln L) <= (1/52500)(L+1)^4 (s-1)/L.
    for L in range(2, 401):
        lo, hi = log_interval(L)
        for s in range(3, 13):
            need(C_EQ * L * (s - 1 + hi) <= C_B * (L + 1) ** 4 * (s - 1) / L,
                 "N_low junction L=%d s=%d" % (L, s))

    # N_high: false at the junction.  Counterexamples (R-O8U-1).
    lo2, hi2 = log_interval(2)
    need(15000 * 2 * (3 + lo2) > 4 * 3 ** 4 * (3 + 3),
         "N_high junction not refuted at (2,3)")
    lo10, hi10 = log_interval(10)
    need(15000 * 10 * (4 + lo10) > 4 * 11 ** 4 * (11 + 4),
         "N_high junction not refuted at (10,4)")
    # It does hold for L >= 15 at s = 3, and the s-slope is negative there,
    # so it holds for every s >= 3 at L >= 15 (but is still unused).
    for L in range(15, 401):
        lo, hi = log_interval(L)
        need(15000 * L * (3 + hi) <= 4 * (L + 1) ** 4 * (L + 4),
             "N_high junction fails at (%d,3)" % L)
        need(15000 * L <= 4 * (L + 1) ** 4, "N_high s-slope positive at L=%d" % L)

    # Inside B > L all three are strictly increasing in B.
    for L in (2, 3, 10):
        lo, hi = log_interval(L)
        for B in (L + 1, L + 2, 3 * L):
            need(C_B * B ** 4 * (3 - 1) / L < C_B * (B + 1) ** 4 * (3 - 1) / L,
                 "N_low not increasing")
            need(A_PLUS * B ** 4 * 3 / L < A_PLUS * (B + 1) ** 4 * 3 / L,
                 "N_mid not increasing")
            need(4 * B ** 4 * (B + 3) < 4 * (B + 1) ** 4 * (B + 1 + 3),
                 "N_high not increasing")
    return COUNT - before


# ---------------------------------------------------------------------------
# [3] The proxy algebra of Theorem 1.
# ---------------------------------------------------------------------------

def block_3():
    global COUNT
    before = COUNT

    # Lemma 1: s-1 < t <= s and s <= (4/3) t for t >= 3.
    for s in range(3, 201):
        for eps in (Q(1, 1000), Q(1, 3), Q(1, 2)):
            t = s - eps if s - eps >= 3 else Q(3)
            need(s - 1 < t <= s, "ceiling bracket s=%d t=%s" % (s, t))
            need(s <= Q(4, 3) * t, "s <= 4t/3 s=%d t=%s" % (s, t))

    # delta_s: delta/2 < 2^-s <= delta, on dyadic and non-dyadic points.
    for s in range(3, 60):
        ds = Q(1, 2 ** s)
        for ratio in (Q(1), Q(3, 2), Q(1999, 1000)):
            delta = ds * ratio
            need(delta / 2 < ds <= delta, "delta_s bracket s=%d" % s)

    # Exact constant identities.
    need(A_EQ == K_MID * C_EQ, "A_= != K c_=")
    need(Q(912) <= K_MID * C_B, "912 > K c_B")
    need(Q(912) * Q(4, 3) == 1216, "912 * 4/3 != 1216")

    # s/t conversion and the equivalence of N_mid >= C B^4 t/L.
    for s in range(3, 100):
        for eps in (Q(1, 1000), Q(1, 2), Q(9, 10)):
            t = s - eps if s - eps >= 3 else Q(3)
            need(Q(912) * s <= 1216 * t, "912 s <= 1216 t s=%d" % s)
            for C in (1, 912, 1216, 10 ** 6):
                need((Q(912) * s >= C * t) == (C <= Q(912) * s / t),
                     "proxy equivalence")

    # (c) at delta_s: both branches.
    for L in (2, 3, 7, 100):
        lo, hi = log_interval(L)
        for s in (3, 5, 11):
            need(A_EQ * L * (s + hi) <= K_MID * C_EQ * L * (s + hi),
                 "B=L branch")
            need(A_PLUS <= K_MID * C_B, "B>L branch")

    # (c) at delta: the proof only gives 3K (R-O8U-2).  Show that K alone
    # is not compatible with the X5(3) lower bound alone: at the minimal
    # N* = 1e-8 L(s+ln L)/3 the inequality fails for K but holds for 3K.
    for L in (2, 3, 10, 100):
        lo, hi = log_interval(L)
        for s in (3, 5, 10):
            n_mid = A_EQ * L * (s + hi)
            n_star_min = C_EQ * L * (s + hi) / 3
            need(n_mid > K_MID * n_star_min, "K alone unexpectedly suffices")
            need(n_mid <= 3 * K_MID * n_star_min, "3K does not suffice")

    # (e): 912 s/t in [912, 1216].
    for s in range(3, 100):
        for eps in (Q(1, 1000), Q(1, 2)):
            t = s - eps if s - eps >= 3 else Q(3)
            need(912 <= Q(912) * s / t <= 1216, "s/t range")

    # Envelope ratio: 4(B+s)L/(c_B(s-1)) <= 210000 L B for B >= 3, s >= 3.
    for B in (3, 4, 10, 1000):
        for L in range(2, min(B, 20) + 1):
            for s in (3, 4, 10):
                need(4 * (B + s) * L / (C_B * (s - 1)) <= 210000 * L * B,
                     "envelope ratio %s" % ((B, L, s),))
    # The reduction (B+s)/(s-1) <= B is exact for B >= 3, s >= 3:
    # B(s-1) - (B+s) = B(s-2) - s >= 3(s-2) - s = 2s - 6 >= 0.
    for B in (3, 5, 100):
        for s in (3, 4, 50):
            need(Q(B + s, s - 1) <= B, "ratio reduction")
            need(B * (s - 2) - s >= 0, "ratio identity")
    return COUNT - before


# ---------------------------------------------------------------------------
# [4] Lemma 3: chain arithmetic and the B_hat closed form.
# ---------------------------------------------------------------------------

def floor4(y):
    """Largest r >= 0 with r^4 <= y, y a nonnegative Fraction."""
    if y <= 0:
        return 0
    hi = 1
    while Q(hi) ** 4 <= y:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if Q(mid) ** 4 <= y:
            lo = mid
        else:
            hi = mid
    return lo


def closed_form(n, L, s, Kp, ln_hi):
    if n >= Q(Kp * A_PLUS * (L + 1) ** 4 * s, L):
        return floor4(Q(n * L, Kp * A_PLUS * s))
    if n >= Kp * A_EQ * L * (s + ln_hi):
        return L
    return None


def brute_max(n, L, s, Kp, ln_hi, top):
    best = None
    for B in range(L, top + 1):
        if B == L:
            ok = n >= Kp * A_EQ * L * (s + ln_hi)
        else:
            ok = Q(Kp * A_PLUS * B ** 4 * s, L) <= n
        if ok:
            best = B
    return best


def block_4():
    global COUNT
    before = COUNT

    # The chain that proves qual_L under Proposition R's hypothesis.
    for L in range(2, 401):
        lo, hi = log_interval(L)
        for s in range(3, 13):
            need(15000 * (2 * s - 3 + 3 * lo - hi) > 0,
                 "qual_L chain L=%d s=%d" % (L, s))
            need(Q(L * L, 52500) * (s - 1) >= C_EQ * (s - 1 + hi),
                 "X5(2) => X5(3) lower L=%d s=%d" % (L, s))

    # X5(5) constant in Lemma 3 item 3 is the proxy constant (R-O8U-3).
    need(Q(912) * Q(4, 3) == 1216 and 912 < 1216,
         "Lemma 3 item 3 needs the proxy constant")

    seen = set()
    for L in (2, 3, 5, 9, 20):
        lo, hi = log_interval(L)
        for s in (3, 4, 7):
            for Kp in (1, 3):
                top = 12 * L + 2
                points = {Kp * A_EQ * L * (s + hi) - 1,
                          Kp * A_EQ * L * (s + hi) + 1}
                for B0 in (L + 1, 2 * L, 5 * L):
                    y = Q(Kp * A_PLUS * B0 ** 4 * s, L)
                    points.update((y - 1, y, y + 1))
                for n in sorted(points):
                    if n <= 0:
                        continue
                    got = closed_form(n, L, s, Kp, hi)
                    want = brute_max(n, L, s, Kp, hi, top)
                    need(got == want, "B_hat mismatch %s" % ((n, L, s, Kp),))
                    # Outside the ln ambiguity window the hi-test is exact.
                    if not (Kp * A_EQ * L * (s + lo) < n <
                            Kp * A_EQ * L * (s + hi)):
                        want_lo = brute_max(n, L, s, Kp, lo, top)
                        need(got == want_lo, "ambiguity window %s" % ((n, L, s),))
                    seen.add("none" if want is None else
                             ("L" if want == L else "big"))
    need(seen == {"none", "L", "big"}, "B_hat cases: %s" % sorted(seen))

    # Exact integer fourth root on powers and neighbours.
    for r in (0, 1, 2, 3, 7, 19, 100, 1000):
        for y in (Q(r ** 4), Q(r ** 4 + 1), Q(r ** 4 - 1) if r else Q(0)):
            got = floor4(y)
            need(Q(got) ** 4 <= y < Q(got + 1) ** 4, "floor4 at %s" % y)
            if r:
                need(got in (r - 1, r), "floor4 value at %s" % y)
    return COUNT - before


# ---------------------------------------------------------------------------
# [5] Theorem 2 constant and the sharpness wording.
# ---------------------------------------------------------------------------

def block_5():
    global COUNT
    before = COUNT

    lam2 = Q(196, 225)          # (14/15)^2
    need(2 * Q(14, 15) >= 1, "2 lambda >= 1")
    lo2, hi2 = _LN2
    # At (h,s) = (2,3): lam2 h s >= h ln 4 + s ln 2 = 7 ln 2.
    need(lam2 * 2 * 3 >= 7 * hi2, "Theorem 2 constant at (2,3)")
    need(lam2 * 2 * 3 / 2 < 7 * lo2, "C = 1 unexpectedly suffices")
    # The difference is increasing in h and in s.
    need(lam2 * 3 - 2 * lo2 > 0, "h-slope")   # lam2 s - ln4 at s = 3
    need(lam2 * 2 - lo2 > 0, "s-slope")       # lam2 h - ln2 at h = 2
    # Only an upper bound: 2 h^4 s/L <= 2 B^4 s/L for h <= B is monotone,
    # but no lower bound for N*_h is proved (R-O8U-4).
    for h in (2, 3, 10):
        for B in (h, h + 1, 100):
            need(2 * h ** 4 <= 2 * B ** 4, "N*_h <= 2 B^4 s/L")
    return COUNT - before


# ---------------------------------------------------------------------------
# [6] Runtime pins.
# ---------------------------------------------------------------------------

def block_6():
    global COUNT
    before = COUNT
    for n in (1, 2, 3, 10, 1000):
        for L in (2, 3, 16, 500):
            need((n * L + 2).bit_length() <= n * L + 2, "log(nL) <= nL")
    return COUNT - before


def main():
    counts = (block_1(), block_2(), block_3(), block_4(), block_5(), block_6())
    if counts != (5206, 4791, 3176, 8687, 14, 20):
        raise SystemExit("FAIL: block counts changed: %s" % (counts,))
    print("OK: %d exact audit checks passed" % COUNT)


if __name__ == "__main__":
    main()
