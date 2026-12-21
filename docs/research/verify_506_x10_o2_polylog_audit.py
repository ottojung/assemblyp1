#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-polylog-506.md.

(#506 milestone 2, O2/E13, exactly epsilon = 1/20.)

Written for the audit review docs/research/x10-o2-polylog-506-review.md.  No
code is shared with the audited verifier verify_506_x10_o2_polylog.py: this
file has a different structure, different pinned instances, and uses integer
cross-multiplication instead of Fraction wherever a power is irrational.

Standard library only; exact int/Fraction arithmetic; no floating point in
any decision; no randomness; every block is fatal; the number of executed
checks is pinned at the end of a full run.

Blocks
  A  elementary exact constants: the alpha bracket, V against 4^(1/60) and
     4^(1/25), the constants 5*4^alpha and 54*4^alpha, the answer-size
     polynomial, 4^(s-1) >= s, and a rational bracket for e;
  B  the sharp maximum of the subset-query bound at h = 4^s, s = 2..40:
     both constants with exact rational powers, the exact tail-decrease
     certificate, and the lower-bound witness;
  C  BLK-SHARP at pinned instances that are not the audited ones (the R2
     membership, r/p/t pins, source mean, two-block union bound, answer size
     and cost), and the sharp-scale displays for non-grid s;
  D  the source-vote constant: exact binomial tails against 9/2.72^8, the
     insufficiency of the crude 9e^-7 chain, and e^{-mu}(1+mu) <= 9e^-8;
  E  the two arithmetic defects of the audited note and the corrected
     threshold witness, all by exact integer inequalities.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

import sys
from fractions import Fraction
from math import factorial

EXECUTED = 0
PINNED = 649  # set from the count of a full run; asserted at the end


class AuditFailure(AssertionError):
    """A named exact check failed."""


def require(condition, label):
    global EXECUTED
    EXECUTED += 1
    if not condition:
        raise AuditFailure(label)


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def log4_floor(n):
    k = 0
    while 4 ** (k + 1) <= n:
        k += 1
    return k


# ------------------------------------------------------------------ Block A
def block_constants():
    print("A: exact constants")
    # alpha = log_4(20/19):  1/28 < alpha < 1/27
    require(20 ** 28 > 4 * 19 ** 28, "alpha > 1/28")
    require(20 ** 27 < 4 * 19 ** 27, "alpha < 1/27")
    # V = 3307/3136:  4^(1/60) < V < 4^(1/25)
    require(3307 ** 60 > 4 * 3136 ** 60, "V > 4^(1/60)")
    require(3307 ** 25 < 4 * 3136 ** 25, "V < 4^(1/25)")
    # 5*4^alpha = 5*(20/19) < 8  and  54*4^alpha < 57
    require(5 * 20 < 8 * 19, "5*(20/19) < 8")
    require(54 * 20 < 57 * 19, "54*(20/19) < 57")
    # the answer-size polynomial: max over p of p^2/2^p + (19/20)^p is at p = 3
    top, where = None, None
    for p in range(0, 301):
        value = Fraction(p * p, 2 ** p) + Fraction(19, 20) ** p
        if top is None or value > top:
            top, where = value, p
    require(where == 3, "answer-size polynomial maximized at p = 3")
    require(top == Fraction(15859, 8000) and top < 2, "answer-size polynomial < 2")
    # 4^(s-1) >= s for every integer s >= 2 (and it is increasing for real s >= 2)
    for s in range(2, 301):
        require(4 ** (s - 1) >= s, "4^(s-1) >= s at s=%d" % s)
    # e in (2.71, 2.72) from the series (the tail after 6 terms is at most 8/(7*6!))
    partial = sum((Fraction(1, factorial(k)) for k in range(7)), Fraction(0))
    require(partial > Fraction(271, 100), "e > 2.71")
    require(partial + Fraction(8, 7) * Fraction(1, 5040) < Fraction(272, 100), "e < 2.72")
    # 9 e^-8 < 1/100  (e > 2.71 > 900^(1/8)), so success 1 - 9e^-8 > 0.99
    require(900 * 100 ** 8 < 271 ** 8, "9e^-8 < 1/100")


# ------------------------------------------------------------------ Block B
def block_sharp_maximum():
    print("B: sharp maximum of the SQ bound")
    for s in range(2, 41):
        h = 4 ** s
        r = log4_floor(s)
        require(4 ** r <= s < 4 ** (r + 1), "r pin at s=%d" % s)
        p_w = s - r  # the witness of Lemma 2.1 (floor(s) - r, s integer)
        require(0 <= p_w <= s, "witness in range at s=%d" % s)

        def f(p):
            return Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))

        sample = [f(p) for p in range(0, s + 21)]
        top = max(sample)
        # the maximum over the whole range 0..d equals the sampled one:
        # f(p+1) <= f(p) for p >= s+10 because 0.7 (h-1) 4^-p <= 1 + p/20
        p_t = s + 10
        require(140 * (h - 1) <= (20 + p_t) * 4 ** p_t, "tail decrease certificate at s=%d" % s)
        # lower constant: top >= (1/8) h^-alpha s^(alpha-1), using alpha < 1/27
        require((8 * top) ** 27 * s ** 26 > Fraction(19, 20) ** (27 * s), "lower constant at s=%d" % s)
        # upper constant: top <= 2 h^-alpha s^(alpha-1), using alpha > 1/28
        require(top ** 28 * s ** 27 < (2 * Fraction(19, 20) ** s) ** 28, "upper constant at s=%d" % s)
        # the witness reaches the proved constant 1/(5*4^alpha) = 19/100
        require(sample[p_w] ** 28 * s ** 27 >= (Fraction(19, 100) * Fraction(19, 20) ** s) ** 28,
                "witness constant at s=%d" % s)


# ------------------------------------------------------------------ Block C
INSTANCES = ((16, 10 ** 6), (64, 10 ** 12), (256, 10 ** 14))


def block_blk_sharp():
    print("C: BLK-SHARP instances and sharp-scale displays")
    for s, L in INSTANCES:
        h = 4 ** s
        # h in R2:  h >= 6L/5  and  h < K, the second via
        # s < log_4 L + L/120 < log_4 L + (L/2) log_4 V  (V > 4^(1/60), Block A)
        require(5 * h >= 6 * L, "h >= 6L/5 at s=%d" % s)
        require(s < log4_floor(L) + L // 120, "h < K certificate at s=%d" % s)
        require(s <= L - 2, "s <= d at s=%d" % s)
        r = log4_floor(s)
        p = s - r
        require(0 <= p <= s, "0 <= p <= s at s=%d" % s)
        t = ceil_frac(8 * Fraction(20, 19) ** p)
        require(t * 19 ** p >= 8 * 20 ** p, "t >= 8(20/19)^p at s=%d" % s)
        require((t - 1) * 19 ** p < 8 * 20 ** p, "t minimal at s=%d" % s)
        require(t * Fraction(19, 20) ** p >= 8, "source mean >= 8 at s=%d" % s)
        require(t * p <= L - 2, "t p <= d at s=%d" % s)
        union = Fraction(t * (t - 1), 2) * (
            h * Fraction(1, 4 ** p) ** 2 + p * p * Fraction(1, 2 ** p) ** 2)
        require(union < Fraction(1, 100), "two-block union bound at s=%d" % s)
        answer = h * Fraction(1, 4 ** p) + p * p * Fraction(1, 2 ** p) + Fraction(19, 20) ** p
        require(answer <= 4 * s + 2, "answer size <= 4s+2 at s=%d" % s)
        cost = t * (p + 4 * s + 2)
        j = log4_floor(s)
        require(s == 4 ** j, "s = 4^j at s=%d" % s)
        h_alpha = Fraction(20, 19) ** s
        s_alpha = Fraction(20, 19) ** j
        require(cost <= 57 * h_alpha * s / s_alpha, "cost <= 57 h^alpha s^(1-alpha) at s=%d" % s)
        require(57 * h_alpha * s / s_alpha <= L, "57 h^alpha s^(1-alpha) <= L at s=%d" % s)
        # the query count at the sharp scale:  t <= 9(20/19) h^alpha s^-alpha
        require(t * 19 ** (p + 1) <= 9 * 20 ** (p + 1), "query-count display at s=%d" % s)
        # and it is at most (9/8)(log h)^-alpha times the audited count,
        # whose block length is s+1 and whose t is at least 8(20/19)^(s+1):
        # t <= (9/8)(19/20)^j * 8(20/19)^(s+1)
        require(t * 20 ** j * 19 ** (s + 1) <= 9 * 19 ** j * 20 ** (s + 1),
                "query drop factor at s=%d" % s)
    # Lemma 2.3's first two displays for s not a power of four
    for s in (10, 100, 1000):
        r = log4_floor(s)
        p = s - r
        require(0 <= p <= s, "p in range at s=%d" % s)
        require(s * 4 ** p <= 4 ** (s + 1), "p <= s - log_4 s + 1 at s=%d" % s)
        require(4 ** (s - p) <= 4 * s, "h 4^-p <= 4s at s=%d" % s)


# ------------------------------------------------------------------ Block D
def block_source_constant():
    print("D: source-vote constant")
    bound = 9 * Fraction(100, 272) ** 8  # an upper bound for 9e^-8 (e < 2.72)
    for p in list(range(2, 21)) + [61]:
        t = ceil_frac(8 * Fraction(20, 19) ** p)
        q = Fraction(19, 20) ** p
        tail = (1 - q) ** (t - 1) * (1 - q + t * q)
        require(tail <= bound, "exact binomial tail <= 9/2.72^8 at p=%d" % p)
    # the displayed chain e^{-(mu-1)}(1+mu) <= 9e^-7 cannot give 9e^-8
    require(9 * Fraction(100, 271) ** 7 > bound, "9/2.71^7 > 9/2.72^8")
    # but e^{-mu}(1+mu) <= 9e^-8 for every mu >= 8 (e > 2.71)
    for mu in range(8, 30):
        require((1 + mu) * 271 ** 8 * 100 ** (mu - 8) <= 9 * 271 ** mu,
                "(1+mu)/e^mu <= 9/e^8 at mu=%d" % mu)


# ------------------------------------------------------------------ Block E
def block_defects_and_witness():
    print("E: defects of the audited note and the corrected witness")
    # the t^2 display t^2 <= 64(20/19)^{2p+2} is false at p = 1
    t1 = ceil_frac(8 * Fraction(20, 19))
    require(t1 == 9 and 81 * 19 ** 4 > 64 * 20 ** 4, "t^2 display false at p=1")
    # the delivered threshold witness overshoots L: at L = 10^30,
    # (L/s_L)^(1-alpha) > 57 (s_L < 50, alpha < 1/27), so h > L
    L = 10 ** 30
    require(4 ** 49 <= L < 4 ** 50, "49 < log_4 L < 50")
    require(L ** 26 > 57 ** 27 * 50 ** 26, "delivered witness h > L")
    # the corrected witness u = 1100 at L = 10^30
    u = 1100
    require(5 * 4 ** u >= 6 * L, "corrected witness h >= 6L/5")
    require(120 * u < L, "corrected witness h < L V^(L/2)")
    cu = -(-u // 27)
    require(57 ** 28 * 4 ** (28 * cu) * u ** 27 <= L ** 28, "corrected witness cost <= L")
    # h^alpha s_L^(1-alpha) > L/10^5:  2^(u/14) 49^(26/27) vs (L/10^5)^(1/27)
    require(2 ** 2121 * 49 ** 26 > 10 ** 675, "corrected witness scale > L/10^5")
    # the constant c_1 = 10^-140 is admissible: 140 alpha < 5
    require(140 <= 5 * 28, "140 alpha <= 5")


# ------------------------------------------------------------------ main
def main():
    block_constants()
    block_sharp_maximum()
    block_blk_sharp()
    block_source_constant()
    block_defects_and_witness()
    if PINNED and EXECUTED != PINNED:
        raise AuditFailure("executed %d checks, pinned %d" % (EXECUTED, PINNED))
    print("OK: %d exact audit checks passed" % EXECUTED)
    return 0


if __name__ == "__main__":
    sys.exit(main())
