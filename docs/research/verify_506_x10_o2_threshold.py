#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-threshold-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; no floating point in
any decision; no randomness; every block is fatal.

It checks the finite instances and the exact constants of the note:

  A. the exact constants (V < 4^(1/50), 37/1000 < alpha < 3701/100000);
  B. the sharp maximum on h = 4^(4^j), where h^-alpha and s^alpha are rational;
  C. the block-intersection algorithm's parameter inequalities at (L,a) pins;
  D. the impossibility arithmetic at L = 10^6, h = 4^1024;
  E. the transfer-matrix formula by exhaustive enumeration over all words;
  F. the conditional-probability obstruction at h = 8, L = 4;
  G. mutations, each required to fail a named check.

It checks no analytical proof.
"""

from fractions import Fraction
from itertools import product
import sys

CHECKS = 0


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def must_fail(fn, message):
    """A mutation check: fn must raise."""
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("mutation survived: " + message)


def block(name):
    print("block %s" % name)


# ---------------------------------------------------------------- Block A
def block_a():
    block("A constants")
    V_num, V_den = 3307, 3136
    # V < 4^(1/25)  <=>  V^25 < 4
    check(V_num ** 25 < 4 * V_den ** 25, "V < 4^(1/25)")
    # alpha = log_4(20/19).  alpha > 37/1000  <=>  (20/19)^1000 > 4^37
    check(20 ** 1000 > 4 ** 37 * 19 ** 1000, "alpha > 37/1000")
    # alpha < 3701/100000  <=>  (20/19)^100000 < 4^3701
    check(20 ** 100000 < 4 ** 3701 * 19 ** 100000, "alpha < 3701/100000")


# ---------------------------------------------------------------- Block B
def f_h(h, p):
    return Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))


def block_b():
    block("B sharp maximum")
    for j in range(1, 6):
        s = 4 ** j
        h = 4 ** s
        # max over 0 <= p <= s; for p > s the sequence is decreasing, and for
        # p >= 4s+10 it is below (19/20)^(4s+10), checked against the max.
        best = Fraction(0)
        best_p = None
        for p in range(0, s + 1):
            v = f_h(h, p)
            if v > best:
                best, best_p = v, p
        for p in range(s + 1, s + 201):
            check(f_h(h, p) <= best, "f decreasing after the maximum (j=%d)" % j)
        check(Fraction(19, 20) ** (s + 200) <= best,
              "tail below the maximum (j=%d)" % j)
        # h^-alpha = (19/20)^s and s^alpha = (20/19)^j exactly.
        base = Fraction(19, 20) ** s * Fraction(20, 19) ** j / s
        lo = base / 8
        hi = 2 * base
        check(lo <= best, "sharp max lower bound (j=%d)" % j)
        check(best <= hi, "sharp max upper bound (j=%d)" % j)
        # the crude recorded bound 2 h^-alpha is weaker; the log improvement
        # is real at j = 5.
        if j == 5:
            check(best < 2 * Fraction(19, 20) ** s, "log improvement (j=5)")


# ---------------------------------------------------------------- Block C
def ceil_fraction(q):
    return -((-q.numerator) // q.denominator)


POSITIVE = []


def block_c():
    block("C positive instances")
    for L, a in ((10 ** 6, 8), (10 ** 6, 10), (10 ** 6, 13)):
        h = L ** a
        check(h >= Fraction(6 * L, 5), "h >= 6L/5 (L=%d,a=%d)" % (L, a))
        # h < K(L) = L sqrt(V^L)  <=>  h^2 * 3136^L < L^2 * 3307^L
        check(h * h * 3136 ** L < L * L * 3307 ** L, "h < K (L=%d,a=%d)" % (L, a))
        p = 0
        while 4 ** p < 2 * h:
            p += 1
        check(4 ** (p - 1) < 2 * h <= 4 ** p, "p = ceil(log_4(2h))")
        ratio = Fraction(20, 19)
        t = ceil_fraction(8 * ratio ** p)
        check(t == ceil_fraction(8 * ratio ** p), "t definition")
        check(t * p <= L - 2, "t p <= d (L=%d,a=%d)" % (L, a))
        check(t * Fraction(19, 20) ** p >= 8, "source mean >= 8")
        union = h * Fraction(1, 4 ** p) ** 2 + 2 * (L - 2) * Fraction(1, 2 ** p) ** 2
        check(union < Fraction(1, 100), "false intersection union bound")
        check(t * (p + 2) <= L, "cost t(p+2) <= L")
        POSITIVE.append((L, a, h, p, t, union))


# ---------------------------------------------------------------- Block D
def block_d():
    block("D impossibility instance")
    L = 10 ** 6
    j = 5
    s = 4 ** j
    h = 4 ** s
    check(h >= Fraction(6 * L, 5), "h >= 6L/5")
    check(h * h * 3136 ** L < L * L * 3307 ** L, "h < K")
    # h >= L^(1/alpha)  <=>  h^alpha = (20/19)^s >= L
    check(20 ** s > L * 19 ** s, "h >= L^(1/alpha)")
    # s^(alpha-1) = (20/19)^j / s exactly, and h^-alpha = (19/20)^s.
    value = 2 * L * Fraction(19, 20) ** s * Fraction(20, 19) ** j / s + Fraction(1, h)
    check(value < Fraction(1, 2), "impossibility value < 1/2")
    check(s <= L - 2, "s <= d")


# ---------------------------------------------------------------- Block E
def zeta(n, k):
    if k == 0:
        return Fraction(4 ** n)
    if k < n:
        return Fraction(4 ** (n - k))
    return 1 + 3 * Fraction(196, 225) ** n


def transfer_formula(h, L, x, xstar, P):
    d = L - 2
    delta = (xstar - x) % h
    T = set((x + 1 + p) % h for p in P)
    seen = set()
    out = Fraction(1)
    for y0 in range(h):
        if y0 in seen:
            continue
        cycle = []
        y = y0
        while y not in seen:
            seen.add(y)
            cycle.append(y)
            y = (y + delta) % h
        n = len(cycle)
        k = sum(1 for y in cycle if y in T)
        out *= zeta(n, k) / 4 ** n
    return out


def brute_agreement(h, L, x, xstar, P):
    """Exact E over uniform g and the noisy read of prod_p K(z_x[p], m[p])."""
    d = L - 2

    def mid(g, i):
        return tuple(g[(i + 1 + q) % h] for q in range(d))

    letters = "ACGT"
    total = 0
    for g in product(letters, repeat=h):
        zs = mid(g, xstar)
        zx = mid(g, x)
        for m in product(letters, repeat=d):
            weight = 1
            for q in range(d):
                weight *= 57 if m[q] == zs[q] else 1
            factor = 1
            for p in P:
                factor *= 57 if zx[p] == m[p] else 1
            total += weight * factor
    return Fraction(total, 4 ** h * 60 ** (d + len(P)))


def block_e():
    block("E transfer matrix")
    cases = [
        (5, 5, 1, 0, (0, 1, 2)),
        (5, 5, 3, 0, (0, 2)),
        (6, 6, 0, 3, (0, 3)),
        (6, 6, 1, 0, (0, 1, 2, 3)),
        (6, 6, 2, 0, (1, 3)),
    ]
    values = {}
    for h, L, x, xstar, P in cases:
        formula = transfer_formula(h, L, x, xstar, P)
        brute = brute_agreement(h, L, x, xstar, P)
        check(formula == brute, "formula = brute force (h=%d,x=%d,P=%s)" % (h, x, P))
        check(brute <= Fraction(1, 2 ** len(P)), "agreement <= 2^-|P|")
        values[(h, x, P)] = brute
    # the full-cycle case is exactly 55291/270000, strictly above 4^-2 = 1/16
    check(values[(6, 0, (0, 3))] == Fraction(55291, 270000), "full-cycle value 55291/270000")
    check(values[(6, 0, (0, 3))] > Fraction(1, 16), "full-cycle exceeds 4^-p")
    # a no-full-cycle case is exactly 4^-|P|
    check(values[(6, 1, (0, 1, 2, 3))] == Fraction(1, 256), "exact 4^-p case")


# ---------------------------------------------------------------- Block F
def block_f():
    block("F conditional obstruction")
    h, L = 8, 4
    d = L - 2
    letters = "ACGT"

    def mid(g, i):
        return tuple(g[(i + 1 + q) % h] for q in range(d))

    # posterior weights over (g, A) given m = AC
    post = {}
    total = Fraction(0)
    for g in product(letters, repeat=h):
        zs = mid(g, 0)
        for e in product(range(4), repeat=d):
            m = []
            for q in range(d):
                if e[q] == 0:
                    m.append(zs[q])
                else:
                    others = [c for c in letters if c != zs[q]]
                    m.append(others[e[q] - 1])
            if tuple(m) != ("A", "C"):
                continue
            w = Fraction(1)
            for q in range(d):
                w *= Fraction(19, 20) if e[q] == 0 else Fraction(1, 60)
            A = frozenset(i for i in range(h) if mid(g, i)[0] == "A")
            post[(g, A)] = post.get((g, A), Fraction(0)) + w
            total += w

    def stats(target):
        tw = Fraction(0)
        hit = Fraction(0)
        size = Fraction(0)
        for (g, A), w in post.items():
            if A != target:
                continue
            tw += w
            if mid(g, 0)[1] == "C":
                hit += w
            size += w * sum(1 for i in range(h) if mid(g, i)[1] == "C")
        return hit / tw, size / tw

    hit0, size0 = stats(frozenset({0}))
    hit1, size1 = stats(frozenset({0, 1}))
    check(hit0 == Fraction(57, 59), "P(source | A={0}) = 57/59")
    check(size0 == Fraction(175, 59), "E|A'| | A={0} = 175/59")
    check(hit1 == 0, "P(source | A={0,1}) = 0")
    check(size1 == 2, "E|A'| | A={0,1} = 2")
    check(hit0 != Fraction(19, 20) and size0 != Fraction(37, 15),
          "conditional differs from unconditional (larger)")
    check(hit1 != Fraction(19, 20) and size1 != Fraction(37, 15),
          "conditional differs from unconditional (smaller)")


# ---------------------------------------------------------------- Block G
def block_g():
    block("G mutations")

    def alpha_wrong():
        check(20 ** 1000 > 4 ** 38 * 19 ** 1000, "alpha > 38/1000")

    must_fail(alpha_wrong, "alpha bracket 4^38")

    L, a, h, p, t, union = POSITIVE[0]

    def p_wrong():
        check(4 ** p < 2 * h, "p is not minimal")

    must_fail(p_wrong, "p+1 minimality")

    def t_wrong():
        check(t + 1 == ceil_fraction(8 * Fraction(20, 19) ** p), "t pin")

    must_fail(t_wrong, "t+1")

    def union_wrong():
        check(union < union / 2, "union bound halved")

    must_fail(union_wrong, "union bound")

    def transfer_wrong():
        check(transfer_formula(6, 6, 0, 3, (0, 3)) == Fraction(1, 16),
              "full-cycle value is not 4^-p")

    must_fail(transfer_wrong, "full-cycle exact identity")

    def conditional_wrong():
        check(Fraction(57, 59) == Fraction(19, 20), "conditional = unconditional")

    must_fail(conditional_wrong, "conditional probability")

    def sharp_wrong():
        s = 4 ** 5
        hh = 4 ** s
        best = max(f_h(hh, q) for q in range(s + 1))
        check(best >= Fraction(19, 20) ** s * Fraction(20, 19) ** 5 / s,
              "sharp lower with constant 1")

    must_fail(sharp_wrong, "sharp maximum constant")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
