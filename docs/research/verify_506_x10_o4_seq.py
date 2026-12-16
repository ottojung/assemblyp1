#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-seq-506.md (#506, O4).

Standard library and fractions.Fraction only; exact integer/rational
arithmetic; no randomness.

  [A] Lemma SD: with D' = L//4 + 1, the target-pair counts N_e(T,C)
      agree between H_d(L) and H_{D'}(L) at every scanned lag
      e in 1..D, e != d, for 8 <= L <= 60 and every 1 <= d <= D <= L//4;
      multiplicities agree; at lag d the target pair differs (1 vs 0).
  [B] Exact one-read means by noise-mask enumeration at L = 8: the
      mean of Zbar_d^{T,C} equals the orientation-averaged (I-MEAN)
      value under H_d and under H_{D'}, and the gap is >= 98/(225L).
  [C] Exact one-read variance at L = 8 under H_{D'}: it obeys the exact
      Section 3 bound, and that bound is <= 1/(60 L) at L = 20000.
  [D] The exact law of Zbar_2^{T,C} at L = 8 differs between H_1 and
      H_3 (the Section 4 counterexample to single-lag attribution), and
      the exact KL ratio sum_{d<D,d!=e} KL_e / KL_e is <= 2 at L = 8
      (finite support only for the (Info-Off) conjecture).
  [E] Constants and text tokens.
"""

import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-seq-506.md"
GAPMAP = HERE / "m2-gap-map-506.md"

CHECKS = 0
FAILED = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(msg)


def H(L, d):
    w = ["A"] * L
    w[0] = "T"
    w[d] = "C"
    w[(d + 1) % L] = "G"
    return "".join(w)


def rc(w):
    return "".join({"A": "T", "C": "G", "G": "C", "T": "A"}[c]
                   for c in reversed(w))


def pair_count(w, e, a="T", c="C"):
    L = len(w)
    return sum(1 for i in range(L) if w[i] == a and w[(i + e) % L] == c)


# ---------------------------------------------------------------- [A]
def block_A():
    for L in range(8, 61):
        D = L // 4
        Dp = L // 4 + 1
        wR = H(L, Dp)
        for d in range(1, D + 1):
            wd = H(L, d)
            check(sorted(wd) == sorted(wR), "multiplicities L=%d d=%d" % (L, d))
            for e in range(1, D + 1):
                if e == d:
                    continue
                check(pair_count(wd, e) == 0,
                      "target pair zero, H_d, L=%d d=%d e=%d" % (L, d, e))
                check(pair_count(wR, e) == 0,
                      "target pair zero, H_D', L=%d d=%d e=%d" % (L, d, e))
            check(pair_count(wd, d) == 1,
                  "target pair at d, H_d, L=%d d=%d" % (L, d))
            check(pair_count(wR, d) == 0,
                  "target pair at d, H_D', L=%d d=%d D'=%d" % (L, d, Dp))


# ------------------------------------------------------------ [B], [C]
def read_count_distribution(L, S, d):
    """Exact law of the integer count #{i<L-d: Y_i=T, Y_{i+d}=C} for one
    read: uniform rotation and orientation, 5% substitution.  Weights are
    integers in units of 1/60^L: a match weighs 57, a substitution 1."""
    dist = {}
    for orient in (0, 1):
        W = S if orient == 0 else rc(S)
        for p in range(L):
            base = [W[(p + i) % L] for i in range(L)]
            Y = ["A"] * L

            def rec(pos, weight, count):
                if pos == L:
                    dist[count] = dist.get(count, 0) + weight
                    return
                b = base[pos]
                Y[pos] = b
                add = 1 if (pos >= d and Y[pos - d] == "T" and b == "C") else 0
                rec(pos + 1, weight * 57, count + add)
                for x in "ACGT":
                    if x == b:
                        continue
                    Y[pos] = x
                    add = 1 if (pos >= d and Y[pos - d] == "T" and x == "C") else 0
                    rec(pos + 1, weight, count + add)
                Y[pos] = "A"

            rec(0, 1, 0)
    return dist


def law(L, S, d):
    dist = read_count_distribution(L, S, d)
    total = sum(dist.values())
    assert total == 60 ** L * 2 * L
    return {c: Fraction(w, total) for c, w in dist.items()}


def mean_of(dist, npos):
    return sum(Fraction(c) * p for c, p in dist.items()) / npos


def var_of(dist, npos):
    m = sum(Fraction(c) * p for c, p in dist.items())
    m2 = sum(Fraction(c * c) * p for c, p in dist.items())
    return (m2 - m * m) / npos ** 2


def block_BC():
    alpha = Fraction(1, 60)
    beta = Fraction(14, 15)
    L = 8
    D = L // 4
    Dp = L // 4 + 1
    for d in range(1, D + 1):
        wd, wR = H(L, d), H(L, Dp)
        ld, lR = law(L, wd, d), law(L, wR, d)
        m_d, m_R = mean_of(ld, L - d), mean_of(lR, L - d)

        def f(S, Nd):
            m = {a: S.count(a) for a in "ACGT"}
            return Fraction(1, L) * (
                alpha * alpha * L
                + alpha * beta * (m["T"] + m["C"])
                + beta * beta * Nd
            )

        mean_d = (f(wd, 1) + f(rc(wd), 1)) / 2
        mean_R = (f(wR, 0) + f(rc(wR), 1)) / 2
        check(m_d == mean_d, "mean under H_d L=%d d=%d" % (L, d))
        check(m_R == mean_R, "mean under H_D' L=%d d=%d" % (L, d))
        check(m_d - m_R >= Fraction(98, 225 * L), "mean gap L=%d d=%d" % (L, d))

        v_R = var_of(lR, L - d)
        proof_bound = (
            L * (alpha * alpha + alpha * beta / 2 + beta * beta / L) / (L - d) ** 2
            + (alpha * beta / (L - d)) ** 2
        )
        check(v_R <= proof_bound, "variance L=%d d=%d" % (L, d))

    proof_bound = (
        20000 * (Fraction(1, 3600) + Fraction(14, 900) / 2
                 + Fraction(196, 225) / 20000) / 15000 ** 2
        + (Fraction(14, 900) / 15000) ** 2
    )
    check(proof_bound <= Fraction(1, 60 * 20000),
          "asymptotic variance step at L=20000")


# ---------------------------------------------------------------- [D]
def ln_bounds(x, terms=120):
    """Rigorous rational lower/upper bounds for ln(x), x > 0, via atanh."""
    z = (x - 1) / (x + 1)
    w = abs(z)
    s = Fraction(0)
    term = w
    for k in range(terms):
        s += term / (2 * k + 1)
        term *= w * w
    tail = term / ((2 * terms + 1) * (1 - w * w))
    if z >= 0:
        return 2 * s, 2 * (s + tail)
    return -2 * (s + tail), -2 * s


def kl_bounds(p, q):
    lo = Fraction(0)
    hi = Fraction(0)
    for k in set(p) | set(q):
        x, y = p.get(k, Fraction(0)), q.get(k, Fraction(0))
        if x == 0:
            continue
        if y == 0:
            return None, None
        l, h = ln_bounds(x / y)
        lo += x * l
        hi += x * h
    return lo, hi


def block_D():
    L = 8
    D = L // 4
    Dp = L // 4 + 1
    laws = {}
    for e in range(1, D + 1):
        for d in range(1, D + 1):
            laws[(e, d)] = law(L, H(L, d), e)
        laws[(e, "R")] = law(L, H(L, Dp), e)

    # the counterexample: the law at e = 2 differs between H_1 and H_3
    check(laws[(2, 1)] != laws[(2, "R")], "L=8 e=2 law difference")

    for e in range(1, D + 1):
        kl_self_lo, _ = kl_bounds(laws[(e, "R")], laws[(e, e)])
        check(kl_self_lo >= Fraction(739, 1200) / L,
              "KL_e(e) >= 739/(1200L) e=%d" % e)
        num_hi = Fraction(0)
        for d in range(1, D):
            if d == e:
                continue
            _, hi = kl_bounds(laws[(e, "R")], laws[(e, d)])
            num_hi += hi
        check(num_hi <= 2 * kl_self_lo, "Info-Off ratio <= 2 at L=8 e=%d" % e)


# ---------------------------------------------------------------- [E]
def block_E():
    text = NOTE.read_text()
    gap = GAPMAP.read_text()
    for token in (
        "Theorem KLB",
        "SEQ-TC",
        "(Info-Off)",
        "conjecture",
        "not a general lower bound",
        "O4 stays **OPEN**",
        "## Ledger",
        "Lemma SD",
        "Lemma INFO",
        "Lemma BANDIT-KL",
    ):
        check(token in text, "note token %r" % token)
    check("x10-o4-seq-506.md" in gap, "gap map cites the note")
    check("Theorem KLB" in gap, "gap map records Theorem KLB")

    g = Fraction(98, 225)
    sigma2 = Fraction(1, 60)
    check(Fraction(3, 2) * g - Fraction(9, 4) * sigma2 == Fraction(739, 1200),
          "KL coefficient")


def main():
    block_A()
    block_BC()
    block_D()
    block_E()
    if FAILED:
        for msg in FAILED[:20]:
            print("FAIL:", msg)
        print("%d/%d checks failed" % (len(FAILED), CHECKS))
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
