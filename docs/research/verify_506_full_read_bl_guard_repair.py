#!/usr/bin/env python3
"""Exact checks for docs/research/full-read-bl-guard-repair-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
"""

from fractions import Fraction
from itertools import product

DNA = "ACGT"
K_SAME = Fraction(19, 20)
K_DIFF = Fraction(1, 60)


def K(b, a):
    return K_SAME if a == b else K_DIFF


def windows(S, L):
    h = len(S)
    return [tuple(S[(t + i) % h] for i in range(L)) for t in range(h)]


def var_of(values):
    h = len(values)
    mean = Fraction(sum(values), h)
    return Fraction(sum(v * v for v in values), h) - mean * mean


def is_primitive(S):
    h = len(S)
    for d in range(1, h):
        if h % d == 0 and S == S[:d] * (h // d):
            return False
    return True


def require(condition, label):
    if not condition:
        raise SystemExit("FAIL: " + label)


def check(condition, label):
    require(condition, label)
    print("[ok] " + label)


def block_A():
    print("== [A] kernel-checked instance A^13 C^14, L = 18 ==")
    S = "A" * 13 + "C" * 14
    L = 18
    h = len(S)
    counts = [w.count("A") for w in windows(S, L)]
    check(len(counts) == 27, "[A] h = 27 windows")
    check(sum(counts) == L * 13 == 234, "[A] sum_t C_A(t) = L*13 = 234")
    sumsq = sum(c * c for c in counts)
    check(sumsq == 2334, "[A] sum_t C_A(t)^2 = 2334")
    var = Fraction(sumsq, h) - Fraction(234, h) ** 2
    check(var == Fraction(34, 3), "[A] Var_t(C_A) = 34/3")
    p = Fraction(13, 27)
    varX = (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * p
            + Fraction(196, 225) * var)
    check(varX == Fraction(18787, 1800), "[A] Var(X_A) = 18787/1800")
    D = 2 * var  # binary A/C: C_C = L - C_A
    check(D == Fraction(68, 3), "[A] D = 2 Var_t(C_A) = 68/3")
    check(D > Fraction(L, 4), "[A] D = 68/3 > L/4 = 9/2")
    check(Fraction(196, 225) * var == Fraction(6664, 675),
          "[A] (196/225) Var_t(C_A) = 6664/675")
    check(Fraction(196, 225) * var > Fraction(243, 50),
          "[A] 6664/675 > 243/50 = (27/100)18")


def family_counts(L, m):
    S = "A" * m + "C" * (m + 1)
    return S, [w.count("A") for w in windows(S, L)]


def block_B():
    print("== [B] family S = A^m C^(m+1): D -> L^2/2, spectrum invariants ==")
    for L in range(2, 9):
        for mult in (1, 2, 4, 10, 100, 1000):
            m = max(L, mult * L)
            S, counts = family_counts(L, m)
            h = len(S)
            tag = "(L=%d,m=%d)" % (L, m)
            require(h == 2 * m + 1, "[B] h = 2m+1 " + tag)
            require(counts.count(L) == m - L + 1, "[B] mult of L is m-L+1 " + tag)
            require(counts.count(0) == m - L + 2, "[B] mult of 0 is m-L+2 " + tag)
            for j in range(1, L):
                require(counts.count(j) == 2, "[B] mult of %d is 2 %s" % (j, tag))
            require(sum(counts) == L * m, "[B] sum C_A = Lm " + tag)
            sumsq = sum(c * c for c in counts)
            formula = L * L * (m - L + 1) + L * (L - 1) * (2 * L - 1) // 3
            require(sumsq == formula, "[B] sum C_A^2 formula " + tag)
            var = Fraction(sumsq, h) - Fraction(L * m, h) ** 2
            D = 2 * var
            require(D == 2 * (Fraction(sumsq, h) - (Fraction(L * m, h) ** 2)),
                  "[B] D = 2 Var_t(C_A) " + tag)
            gap = Fraction(L * L, 2) - D
            require(gap >= 0, "[B] D <= L^2/2 " + tag)
            if mult == 1000:
                require(D >= Fraction(L * L, 4), "[B] D >= L^2/4 at m=1000L (L=%d)" % L)
            wins = windows(S, L)
            require(wins.count(tuple("A" * L)) == m - L + 1,
                  "[B] A^L multiplicity " + tag)
            require(wins.count(tuple("A" * (L - 1) + "C")) == 1,
                  "[B] A^(L-1)C multiplicity 1 " + tag)
            require(wins.count(tuple("C" * (L - 1) + "A")) == 1,
                  "[B] C^(L-1)A multiplicity 1 " + tag)
            doubled = S + S[:L]
            for s in range(1, L - 1):
                require(("C" + "A" * s + "C") not in doubled,
                      "[B] no C A^%d C window %s" % (s, tag))
                require(("A" + "C" * s + "A") not in doubled,
                      "[B] no A C^%d A window %s" % (s, tag))
            require(sum(w.count("A") for w in wins) == L * m,
                  "[B] window incidence L*#A gives #A = m " + tag)
        print("[ok] [B] L=%d: multiplicities, exact Var formula, D<=L^2/2, "
              "spectrum reconstruction invariants (6 scales)" % L)
    for L in (3, 5, 8):
        gaps = []
        for m in (10 * L, 100 * L, 1000 * L, 10000 * L):
            _, counts = family_counts(L, m)
            h = 2 * m + 1
            var = Fraction(sum(c * c for c in counts), h) - Fraction(L * m, h) ** 2
            gaps.append(Fraction(L * L, 2) - 2 * var)
        require(all(gaps[i] > gaps[i + 1] for i in range(len(gaps) - 1)),
              "[B] L^2/2 - D strictly decreases in m (L=%d)" % L)
        require(gaps[-1] < Fraction(1, 100),
              "[B] L^2/2 - D < 1/100 at m=10000L (L=%d)" % L)
        print("[ok] [B] L=%d: L^2/2 - D decreases to < 1/100" % L)


def block_C():
    print("== [C] dichotomy constants ==")
    s2 = Fraction(171, 3600) + Fraction(196, 225) * Fraction(1, 4)
    check(s2 == Fraction(955, 3600), "[C] 171/3600 + 49/225 = 955/3600")
    check(s2 <= Fraction(27, 100), "[C] 955/3600 <= 27/100")
    theta = Fraction(29, 300) + Fraction(49, 450)
    check(Fraction(29, 300) + Fraction(49, 225) == theta + Fraction(49, 450),
          "[C] 29L/300 + 49L/225 = Theta + 49L/450")
    check(theta - Fraction(29, 300) == Fraction(49, 450),
          "[C] Theta - 29L/300 = 49L/450")

    def coeff(L):
        return Fraction(2 ** 200 * L * 49 * 49, 900 * 900 * 52500 * 128)

    check(coeff(18) >= Fraction(7, 6),
          "[C] soundness exponent coefficient at L=18 is >= 7/6")
    check(coeff(18) < coeff(19) < coeff(100),
          "[C] soundness exponent coefficient increases in L")
    check(Fraction(7, 6) >= Fraction(5, 3) * Fraction(7, 10),
          "[C] 7/6 >= (5/3)(7/10) converts the exponent using ln2 < 7/10")
    L = 18
    check(Fraction((L + 1) ** 4, L) >= L ** 3,
          "[C] (L+1)^4/L >= L^3 (so N* >= L^3 u/52500 for B > L)")


def block_D():
    print("== [D] h = L gives D = 0; S = A^(h-1)C has D = O(1/h) ==")
    for L in range(2, 9):
        for S in ("".join(w) for w in product("AC", repeat=L)):
            if not is_primitive(S):
                continue
            if var_of([w.count("A") for w in windows(S, L)]) != 0:
                raise SystemExit("FAIL: [D] D != 0 at h=L, L=%d S=%s" % (L, S))
        print("[ok] [D] D = 0 for every primitive binary S at L=%d" % L)
    for L in range(2, 7):
        for h in (4 * L, 10 * L, 40 * L):
            S = "A" * (h - 1) + "C"
            counts = [w.count("A") for w in windows(S, L)]
            require(counts.count(L - 1) == L and counts.count(L) == h - L,
                    "[D] A^(h-1)C window counts (L=%d,h=%d)" % (L, h))
            D = 2 * var_of(counts)
            require(D == Fraction(2 * L * (h - L), h * h),
                    "[D] D = 2L(h-L)/h^2 for A^(h-1)C (L=%d,h=%d)" % (L, h))
            require(D <= Fraction(L, 4),
                    "[D] D <= L/4 for A^(h-1)C (L=%d,h=%d)" % (L, h))
        print("[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, "
              "D = 2L(h-L)/h^2 <= L/4 (L=%d, h=4L,10L,40L)" % L)


def noisy_law(S, L):
    h = len(S)
    wins = windows(S, L)
    law = {}
    for y in product(DNA, repeat=L):
        q = Fraction(0)
        for W in wins:
            pr = Fraction(1)
            for i in range(L):
                pr *= K(y[i], W[i])
            q += pr
        law[y] = q / h
    return law


def block_E():
    print("== [E] exact identity of Proposition 1.2 by channel enumeration ==")
    instances = []
    for L in (2, 3):
        for h in range(L, 2 * L):
            for S in ("".join(w) for w in product("AC", repeat=h)):
                instances.append((S, L))
    for S in ("ACGT", "AACC", "ACGTA", "AACCG", "AACGTA", "ACGTAC"):
        instances.append((S, 4))
    checked = 0
    for S, L in instances:
        h = len(S)
        law = noisy_law(S, L)
        if sum(law.values()) != 1:
            raise SystemExit("FAIL: [E] read law does not sum to 1")
        wins = windows(S, L)
        counts_t = [[w.count(a) for w in wins] for a in DNA]
        for ai, a in enumerate(DNA):
            p = Fraction(S.count(a), h)
            ex = Fraction(0)
            ex2 = Fraction(0)
            for y, q in law.items():
                x = y.count(a)
                ex += q * x
                ex2 += q * x * x
            var = ex2 - ex * ex
            rhs = (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * p
                   + Fraction(196, 225) * var_of(counts_t[ai]))
            if var != rhs:
                raise SystemExit(
                    "FAIL: [E] identity L=%d S=%s a=%s: %s != %s"
                    % (L, S, a, var, rhs))
        D1 = sum(var_of(counts_t[ai]) for ai in range(4))
        D2 = Fraction(0)
        for t in range(h):
            W = wins[t]
            D2 += sum((W.count(a) - L * Fraction(S.count(a), h)) ** 2
                      for a in DNA)
        if D1 != D2 / h:
            raise SystemExit("FAIL: [E] D identity at L=%d S=%s" % (L, S))
        checked += 1
    print("[ok] [E] identity and D formula on %d (S,L) instances" % checked)


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print("OK: all guard-repair checks passed")


if __name__ == "__main__":
    main()
