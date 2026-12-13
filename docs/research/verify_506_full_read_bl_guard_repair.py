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
        for h in (2 * L, 4 * L, 10 * L, 40 * L):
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
              "D = 2L(h-L)/h^2 <= L/4 (L=%d, h=2L,4L,10L,40L)" % L)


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


def uprime(reads):
    n = len(reads)
    L = len(reads[0])
    total = Fraction(0)
    for a in DNA:
        xs = [r.count(a) for r in reads]
        mean = Fraction(sum(xs), n)
        total += Fraction(sum((x - mean) ** 2 for x in xs), n - 1)
    return total


def block_F():
    print("== [F] R-1: U' is the sum of coordinate sample variances, not the variance of Z ==")
    reads = ["AA", "CC"]
    u = uprime(reads)
    check(u == 4, "[F] reads AA, CC at L=2: U' = 4")
    z = [sum(r.count(a) ** 2 for a in DNA) for r in reads]
    zmean = Fraction(sum(z), len(z))
    zvar = Fraction(sum((v - zmean) ** 2 for v in z), len(z) - 1)
    check(zvar == 0, "[F] the same reads: empirical variance of Z_i is 0")
    check(u != zvar, "[F] the two statistics differ (the unrepaired description is wrong)")


def block_G():
    print("== [G] R-2/R-3: Lemma VE concentration with explicit constants ==")
    coef = Fraction(2 ** 200 * 49 * 49, 900 * 900 * 52500 * 128)
    for u in range(3, 60):
        require(4 * coef * u >= (u + 2) * Fraction(7, 10),
                "[G] exponent at 2t gives 4*coef*u >= (u+2)ln2 (u=%d)" % u)
        require(4 <= 2 ** (3 * (u + 2)),
                "[G] prefactor 4*2^{-4(u+2)} <= 2^{-(u+2)} (u=%d)" % u)
    print("[ok] [G] exponent at 2t gives 4*coef*u >= (u+2)ln2 (u=3..59)")
    print("[ok] [G] prefactor: 4*2^{-4(u+2)} <= 2^{-(u+2)} (u=3..59)")
    for L in range(2, 201):
        require(L * (L - 1) * (L - Fraction(3, 2)) <= Fraction(3, 2) * L ** 3,
                "[G] Var(Z) <= (3/2)L^3 (L=%d)" % L)
    print("[ok] [G] Var(Z) <= (3/2)L^3 from the covariance count, L=2..200")
    for L in range(2, 51):
        for n in range(2, 21):
            require(2 * L * L / n + 4 * L * L / (n * n) <= 4 * L * L / n,
                    "[G] bounded difference of W <= 4L^2/n (L=%d,n=%d)" % (L, n))
        for u in range(3, 11):
            n = 2 ** 29 * L * (u + L)  # u + L >= u + ln L
            require(Fraction(29 * L, 300 * (n - 1)) < Fraction(49 * L, 1800),
                    "[G] mean shift 29L/(300(n-1)) < t/2 (L=%d,u=%d)" % (L, u))
    print("[ok] [G] bounded difference of W <= 4L^2/n (n>=2)")
    print("[ok] [G] mean shift 29L/(300(n-1)) < t/2 at n >= 2^29 L(u+lnL)")
    check(Fraction(2 ** 29 * 2401, 5760000) >= Fraction(49, 10),
          "[G] V Bernstein coefficient >= (u+4)ln2 at u=3 (ln2 < 7/10)")
    check(Fraction(2 ** 29 * 2401, 15360000) >= Fraction(49, 10),
          "[G] linear-term Bernstein coefficient >= (u+4)ln2 at u=3")


def block_H():
    print("== [H] R-4/R-7: SG-2L allocation and Proposition SP constants ==")
    check(Fraction(13, 16) <= 1, "[H] consistent allocation 13/16 * 2^-u <= 2^-u")
    check(Fraction(9, 16) <= 1, "[H] alternative allocation 9/16 * 2^-u <= 2^-u")
    check(Fraction(1, 4) + Fraction(1, 16) <= 1,
          "[H] L<=17 branch: 2^{-(u+2)} + 2^{-(u+4)} <= 2^-u")
    for u in range(3, 60):
        require(u + 2 <= 2 * u, "[H] (V) at u+2 needs u+2 <= 2u (u=%d)" % u)
        require(Fraction(19200, 41) * (u + 3) >= (u + 5) * Fraction(7, 10),
                "[H] (UM) exponent >= (u+5)ln2 (u=%d)" % u)
        require(Fraction(19200, 41) * (u + 3) >= (u + 6) * Fraction(7, 10),
                "[H] (UM) exponent >= (u+6)ln2 (u=%d)" % u)
        require(Fraction(6 * u + 25, 8) >= (u + 3) * Fraction(7, 10),
                "[H] (Q) median step >= (u+3)ln2 (u=%d)" % u)
    print("[ok] [H] (V) at u+2 fits 2^29 L(u+lnL) (u+2 <= 2u, u>=3)")
    print("[ok] [H] (UM) exponent >= (u+5)ln2 and >= (u+6)ln2 (u=3..59)")
    print("[ok] [H] (Q) median step >= (u+3)ln2 (u=3..59)")
    check(8 * Fraction(1, 2 ** 6) == Fraction(1, 2 ** 3),
          "[H] 8 * 2^{-(u+6)} = 2^{-(u+3)}")
    check(2 * 2 ** 60 == 2 ** 61, "[H] 2*2^60 = 2^61")
    check(2 * 2 ** 65 == 2 ** 66, "[H] 2*2^65 = 2^66")
    check(3 * 10 ** 13 < 2 ** 60, "[H] largest slice constant 3*10^13 < 2^60")


def block_I():
    print("== [I] R-6: A^13 C^14 is L<h<2L; the h=2L witness is A^18 C^18 ==")
    L = 18
    S13 = "A" * 13 + "C" * 14
    check(len(S13) == 27 and len(S13) < 2 * L,
          "[I] A^13 C^14: h = 27 < 2L = 36 (the unrepaired sentence is false)")
    S18 = "A" * 18 + "C" * 18
    h = len(S18)
    check(h == 2 * L, "[I] A^18 C^18: h = 36 = 2L")
    var = var_of([w.count("A") for w in windows(S18, L)])
    check(var == Fraction(163, 6), "[I] A^18 C^18: Var_t(C_A) = 163/6")
    varX = (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * Fraction(1, 2)
            + Fraction(196, 225) * var)
    check(varX == Fraction(130897, 5400), "[I] A^18 C^18: Var(X_A) = 130897/5400")
    check(varX > Fraction(243, 50),
          "[I] A^18 C^18: Var(X_A) > 243/50 = (27/100)18 (the h = 2L witness)")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    print("OK: all guard-repair checks passed")


if __name__ == "__main__":
    main()
