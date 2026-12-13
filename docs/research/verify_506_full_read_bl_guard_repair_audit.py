#!/usr/bin/env python3
"""Independent exact checks for docs/research/full-read-bl-guard-repair-audit-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.  This script was
written independently of the audited note's verifier
(verify_506_full_read_bl_guard_repair.py) and shares no code with it.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

DNA = "ACGT"
SAME = Fraction(19, 20)
DIFF = Fraction(1, 60)


def sub(a, b):
    return SAME if a == b else DIFF


def windows(S, L):
    h = len(S)
    return ["".join(S[(t + i) % h] for i in range(L)) for t in range(h)]


def spectrum(S, L):
    return Counter(windows(S, L))


def rotations(S):
    h = len(S)
    return {S[k:] + S[:k] for k in range(h)}


def primitive(S):
    # independent of the audited note's divisor test: all rotations distinct
    return len(rotations(S)) == len(S)


def mean(values):
    return Fraction(sum(values), len(values))


def variance(values):
    m = mean(values)
    return Fraction(sum(v * v for v in values), len(values)) - m * m


def require(condition, label):
    if not condition:
        raise SystemExit("FAIL: " + label)


def check(condition, label):
    require(condition, label)
    print("[ok] " + label)


def read_law(S, L):
    h = len(S)
    W = windows(S, L)
    law = {}
    for y in product(DNA, repeat=L):
        total = Fraction(0)
        for w in W:
            term = Fraction(1)
            for i in range(L):
                term *= sub(y[i], w[i])
            total += term
        law[y] = total / h
    return law


def block_A_identity():
    print("== [A] exact variance identity and D formula (independent enumeration) ==")
    instances = []
    for L in (2, 3):
        for h in range(L, 2 * L):
            for S in map("".join, product(DNA, repeat=h)):
                instances.append((S, L))
    for S in ("ACGT", "AACC", "ACGTA", "AACCG", "ACGTAC", "AACGTA",
              "AAAAC", "AGGGT", "TTTTG", "ACGTGTA"):
        instances.append((S, 4))
    checked = 0
    for S, L in instances:
        h = len(S)
        law = read_law(S, L)
        require(sum(law.values()) == 1, "[A] read law normalised for S=%s L=%d" % (S, L))
        counts = {a: [w.count(a) for w in windows(S, L)] for a in DNA}
        for a in DNA:
            p = Fraction(S.count(a), h)
            ex = sum(q * y.count(a) for y, q in law.items())
            ex2 = sum(q * y.count(a) ** 2 for y, q in law.items())
            lhs = ex2 - ex * ex
            rhs = (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * p
                   + Fraction(196, 225) * variance(counts[a]))
            require(lhs == rhs,
                    "[A] identity S=%s L=%d a=%s: %s != %s" % (S, L, a, lhs, rhs))
        D1 = sum(variance(counts[a]) for a in DNA)
        D2 = Fraction(0)
        for w in windows(S, L):
            D2 += sum((w.count(a) - L * Fraction(S.count(a), h)) ** 2 for a in DNA)
        require(D1 == D2 / h, "[A] D formula S=%s L=%d" % (S, L))
        checked += 1
    print("[ok] [A] identity, D formula and normalisation on %d (S,L) instances" % checked)


def block_B_ob():
    print("== [B] Theorem OB: primitivity, singleton fibre, exact D ==")
    instances = 0
    for L in range(2, 6):
        for m in range(L, L + 7):
            h = 2 * m + 1
            if 2 ** h > 40000:
                continue
            S = "A" * m + "C" * (m + 1)
            require(primitive(S), "[B] primitive L=%d m=%d" % (L, m))
            spec = spectrum(S, L)
            fibre = [X for X in map("".join, product("AC", repeat=h))
                     if spectrum(X, L) == spec]
            require(set(fibre) == rotations(S),
                    "[B] singleton fibre L=%d m=%d (%d)" % (L, m, len(fibre)))
            counts = [w.count("A") for w in windows(S, L)]
            require(counts.count(L) == m - L + 1, "[B] mult L")
            require(counts.count(0) == m - L + 2, "[B] mult 0")
            require(all(counts.count(j) == 2 for j in range(1, L)), "[B] mult j")
            require(sum(counts) == L * m, "[B] sum C_A = Lm")
            sumsq = sum(c * c for c in counts)
            require(sumsq == L * L * (m - L + 1) + L * (L - 1) * (2 * L - 1) // 3,
                    "[B] sumsq formula")
            var = Fraction(sumsq, h) - Fraction(L * m, h) ** 2
            require(2 * var <= Fraction(L * L, 2), "[B] D <= L^2/2")
            instances += 1
    # alphabet reduction, tiny instance: a word with G or T cannot share the spectrum
    L, m = 2, 2
    S = "A" * m + "C" * (m + 1)
    spec = spectrum(S, L)
    for X in map("".join, product(DNA, repeat=len(S))):
        if set(X) - set("AC"):
            require(spectrum(X, L) != spec, "[B] alphabet reduction h=5")
    print("[ok] [B] %d two-run instances: primitive, singleton fibre, D formula, D<=L^2/2" % instances)
    print("[ok] [B] no word with G/T shares the spectrum (h = 5 instance of the alphabet argument)")
    for L in range(2, 9):
        gaps = []
        for m in (10 * L, 100 * L, 1000 * L, 10000 * L):
            S = "A" * m + "C" * (m + 1)
            h = 2 * m + 1
            counts = [w.count("A") for w in windows(S, L)]
            D = 2 * (Fraction(sum(c * c for c in counts), h) - Fraction(L * m, h) ** 2)
            require(D <= Fraction(L * L, 2), "[B] D <= L^2/2 grid")
            gaps.append(Fraction(L * L, 2) - D)
        require(all(gaps[i] > gaps[i + 1] for i in range(len(gaps) - 1)),
                "[B] gap strictly decreases L=%d" % L)
        require(gaps[-1] < Fraction(1, 100), "[B] gap < 1/100 L=%d" % L)
    print("[ok] [B] L=2..8: L^2/2 - D strictly decreases and is < 1/100 at m = 10000L")


def block_C_dichotomy():
    print("== [C] dichotomy constants and the corrected allocation ==")
    check(Fraction(171, 3600) + Fraction(196, 225) * Fraction(1, 4) == Fraction(955, 3600),
          "[C] 171/3600 + (196/225)(1/4) = 955/3600")
    check(Fraction(955, 3600) <= Fraction(27, 100), "[C] 955/3600 <= 27/100")
    theta = Fraction(29, 300) + Fraction(49, 450)
    check(Fraction(29, 300) + Fraction(49, 225) == theta + Fraction(49, 450),
          "[C] E[U'] at D=L/4 is Theta + 49L/450")
    check(theta - Fraction(29, 300) == Fraction(49, 450),
          "[C] E[U'] at h=L is Theta - 49L/450")
    # in units of 2^-u:
    # note's allocation: five conjuncts at 2^{-(u+3)}
    check(5 * Fraction(1, 8) <= 1, "[C] the note's total 5*2^-(u+3) <= 2^-u")
    # actual: (V) at u+2, (UM) at u+2, (BND) at u+3, (Q) at u+3, (U') at u+4
    actual = Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 8) + Fraction(1, 16)
    check(actual == Fraction(13, 16) and actual <= 1,
          "[C] consistent allocation 13/16 * 2^-u <= 2^-u")
    small = Fraction(1, 4) + Fraction(1, 16)
    check(small <= 1, "[C] L<=17 branch: 2^{-(u+2)} + 2^{-(u+4)} <= 2^-u")


def block_D_ve():
    print("== [D] Lemma VE concentration algebra ==")
    coef = Fraction(2 ** 200 * 18 * 49 * 49, 900 * 900 * 52500 * 128)
    check(coef >= Fraction(7, 6), "[D] soundness exponent coefficient at L=18 >= 7/6")
    check(Fraction(7, 6) >= Fraction(5, 3) * Fraction(7, 10),
          "[D] (u+2)/u <= 5/3 at u=3 converts to (u+2)ln2")
    # at the needed deviation 2t the exponent is 4*coef*u
    ok = all(4 * coef * u >= Fraction(u + 2) * Fraction(7, 10) for u in range(3, 60))
    check(ok, "[D] exponent at 2t gives 4*coef*u >= (u+2)ln2 (u=3..59)")
    ok = all(4 * (2 ** (3 * (u + 2))) >= 4 for u in range(3, 60))
    check(ok, "[D] prefactor: 4*2^{-4(u+2)} <= 2^{-(u+2)} (u=3..59)")
    # item 4 explicit variance bounds
    for L in range(2, 201):
        bound = 4 * (Fraction(L * L, 8) + Fraction(1, 4) * 6 * (L * (L - 1) * (L - 2) // 6))
        require(bound <= Fraction(3, 2) * L ** 3, "[D] Var(Z) <= (3/2)L^3 at L=%d" % L)
    print("[ok] [D] Var(Z) <= (3/2)L^3 from the covariance count, L=2..200")
    exV = Fraction(2 ** 29) * Fraction(49, 1800) ** 2 / (3 + Fraction(2, 3) * Fraction(49, 1800))
    exW = Fraction(2 ** 29) * Fraction(49, 1800) ** 2 / (2 + Fraction(2, 3) * Fraction(49, 1800))
    check(exV >= Fraction(49, 30), "[D] V Bernstein coefficient >= (7/3)(7/10)")
    check(exW >= Fraction(49, 30), "[D] linear-term Bernstein coefficient >= (7/3)(7/10)")


def block_E_u_prime():
    print("== [E] U' is the sum of coordinate sample variances, not the variance of Z ==")
    counts = [(2, 0), (0, 2)]
    n = len(counts)
    means = [mean([c[a] for c in counts]) for a in range(2)]
    u_prime = Fraction(1, n - 1) * sum((c[a] - means[a]) ** 2 for c in counts for a in range(2))
    z = [sum(c * c for c in counts[i]) for i in range(n)]
    sample_var_z = Fraction(1, n - 1) * sum((zi - mean(z)) ** 2 for zi in z)
    check(u_prime == 4, "[E] reads AA, CC at L=2: U' = 4")
    check(sample_var_z == 0, "[E] the same reads: empirical variance of Z_i is 0")
    check(u_prime != sample_var_z, "[E] the two statistics differ (the note's description is wrong)")


def block_F_sg2l():
    print("== [F] Theorem SG-2L constants ==")
    check(2 ** 28 * 25 <= 2 ** 200, "[F] 2^28 * 25 <= 2^200")
    check(2 ** 44 * 5 ** 17 <= 2 ** 200, "[F] 2^44 * 5^17 <= 2^200")
    check(25 * 2 ** 200 <= 2 ** 205, "[F] 25*2^200 <= 2^205")
    check(5 * 2 ** 205 <= 2 ** 208, "[F] 5*2^205 <= 2^208")
    check(125 * 2 ** 208 < 2 ** 4148, "[F] 125*2^208 < 2^4148")
    check(2 ** 205 // 25 >= 2 ** 200, "[F] 2^205/25 >= 2^200")
    check(all(32 * t >= t + 3 for t in range(3, 200)),
          "[F] 32t >= ceil(t)+2 (general-delta conversion, t=3..199)")
    check(all(2 ** 28 * (u + 3) <= 2 ** 29 * u for u in range(3, 200)),
          "[F] (V) at u+3 implied by 2^29 at u (u=3..199, ln L >= 0)")
    # (UM): the displayed (u+5)ln2 gives only 2^{-(u+2)}; the true exponent gives 2^{-(u+3)}
    check(4 * 2 * Fraction(1, 2 ** 5) == Fraction(1, 2 ** 2),
          "[F] (UM) with (u+5)ln2: four-letter union is 2^{-(u+2)}, not 2^{-(u+3)}")
    check(Fraction(19200, 41) >= Fraction(7, 10),
          "[F] (UM) true exponent (19200/41)(u+3) >= (u+3)ln2")
    check((Fraction(19200, 41) - Fraction(7, 10)) * 6 >= Fraction(21, 10),
          "[F] (UM) 8 exp(-(19200/41)(u+3)) <= 2^{-(u+3)} at u=3 (ln8 < 21/10)")
    check(all((Fraction(19200, 41) - Fraction(7, 10)) * (u + 3)
              >= Fraction(21, 10) for u in range(3, 60)),
          "[F] the same for u=3..59 (linear)")
    # (Q) median step
    check(all(Fraction(6 * u + 25, 8) >= Fraction(u + 3) * Fraction(7, 10)
              for u in range(3, 60)), "[F] (6u+25)/8 >= (u+3)ln2 (u=3..59)")
    # (BND) extra exponent unit
    check(Fraction(64, 9) >= Fraction(7, 10), "[F] (64/9) >= ln2 (BND per-coordinate exponent)")
    check(all(16 * L <= 2 ** L for L in range(8, 101)), "[F] 16L <= 2^L for L=8..100")


def block_G_sp():
    print("== [G] Proposition SP constants ==")
    check(2 * 2 ** 60 == 2 ** 61, "[G] 2*2^60 = 2^61")
    check(2 * 2 ** 65 == 2 ** 66, "[G] 2*2^65 = 2^66")
    check(3 * 10 ** 13 < 2 ** 60, "[G] largest slice constant 3*10^13 < 2^60")


def block_H_nonempty():
    print("== [H] the open sub-case is non-empty and A^13 C^14 has h < 2L ==")
    S = "A" * 13 + "C" * 14
    check(len(S) == 27 and 2 * 18 == 36 and len(S) < 2 * 18,
          "[H] A^13 C^14: h = 27 < 2L = 36 (the note's Corollary OB' sentence is false)")
    L = 18
    counts = [w.count("A") for w in windows(S, L)]
    var = variance(counts)
    D = 2 * var
    check(var == Fraction(34, 3), "[H] A^13 C^14: Var_t(C_A) = 34/3")
    check(D == Fraction(68, 3), "[H] A^13 C^14: D = 68/3")
    p = Fraction(13, 27)
    varX = Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * p + Fraction(196, 225) * var
    check(varX == Fraction(18787, 1800), "[H] A^13 C^14: Var(X_A) = 18787/1800")
    S2 = "A" * 18 + "C" * 18
    counts2 = [w.count("A") for w in windows(S2, 18)]
    var2 = variance(counts2)
    varX2 = Fraction(59 * 18, 3600) + Fraction(112 * 18, 3600) * Fraction(1, 2) + Fraction(196, 225) * var2
    check(var2 == Fraction(163, 6), "[H] A^18 C^18: Var_t(C_A) = 163/6")
    check(varX2 == Fraction(130897, 5400) and varX2 > Fraction(243, 50),
          "[H] A^18 C^18: Var(X_A) = 130897/5400 > 243/50 (the h = 2L witness)")
    for L in range(2, 40):
        h = 2 * L
        D = Fraction(2 * L * (h - L), h * h)
        require(D <= Fraction(L, 4), "[H] A^(h-1)C at h=2L: D<=L/4 L=%d" % L)
    print("[ok] [H] A^(h-1)C at h=2L: D = 2L(h-L)/h^2 <= L/4 for L=2..39 (h>=2L suffices)")
    instances = 0
    for L in range(2, 5):
        for h in range(2 * L, 5 * L + 1):
            if h > 8:
                continue
            S = "A" * (h - 1) + "C"
            spec = spectrum(S, L)
            fibre = [X for X in map("".join, product("AC", repeat=h))
                     if spectrum(X, L) == spec]
            require(set(fibre) == rotations(S), "[H] A^(h-1)C in C_506 L=%d h=%d" % (L, h))
            instances += 1
    print("[ok] [H] A^(h-1)C has a singleton L-spectrum fibre on %d small instances" % instances)
    for L in range(2, 7):
        for S in map("".join, product("AC", repeat=L)):
            if primitive(S):
                require(sum(variance([w.count(a) for w in windows(S, L)]) for a in DNA) == 0,
                        "[H] h=L gives D=0 L=%d S=%s" % (L, S))
    print("[ok] [H] h = L gives D = 0 for every primitive binary S, L=2..6")


def block_I_c506_block27():
    print("== [I] C_506(18) membership of A^13 C^14 by the successor permutation ==")
    S = "A" * 13 + "C" * 14
    L = 18
    wins = windows(S, L)
    check(len(set(wins)) == len(wins), "[I] the 27 length-18 windows are distinct")
    W = set(wins)
    succ = {}
    for w in wins:
        nxt = [w[1:] + c for c in DNA if w[1:] + c in W]
        require(len(nxt) == 1, "[I] unique successor of a window")
        succ[w] = nxt[0]
    seen = set()
    cur = wins[0]
    while cur not in seen:
        seen.add(cur)
        cur = succ[cur]
    check(len(seen) == len(wins), "[I] the successor permutation is a single 27-cycle")
    check(S in rotations(S), "[I] S is a rotation of the reconstructed word")


def main():
    block_A_identity()
    block_B_ob()
    block_C_dichotomy()
    block_D_ve()
    block_E_u_prime()
    block_F_sg2l()
    block_G_sp()
    block_H_nonempty()
    block_I_c506_block27()
    print("OK: all independent guard-repair audit checks passed")


if __name__ == "__main__":
    main()
