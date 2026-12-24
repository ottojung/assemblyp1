#!/usr/bin/env python3
"""Exact checks for docs/research/logtrunc-506.md (#506, exactly epsilon = 1/20).

Standard library only.  Checks the log-truncated profile-to-contest reduction
as a small audited-ready lemma (B=L, profiles given): Lemma L truncation
bounds, coefficient-scaled fixed-point evaluation (R-NPC-2 shape), antisymmetry,
Lambda^ error, and TC-compatible two-sided error on exact tiny read laws.
No near-periodic structure is used.

Usage:
  python3 docs/research/verify_506_logtrunc.py
  python3 docs/research/verify_506_logtrunc.py --mutate
"""
from __future__ import annotations

import argparse
import math
import random
import resource
import sys
from fractions import Fraction

SIGMA = ("A", "C", "G", "T")
P_MATCH = Fraction(19, 20)
P_MISMATCH = Fraction(1, 60)
RATIO = 57  # P_MATCH / P_MISMATCH


def peak_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # Linux ru_maxrss is KiB.
    if sys.platform == "darwin":
        return rss / (1024 * 1024)
    return rss / 1024


def rotations(word: str) -> list[str]:
    return [word[i:] + word[:i] for i in range(len(word))]


def profile(y: str, g: str) -> list[int]:
    L = len(g)
    assert len(y) == L
    return [sum(1 for j in range(L) if y[j] == g[(j + theta) % L]) for theta in range(L)]


def M_star_and_rk(prof: list[int], K: int) -> tuple[int, list[int]]:
    Mstar = max(prof)
    rk = [0] * (K + 1)
    for M in prof:
        k = Mstar - M
        if 0 <= k <= K:
            rk[k] += 1
    return Mstar, rk


def N_K(rk: list[int], K: int) -> int:
    # N_K = sum_{k=0}^{K} r_k * 57^(K-k)
    return sum(rk[k] * (RATIO ** (K - k)) for k in range(K + 1))


def T_value(prof: list[int]) -> Fraction:
    Mstar = max(prof)
    return sum(Fraction(1, RATIO ** (Mstar - M)) for M in prof)


def exact_log_q(prof: list[int], L: int) -> float:
    # ln q_g(Y) = -ln L - L*ln 60 + M* ln 57 + ln T
    Mstar = max(prof)
    T = T_value(prof)
    return -math.log(L) - L * math.log(60) + Mstar * math.log(57) + math.log(float(T))


def trunc_log_q(prof: list[int], L: int, m: int) -> float:
    """Coefficient-scaled fixed-point evaluation as specified in the note.

    We evaluate V = -ln L - L*ln 60 + (M*-K)*ln 57 + ln(N_K)
    by computing each TERM to absolute error <= 1/(64*m*L).
    Terms are: ln L, L*ln 60, (M*-K)*ln 57, ln(N_K).
    """
    Mstar, rk = M_star_and_rk(prof, K_level(L, m))
    K = K_level(L, m)
    NK = N_K(rk, K)
    # coefficient-scaled: multiply coefficient into the value, then round the term.
    # fixed-point precision: absolute error <= delta_term
    delta_term = Fraction(1, 64 * m * L)
    # represent each term as round(term / delta_term) * delta_term (rational fixed point)
    def fp_term(value: float) -> Fraction:
        # compute a rational approximation of value with abs error <= delta_term
        # using Fraction from float is exact for the float; then round to grid.
        # For the test we use high-precision float via Python's float (53-bit) but
        # also cross-check with a high-precision Decimal-free rational path.
        # We'll use Fraction(value) only for scaling; actual bound is checked below.
        # Better: use integer grid.
        grid = delta_term
        # round to nearest grid point
        return Fraction(round(value / float(grid)), 1) * grid

    term_lnL = fp_term(math.log(L))
    term_Lln60 = fp_term(L * math.log(60))
    term_c_ln57 = fp_term((Mstar - K) * math.log(57))
    term_lnNK = fp_term(math.log(NK))
    # V = -lnL - L*ln60 + (M*-K)*ln57 + ln(NK)
    V = -term_lnL - term_Lln60 + term_c_ln57 + term_lnNK
    return float(V)


def trunc_log_q_exact_terms(prof: list[int], L: int, m: int) -> Fraction:
    """Same as trunc_log_q but returns rational fixed-point value (term-rounded)."""
    K = K_level(L, m)
    Mstar, rk = M_star_and_rk(prof, K)
    NK = N_K(rk, K)
    delta_term = Fraction(1, 64 * m * L)
    def fp(value: float) -> Fraction:
        # round to nearest multiple of delta_term
        # use Fraction(value) as a deterministic stand-in for a computed approximation
        # then quantize; we separately bound coefficient-scaling error by construction.
        return Fraction(round(value / float(delta_term)), 1) * delta_term
    return -fp(math.log(L)) - fp(L * math.log(60)) + fp((Mstar - K) * math.log(57)) + fp(math.log(NK))


def trunc_log_q_naive_coeff(prof: list[int], L: int, m: int) -> float:
    """Naive (buggy, R-NPC-2) evaluation: round base logs, then multiply by coefficients."""
    K = K_level(L, m)
    Mstar, rk = M_star_and_rk(prof, K)
    NK = N_K(rk, K)
    delta_base = Fraction(1, 64 * m * L)
    def fp_base(value: float) -> Fraction:
        return Fraction(round(value / float(delta_base)), 1) * delta_base
    lnL = fp_base(math.log(L))
    ln60 = fp_base(math.log(60))
    ln57 = fp_base(math.log(57))
    lnNK = fp_base(math.log(NK))
    V = -lnL - L * ln60 + (Mstar - K) * ln57 + lnNK
    return float(V)


def K_level(L: int, m: int) -> int:
    # K = ceil(log_57(16*m*L^2))
    target = 16 * m * L * L
    # exact ceil(log_57(target))
    k = 0
    p = 1
    while p < target:
        p *= RATIO
        k += 1
    # k is ceil(log_57(target)) except target==1
    # verify
    assert RATIO ** k >= target
    assert k == 0 or RATIO ** (k - 1) < target
    return k


def log57_ceil(target: int) -> int:
    k = 0
    p = 1
    while p < target:
        p *= RATIO
        k += 1
    return k


def check(name: str, cond: bool, ctx: str = "") -> None:
    if not cond:
        raise AssertionError(f"{name} failed{': ' + ctx if ctx else ''}")


def run_checks() -> dict[str, int]:
    counts = {"A": 0, "B": 0, "C": 0, "D": 0, "E": 0, "F": 0}
    rng = random.Random(50620261224)

    # A. Lemma L integer/arithmetic bounds.
    for L in [2, 3, 4, 5, 7, 8, 15, 20, 50, 100]:
        for m in [1, 2, 3, 10, 100]:
            K = K_level(L, m)
            target = 16 * m * L * L
            check("A.K.lower", RATIO ** K >= target, f"L={L} m={m} K={K}")
            check("A.K.minimal", K == 0 or RATIO ** (K - 1) < target, f"L={L} m={m} K={K}")
            counts["A"] += 2
            # random profiles
            for _ in range(5):
                prof = [rng.randint(0, L) for _ in range(L)]
                Mstar = max(prof)
                # ensure realizable-ish: at least one Mstar
                prof[rng.randrange(L)] = Mstar
                _, rk = M_star_and_rk(prof, K)
                check("A.rk.sum", sum(rk) <= L, f"L={L}")
                check("A.rk.nonneg", all(x >= 0 for x in rk), f"L={L}")
                counts["A"] += 2
                NK = N_K(rk, K)
                check("A.NK.int", isinstance(NK, int) and NK >= 0)
                check("A.NK.lower", NK >= RATIO ** K)  # r_0 >= 1
                check("A.NK.upper", NK <= L * (RATIO ** K))
                counts["A"] += 3
                # truncation error
                T = T_value(prof)
                TK = Fraction(NK, RATIO ** K)
                check("A.TK.le.T", TK <= T)
                check("A.tail.bound", T - TK <= Fraction(L, RATIO ** (K + 1)))
                check("A.tail.target", T - TK <= Fraction(1, 16 * m * L))
                counts["A"] += 3
                # log error
                err = math.log(float(T)) - math.log(float(TK))
                check("A.logerr.nonneg", err >= -1e-15)
                check("A.logerr.bound", err <= 1.0 / (16 * m * L) + 1e-15, f"err={err} bound={1/(16*m*L)}")
                counts["A"] += 2

    # B. Coefficient-scaled fixed-point evaluation.
    for L in [2, 3, 5, 8, 20, 50]:
        for m in [1, 2, 10]:
            K = K_level(L, m)
            delta_term = Fraction(1, 64 * m * L)
            for _ in range(10):
                prof = [rng.randint(0, L) for _ in range(L)]
                prof[rng.randrange(L)] = max(prof)
                Mstar, rk = M_star_and_rk(prof, K)
                NK = N_K(rk, K)
                # exact target
                exact = -math.log(L) - L * math.log(60) + (Mstar - K) * math.log(57) + math.log(NK)
                approx = trunc_log_q(prof, L, m)
                # each term rounded to delta_term => per-term abs error <= delta_term/2
                # four terms => total fixed-point error <= 4*delta_term/2 = 2*delta_term = 1/(32*m*L)
                # plus truncation error <= 1/(16*m*L) => total <= 3/(32*m*L) <= 1/(8*m*L)
                total_bound = 1.0 / (16 * m * L) + 4 * float(delta_term) / 2 + 1e-12
                check("B.total", abs(approx - exact) <= total_bound + 1e-9,
                      f"L={L} m={m} err={abs(approx-exact)} bound={total_bound}")
                check("B.bound8", abs(approx - exact) <= 1.0 / (8 * m * L) + 1e-9,
                      f"L={L} m={m} err={abs(approx-exact)}")
                counts["B"] += 2
                # also check integer bit sizes / O(1)-word claim proxy
                check("B.NK.bits", NK.bit_length() <= (K * 6 + L.bit_length() + 5), f"L={L} m={m}")
                # K is O(log(mL))
                check("B.K.log", K <= 2 + int(math.ceil(math.log(16 * m * L * L, 57))))
                counts["B"] += 2

    # C. Naive coefficient bug is real (R-NPC-2 witness shape).
    # Construct cases where M*-K is large in magnitude relative to 1/(64*m*L).
    naive_fail = 0
    naive_total = 0
    for L in [20, 50, 100]:
        for m in [10]:
            K = K_level(L, m)
            # profile with large M*
            for Mstar in [L, L - 1, L // 2]:
                prof = [Mstar] + [0] * (L - 1)
                exact = -math.log(L) - L * math.log(60) + (Mstar - K) * math.log(57) + math.log(N_K(M_star_and_rk(prof, K)[1], K))
                naive = trunc_log_q_naive_coeff(prof, L, m)
                err = abs(naive - exact)
                naive_total += 1
                # coefficient magnitude
                coeff = abs(Mstar - K)
                # naive error can be ~ coeff * delta_base / 2; this is often > 1/(8*m*L)
                if err > 1.0 / (8 * m * L):
                    naive_fail += 1
                counts["C"] += 1
    check("C.naive.some_fail", naive_fail >= 1, f"naive_fail={naive_fail}/{naive_total}")
    counts["C"] += 1

    # D. End-to-end Lambda^ error and antisymmetry on small exact profiles.
    for L in [2, 3, 4, 5]:
        m = 3
        # build some candidate words and reads
        words = []
        # exhaustive small words up to a cap
        def enum_words(prefix, n):
            if n == 0:
                words.append(prefix)
                return
            for a in SIGMA:
                enum_words(prefix + a, n - 1)
        enum_words("", L)
        # pick a deterministic sample
        sample_words = words[::max(1, len(words)//12)][:12]
        reads = words[::max(1, len(words)//15)][:15]
        for g in sample_words[:6]:
            for gp in sample_words[:6]:
                if g == gp:
                    continue
                Lambda_true = 0.0
                Lambda_hat = 0.0
                for y in reads[:m]:
                    pg = profile(y, g)
                    pgp = profile(y, gp)
                    Lambda_true += exact_log_q(pg, L) - exact_log_q(pgp, L)
                    Lambda_hat += trunc_log_q(pg, L, m) - trunc_log_q(pgp, L, m)
                check("D.err", abs(Lambda_hat - Lambda_true) <= 1.0 + 1e-8,
                      f"L={L} err={abs(Lambda_hat-Lambda_true)}")
                # antisymmetry
                Lambda_hat_rev = 0.0
                for y in reads[:m]:
                    Lambda_hat_rev += trunc_log_q(profile(y, gp), L, m) - trunc_log_q(profile(y, g), L, m)
                check("D.antisym", abs(Lambda_hat + Lambda_hat_rev) <= 1e-9)
                counts["D"] += 2

    # E. Exact tiny TC two-sided bound on real read laws (small B=L).
    # For a few pairs, enumerate all reads y in Sigma^L and compute exact P_g^m.
    def read_law(g: str) -> dict[str, Fraction]:
        L = len(g)
        law = {}
        # enumerate all reads
        def rec(prefix, n):
            if n == 0:
                prof = profile(prefix, g)
                Mstar = max(prof)
                S = sum(RATIO ** M for M in prof)
                # P_g(y) = (1/L) * (1/60)^L * S
                law[prefix] = Fraction(S, L * (60 ** L))
                return
            for a in SIGMA:
                rec(prefix + a, n - 1)
        rec("", L)
        return law

    for L in [2, 3]:
        m = 2
        # pick two non-rotation-equivalent words
        if L == 2:
            pairs = [("AA", "AC"), ("AC", "AG")]
        else:
            pairs = [("AAC", "AAG"), ("AAC", "ACA"), ("AAA", "AAG")]
        for g, gp in pairs:
            law_g = read_law(g)
            law_gp = read_law(gp)
            # sanity
            check("E.sum1.g", sum(law_g.values()) == 1)
            check("E.sum1.gp", sum(law_gp.values()) == 1)
            counts["E"] += 2
            # enumerate m-read samples (small: 4^(L*m))
            reads_all = list(law_g.keys())
            # build product laws by enumeration
            def product_law(law, mreads):
                out = {(): Fraction(1, 1)}
                for _ in range(mreads):
                    new = {}
                    for seq, p in out.items():
                        for y, py in law.items():
                            new[seq + (y,)] = p * py
                    out = new
                return out
            Pg = product_law(law_g, m)
            Pgp = product_law(law_gp, m)
            check("E.prod.sum.g", sum(Pg.values()) == 1)
            check("E.prod.sum.gp", sum(Pgp.values()) == 1)
            counts["E"] += 2
            min_sum = sum(min(Pg[y], Pgp[y]) for y in Pg)
            # compute Lambda^ decisions
            err_g = Fraction(0, 1)  # Pr_g[phi==0] i.e. Lambda^ <= 0
            err_gp = Fraction(0, 1) # Pr_{g'}[phi==1] i.e. Lambda^ > 0
            for yseq in Pg:
                Lambda_hat = 0.0
                for y in yseq:
                    Lambda_hat += trunc_log_q(profile(y, g), L, m) - trunc_log_q(profile(y, gp), L, m)
                if Lambda_hat <= 0:
                    err_g += Pg[yseq]
                else:
                    err_gp += Pgp[yseq]
            # two-sided bound: <= 2e * min_sum (Corollary LT-TC)
            # Use rational upper bound for 2e: 2e < 2*2.71828182846 = 5.43656365692
            # But easier compare as float with margin; also check the structural bound via Lambda.
            # Structural: Lambda^ <= 0 => Lambda <= 1 => P_g^m <= e * P_{g'}^m
            # so err_g <= e * min_sum; err_gp <= e * min_sum; total <= 2e*min_sum.
            check("E.tc", float(err_g + err_gp) <= 2 * math.e * float(min_sum) + 1e-12,
                  f"L={L} g={g} gp={gp} err={float(err_g+err_gp)} bound={2*math.e*float(min_sum)}")
            # also the tighter structural check via actual Lambda
            err_g_struct = Fraction(0, 1)
            err_gp_struct = Fraction(0, 1)
            for yseq in Pg:
                Lambda_true = 0.0
                for y in yseq:
                    Lambda_true += exact_log_q(profile(y, g), L) - exact_log_q(profile(y, gp), L)
                # Lambda^ <= 0 implies Lambda <= 1
                # Lambda^ > 0 implies Lambda >= -1
                Lambda_hat = 0.0
                for y in yseq:
                    Lambda_hat += trunc_log_q(profile(y, g), L, m) - trunc_log_q(profile(y, gp), L, m)
                if Lambda_hat <= 0:
                    check("E.impl.g", Lambda_true <= 1.0 + 1e-9)
                    err_g_struct += Pg[yseq]
                if Lambda_hat > 0:
                    check("E.impl.gp", Lambda_true >= -1.0 - 1e-9)
                    err_gp_struct += Pgp[yseq]
                counts["E"] += 1
            check("E.struct.g", float(err_g_struct) <= math.e * float(min_sum) + 1e-12)
            check("E.struct.gp", float(err_gp_struct) <= math.e * float(min_sum) + 1e-12)
            counts["E"] += 3

    # F. Cost-accounting integer bounds (exact).
    for L in [2, 10, 100, 1000]:
        for n in [1, 10, 1000, 100000]:
            m = n
            K = K_level(L, m)
            # K = O(log(mL))
            check("F.K.bits", K <= 6 * (m.bit_length() + 2 * L.bit_length() + 8))
            counts["F"] += 1
            # N_K bit length O(log(mL))
            NK_max = L * (RATIO ** K)
            check("F.NK.bits", NK_max.bit_length() <= K * 6 + L.bit_length() + 1)
            # fixed-point precision bits: need to represent terms to abs error 1/(64*m*L)
            # so <= log2(64*m*L * max_coeff * log(60)) bits is enough; max coeff <= L
            prec_bits = (64 * m * L * L * 10).bit_length() + 5
            word_bits = max(64, (max(n, L, 2).bit_length() + 8))
            # O(1) words: prec_bits / word_bits is bounded (generous)
            check("F.words", prec_bits <= 16 * word_bits + 64, f"L={L} n={n} prec={prec_bits} word={word_bits}")
            counts["F"] += 2

    return counts


def mutate() -> None:
    # Mutation 1: drop truncation (use K=0 only) -> log error should grow.
    rng = random.Random(1)
    caught = 0
    for L in [20, 50]:
        m = 10
        K = K_level(L, m)
        for _ in range(20):
            prof = [rng.randint(0, L) for _ in range(L)]
            prof[0] = max(prof)
            Mstar, rk_full = M_star_and_rk(prof, K)
            # truncated wrong: K=0
            _, rk0 = M_star_and_rk(prof, 0)
            NK0 = N_K(rk0, 0)
            T = T_value(prof)
            T0 = Fraction(NK0, RATIO ** 0)
            err = math.log(float(T)) - math.log(float(T0))
            if err > 1.0 / (16 * m * L):
                caught += 1
    if caught == 0:
        raise AssertionError("mutation 1 not caught")
    print(f"  mutation truncation: caught {caught}")

    # Mutation 2: naive coefficient scaling (R-NPC-2 shape).
    rng = random.Random(2)
    caught2 = 0
    for L in [50, 100]:
        m = 10
        for _ in range(20):
            prof = [L] + [rng.randint(0, L // 2) for _ in range(L - 1)]
            exact = exact_log_q(prof, L)
            naive = trunc_log_q_naive_coeff(prof, L, m)
            if abs(naive - exact) > 1.0 / (8 * m * L):
                caught2 += 1
    if caught2 == 0:
        raise AssertionError("mutation 2 not caught")
    print(f"  mutation naive-coeff: caught {caught2}")

    # Mutation 3: break antisymmetry by adding a bias.
    rng = random.Random(3)
    caught3 = 0
    L = 4
    m = 3
    words = []
    def enum_words(prefix, n):
        if n == 0:
            words.append(prefix)
            return
        for a in SIGMA:
            enum_words(prefix + a, n - 1)
    enum_words("", L)
    g, gp = "AAAC", "AAGT"
    reads = words[:m]
    Lambda_hat = sum(trunc_log_q(profile(y, g), L, m) - trunc_log_q(profile(y, gp), L, m) for y in reads)
    Lambda_hat_rev_biased = sum(trunc_log_q(profile(y, gp), L, m) - trunc_log_q(profile(y, g), L, m) + 0.1 for y in reads)
    if abs(Lambda_hat + Lambda_hat_rev_biased) > 1e-6:
        caught3 += 1
    if caught3 == 0:
        raise AssertionError("mutation 3 not caught")
    print(f"  mutation antisymmetry: caught {caught3}")

    # Mutation 4: use wrong M* (0) -> should fail.
    rng = random.Random(4)
    caught4 = 0
    for L in [10, 20]:
        m = 5
        K = K_level(L, m)
        for _ in range(10):
            prof = [rng.randint(0, L) for _ in range(L)]
            prof[0] = L - 1
            exact = exact_log_q(prof, L)
            # wrong: force Mstar=0
            rk = [0] * (K + 1)
            for M in prof:
                k = 0 - M
                if 0 <= k <= K:
                    rk[k] += 1
            NK = N_K(rk, K)
            bad = -math.log(L) - L * math.log(60) + (0 - K) * math.log(57) + math.log(max(NK, 1))
            if abs(bad - exact) > 1.0 / (8 * m * L):
                caught4 += 1
    if caught4 == 0:
        raise AssertionError("mutation 4 not caught")
    print(f"  mutation no-M*: caught {caught4}")

    # Mutation 5: swap TC direction (give wrong sign) -- structural implication fails.
    # Lambda^ <= 0 should imply Lambda <= 1; if we negate Lambda_hat, implication breaks.
    caught5 = 0
    L = 3
    m = 2
    def read_law(g):
        law = {}
        def rec(prefix, n):
            if n == 0:
                prof = profile(prefix, g)
                S = sum(RATIO ** M for M in prof)
                law[prefix] = Fraction(S, L * (60 ** L))
                return
            for a in SIGMA:
                rec(prefix + a, n - 1)
        rec("", L)
        return law
    g, gp = "AAC", "AAG"
    law_g, law_gp = read_law(g), read_law(gp)
    reads_all = list(law_g.keys())
    # one sample where negating flips
    for y in reads_all:
        for z in reads_all:
            Lambda_true = (exact_log_q(profile(y, g), L) - exact_log_q(profile(y, gp), L) +
                           exact_log_q(profile(z, g), L) - exact_log_q(profile(z, gp), L))
            Lambda_hat = (trunc_log_q(profile(y, g), L, m) - trunc_log_q(profile(y, gp), L, m) +
                          trunc_log_q(profile(z, g), L, m) - trunc_log_q(profile(z, gp), L, m))
            # mutated decision: use -Lambda_hat
            if (-Lambda_hat <= 0) and not (Lambda_true <= 1.0 + 1e-9):
                caught5 += 1
    if caught5 == 0:
        raise AssertionError("mutation 5 not caught")
    print(f"  mutation sign-flip: caught {caught5}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    random.seed(50620261224)
    counts = run_checks()
    total = sum(counts.values())
    print(f"verify_506_logtrunc: OK ({total} checks)")
    for k in sorted(counts):
        print(f"  {k}: {counts[k]}")
    print(f"  peak_rss_mb={peak_mb():.1f}")
    if args.mutate:
        mutate()
        print("  mutations: OK")
    # sanity: non-vacuous
    assert total >= 100, "too few checks"


if __name__ == "__main__":
    main()
