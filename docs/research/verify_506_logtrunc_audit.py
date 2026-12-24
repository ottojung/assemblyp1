#!/usr/bin/env python3
"""Independent audit verifier for docs/research/logtrunc-506.md (#506).

Stdlib only, no code reuse from verify_506_logtrunc.py.
Checks Lemma 1/2/3/Proposition 1 claims by independent exact/rational paths.
"""
from __future__ import annotations

import math
import random
import resource
import sys
from fractions import Fraction

SIG = ("A", "C", "G", "T")
R = 57
P_MATCH = Fraction(19, 20)
P_MISS = Fraction(1, 60)


def rss_mb() -> float:
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return (r / (1024 * 1024)) if sys.platform == "darwin" else (r / 1024)


def rot(w: str, t: int) -> str:
    t %= len(w)
    return w[t:] + w[:t]


def match_profile(y: str, g: str) -> list[int]:
    L = len(g)
    return [sum(y[j] == g[(j + t) % L] for j in range(L)) for t in range(L)]


def ceil_log57(x: int) -> int:
    # smallest k>=0 with 57^k >= x
    assert x >= 1
    k = 0
    p = 1
    while p < x:
        p *= R
        k += 1
    # verify
    assert p == R ** k
    assert R ** k >= x
    assert k == 0 or R ** (k - 1) < x
    return k


def mstar_rk(prof: list[int], K: int) -> tuple[int, list[int]]:
    ms = max(prof)
    rk = [0] * (K + 1)
    for v in prof:
        d = ms - v
        if d <= K:
            rk[d] += 1
    return ms, rk


def N_of_K(rk: list[int], K: int) -> int:
    # N_K = sum_{k=0}^{K} r_k * 57^(K-k)
    s = 0
    for k in range(K + 1):
        s += rk[k] * (R ** (K - k))
    return s


def T_exact(prof: list[int]) -> Fraction:
    ms = max(prof)
    return sum(Fraction(1, R ** (ms - v)) for v in prof)


def q_ln_exact(prof: list[int], L: int) -> float:
    # exact in real arithmetic sense via float of rational T
    ms = max(prof)
    T = T_exact(prof)
    return -math.log(L) - L * math.log(60) + ms * math.log(R) + math.log(float(T))


def q_ln_exact_rational_T(prof: list[int], L: int) -> tuple[float, Fraction]:
    ms = max(prof)
    T = T_exact(prof)
    return -math.log(L) - L * math.log(60) + ms * math.log(R) + math.log(float(T)), T


def round_grid(x: float, step: Fraction) -> Fraction:
    # round to nearest grid point; deterministic
    return Fraction(int(round(x / float(step))), 1) * step


def eval_term_scaled(prof: list[int], L: int, m: int) -> Fraction:
    # coefficient-scaled per-term fixed point as in Lemma 2
    K = ceil_log57(16 * m * L * L)
    ms, rk = mstar_rk(prof, K)
    NK = N_of_K(rk, K)
    step = Fraction(1, 64 * m * L)
    t1 = round_grid(math.log(L), step)
    t2 = round_grid(L * math.log(60), step)
    t3 = round_grid((ms - K) * math.log(R), step)
    t4 = round_grid(math.log(NK), step)
    return -t1 - t2 + t3 + t4


def eval_naive(prof: list[int], L: int, m: int) -> Fraction:
    K = ceil_log57(16 * m * L * L)
    ms, rk = mstar_rk(prof, K)
    NK = N_of_K(rk, K)
    step = Fraction(1, 64 * m * L)
    lnL = round_grid(math.log(L), step)
    ln60 = round_grid(math.log(60), step)
    ln57 = round_grid(math.log(R), step)
    lnNK = round_grid(math.log(NK), step)
    return -lnL - L * ln60 + (ms - K) * ln57 + lnNK


def assert_true(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def check_A(rng: random.Random) -> int:
    n = 0
    for L in [2, 3, 4, 5, 7, 13, 20, 50]:
        for m in [1, 2, 5, 20, 200]:
            K = ceil_log57(16 * m * L * L)
            # formula / minimality
            assert_true(R ** K >= 16 * m * L * L, f"A.K.lower L={L} m={m}")
            assert_true(K == 0 or R ** (K - 1) < 16 * m * L * L, f"A.K.min L={L} m={m}")
            n += 2
            for _ in range(8):
                prof = [rng.randrange(0, L + 1) for _ in range(L)]
                # force a max
                i = rng.randrange(L)
                prof[i] = max(prof)
                ms, rk = mstar_rk(prof, K)
                assert_true(ms == max(prof), "A.mstar")
                assert_true(sum(rk) <= L, "A.sumrk")
                assert_true(rk[0] >= 1, "A.r0")
                assert_true(all(x >= 0 for x in rk), "A.rk.nonneg")
                n += 4
                NK = N_of_K(rk, K)
                assert_true(NK == sum(rk[k] * (R ** (K - k)) for k in range(K + 1)), "A.NK.def")
                assert_true(NK >= R ** K, "A.NK.lower")
                assert_true(NK <= L * (R ** K), "A.NK.upper")
                # upper via 912*m*L^3
                assert_true(L * (R ** K) <= 912 * m * L * L * L, "A.NK.912")
                n += 4
                T = T_exact(prof)
                TK = Fraction(NK, R ** K)
                tail = T - TK
                assert_true(tail >= 0, "A.tail.nonneg")
                assert_true(tail <= Fraction(L, R ** (K + 1)), "A.tail.L57")
                assert_true(tail <= Fraction(1, 16 * m * L), "A.tail.target")
                # ln bound: ln T - ln TK <= (T-TK)/TK
                if tail > 0:
                    # rational sufficient condition
                    assert_true(float(tail / TK) <= 1.0 / (16 * m * L) + 1e-15, "A.ratio")
                ln_err = math.log(float(T)) - math.log(float(TK))
                assert_true(ln_err >= -1e-15, "A.ln.nonneg")
                assert_true(ln_err <= 1.0 / (16 * m * L) + 1e-15, "A.ln.bound")
                n += 6
    return n


def check_B(rng: random.Random) -> int:
    n = 0
    for L in [2, 3, 4, 8, 20, 60]:
        for m in [1, 2, 7, 50]:
            K = ceil_log57(16 * m * L * L)
            step = Fraction(1, 64 * m * L)
            for _ in range(10):
                prof = [rng.randrange(0, L + 1) for _ in range(L)]
                prof[rng.randrange(L)] = max(prof)
                ms, rk = mstar_rk(prof, K)
                NK = N_of_K(rk, K)
                # target V = -lnL - L*ln60 + (ms-K)*ln57 + ln(NK)
                V = -math.log(L) - L * math.log(60) + (ms - K) * math.log(R) + math.log(NK)
                approx = eval_term_scaled(prof, L, m)
                # each term rounded to nearest grid point => abs error <= step/2
                # four terms => <= 4*step/2 = 2*step = 1/(32*m*L)
                per_term_bound = float(step) / 2.0 + 1e-15
                # check termwise explicitly
                t1 = round_grid(math.log(L), step)
                t2 = round_grid(L * math.log(60), step)
                t3 = round_grid((ms - K) * math.log(R), step)
                t4 = round_grid(math.log(NK), step)
                assert_true(abs(float(t1) - math.log(L)) <= per_term_bound, "B.t1")
                assert_true(abs(float(t2) - L * math.log(60)) <= per_term_bound, "B.t2")
                assert_true(abs(float(t3) - (ms - K) * math.log(R)) <= per_term_bound, "B.t3")
                assert_true(abs(float(t4) - math.log(NK)) <= per_term_bound, "B.t4")
                n += 4
                approx_v = float(-t1 - t2 + t3 + t4)
                assert_true(abs(approx_v - V) <= 4 * per_term_bound + 1e-12, "B.V")
                # combine with truncation
                qexact = q_ln_exact(prof, L)
                trunc_err = abs(V - qexact)
                assert_true(trunc_err <= 1.0 / (16 * m * L) + 1e-12, "B.trunc")
                total = abs(approx_v - qexact)
                assert_true(total <= 1.0 / (8 * m * L) + 1e-9, "B.total")
                # also verify the function matches
                assert_true(abs(float(approx) - approx_v) <= 1e-15, "B.fn")
                n += 5
    return n


def check_C(rng: random.Random) -> int:
    # R-NPC-2 naive coefficient scaling fails on concrete cases.
    n = 0
    failures = 0
    for L in [20, 50, 100]:
        for m in [1, 5, 10]:
            K = ceil_log57(16 * m * L * L)
            for Mstar in [L, L - 1, max(0, L // 2), 0]:
                prof = [0] * L
                prof[0] = Mstar
                # fill rest with values that keep Mstar max
                for i in range(1, L):
                    prof[i] = rng.randrange(0, Mstar + 1) if Mstar > 0 else 0
                prof[0] = Mstar
                exact = q_ln_exact(prof, L)
                naive = float(eval_naive(prof, L, m))
                err = abs(naive - exact)
                if err > 1.0 / (8 * m * L):
                    failures += 1
                n += 1
    assert_true(failures >= 5, f"C.naive failures={failures}/{n}")
    n += 1
    return n


def check_D(rng: random.Random) -> int:
    # end-to-end antisymmetry and Lambda error
    n = 0
    # exhaustive small L
    for L in [2, 3, 4]:
        m = 3
        words = []
        # enumerate all words
        def enum(prefix, rem):
            if rem == 0:
                words.append(prefix)
                return
            for c in SIG:
                enum(prefix + c, rem - 1)
        enum("", L)
        reads = words  # all reads
        # sample word pairs
        pairs = []
        for i in range(min(len(words), 10)):
            for j in range(min(len(words), 10)):
                if i != j:
                    pairs.append((words[i], words[j]))
        rng.shuffle(pairs)
        pairs = pairs[:40]
        for g, gp in pairs:
            # antisymmetry
            lam_hat = Fraction(0, 1)
            lam_hat_rev = Fraction(0, 1)
            lam_true = 0.0
            for y in reads[:m]:
                pg = match_profile(y, g)
                pgp = match_profile(y, gp)
                lam_hat += eval_term_scaled(pg, L, m) - eval_term_scaled(pgp, L, m)
                lam_hat_rev += eval_term_scaled(pgp, L, m) - eval_term_scaled(pg, L, m)
                lam_true += q_ln_exact(pg, L) - q_ln_exact(pgp, L)
            assert_true(lam_hat + lam_hat_rev == 0, "D.antisym.exact")
            # lambda error
            err = abs(float(lam_hat) - lam_true)
            assert_true(err <= 1.0 + 1e-8, f"D.err L={L} err={err}")
            n += 2
    # larger random L
    for L in [5, 6]:
        m = 4
        words = []
        def enum(prefix, rem):
            if rem == 0:
                words.append(prefix)
                return
            for c in SIG:
                enum(prefix + c, rem - 1)
        enum("", L)
        reads = words[:20]
        for _ in range(20):
            g = rng.choice(words)
            gp = rng.choice(words)
            if g == gp:
                continue
            lam_hat = Fraction(0, 1)
            lam_true = 0.0
            for y in reads[:m]:
                pg = match_profile(y, g)
                pgp = match_profile(y, gp)
                lam_hat += eval_term_scaled(pg, L, m) - eval_term_scaled(pgp, L, m)
                lam_true += q_ln_exact(pg, L) - q_ln_exact(pgp, L)
            err = abs(float(lam_hat) - lam_true)
            assert_true(err <= 1.0 + 1e-8, f"D.err2 L={L} err={err}")
            n += 1
    return n


def read_law_exact(g: str) -> dict[str, Fraction]:
    L = len(g)
    law = {}

    def rec(prefix: str, rem: int) -> None:
        if rem == 0:
            prof = match_profile(prefix, g)
            S = sum(R ** M for M in prof)
            law[prefix] = Fraction(S, L * (60 ** L))
            return
        for c in SIG:
            rec(prefix + c, rem - 1)

    rec("", L)
    return law


def check_E() -> int:
    # Exact tiny TC two-sided bound on real read laws.
    n = 0
    cases = [
        (2, 2, [("AA", "AC"), ("AC", "AG"), ("AA", "AG")]),
        (3, 2, [("AAC", "AAG"), ("AAC", "ACA"), ("AAA", "AAG"), ("ACC", "ACG")]),
    ]
    for L, m, pairs in cases:
        for g, gp in pairs:
            law_g = read_law_exact(g)
            law_gp = read_law_exact(gp)
            assert_true(sum(law_g.values()) == 1, "E.sumg")
            assert_true(sum(law_gp.values()) == 1, "E.sumgp")
            n += 2
            # product law
            Pg = {(): Fraction(1, 1)}
            Pgp = {(): Fraction(1, 1)}
            for _ in range(m):
                Pg2 = {}
                for seq, p in Pg.items():
                    for y, py in law_g.items():
                        Pg2[seq + (y,)] = p * py
                Pg = Pg2
                Pgp2 = {}
                for seq, p in Pgp.items():
                    for y, py in law_gp.items():
                        Pgp2[seq + (y,)] = p * py
                Pgp = Pgp2
            assert_true(sum(Pg.values()) == 1, "E.prodg")
            assert_true(sum(Pgp.values()) == 1, "E.prodgp")
            n += 2
            minsum = sum(min(Pg[y], Pgp[y]) for y in Pg)
            err_g = Fraction(0, 1)
            err_gp = Fraction(0, 1)
            for yseq in Pg:
                lam_hat = Fraction(0, 1)
                lam_true = 0.0
                for y in yseq:
                    pgp_prof = match_profile(y, g)
                    gpp_prof = match_profile(y, gp)
                    lam_hat += eval_term_scaled(pgp_prof, L, m) - eval_term_scaled(gpp_prof, L, m)
                    lam_true += q_ln_exact(pgp_prof, L) - q_ln_exact(gpp_prof, L)
                if lam_hat <= 0:
                    assert_true(lam_true <= 1.0 + 1e-9, f"E.impl.g L={L} {g},{gp}")
                    err_g += Pg[yseq]
                else:
                    assert_true(lam_true >= -1.0 - 1e-9, f"E.impl.gp L={L} {g},{gp}")
                    err_gp += Pgp[yseq]
                n += 1
            # structural
            assert_true(float(err_g) <= math.e * float(minsum) + 1e-12, "E.struct.g")
            assert_true(float(err_gp) <= math.e * float(minsum) + 1e-12, "E.struct.gp")
            assert_true(float(err_g + err_gp) <= 2 * math.e * float(minsum) + 1e-12, "E.tc")
            n += 3
    return n


def check_F() -> int:
    # representation / cost bounds
    n = 0
    for L in [2, 3, 10, 100, 500]:
        for m in [1, 5, 100, 10000]:
            K = ceil_log57(16 * m * L * L)
            # K bound is O(log(mL)) - use a generous explicit bound
            import math as _m
            # log_57(16*m*L^2) <= 2 + 2*log2(m*L+1) (very loose but safe)
            assert_true(K <= 4 + 4 * ((m * L + 1).bit_length()), f"F.K L={L} m={m} K={K}")
            n += 1
            NK_max = L * (R ** K)
            assert_true(NK_max.bit_length() <= K * 6 + L.bit_length() + 2, "F.NKbits")
            # fixed-point: integer part magnitude O(L) for large L, O(log(mL)) otherwise
            # max term magnitude in naturals is roughly L*ln(60) ~ 4.1*L
            int_bits = max(1, int(math.ceil(math.log2(10 * L + 10 * K + 10))))
            frac_bits = (64 * m * L).bit_length() + 2
            total_bits = int_bits + frac_bits
            w = max(64, (max(m, L, 2).bit_length() + 8))
            assert_true(total_bits <= 20 * w + 64, f"F.words L={L} m={m} total={total_bits} w={w}")
            n += 2
    return n


def check_G_finding() -> int:
    # Audit finding: Lemma 2 states |a| <= L for coefficient (M*-K),
    # but |M*-K| can exceed L when K > L (small L, larger m).
    n = 0
    found = 0
    for L in range(2, 50):
        for m in [1, 2, 10, 100, 1000]:
            K = ceil_log57(16 * m * L * L)
            max_abs = max(K, abs(L - K))  # max_{M* in 0..L} |M*-K|
            if max_abs > L:
                found += 1
            # but it should still be O(log(mL)+L) and within word-representable range
            assert_true(max_abs <= max(L, K), "G.max")
            assert_true(max_abs <= L + K, "G.sum")
            n += 2
    assert_true(found >= 1, "G.should_find_counterexample")
    n += 1
    # concrete witness
    L, m = 2, 100
    K = ceil_log57(16 * m * L * L)
    assert_true(max(K, abs(L - K)) > L, "G.concrete")
    n += 1
    return n


def main() -> None:
    rng = random.Random(20261224 + 506)
    total = 0
    for name, fn in [
        ("A", lambda: check_A(rng)),
        ("B", lambda: check_B(rng)),
        ("C", lambda: check_C(rng)),
        ("D", lambda: check_D(rng)),
        ("E", check_E),
        ("F", check_F),
        ("G", check_G_finding),
    ]:
        c = fn()
        print(f"  {name}: {c} checks")
        total += c
    print(f"verify_506_logtrunc_audit: OK ({total} checks)")
    print(f"  peak_rss_mb={rss_mb():.1f}")


if __name__ == "__main__":
    main()
