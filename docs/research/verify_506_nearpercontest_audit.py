#!/usr/bin/env python3
"""Independent audit for nearpercontest-506.md.

No code reuse from verify_506_nearpercontest.py. Stdlib only.
Checks concrete finite claims from Lemma L, Proposition LT, Lemma CP,
Proposition BL arithmetic, and Corollary LT-TC.
"""
from __future__ import annotations

import math
import random
import resource
import sys

SIG = "ACGT"


def rss_mb() -> float:
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # Linux: KiB
    return r / 1024 if sys.platform != "darwin" else r / (1024 * 1024)


def rot_right(word: str, theta: int) -> str:
    # (rot_theta g)_j = g_{j+theta mod L}
    L = len(word)
    theta %= L
    return ''.join(word[(j + theta) % L] for j in range(L))


def m_theta(y: str, g: str, theta: int) -> int:
    L = len(g)
    th = theta % L
    return sum(1 for j in range(L) if y[j] == g[(j + th) % L])


def direct_profile(y: str, g: str) -> list[int]:
    L = len(g)
    return [m_theta(y, g, th) for th in range(L)]


def defect_indices(g: str, s: int) -> list[int]:
    L = len(g)
    s %= L
    return [i for i in range(L) if g[i] != g[(i + s) % L]]


def coset_profile(y: str, g: str, s: int) -> list[int]:
    L = len(g)
    s %= L
    if s == 0:
        return direct_profile(y, g)
    Dset = defect_indices(g, s)
    g0 = math.gcd(s, L)
    Lp = L // g0
    out = [None] * L
    for r in range(g0):
        M = sum(1 for j in range(L) if y[j] == g[(j + r) % L])
        phi = r
        out[phi] = M
        for _ in range(1, Lp):
            delta = 0
            for i in Dset:
                j = (i - phi) % L
                # contribution: 1[Y_j == g_{i+s}] - 1[Y_j == g_i]
                delta += (1 if y[j] == g[(i + s) % L] else 0) - (1 if y[j] == g[i] else 0)
            M += delta
            phi = (phi + s) % L
            out[phi] = M
    assert all(v is not None for v in out)
    return out  # type: ignore


def ln_int_exact(n: int) -> float:
    # exact-enough natural log for positive int using bit scaling
    if n <= 0:
        raise ValueError(n)
    b = n.bit_length()
    if b < 1024:
        return math.log(n)
    shift = b - 200
    m = n >> shift
    return math.log(m) + shift * math.log(2.0)


def ref_lnT(profile: list[int]) -> float:
    Mstar = max(profile)
    # S = sum_{k>=0} r_k * 57^(Mstar-k) = sum_theta 57^{M_theta}
    S = 0
    for m in profile:
        S += 57 ** m
    return ln_int_exact(S) - Mstar * math.log(57.0)


def trunc_lnT(profile: list[int], K: int) -> float:
    Mstar = max(profile)
    r = [0] * (Mstar + 1)
    for m in profile:
        r[Mstar - m] += 1
    N = 0
    for k in range(min(K, len(r) - 1) + 1):
        N += r[k] * (57 ** (K - k))
    # N can be 0? no, r0>=1
    return ln_int_exact(N) - K * math.log(57.0)


def trunc_lq(profile: list[int], L: int, m_reads: int) -> float:
    Mstar = max(profile)
    K = math.ceil(math.log(16 * m_reads * L * L) / math.log(57.0))
    return -math.log(L) - L * math.log(60.0) + Mstar * math.log(57.0) + trunc_lnT(profile, K)


def ref_lq(profile: list[int], L: int) -> float:
    Mstar = max(profile)
    return -math.log(L) - L * math.log(60.0) + Mstar * math.log(57.0) + ref_lnT(profile)


def random_word(L: int, rng: random.Random) -> str:
    return ''.join(rng.choice(SIG) for _ in range(L))


def main() -> None:
    rng = random.Random(20261224)
    checks = 0

    # A: Lemma L arithmetic
    for L in [2, 3, 5, 17, 64, 709, 10000]:
        for m in [1, 2, 17, 10**6]:
            K = math.ceil(math.log(16 * m * L * L) / math.log(57.0))
            X = 16 * m * L * L
            assert 57 ** K >= X
            if K > 0:
                assert 57 ** (K - 1) < X
            # truncation bound integer form: L / 57^(K+1) <= 1/(16*m*L)
            assert 16 * m * L * L <= 57 ** (K + 1)
            # N_K bound
            Nmax = L * (57 ** K)
            assert Nmax <= 912 * m * L * L * L
            checks += 5
    print('A ok', checks)

    # B: truncation error bound (Lemma L/Prop LT) concrete
    for L in [2, 3, 4, 5, 6, 7, 8, 9, 12]:
        for _ in range(60):
            y = random_word(L, rng)
            g = random_word(L, rng)
            prof = direct_profile(y, g)
            Mstar = max(prof)
            r0 = sum(1 for v in prof if v == Mstar)
            assert r0 >= 1
            assert sum(prof) >= 0
            ref = ref_lnT(prof)
            for m_reads in [1, 3, 100, 10**5]:
                K = math.ceil(math.log(16 * m_reads * L * L) / math.log(57.0))
                tr = trunc_lnT(prof, K)
                # Lemma L: 0 <= lnT - lnT_K <= 1/(16*m*L)
                err = ref - tr
                assert err >= -1e-12
                assert err <= 1.0 / (16 * m_reads * L) + 1e-12
                # full lq error
                lq_tr = trunc_lq(prof, L, m_reads)
                lq_ref = ref_lq(prof, L)
                assert abs(lq_tr - lq_ref) <= 1.0 / (8 * m_reads * L) + 1e-12
                checks += 4
    print('B ok', checks)

    # B2: coefficient error-accounting pitfall (R-NPC-2 motivation)
    # naive: compute ln57 to abs error eps and use M*ln57 => error M*eps
    rng2 = random.Random(99)
    bad_cases = 0
    for L in [20, 50, 100]:
        for _ in range(20):
            y = random_word(L, rng2)
            g = random_word(L, rng2)
            prof = direct_profile(y, g)
            Mstar = max(prof)
            m_reads = 10
            eps = 1.0 / (64 * m_reads * L)  # note's old per-log accuracy
            # naive error contribution from M* * ln57 alone
            naive_err = Mstar * eps
            if naive_err > 1.0 / (16 * m_reads * L):
                bad_cases += 1
            checks += 1
    assert bad_cases > 0, "expected naive coefficient accounting to fail"
    print('B2 ok (naive coefficient cases caught)', bad_cases, checks)

    # C: Lemma CP identity
    for L in [2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 24]:
        for _ in range(40):
            g = random_word(L, rng)
            y = random_word(L, rng)
            p_direct = direct_profile(y, g)
            for s in range(1, L):
                p_coset = coset_profile(y, g, s)
                assert p_direct == p_coset
                # also check defect formula directly
                Dset = defect_indices(g, s)
                for phi in [0, 1, L - 1, rng.randrange(L)]:
                    delta = m_theta(y, g, (phi + s) % L) - m_theta(y, g, phi)
                    delta2 = 0
                    for i in Dset:
                        j = (i - phi) % L
                        delta2 += (1 if y[j] == g[(i + s) % L] else 0) - (1 if y[j] == g[i] else 0)
                    assert delta == delta2
                    checks += 1
                checks += 1
    print('C ok', checks)

    # D: Proposition BL arithmetic
    # 2.76e-6 limit as t -> inf is 4.14/1.5e6
    limit = 4.14 / 1.5e6
    assert abs(limit - 2.76e-6) < 1e-12
    # monotonicity in effect: for large t approaches limit from below
    for L in [2, 3, 10, 100, 709, 1000]:
        for t in [3, 10, 100, 1000]:
            thr = 4.14 * t / (1.5e6 * (t + math.log(L)) - 1)
            assert thr <= 2.76e-6 + 1e-15
            checks += 1
    # crossover at t=3
    t = 3
    last_ok = None
    for L in range(2, 5000):
        thr = 4.14 * t / (1.5e6 * (t + math.log(L)) - 1)
        dB = 0.435555 / (L * L)
        if dB >= thr:
            last_ok = L
    assert last_ok == 709
    # neighbors
    thr709 = 4.14 * t / (1.5e6 * (t + math.log(709)) - 1)
    thr710 = 4.14 * t / (1.5e6 * (t + math.log(710)) - 1)
    assert 0.435555 / (709 * 709) >= thr709
    assert 0.435555 / (710 * 710) < thr710
    checks += 5
    print('D ok (crossover 709)', checks)

    # E: Corollary LT-TC two-sided bound on tiny exact family
    # Use exact rational/float-exact enough for small L via integer counts.
    # Build exact read law for all reads of length L by profile/57^M sum.
    def exact_law(g: str):
        L = len(g)
        law = {}
        total = 0
        for idx in range(4 ** L):
            y = []
            x = idx
            for _ in range(L):
                y.append(SIG[x % 4])
                x //= 4
            y = ''.join(y)
            prof = direct_profile(y, g)
            S = sum(57 ** m for m in prof)
            # probability numerator S, denominator L*60^L
            law[y] = S  # store numerator; common denom D=L*60^L
            total += S
        D = len(g) * (60 ** len(g))
        assert total == D
        return law, D

    for L in [2, 3]:
        # build all canonical primitive words
        words = []
        seen = set()
        for idx in range(4 ** L):
            x = idx
            w = []
            for _ in range(L):
                w.append(SIG[x % 4])
                x //= 4
            w = ''.join(w)
            # canonical rotation
            c = min(w[r:] + w[:r] for r in range(L))
            if c in seen:
                continue
            seen.add(c)
            # primitive
            prim = True
            for d in range(1, L):
                if L % d == 0 and c == c[:d] * (L // d):
                    prim = False
                    break
            if prim:
                words.append(c)
        laws = {}
        for w in words:
            laws[w] = exact_law(w)
        pairs = [(words[i], words[j]) for i in range(len(words)) for j in range(i + 1, len(words))]
        for g, gp in pairs[:15]:
            lawg, D = laws[g]
            lawgp, D2 = laws[gp]
            assert D == D2
            minsum = sum(min(lawg[y], lawgp[y]) for y in lawg) / D
            err_g = 0.0
            err_gp = 0.0
            for y in lawg:
                profg = direct_profile(y, g)
                profgp = direct_profile(y, gp)
                # use truncated l^ (actual note path)
                lg = trunc_lq(profg, L, 10**6)
                lgp = trunc_lq(profgp, L, 10**6)
                lamhat = lg - lgp
                # bound in note: |Lambda^-Lambda| <= 1/(4L) <= 1/8
                # but we only need the decision bound; check margin
                lam_true = math.log(lawg[y] / D) - math.log(lawgp[y] / D)
                assert abs(lamhat - lam_true) <= 1.0 / (4 * L) + 1e-9
                if lamhat <= 0:
                    err_g += lawg[y] / D
                if lamhat > 0:
                    err_gp += lawgp[y] / D
            assert err_g + err_gp <= 2 * math.e * minsum + 1e-9
            checks += 1
    print('E ok', checks)

    peak = rss_mb()
    print(f'PEAK_RSS_MB={peak:.1f}')
    assert peak < 1500
    print(f'OK: {checks} checks passed')


if __name__ == '__main__':
    main()
