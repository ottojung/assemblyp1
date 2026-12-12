#!/usr/bin/env python3
"""Independent exact audit verifier for full-read-bl-stable-506.md.

Standard library and fractions.Fraction only. No randomness, no floats.
Finite enumerations are evidence for the listed instances only; the
all-parameter statements audited are the proofs in the stable note.
Sections: [A] COLLAPSE/SL, [B] STAB-PER threshold search, [C] STAB-S1
on nontrivial word pairs, [D] DEF (incl. run-count diagnostic),
[E] E1-STAB constants/conversion, [F] matrix shadow + scope diagnostics.
"""
from fractions import Fraction
from itertools import product
from math import gcd


# ---------- helpers (own implementations) ----------
def lag_counts(X, t, sigma):
    N = len(X)
    C = [[0] * sigma for _ in range(sigma)]
    for i in range(N):
        C[X[i]][X[(i + t) % N]] += 1
    return C


def all_lags(X, sigma):
    return [lag_counts(X, t, sigma) for t in range(len(X))]


def letter_counts(X, sigma):
    return [X.count(a) for a in range(sigma)]


def is_primitive(X):
    N = len(X)
    for p in range(1, N):
        if N % p == 0 and all(X[i] == X[i % p] for i in range(N)):
            return False
    return True


def window_vectors(S, L, sigma):
    h = len(S)
    out = []
    for R in range(h):
        c = [0] * sigma
        for i in range(L):
            c[S[(R + i) % h]] += 1
        out.append(tuple(c))
    return out


def rho(t, g0):
    return (t - 1) % g0 + 1


def frac_mat(C, scale):
    return [[Fraction(C[a][b], scale) for b in range(len(C[0]))]
            for a in range(len(C))]


def mat_add(A, B):
    return [[A[a][b] + B[a][b] for b in range(len(A[0]))] for a in range(len(A))]


def mat_scale(A, k):
    return [[k * A[a][b] for b in range(len(A[0]))] for a in range(len(A))]


def zero_mat(sigma):
    return [[0] * sigma for _ in range(sigma)]


# ---------- [A] COLLAPSE / SL ----------
def check_A():
    # Triangular identity (*) direct windows: binary N=8,L=5 and ternary N=6,L=4.
    for (N, L, alpha, letter) in [(8, 5, 2, 0), (6, 4, 3, 1)]:
        for tup in product(range(alpha), repeat=N):
            X = list(tup)
            wins = window_vectors(X, L, alpha)
            lhs = Fraction(sum(w[letter] ** 2 for w in wins), N)
            rhs = Fraction(L * X.count(letter), N)
            for t in range(1, L):
                rhs += 2 * (L - t) * Fraction(lag_counts(X, t, alpha)[letter][letter], N)
            assert lhs == rhs, (X, lhs, rhs)
    # SL quantitative + COLLAPSE implications, exhaustive pairs.
    total_pairs = 0
    collapse_hits = 0
    prim_survivors = 0
    param_sets = [((2, 3), 2), ((3, 4), 2), ((3, 5), 2), ((4, 5), 2), ((4, 6), 2),
                  ((4, 7), 2), ((5, 6), 2), ((5, 7), 2), ((5, 8), 2), ((6, 8), 2),
                  ((3, 4), 3), ((3, 5), 3), ((4, 5), 3)]
    for (L, h), alpha in param_sets:
        d = gcd(L, h); L1, h1 = L // d, h // d; g0 = h - L
        gwords = [list(x) for x in product(range(alpha), repeat=L)]
        swords = [list(x) for x in product(range(alpha), repeat=h)]
        Cg_all = [all_lags(x, alpha) for x in gwords]
        Cs_all = [all_lags(x, alpha) for x in swords]
        cg_cnt = [letter_counts(x, alpha) for x in gwords]
        cs_cnt = [letter_counts(x, alpha) for x in swords]
        primg = [is_primitive(x) for x in gwords]
        prims = [is_primitive(x) for x in swords]
        for gi, g in enumerate(gwords):
            Cg = Cg_all[gi]
            for si, S in enumerate(swords):
                Cs = Cs_all[si]
                total_pairs += 1
                # SL quantitative (integer cross-multiplication by L*h)
                for t in range(1, L):
                    for a in range(alpha):
                        for b in range(alpha):
                            assert (L * Cs[t][a][b] - h * Cg[t][a][b] ==
                                    L * Cs[h - t][b][a] - h * Cg[L - t][b][a]), (S, g, t, a, b)
                delta_zero = all(L1 * Cs[g0 + s][b][a] == h1 * Cg[s][b][a]
                                 for s in range(1, L) for a in range(alpha) for b in range(alpha))
                order1 = all(cs_cnt[si][a] * L == cg_cnt[gi][a] * h for a in range(alpha))
                if delta_zero and order1:
                    collapse_hits += 1
                    if prims[si]:
                        prim_survivors += 1
                    for t in range(1, L):
                        for a in range(alpha):
                            for b in range(alpha):
                                assert L * Cs[t][a][b] == h * Cg[t][a][b]
                    wins = window_vectors(S, L, alpha)
                    assert all(w == tuple(cg_cnt[gi]) for w in wins)
                    assert all(S[i] == S[(i + L) % h] for i in range(h))
                    assert all(S[i] == S[(i + d) % h] for i in range(h))
    assert prim_survivors == 0
    assert collapse_hits > 0
    print(f"[ok] [A] SL quantitative + COLLAPSE implications on exhaustive pairs "
          f"({total_pairs} pairs, {collapse_hits} all-zero/order-1 hits, "
          f"0 primitive survivors); triangular identity binary N=8,L=5 + ternary N=6,L=4 (exact)")


# ---------- [B] STAB-PER ----------
def check_B():
    total_below = 0
    max_ratio = Fraction(0)
    eq_8_10 = 0
    eq_8_10_per_ok = 0
    param_sets = [((4, 6), 2), ((4, 7), 2), ((5, 7), 2), ((5, 8), 2), ((6, 9), 2),
                  ((6, 10), 2), ((8, 10), 2), ((3, 5), 3), ((4, 6), 3)]
    for (L, h), alpha in param_sets:
        d = gcd(L, h); L1, h1 = L // d, h // d; g0 = h - L
        thr = Fraction(1, 2 * h)
        gwords = [list(x) for x in product(range(alpha), repeat=L)]
        swords = [list(x) for x in product(range(alpha), repeat=h)]
        Cg_all = [all_lags(x, alpha) for x in gwords]
        Cs_all = [all_lags(x, alpha) for x in swords]
        for gi, g in enumerate(gwords):
            Cg = Cg_all[gi]
            for si, S in enumerate(swords):
                Cs = Cs_all[si]
                mmax = 0
                for s in range(1, L):
                    for a in range(alpha):
                        for b in range(alpha):
                            m = abs(L1 * Cs[g0 + s][b][a] - h1 * Cg[s][b][a])
                            if m > mmax:
                                mmax = m
                tau = Fraction(mmax, L1 * h)
                if tau < thr:
                    total_below += 1
                    if tau / thr > max_ratio:
                        max_ratio = tau / thr
                    # g periodicity on stated range, S periodicity, rho reduction
                    for t in range(1, L - g0):
                        assert Cg[t + g0] == Cg[t], (S, g, t)
                    for t in range(1, L):
                        assert Cs[t + g0] == Cs[t], (S, g, t)
                    for t in range(1, L):
                        assert Cg[t] == Cg[rho(t, g0)], (S, g, t)
                    for t in range(1, h):
                        assert Cs[t] == Cs[rho(t, g0)], (S, g, t)
                    # delta_s = eps_{rho(s)} entrywise (integer numerators)
                    for s in range(1, L):
                        r = rho(s, g0)
                        for a in range(alpha):
                            for b in range(alpha):
                                assert (L * Cs[g0 + s][a][b] - h * Cg[s][a][b] ==
                                        L * Cs[r][a][b] - h * Cg[r][a][b])
                    # max|M_r| = mmax
                    mmax_r = 0
                    for r in range(1, g0 + 1):
                        for a in range(alpha):
                            for b in range(alpha):
                                mmax_r = max(mmax_r, abs(L1 * Cs[r][a][b] - h1 * Cg[r][a][b]))
                    assert mmax_r == mmax
                elif tau == thr and (L, h, alpha) == (8, 10, 2):
                    eq_8_10 += 1
                    okg = all(Cg[t + g0] == Cg[t] for t in range(1, L - g0))
                    okS = all(Cs[t + g0] == Cs[t] for t in range(1, L))
                    if okg and okS:
                        eq_8_10_per_ok += 1
    assert total_below > 0
    assert max_ratio >= Fraction(2, 3)
    # Scaled identities at (4,6) binary, all pairs (definition algebra).
    L, h = 4, 6; d = gcd(L, h); L1, h1 = L // d, h // d; g0 = h - L
    for Sb in product([0, 1], repeat=h):
        S = list(Sb); Cs = all_lags(S, 2)
        for gb in product([0, 1], repeat=L):
            g = list(gb); Cg = all_lags(g, 2)
            for t in range(1, L):
                for a in range(2):
                    for b in range(2):
                        m_t = L1 * Cs[t + g0][a][b] - h1 * Cg[t][a][b]
                        M_t = L1 * Cs[t][a][b] - h1 * Cg[t][a][b]
                        assert m_t - M_t == L1 * (Cs[t + g0][a][b] - Cs[t][a][b])
                        if t + g0 <= L - 1:
                            M_tg = L1 * Cs[t + g0][a][b] - h1 * Cg[t + g0][a][b]
                            assert m_t - M_tg == h1 * (Cg[t + g0][a][b] - Cg[t][a][b])
    print(f"[ok] [B] STAB-PER: tau<1/(2h) => exact g0-periodicity on exhaustive pairs "
          f"({total_below} below-threshold pairs, max tau/threshold={max_ratio}, 0 failures); "
          f"(8,10) equality pairs tau=1/(2h): {eq_8_10_per_ok}/{eq_8_10} still periodic (finite diagnostic)")


# ---------- [C] STAB-S1 on (6,10) word pairs ----------
def check_C():
    L, h, alpha = 6, 10, 2
    d = gcd(L, h); L1, h1 = L // d, h // d; g0 = h - L
    gwords = [list(x) for x in product(range(alpha), repeat=L)]
    swords = [list(x) for x in product(range(alpha), repeat=h)]
    Cg_all = [all_lags(x, alpha) for x in gwords]
    Cs_all = [all_lags(x, alpha) for x in swords]
    by_g = {}
    for gi, g in enumerate(gwords):
        by_g.setdefault(g.count(0), []).append(gi)
    records = []
    checked = 0
    nontrivial = 0
    tiny_checked = 0
    first_nontrivial = None
    for si, S in enumerate(swords):
        Cs = Cs_all[si]
        need_cg0 = S.count(0) * L // h if (S.count(0) * L) % h == 0 else None
        if need_cg0 is None or need_cg0 not in by_g:
            continue
        for gi in by_g[need_cg0]:
            g = gwords[gi]; Cg = Cg_all[gi]
            if not all(S.count(a) * L == g.count(a) * h for a in range(alpha)):
                continue
            mmax = 0
            for s in range(1, L):
                for a in range(alpha):
                    for b in range(alpha):
                        mmax = max(mmax, abs(L1 * Cs[g0 + s][b][a] - h1 * Cg[s][b][a]))
            tau = Fraction(mmax, L1 * h)
            if not tau < Fraction(1, 2 * h):
                continue
            checked += 1
            if mmax > 0:
                nontrivial += 1
                if first_nontrivial is None:
                    first_nontrivial = (S, g, mmax)
            records.append((S, g, tau, mmax, Cs, Cg))
            # residue counts by direct lag loop
            cnt_g = [0] * (g0 + 1); cnt_s = [0] * (g0 + 1)
            for t in range(1, L):
                cnt_g[rho(t, g0)] += 1
            for t in range(1, h):
                cnt_s[rho(t, g0)] += 1
            cg_cnt = letter_counts(g, alpha); cs_cnt = letter_counts(S, alpha)
            assert all(cg_cnt[a] % L1 == 0 for a in range(alpha))
            k = [cg_cnt[a] // L1 for a in range(alpha)]
            assert all(cs_cnt[a] == h1 * k[a] for a in range(alpha))
            # grouped total sums (integer)
            lhs = [[cg_cnt[a] if a == b else 0 for b in range(alpha)] for a in range(alpha)]
            for r in range(1, g0 + 1):
                for a in range(alpha):
                    for b in range(alpha):
                        lhs[a][b] += cnt_g[r] * Cg[r][a][b]
            assert lhs == [[cg_cnt[a] * cg_cnt[b] for b in range(alpha)] for a in range(alpha)]
            lhsS = [[cs_cnt[a] if a == b else 0 for b in range(alpha)] for a in range(alpha)]
            for r in range(1, g0 + 1):
                for a in range(alpha):
                    for b in range(alpha):
                        lhsS[a][b] += cnt_s[r] * Cs[r][a][b]
            assert lhsS == [[cs_cnt[a] * cs_cnt[b] for b in range(alpha)] for a in range(alpha)]
            # STAB-S1
            e = h1 - L1
            Kg = [None] + [frac_mat(Cg[r], L1) for r in range(1, g0 + 1)]
            Ks = [None] + [frac_mat(Cs[r], h1) for r in range(1, g0 + 1)]
            M = [None] + [[[L1 * Cs[r][a][b] - h1 * Cg[r][a][b] for b in range(alpha)]
                           for a in range(alpha)] for r in range(1, g0 + 1)]
            for a in range(alpha):
                for b in range(alpha):
                    ssum = sum(Ks[r][a][b] for r in range(1, g0 + 1))
                    err = sum(cnt_g[r] * (Ks[r][a][b] - Kg[r][a][b]) for r in range(1, g0 + 1))
                    assert ssum + err == Fraction(e * k[a] * k[b])
            # Emat integrality, margins, bound
            for a in range(alpha):
                rowsum = Fraction(0); colsum = Fraction(0)
                for b in range(alpha):
                    em = Fraction(sum(cnt_g[r] * M[r][a][b] for r in range(1, g0 + 1)), L1)
                    assert em.denominator == 1
                    assert abs(em) <= (L - 1) * h * tau
                    if tau < Fraction(1, 50 * h):
                        assert abs(em) < Fraction(L - 1, 50)
                    rowsum += em
                # column sum recomputed below via symmetry of loop structure
                assert rowsum == 0
            for b in range(alpha):
                colsum = Fraction(0)
                for a in range(alpha):
                    colsum += Fraction(sum(cnt_g[r] * M[r][a][b] for r in range(1, g0 + 1)), L1)
                assert colsum == 0
            if tau < Fraction(1, 50 * h):
                tiny_checked += 1
    assert checked > 0 and nontrivial > 0
    print(f"[ok] [C] STAB-S1 grouped sums + integer Emat + bound on (6,10) order-1 PER pairs "
          f"({checked} pairs, {nontrivial} nontrivial mmax>0, {tiny_checked} tiny)")
    print(f"    NUMERIC-INT first nontrivial (6,10) pair: S={first_nontrivial[0]} g={first_nontrivial[1]} mmax={first_nontrivial[2]}")
    return records


# ---------- [D] DEF ----------
def cyclic_runs(cs, mu_t):
    h = len(cs)
    if all(c == cs[0] for c in cs):
        return [cs[0]]
    trans = [R for R in range(h) if cs[R] != cs[(R + 1) % h]]
    assert trans
    s0 = (trans[0] + 1) % h
    runs = [cs[s0]]
    for kk in range(1, h):
        v = cs[(s0 + kk) % h]
        if v != runs[-1]:
            runs.append(v)
    return runs


def check_D(records_6_10):
    total = 0
    for (h, L) in [(8, 4), (6, 4), (9, 6), (8, 6), (10, 6), (12, 8)]:
        d = gcd(L, h)
        for tup in product([0, 1], repeat=h):
            S = list(tup)
            if (L * S.count(0)) % h != 0 or (L * S.count(1)) % h != 0:
                continue
            total += 1
            mu = (L * S.count(0) // h, L * S.count(1) // h)
            wins = window_vectors(S, L, 2)
            terms = [sum((w[a] - mu[a]) ** 2 for a in range(2)) for w in wins]
            assert all(t == 0 or (t >= 2 and t % 2 == 0) for t in terms)
            Kdef = sum(terms)
            b = sum(1 for i in range(h) if S[i] != S[(i + L) % h])
            assert b <= Kdef, (S, L, b, Kdef)
            assert b != 1
            for r in range(d):
                orb = sum(1 for i in range(h) if i % d == r and S[i] != S[(i + L) % h])
                assert orb == 0 or orb >= 2
            runs = cyclic_runs(wins, mu)
            if b > 0:
                assert len(runs) == b
                nmu = sum(1 for x in runs if x == mu)
                nnon = len(runs) - nmu
                if nmu > 0 and nnon > 0:
                    assert nmu <= nnon, (S, L, runs, mu)
    # Diagnostic: stable proof sentence "run types strictly alternate /
    # #mu-runs = #nonmu-runs" is false; refined inequality nmu<=nnon holds.
    S = [0, 0, 0, 0, 1, 1, 1, 1]; L = 4; h = 8
    mu = (2, 2)
    wins = window_vectors(S, L, 2)
    runs = cyclic_runs(wins, mu)
    nmu = sum(1 for x in runs if x == mu); nnon = len(runs) - nmu
    b = sum(1 for i in range(h) if S[i] != S[(i + L) % h])
    Kdef = sum(sum((w[a] - mu[a]) ** 2 for a in range(2)) for w in wins)
    assert (nmu, nnon, b, Kdef) == (2, 6, 8, 24)
    assert any(runs[i] != mu and runs[(i + 1) % len(runs)] != mu for i in range(len(runs)))
    # Fractional-mean counterexample (outside DEF hypotheses).
    S0 = [0, 0, 1, 0, 0, 1, 0, 1]
    assert (4 * S0.count(0)) % 8 != 0
    mu0 = [Fraction(4 * S0.count(a), 8) for a in range(2)]
    wins0 = window_vectors(S0, 4, 2)
    K0 = sum(sum((Fraction(w[a]) - mu0[a]) ** 2 for a in range(2)) for w in wins0)
    b0 = sum(1 for i in range(8) if S0[i] != S0[(i + 4) % 8])
    assert K0 == 4 and b0 == 6
    # DEF(d) triangular formula + bound, and DEF(f), on (6,10) records.
    L, h = 6, 10; d = gcd(L, h); L1, h1 = L // d, h // d; g0 = h - L
    r0 = rho(L, g0)
    assert r0 == 2
    for (S, g, tau, mmax, Cs, Cg) in records_6_10:
        wins = window_vectors(S, L, 2)
        for a in range(2):
            mean = Fraction(sum(w[a] for w in wins), h)
            var = Fraction(sum(w[a] ** 2 for w in wins), h) - mean * mean
            rhs = Fraction(0)
            for t in range(1, L):
                eps = Fraction(Cs[t][a][a], h) - Fraction(Cg[t][a][a], L)
                rhs += 2 * (L - t) * eps
            assert var == rhs
        Kdef_r = h * sum(Fraction(sum(w[a] ** 2 for w in wins), h) -
                         Fraction(sum(w[a] for w in wins), h) ** 2 for a in range(2))
        assert Kdef_r <= 4 * h * tau * L * (L - 1)
        b = sum(1 for i in range(h) if S[i] != S[(i + L) % h])
        offS = sum(Cs[r0][a][bb] for a in range(2) for bb in range(2) if a != bb)
        offG = sum(Cg[r0][a][bb] for a in range(2) for bb in range(2) if a != bb)
        assert b == h1 * Fraction(offS, h1) and b == offS
        assert abs(h1 * offG - L1 * b) <= 12 * mmax
    print(f"[ok] [D] DEF(a)-(c) on filtered exhaustive binary words ({total} words); "
          f"DEF(d) triangular formula + DEF(f) Diophantine on (6,10) pairs ({len(records_6_10)} pairs)")
    print(f"    NUMERIC-INT run-count diagnostic: S=00001111 L=4 mu=(2,2) runs={runs} "
          f"#mu-runs=2 #nonmu-runs=6 (adjacent non-mu runs; stable 'strictly alternate' sentence false, "
          f"refined #mu<=#nonmu gives b=8<=Kdef=24) (exact)")
    print(f"    NUMERIC-INT fractional-mu counterexample: S=00100101 L=4 mu={mu0} b=6>Kdef=4 (outside hypotheses)")


# ---------- [E] E1-STAB ----------
def check_E():
    coeff = Fraction(960400 * 10 ** 9, 27 * 588490)
    assert coeff == Fraction(1960000000000, 32427)
    Tstar = coeff.numerator // coeff.denominator
    assert Tstar == 60443457
    assert Fraction(0) <= coeff - Tstar < 1
    # Correct T -> C -> L conversion (stable note's parenthetical is off by 100).
    C0 = 3 * Tstar - 7 + 1
    assert C0 == 181330365
    for C in range(C0 - 3, C0 + 4):
        assert (Fraction(7 + C, 3) > Tstar) == (C >= C0)
    # L=2^k => C=k+4 exactly (16L=2^(k+4)); exponent-only checks, no huge ints.
    def T_le(k):
        return Fraction(7 + k + 4, 3) <= Tstar
    assert T_le(181330360) and not T_le(181330361)
    assert T_le(181330300) and 181330300 > 181330260  # stable claimed L>2^181330260 = open range
    # 81L form samples (e=1)
    for d in [1, 2, 10, 100, 10 ** 6]:
        for L1 in [2, 3, 10, 100, 200001]:
            h1 = L1 + 1; L = d * L1
            assert (81 * L > 960400 * h1 * h1) == (Fraction(d) > Fraction(960400 * h1 * h1, 81 * L1))
    # gamma constant algebra for DEF(e)
    assert Fraction(225, 196) * Fraction(1, 250) == Fraction(9, 1960)
    assert 2 * Fraction(9, 1960) == Fraction(9, 980)
    assert Fraction(9, 980) ** 2 == Fraction(81, 960400)
    # tiny3 (BND) constant transcription + ratio identity samples
    assert Fraction(2402, 75) * 6125 == Fraction(588490, 3)
    for (d, L1, h1, m, T) in [(10, 200001, 200002, 1, Fraction(32, 3)),
                              (10, 200001, 200003, 2, Fraction(32, 3)),
                              (4, 3000, 3001, 3, Fraction(20, 3)),
                              (490, 100000, 100001, 1, Fraction(37, 3))]:
        L = d * L1; h = d * h1
        gamma = Fraction(m, L1 * h)
        ratio = (gamma * gamma / (Fraction(2402, 75) * T)) / Fraction(6125 * L, 10 ** 9 * h ** 4)
        expect = Fraction(m * m * d * h1 * h1 * 10 ** 9) / (Fraction(588490, 3) * T * L1 ** 3)
        assert ratio == expect
    # BND holds at worst T=Tstar for minimal d forced by E1-STAB (m=1 samples)
    for L1 in [2, 3, 10, 100, 100000]:
        h1 = L1 + 1
        bound = Fraction(960400 * h1 * h1, 81 * L1)
        dmin = bound.numerator // bound.denominator + 1
        assert Fraction(dmin * h1 * h1 * 10 ** 9) >= Fraction(588490, 3) * Tstar * L1 ** 3
    # Periodic e=1 instances: M_d=0, K_d=diag(k) full matrices
    for (B, L1) in [([0, 1, 2, 3], 3), ([0, 1, 1, 2, 3], 4)]:
        d = len(B); h1 = L1 + 1; L = d * L1; h = d * h1
        g = B * L1; S = B * h1
        k = letter_counts(B, 4)
        Cg = lag_counts(g, d, 4); Cs = lag_counts(S, d, 4)
        assert all(L1 * Cs[a][b] - h1 * Cg[a][b] == 0 for a in range(4) for b in range(4))
        expect = [[Fraction(k[a]) if a == b else Fraction(0) for b in range(4)] for a in range(4)]
        assert frac_mat(Cg, L1) == expect and frac_mat(Cs, h1) == expect
    # Nontrivial e=1 matrix instance, full 4x4 (algebra only)
    d, L1 = 10, 200001; h1 = L1 + 1; e = 1; g0 = d
    L, h = d * L1, d * h1
    QL, RL = divmod(L - 1, g0)
    assert (QL, RL) == (L1 - 1, d - 1)
    x = [None, 5, 5, 5, 1, 0, 0, 0, 0, 4, 4]
    u = [0] * 11; u[9] = 1
    res = [0] * 11; off = [0] * 11
    res[9] = L1 - 1; off[9] = L1
    assert L1 * off[9] - h1 * res[9] == 1
    G = [0] + [L1 * x[r] + res[r] for r in range(1, 11)]
    T = [0] + [h1 * x[r] + off[r] for r in range(1, 11)]

    def block_mat(diag_entry, scale):
        return [[diag_entry, 5 * scale - diag_entry, 0, 0],
                [5 * scale - diag_entry, diag_entry, 0, 0],
                [0, 0, 0, 0], [0, 0, 0, 0]]
    Cg_m = [None] + [block_mat(G[r], L1) for r in range(1, 11)]
    Cs_m = [None] + [block_mat(T[r], h1) for r in range(1, 11)]
    for r in range(1, 11):
        assert 0 <= G[r] <= 5 * L1 and 0 <= T[r] <= 5 * h1
        M_r = [[L1 * Cs_m[r][a][b] - h1 * Cg_m[r][a][b] for b in range(4)] for a in range(4)]
        assert M_r[0][0] == u[r] and M_r[0][1] == -u[r] and M_r[1][1] == u[r]
        assert all(M_r[a][b] == 0 for a in (2, 3) for b in range(4))
    assert max(abs(uu) for uu in u[1:]) == 1 < L1 // 50 + 1 and 50 * 1 < L1
    cnt_g = [0] + [QL + (1 if r <= RL else 0) for r in range(1, 11)]
    cnt_s = [0] + [QL + 1 + (1 if r <= RL else 0) for r in range(1, 11)]
    cg_cnt = [5 * L1, 5 * L1, 0, 0]; cs_cnt = [5 * h1, 5 * h1, 0, 0]
    lhs = [[cg_cnt[a] if a == b else 0 for b in range(4)] for a in range(4)]
    lhsS = [[cs_cnt[a] if a == b else 0 for b in range(4)] for a in range(4)]
    for r in range(1, 11):
        for a in range(4):
            for b in range(4):
                lhs[a][b] += cnt_g[r] * Cg_m[r][a][b]
                lhsS[a][b] += cnt_s[r] * Cs_m[r][a][b]
    assert lhs == [[cg_cnt[a] * cg_cnt[b] for b in range(4)] for a in range(4)]
    assert lhsS == [[cs_cnt[a] * cs_cnt[b] for b in range(4)] for a in range(4)]
    # M_d = 0 and K_d formula full matrices
    M_all = [None] + [[[L1 * Cs_m[r][a][b] - h1 * Cg_m[r][a][b] for b in range(4)]
                       for a in range(4)] for r in range(1, 11)]
    assert all(v == 0 for row in M_all[10] for v in row)
    wsum = [[sum(cnt_g[r] * M_all[r][a][b] for r in range(1, 11)) for b in range(4)] for a in range(4)]
    assert all(wsum[a][b] % L1 == 0 for a in range(4) for b in range(4))
    kk = [5, 5, 0, 0]
    expectKd = [[Fraction(kk[a] if a == b else 0) - sum(M_all[r][a][b] for r in range(1, 10))
                 for b in range(4)] for a in range(4)]
    assert frac_mat(Cg_m[10], L1) == expectKd
    assert frac_mat(Cs_m[10], h1) == expectKd
    Dint = sum(expectKd[a][b] for a in range(4) for b in range(4) if a != b)
    assert Dint == 2 and Dint.denominator == 1
    print(f"[ok] [E] E1-STAB constants: coeff={coeff} floor={Tstar}; "
          f"correct conversion T>{Tstar} iff C>={C0} iff L>2^181330360 (exponent arithmetic); "
          f"BND ratio identity + worst-T samples; periodic + nontrivial e=1 matrix instances (full matrices)")
    print(f"    NUMERIC-INT conversion diagnostic: stable note claims C>=181330265 / L>2^181330260; "
          f"but L=2^181330300 (>2^181330260) has C=181330304, T=60443437<={Tstar} (exact exponent arithmetic)")


# ---------- [F] matrix shadow ----------
def check_F():
    alpha = 100000; d, e, beta = 10, 2, 1
    L1 = alpha * e + beta; h1 = L1 + e
    assert (L1, h1) == (200001, 200003) and gcd(L1, h1) == 1
    L, h = d * L1, d * h1; g0 = d * e
    QL, RL = divmod(L - 1, g0)
    assert (L, h, g0, QL, RL) == (2000010, 2000030, 20, 100000, 9)
    x = [None, 5, 5, 5, 5, 0, 0, 0, 0, 0, 4, 0, 0, 5, 5, 5, 5, 4, 0, 0, 0]
    assert sum(x[1:]) == 48 and sum(x[1:10]) == 20
    u = [0] * 21; u[10] = 2; u[11] = -1; u[12] = -1
    inv2 = (L1 + 1) // 2
    assert (2 * inv2) % L1 == 1
    res = [0] * 21; off = [0] * 21
    for r in range(1, 21):
        if u[r] != 0:
            res[r] = (-u[r] * inv2) % L1
            assert (h1 * res[r] + u[r]) % L1 == 0
            off[r] = (h1 * res[r] + u[r]) // L1
    assert (res[10], off[10]) == (200000, 200002)
    assert (res[11], off[11]) == (100001, 100002) and (res[12], off[12]) == (100001, 100002)
    G = [0] + [L1 * x[r] + res[r] for r in range(1, 21)]
    T = [0] + [h1 * x[r] + off[r] for r in range(1, 21)]

    def block_mat(diag_entry, scale):
        return [[diag_entry, 5 * scale - diag_entry, 0, 0],
                [5 * scale - diag_entry, diag_entry, 0, 0],
                [0, 0, 0, 0], [0, 0, 0, 0]]
    Cg_m = [None] + [block_mat(G[r], L1) for r in range(1, 21)]
    Cs_m = [None] + [block_mat(T[r], h1) for r in range(1, 21)]
    k = [5, 5, 0, 0]
    for r in range(1, 21):
        assert 0 <= G[r] <= 5 * L1 and 0 <= T[r] <= 5 * h1
        assert [sum(row) for row in Cg_m[r]] == [L1 * kk for kk in k]
        assert [sum(row) for row in Cs_m[r]] == [h1 * kk for kk in k]
        assert [sum(Cg_m[r][a][b] for a in range(4)) for b in range(4)] == [L1 * kk for kk in k]
        assert [sum(Cs_m[r][a][b] for a in range(4)) for b in range(4)] == [h1 * kk for kk in k]
        M_r = [[L1 * Cs_m[r][a][b] - h1 * Cg_m[r][a][b] for b in range(4)] for a in range(4)]
        assert M_r[0][0] == u[r] and M_r[0][1] == -u[r] and M_r[1][0] == -u[r] and M_r[1][1] == u[r]
        assert all(M_r[a][b] == 0 for a in range(4) for b in range(4)
                   if not (a < 2 and b < 2))
    mmax = max(abs(uu) for uu in u[1:])
    assert mmax == 2 and 50 * mmax < L1
    assert all(u[r] == 0 for r in range(1, 9))
    assert [r for r in range(1, 21) if u[r] != 0] == [10, 11, 12]
    # Direct lag-loop counts and W_r (independent of w shortcut)
    cnt_g = [0] * 21; cnt_s = [0] * 21; W = [0] * 21
    for t in range(1, h):
        r = rho(t, g0)
        cnt_s[r] += 1
        if t <= L - 1:
            cnt_g[r] += 1
            W[r] += L - t
    assert cnt_g[1:] == [QL + (1 if r <= RL else 0) for r in range(1, 21)]
    assert sum(cnt_g[1:]) == L - 1 and sum(cnt_s[1:]) == h - 1
    Sw = sum(u[r] * W[r] for r in range(1, 21))
    assert Sw == 300000
    assert W[10] - W[11] == 100000 and W[10] - W[12] == 200000
    # Grouped total sums direct from counts, integer form
    cg_cnt = [L1 * kk for kk in k]; cs_cnt = [h1 * kk for kk in k]
    lhs = [[cg_cnt[a] if a == b else 0 for b in range(4)] for a in range(4)]
    lhsS = [[cs_cnt[a] if a == b else 0 for b in range(4)] for a in range(4)]
    for r in range(1, 21):
        for a in range(4):
            for b in range(4):
                lhs[a][b] += cnt_g[r] * Cg_m[r][a][b]
                lhsS[a][b] += cnt_s[r] * Cs_m[r][a][b]
    assert lhs == [[cg_cnt[a] * cg_cnt[b] for b in range(4)] for a in range(4)]
    assert lhsS == [[cs_cnt[a] * cs_cnt[b] for b in range(4)] for a in range(4)]
    # STAB-S1 + Emat integrality (matrix level)
    Kg = [None] + [frac_mat(Cg_m[r], L1) for r in range(1, 21)]
    Ks = [None] + [frac_mat(Cs_m[r], h1) for r in range(1, 21)]
    M_all = [None] + [[[L1 * Cs_m[r][a][b] - h1 * Cg_m[r][a][b] for b in range(4)]
                       for a in range(4)] for r in range(1, 21)]
    for a in range(4):
        for b in range(4):
            ssum = sum(Ks[r][a][b] for r in range(1, 21))
            err = sum(cnt_g[r] * (Ks[r][a][b] - Kg[r][a][b]) for r in range(1, 21))
            assert ssum + err == Fraction(e * k[a] * k[b])
            em = Fraction(sum(cnt_g[r] * M_all[r][a][b] for r in range(1, 21)), L1)
            assert em.denominator == 1 and em == 0
    # Var / gamma / Kdef (matrix level)
    eps00 = [None] + [Fraction(u[r], L1 * h) for r in range(1, 21)]
    for r in range(1, 21):
        assert Fraction(Cs_m[r][0][0], h) - Fraction(Cg_m[r][0][0], L) == eps00[r]
    Var1 = 2 * sum(W[r] * eps00[r] for r in range(1, 21))
    assert Var1 == Fraction(2 * Sw, L1 * h)
    Wtot = 2 * Var1
    gamma = Fraction(196, 225) * Wtot
    assert gamma > 0 and gamma * gamma < Fraction(1, 62500 * L)
    Kdef = h * Wtot
    assert Kdef == Fraction(400000, 66667)
    assert Kdef * Kdef < Fraction(81 * L, 960400)  # DEF(e) squared form, matrix level
    r0 = rho(L, g0)
    assert r0 == 10 == d * beta
    P = sum(Cg_m[r0][a][b] for a in range(4) for b in range(4) if a != b)
    Qb = sum(Cs_m[r0][a][b] for a in range(4) for b in range(4) if a != b)
    assert (P, Qb) == (2, 2)
    assert abs(h1 * P - L1 * Qb) == 4 <= 12 * mmax
    assert Fraction(Qb) <= Kdef
    # LET / BND failure (exact)
    theta = Fraction(627200000, 20493)
    assert theta * Fraction(h ** 4, L ** 5) < 1
    assert Fraction(98, 225) ** 2 * 250 * 10 ** 9 * h ** 4 < 253 * 6125 * L ** 5
    Cceil = (16 * L - 1).bit_length()
    assert Cceil == 25
    TBmax = Fraction(7 + Cceil, 3)
    assert TBmax == Fraction(32, 3)
    assert mmax * mmax * d * h1 * h1 * 10 ** 9 < Fraction(588490, 3) * TBmax * L1 ** 3
    # Exact Phi ratios vs cap (extra audit checks beyond stable verifier)
    cap = Fraction(6125 * L, h ** 4); kappa = Fraction(1, 10 ** 9)
    gamma_gap = Fraction(mmax, L1 * h)
    PhiBND = gamma_gap * gamma_gap / (32 + Fraction(8, 3) * gamma_gap)
    ratio_bnd_exact = (PhiBND / TBmax) / (kappa * cap)
    assert ratio_bnd_exact < 1
    PhiLet_untr = gamma * gamma / (L * L * (1 + 3 * gamma))
    ratio_let_untr = PhiLet_untr / (kappa * cap)
    assert ratio_let_untr > 1  # diagnostic: actual-gamma letter ratio, distinct from (LET) inequality
    # Lag-period primitivity shadow
    seq = Cs_m[1:]
    for p in range(1, 20):
        assert any(seq[i] != seq[(i + p) % 20] for i in range(20))
    diagS = [[h1 * k[a] if a == b else 0 for b in range(4)] for a in range(4)]
    assert Cs_m[20] != diagS
    # Scope diagnostics (expected failures of unlisted word identities):
    # (i) single-word symmetry for g under rho-extension fails at t=10:
    assert rho(L - 10, g0) == 20
    assert Cg_m[20] != Cg_m[10]  # Cg_m[10] is symmetric, so A_g(L-10)=A_g(10)^T would require equality
    # (ii) SL transpose identity fails at t=10 under extension:
    eps10_00 = Fraction(Cs_m[10][0][0], h) - Fraction(Cg_m[10][0][0], L)
    delta_Lm10_00 = Fraction(Cs_m[20][0][0], h) - Fraction(Cg_m[20][0][0], L)
    assert eps10_00 != 0 and delta_Lm10_00 == 0
    # (iii) matrix-level Kdef is not an even integer (DEF(a) is word-level)
    assert Kdef.denominator != 1
    print(f"[ok] [F] shadow: params/margins/M_r/mmax=2/grouped/S1/Emat=0/Sw={Sw}/"
          f"Kdef={Kdef}/P=Q=2/LET+BND fail/TBmax={TBmax}/lag-period shadow (exact finite)")
    print(f"    NUMERIC-INT exact ratios vs kappa*cap: Phi_BND(exact)/TBmax ratio={ratio_bnd_exact} <1; "
          f"Phi_Let^untr(actual gamma) ratio={ratio_let_untr} >1 (diagnostic: (LET) inequality uses gamma lower bound)")
    print(f"    NUMERIC-INT scope diagnostics: symmetry/SL under rho-extension fails at t=10 "
          f"(Cg_20!=Cg_10, eps_10(0,0)={eps10_00} != delta_{{L-10}}(0,0)={delta_Lm10_00}); "
          f"matrix Kdef={Kdef} non-integer")


def main():
    check_A()
    check_B()
    records = check_C()
    check_D(records)
    check_E()
    check_F()
    print("OK: all stable-audit checks passed")


if __name__ == "__main__":
    main()
