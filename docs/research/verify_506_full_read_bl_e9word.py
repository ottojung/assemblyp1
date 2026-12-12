#!/usr/bin/env python3
"""Exact verifier for docs/research/full-read-bl-e9word-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

Checks (finite evidence for the instances listed; the all-parameter
statements are the proofs in the note):
[A] scaled identities eps_t = delta_{L-t}^T,
    m_t - M_{t+g0} = h1*(C_g(t+g0)-C_g(t)),
    m_t - M_t = L1*(C_S(t+g0)-C_S(t)) on all binary pairs at (L,h)=(4,6),
    and the triangular window-variance identity on all binary words
    at N=8, window length 5.
[B] orbit/W identity: for a grid of (d,e,L1) with gcd(L1,h1)=1,
    W_r = S_{r*}, and for every r*-orbit O,
    sum_O W_r = (dL1/2) * sum_O n_r, hence for every orbit-constant
    integer sequence u, sum_r u_r W_r = (dL1/2) * sum_r n_r u_r.
[C] the stable-note matrix shadow at (d,L1,h1)=(10,200001,200003)
    recomputed: grouped equations, Sw=300000, gamma-small, LET/BND
    failure (constants modulo (I-ln2) at tiny3 audited scope; theta
    derived from tiny3's displayed (LET) inequality), lag-period shadow,
    and failure of the word symmetry C_X(r*) = C_X(r)^T as full 4x4
    matrices (16 of 20 residues, both words, exact), plus the K_a vs
    Emat diagnostic (K_0 = 600000/200001 != 0 = d * sum_r n_r u_r).
[D] periodic instances S=B^h1, g=B^L1: Delta=0, M_r=0, K_a=0,
    Emat diag 0, grouped equations, period d, non-primitive.
[E] positive Bezout form k*L = d (mod h) on all 2<=L<h<=300.
[F] gamma arithmetic: 98/225 > 1/250 >= 1/(250 sqrt L) for all L>=1
    (second inequality in squared exact form; the all-L statement is the
    positive-slope linear form 98^2*62500*L-225^2, value at L=1 checked).
[G] beta = L1 mod e: beta=0 iff e=1 under gcd(L1,h1)=1 (finite grid).
"""

from fractions import Fraction
from math import gcd
from itertools import product


def lag_counts(X, t, sigma=2):
    """C_X(t;a,b) = #{i: X_i=a, X_{i+t}=b}, indices mod |X|."""
    N = len(X)
    C = [[0] * sigma for _ in range(sigma)]
    for i in range(N):
        C[X[i]][X[(i + t) % N]] += 1
    return C


def rho(t, g0):
    return ((t - 1) % g0) + 1


def check_A():
    # All binary pairs at (L,h) = (4,6): d=2, L1=2, h1=3, e=1, g0=2.
    L, h = 4, 6
    d = gcd(L, h)
    L1, h1 = L // d, h // d
    g0 = h - L
    sigma = 2
    npairs = 0
    for gv in product(range(2), repeat=L):
        g = list(gv)
        Cg = [lag_counts(g, t, sigma) for t in range(L)]
        for sv in product(range(2), repeat=h):
            S = list(sv)
            CS = [lag_counts(S, t, sigma) for t in range(h)]
            npairs += 1

            def R(Xlen, C, a, b):
                return Fraction(C[a][b], Xlen)

            # eps_t = delta_{L-t}^T for 1<=t<=L-1
            for t in range(1, L):
                s = L - t
                for a in range(sigma):
                    for b in range(sigma):
                        eps = R(h, CS[t], a, b) - R(L, Cg[t], a, b)
                        delta = R(h, CS[g0 + s], b, a) - R(L, Cg[s], b, a)
                        assert eps == delta, (S, g, t, a, b)
            # m_t - M_{t+g0} = h1*(C_g(t+g0)-C_g(t)), 1<=t<=L-g0-1
            for t in range(1, L - g0):
                for a in range(sigma):
                    for b in range(sigma):
                        m_t = L1 * CS[g0 + t][a][b] - h1 * Cg[t][a][b]
                        M_tg = L1 * CS[t + g0][a][b] - h1 * Cg[t + g0][a][b]
                        assert m_t - M_tg == h1 * (Cg[t + g0][a][b] - Cg[t][a][b])
            # m_t - M_t = L1*(C_S(t+g0)-C_S(t)), 1<=t<=L-1
            for t in range(1, L):
                for a in range(sigma):
                    for b in range(sigma):
                        m_t = L1 * CS[g0 + t][a][b] - h1 * Cg[t][a][b]
                        M_t = L1 * CS[t][a][b] - h1 * Cg[t][a][b]
                        assert m_t - M_t == L1 * (CS[t + g0][a][b] - CS[t][a][b])
            # grouped total sum sum_t C_X(t) = c(X) c(X)^T (both words)
            for X, C in ((g, Cg), (S, CS)):
                N = len(X)
                c = [X.count(a) for a in range(sigma)]
                for a in range(sigma):
                    for b in range(sigma):
                        assert sum(C[t][a][b] for t in range(N)) == c[a] * c[b]
    assert npairs == 1024

    # Triangular identity (*) on all binary words, N=8, window length 5.
    N, Lw = 8, 5
    for wv in product(range(2), repeat=N):
        w = list(wv)
        C = [lag_counts(w, t, 2) for t in range(N)]
        for a in range(2):
            counts = []
            for R0 in range(N):
                counts.append(sum(1 for j in range(Lw) if w[(R0 + j) % N] == a))
            lhs = Fraction(sum(c * c for c in counts), N)
            rhs = Fraction(Lw * C[0][a][a], N) + 2 * sum(
                Fraction((Lw - t) * C[t][a][a], N) for t in range(1, Lw))
            assert lhs == rhs, (w, a)
    print("[ok] [A] eps=delta^T, m-M identities, total sums on all 1024 binary "
          "pairs at (4,6); triangular identity on all binary N=8, Lw=5 (exact)")


def orbit_data(d, e, L1):
    h1 = L1 + e
    L = d * L1
    g0 = d * e
    W = {r: 0 for r in range(1, g0 + 1)}
    Sc = {r: 0 for r in range(1, g0 + 1)}
    n = {r: 0 for r in range(1, g0 + 1)}
    for t in range(1, L):
        r = rho(t, g0)
        W[r] += L - t
        Sc[r] += t
        n[r] += 1
    rstar = {r: rho(L - r, g0) for r in range(1, g0 + 1)}
    return L, h1, g0, W, Sc, n, rstar


def check_B():
    cases = 0
    for d in range(1, 7):
        for e in range(1, 6):
            for L1 in range(e + 1, 40):
                h1 = L1 + e
                if gcd(L1, h1) != 1:
                    continue
                cases += 1
                L, h1v, g0, W, Sc, n, rstar = orbit_data(d, e, L1)
                beta = L1 % e
                alpha = L1 // e
                # W_r = S_{r*}
                for r in range(1, g0 + 1):
                    assert W[r] == Sc[rstar[r]], (d, e, L1, r)
                    assert rstar[rstar[r]] == r
                # n_r shape
                if beta >= 1:
                    assert L1 == alpha * e + beta and alpha >= 1
                    for r in range(1, g0 + 1):
                        assert n[r] == (alpha + 1 if r <= d * beta - 1 else alpha)
                else:
                    assert e == 1 and L1 == alpha
                    for r in range(1, g0 + 1):
                        assert n[r] == (L1 if r < g0 else L1 - 1)
                # orbits and centre sums
                seen = set()
                orbits = []
                for r in range(1, g0 + 1):
                    if r in seen:
                        continue
                    orb = sorted({r, rstar[r]})
                    orbits.append(orb)
                    seen.update(orb)
                    for x in orb:
                        assert rstar[x] in orb
                for orb in orbits:
                    lhs = sum(W[r] for r in orb)
                    rhs = Fraction(d * L1, 2) * sum(n[r] for r in orb)
                    assert lhs == rhs, (d, e, L1, orb, lhs, rhs)
                    if beta >= 1:
                        if orb[0] <= d * beta - 1 and orb[-1] <= d * beta - 1:
                            assert Fraction(sum(orb), len(orb)) == Fraction(d * beta, 2)
                        else:
                            assert orb[0] >= d * beta
                            assert Fraction(sum(orb), len(orb)) == Fraction(g0 + d * beta, 2)
                # two deterministic orbit-constant test sequences u
                for mult, mod, shift in ((7, 5, 2), (3, 7, 3)):
                    u = {}
                    for idx, orb in enumerate(orbits, start=1):
                        val = (idx * mult) % mod - shift
                        for r in orb:
                            u[r] = val
                    lhs = sum(u[r] * W[r] for r in range(1, g0 + 1))
                    rhs = Fraction(d * L1, 2) * sum(n[r] * u[r] for r in range(1, g0 + 1))
                    assert lhs == rhs, (d, e, L1, lhs, rhs)
    print(f"[ok] [B] orbit/W identity W_r=S_{{r*}}, "
          f"sum_O W=(dL1/2)sum_O n, and sum uW=(dL1/2)sum nu for "
          f"orbit-constant u, on {cases} grid cases d<=6,e<=5,L1<40 (exact)")


def Wclass_formula(L, g0, r):
    """sum_{t=1}^{L-1, rho(t)=r} (L-t) by arithmetic series (exact)."""
    t0 = r
    if t0 > L - 1:
        return 0
    nn = (L - 1 - t0) // g0 + 1
    return nn * (L - t0) - g0 * nn * (nn - 1) // 2


def check_C():
    # Stable-note shadow recomputed from its stated x_r, u_r at
    # (d,L1,h1)=(10,200001,200003), e=2, beta=1, alpha=100000.
    alpha, d, e, beta = 100000, 10, 2, 1
    L1 = 200001
    h1 = 200003
    assert gcd(L1, h1) == 1 and L1 == alpha * e + beta
    L, h = d * L1, d * h1
    g0 = d * e
    Rl = d * beta - 1
    QL = alpha
    w = [None] + [QL + 1 if r <= Rl else QL for r in range(1, g0 + 1)]
    x = [None, 5, 5, 5, 5, 0, 0, 0, 0, 0, 4, 0, 0, 5, 5, 5, 5, 4, 0, 0, 0]
    u = [0] * 21
    u[10] = 2
    u[11] = -1
    u[12] = -1
    inv2 = (L1 + 1) // 2
    res = [0] * 21
    off = [0] * 21
    for r in range(1, 21):
        if u[r] != 0:
            res[r] = (-u[r] * inv2) % L1
            assert (h1 * res[r] + u[r]) % L1 == 0
            off[r] = (h1 * res[r] + u[r]) // L1
    G = [0] + [L1 * x[r] + res[r] for r in range(1, 21)]
    T = [0] + [h1 * x[r] + off[r] for r in range(1, 21)]
    for r in range(1, 21):
        assert 0 <= G[r] <= 5 * L1 and 0 <= T[r] <= 5 * h1, r
        assert L1 * T[r] - h1 * G[r] == u[r], r
    mmax = max(abs(uu) for uu in u[1:])
    assert mmax == 2 and mmax * 50 < L1
    assert all(u[r] == 0 for r in range(1, 9))
    assert sum(w[r] * G[r] for r in range(1, 21)) == L1 * 5 * (5 * L1 - 1)
    assert sum((w[r] + 1) * T[r] for r in range(1, 21)) == h1 * 5 * (5 * h1 - 1)

    def Kmat(xi):
        return [[xi, 5 - xi, 0, 0], [5 - xi, xi, 0, 0],
                [0, 0, 0, 0], [0, 0, 0, 0]]

    def grouped_ok(mats, scale_len, Q):
        for a in range(4):
            for b in range(4):
                v = Fraction(5) if (a == b and a < 2) else Fraction(0)
                for r in range(1, 21):
                    v += Q * mats[r][a][b]
                    if r <= Rl:
                        v += mats[r][a][b]
                expect = scale_len * (25 if (a < 2 and b < 2) else 0)
                assert v == expect, (a, b, v, expect)

    Kg = [None] + [Kmat(Fraction(G[r], L1)) for r in range(1, 21)]
    Ks = [None] + [Kmat(Fraction(T[r], h1)) for r in range(1, 21)]
    # Integer lag-count matrices C^g_r = L1*K^g_r, C^S_r = h1*K^S_r.
    CgM = [None] + [[[G[r], 5 * L1 - G[r], 0, 0],
                     [5 * L1 - G[r], G[r], 0, 0],
                     [0, 0, 0, 0], [0, 0, 0, 0]] for r in range(1, 21)]
    CsM = [None] + [[[T[r], 5 * h1 - T[r], 0, 0],
                     [5 * h1 - T[r], T[r], 0, 0],
                     [0, 0, 0, 0], [0, 0, 0, 0]] for r in range(1, 21)]
    grouped_ok(Kg, L1, QL)
    grouped_ok(Ks, h1, QL + 1)
    # STAB-S1 entrywise
    for a in range(4):
        for b in range(4):
            ssum = sum(Ks[r][a][b] for r in range(1, 21))
            err = sum(w[r] * (Ks[r][a][b] - Kg[r][a][b]) for r in range(1, 21))
            target = Fraction(e * 25 if (a < 2 and b < 2) else 0)
            assert ssum + err == target, (a, b)
    Sw = sum(u[r] * Wclass_formula(L, g0, r) for r in range(1, 21))
    assert Sw == 300000, Sw
    Var1 = Fraction(2 * Sw, L1 * h)
    gamma = Fraction(196, 225) * 2 * Var1
    assert gamma > 0 and gamma * gamma < Fraction(1, 62500 * L)
    Kdef = h * 2 * Var1
    assert Kdef == Fraction(400000, 66667)
    assert 2 * (5 * L1 - G[10]) == 2 and 2 * (5 * h1 - T[10]) == 2

    theta = Fraction(98, 225) ** 2 * 250 * 10 ** 9 / (253 * 6125)
    assert theta == Fraction(627200000, 20493), theta
    assert theta * Fraction(h ** 4, L ** 5) < 1
    c = (16 * L - 1).bit_length()
    assert (1 << c) >= 16 * L and (1 << (c - 1)) < 16 * L
    TBmax = Fraction(7 + c, 3)
    assert mmax * mmax * d * h1 * h1 * 10 ** 9 < Fraction(588490, 3) * TBmax * L1 ** 3

    # Lag-period shadow (stable Section 7 list): no cyclic shift 1..19 fixes
    # the K^S sequence (indices mod 20), and K^S_20 != diag(k) in K units
    # (C^S_20 != diag(c(S)) in count units).
    for shift in range(1, 20):
        assert any(CsM[((r + shift - 1) % 20) + 1] != CsM[r] for r in range(1, 21)), shift
    assert CsM[20] != [[5 * h1 if a == b and a < 2 else 0 for b in range(4)] for a in range(4)]

    # Word symmetry failure (new here): any word pair satisfying the
    # rho-extension must have C_X(r*) = C_X(r)^T for every r, as full 4x4
    # matrices for both words (the shadow matrices are symmetric, but the
    # check is done in full-matrix form as in the audit).
    rstar = {r: rho(L - r, g0) for r in range(1, g0 + 1)}

    def transp(M):
        return [[M[b][a] for b in range(4)] for a in range(4)]

    fail_g = [r for r in range(1, g0 + 1) if CgM[rstar[r]] != transp(CgM[r])]
    fail_s = [r for r in range(1, g0 + 1) if CsM[rstar[r]] != transp(CsM[r])]
    expected_fail = [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20]
    assert fail_g == expected_fail, fail_g
    assert fail_s == expected_fail, fail_s
    assert G[1] == 5 * L1 and G[9] == 0 and rstar[1] == 9
    assert T[1] == 5 * h1 and T[9] == 0
    fail_g_scalar = [r for r in range(1, g0 + 1) if G[r] != G[rstar[r]]]
    fail_s_scalar = [r for r in range(1, g0 + 1) if T[r] != T[rstar[r]]]
    assert fail_g_scalar == expected_fail and fail_s_scalar == expected_fail
    assert len(fail_g) == 16 and len(fail_s) == 16, (fail_g, fail_s)
    # K_a vs Emat diagnostic: sum_r n_r u_r = 0 so Emat(0,0)=0, but the
    # shadow Var gives K_0 = 2*Sw/L1 != 0 = d * sum_r n_r u_r.  The word
    # identity K_a = dL1*Emat(a,a) fails for the shadow precisely because
    # u is not orbit-constant (u_{r*} != u_r).
    bracket = sum(w[r] * u[r] for r in range(1, 21))
    assert bracket == 0
    assert Fraction(Sw * 2, L1) == Fraction(600000, 200001)
    assert Fraction(2 * Sw, L1) != d * bracket
    usym = u[:]
    usym[20] = 2
    usym[19] = -1
    usym[18] = -1
    Swsym = sum(usym[r] * Wclass_formula(L, g0, r) for r in range(1, 21))
    assert Swsym == 0
    assert sum(w[r] * usym[r] for r in range(1, 21)) == 0
    print(f"    NUMERIC-INT shadow: Sw={Sw} Kdef={Kdef} TBmax={TBmax} theta={theta} "
          f"symmetry failures g={fail_g} s={fail_s} (exact)")
    print("[ok] [C] shadow recomputed: listed grouped/S1/Var/LET/BND conditions "
          "hold (LET theta derived; constants modulo (I-ln2) at tiny3 audited scope), "
          "lag-period shadow holds, but full-matrix word symmetry C_X(r*)=C_X(r)^T "
          "fails at 16/20 residues for both words; K0=600000/200001 != d*sum(n_r u_r)=0; "
          "symmetrised u gives Sw=0 (exact)")


def prim(X):
    N = len(X)
    for p in range(1, N):
        if N % p == 0 and X == X[:p] * (N // p):
            return False
    return True


def check_D():
    cases = [([0, 1, 2, 3, 1], 21, 23), ([0, 1, 0, 2], 20, 21),
             ([3, 1, 1, 0, 2], 11, 14)]
    for B, L1, h1 in cases:
        d = len(B)
        assert gcd(L1, h1) == 1 and prim(B)
        L, h = d * L1, d * h1
        g = B * L1
        S = B * h1
        assert gcd(L, h) == d
        # Delta = 0 entrywise (4 letters): R_S(g0+s;b,a) = R_g(s;b,a)
        g0 = h - L
        for s in range(1, L):
            CSs = lag_counts(S, g0 + s, 4)
            Cgs = lag_counts(g, s, 4)
            for a in range(4):
                for b in range(4):
                    assert Fraction(CSs[b][a], h) == Fraction(Cgs[b][a], L)
        # M_r = 0 directly (same-lag scaled), K_a = 0, Emat diag = 0
        for r in range(1, d * (h1 - L1) + 1):
            CSr = lag_counts(S, r, 4)
            Cgr = lag_counts(g, r, 4)
            for a in range(4):
                for b in range(4):
                    assert L1 * CSr[a][b] - h1 * Cgr[a][b] == 0
        # window counts constant: K_a = 0 for every letter
        mu = [g.count(a) for a in range(4)]
        for a in range(4):
            tot = 0
            for R0 in range(h):
                cnt = sum(1 for j in range(L) if S[(R0 + j) % h] == a)
                tot += (cnt - mu[a]) ** 2
            assert tot == 0
        assert not prim(S) and not prim(g)
    print("[ok] [D] periodic instances (e>=2 and e=1 cases): M_r=0, K_a=0, "
          "constant window counts, period d, non-primitive (exact)")


def check_EFG():
    # [E] positive Bezout
    for Lv in range(2, 300):
        for hv in range(Lv + 1, 301):
            d = gcd(Lv, hv)
            L1, h1 = Lv // d, hv // d
            if h1 == 1:
                continue
            k = pow(L1, -1, h1)
            assert 1 <= k < h1 and (k * Lv) % hv == d
    print("[ok] [E] Bezout: k = L1^{-1} mod h1 in [1,h1), kL = d (mod h), "
          "all 2<=L<h<=300 (exact)")

    # [F] gamma arithmetic
    assert Fraction(98, 225) > Fraction(1, 250)
    for Lv in [1, 2, 11857, 2000010]:
        # 1/(250 sqrt L) <= 1/250  iff  1/(62500 L) <= 1/62500 iff L>=1
        assert Fraction(1, 62500 * Lv) <= Fraction(1, 62500)
    # All-L form: (98/225)^2 > 1/(62500 L) for all L>=1
    # <=> 98^2*62500*L > 225^2, linear in L with positive slope;
    # check value+slope (all-L proof, not samples).
    slope = 98 * 98 * 62500
    assert slope > 0 and slope * 1 > 225 * 225
    print("[ok] [F] 98/225 > 1/250 >= 1/(250 sqrt L) for all L>=1 "
          "(squared: 98^2*62500*L-225^2 positive-slope linear form, value at L=1 checked) (exact)")

    # [G] beta = 0 iff e = 1 under gcd(L1,h1)=1 (finite grid)
    for e in range(1, 51):
        for L1 in range(e + 1, 201):
            if gcd(L1, L1 + e) != 1:
                continue
            assert (L1 % e == 0) == (e == 1)
    print("[ok] [G] beta=0 iff e=1 under gcd(L1,h1)=1 on finite grid "
          "e<=50, L1<=200 (exact)")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_EFG()
    print("OK: all e9word checks passed")


if __name__ == "__main__":
    main()
