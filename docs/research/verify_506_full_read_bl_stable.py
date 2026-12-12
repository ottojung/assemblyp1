#!/usr/bin/env python3
"""Exact finite verifier for full-read-bl-stable-506.md.

Standard library and fractions.Fraction only. No randomness, no floats
in any decision. Finite checks are evidence for listed instances only;
the all-parameter statements are proved in the accompanying note.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def lag_counts(X, t, sigma=4):
    N = len(X)
    C = [[0] * sigma for _ in range(sigma)]
    for i in range(N):
        C[X[i]][X[(i + t) % N]] += 1
    return C


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def window_K(S, L):
    """K_def = h * W_block(S) = sum_R ||c_R - mu||^2, mu = L*p(S)."""
    h = len(S)
    sigma = 4
    cnt = [0] * sigma
    for a in range(sigma):
        cnt[a] = S.count(a)
    mu = [Fraction(L * cnt[a], h) for a in range(sigma)]
    ext = S + S[: L - 1] if L > 1 else S[:]
    c = [0] * sigma
    for i in range(L):
        c[ext[i]] += 1
    total = Fraction(0)
    for R in range(h):
        if R > 0:
            c[ext[R - 1]] -= 1
            c[ext[R + L - 1]] += 1
        total += sum((Fraction(c[a]) - mu[a]) ** 2 for a in range(sigma))
    return total


def prim(X):
    N = len(X)
    for p in range(1, N):
        if N % p == 0 and all(X[i] == X[i % p] for i in range(N)):
            return False
    return True


def check_A():
    # Triangular identity (*) exhaustive binary N=8, L=5.
    L, N = 5, 8
    for bits in product([0, 1], repeat=N):
        X = list(bits)
        # E[count_0^2] over uniform starts, and RHS of (*)
        s = 0
        ext = X + X[: L - 1]
        for R in range(N):
            c0 = sum(1 for i in range(R, R + L) if ext[i] == 0)
            s += c0 * c0
        lhs = Fraction(s, N)
        rhs = Fraction(L * X.count(0), N)
        for t in range(1, L):
            rhs += 2 * (L - t) * Fraction(lag_counts(X, t, 2)[0][0], N)
        assert lhs == rhs, (X, lhs, rhs)
    # Periodic all-zero instances: Delta=0, same-lag, W=0, S_{i+L}=S_i, period d.
    cases = [
        ([0, 1, 2, 3], 3, 5),
        ([0, 0, 1, 2], 2, 3),
        ([0, 1, 1, 2, 3], 3, 4),
    ]
    for B, L1, h1 in cases:
        d = len(B)
        L, h = d * L1, d * h1
        g = B * L1
        S = B * h1
        g0 = h - L
        for s in range(1, L):
            CS = lag_counts(S, g0 + s)
            Cg = lag_counts(g, s)
            for a in range(4):
                for b in range(4):
                    assert Fraction(CS[b][a], h) == Fraction(Cg[b][a], L)
        for t in range(1, L):
            assert lag_counts(S, t)[0][0] * L == lag_counts(g, t)[0][0] * h
        assert window_K(S, L) == 0
        assert all(S[i] == S[(i + L) % h] for i in range(h))
        assert not prim(S) and not prim(g)
    print("[ok] [A] triangular identity exhaustive binary N=8 L=5; periodic "
          "all-zero instances Delta=0, W=0, S_{i+L}=S_i, period d (exact)")


def check_B():
    # Scaled-integer identities behind STAB-PER, on all binary pairs
    # S length 6, g length 4 (L=4,h=6,g0=2,d=2,L1=2,h1=3). Pure algebra:
    #   m_t - M_{t+g0} = h1*(C_g(t+g0)-C_g(t))
    #   m_t - M_t      = L1*(C_S(t+g0)-C_S(t))
    # and eps_t = Delta_{L-t}^T entrywise (max preserved).
    L, h = 4, 6
    d = gcd(L, h)
    L1, h1 = L // d, h // d
    g0 = h - L
    npairs = 0
    for Sb in product([0, 1], repeat=h):
        S = list(Sb)
        for gb in product([0, 1], repeat=L):
            g = list(gb)
            npairs += 1
            # eps_t(a,b) = delta_{L-t}(b,a) where delta_s=R_S(g0+s)-R_g(s)
            for t in range(1, L):
                eps = [[Fraction(lag_counts(S, t, 2)[a][b], h)
                        - Fraction(lag_counts(g, t, 2)[a][b], L)
                        for b in range(2)] for a in range(2)]
                s = L - t
                delta = [[Fraction(lag_counts(S, g0 + s, 2)[a][b], h)
                          - Fraction(lag_counts(g, s, 2)[a][b], L)
                          for b in range(2)] for a in range(2)]
                for a in range(2):
                    for b in range(2):
                        assert eps[a][b] == delta[b][a], (S, g, t, a, b)
            for t in range(1, L - g0):
                for a in range(2):
                    for b in range(2):
                        def CS(tt):
                            return lag_counts(S, tt, 2)[a][b]

                        def Cg(tt):
                            return lag_counts(g, tt, 2)[a][b]

                        m_t = L1 * CS(g0 + t) - h1 * Cg(t)
                        M_tg = L1 * CS(t + g0) - h1 * Cg(t + g0)
                        M_t = L1 * CS(t) - h1 * Cg(t)
                        assert m_t - M_tg == h1 * (Cg(t + g0) - Cg(t))
                        assert m_t - M_t == L1 * (CS(t + g0) - CS(t))
    print(f"[ok] [B] STAB-PER scaled identities + eps=Delta^T on all "
          f"{npairs} binary pairs (L,h)=(4,6) (exact algebra instances)")


def check_C():
    # Defect bound b <= K_def under integer window mean mu=L*p(S)
    # (equivalently order-1 equality with some g, as in R_W), K_def even,
    # orbit transitions 0 or >=2. Exhaustive binary S at listed (h,L)
    # filtered to mu integer. Plus the fractional-mu counterexample showing
    # the hypothesis is essential: S=00100101, L=4 has b=6 > K_def=4.
    S0 = [0, 0, 1, 0, 0, 1, 0, 1]
    assert window_K(S0, 4) == 4
    assert sum(1 for i in range(8) if S0[i] != S0[(i + 4) % 8]) == 6
    assert (4 * S0.count(0)) % 8 != 0
    total = 0
    for (h, L) in [(8, 4), (6, 4), (9, 6), (8, 6)]:
        d = gcd(L, h)
        for bits in product([0, 1], repeat=h):
            S = list(bits)
            if (L * S.count(0)) % h != 0 or (L * S.count(1)) % h != 0:
                continue
            Kdef = window_K(S, L)
            assert Kdef.denominator == 1 and int(Kdef) % 2 == 0, (S, L, Kdef)
            bad = [1 if S[i] != S[(i + L) % h] else 0 for i in range(h)]
            b = sum(bad)
            assert b <= int(Kdef), (S, L, b, Kdef)
            assert b != 1
            # orbits under +L on Z_h: residue classes mod d
            for r in range(d):
                orb = [bad[i] for i in range(h) if i % d == r]
                assert sum(orb) == 0 or sum(orb) >= 2
            total += 1
    print(f"[ok] [C] defect bound b<=K_def (mu integer), K_def even, b!=1, "
          f"orbit transitions 0-or->=2 on filtered exhaustive binary words "
          f"({total} words; exact); fractional-mu counterexample b=6>K=4 recorded")


def check_D():
    # Grouped total sums under PER on periodic instances (e=1 and e=2 cases),
    # and e=1 formulas M_d=0, K_d^g=diag(k) on those instances.
    cases = [
        ([0, 1, 2, 3], 3, 4),   # d=4,L1=3,h1=4,e=1
        ([0, 1, 1, 2, 3], 3, 5),  # d=5,L1=3,h1=5,e=2
    ]
    for B, L1, h1 in cases:
        d = len(B)
        L, h = d * L1, d * h1
        g = B * L1
        S = B * h1
        e = h1 - L1
        g0 = h - L
        # grouped (Gint): diag(c_g) + Q_L*sum_{r=1}^{g0}C_g(r)+sum_{r<=R}C_g(r)=c_g c_g^T
        QL, RL = divmod(L - 1, g0)
        cg = [g.count(a) for a in range(4)]
        lhs = [[0] * 4 for _ in range(4)]
        for a in range(4):
            lhs[a][a] += cg[a]
        for r in range(1, g0 + 1):
            C = lag_counts(g, r)
            for a in range(4):
                for b in range(4):
                    lhs[a][b] += QL * C[a][b]
                    if r <= RL:
                        lhs[a][b] += C[a][b]
        for a in range(4):
            for b in range(4):
                assert lhs[a][b] == cg[a] * cg[b]
        if e == 1:
            # M_d = 0 and K_d^g = diag(k), k_a = cg[a]/L1
            Cd = lag_counts(g, d)
            CSd = lag_counts(S, d)
            for a in range(4):
                for b in range(4):
                    assert L1 * CSd[a][b] - h1 * Cd[a][b] == 0
                    expect = cg[a] if a == b else 0
                    assert Cd[a][b] == expect
    # Nontrivial e=1 matrix instance (finite): d=10, e=1, L1=200001,
    # u_9=1, u_10=0, others 0; x_1..x_10 = 5,5,5,1,0,0,0,0,4,4 (X=24,Y=20).
    # Checks grouped equations and K^g_d = diag(k) - Sum_{r<d} M_r entrywise.
    d1, L1b = 10, 200001
    h1b = L1b + 1
    xb = [None, 5, 5, 5, 1, 0, 0, 0, 0, 4, 4]
    assert sum(xb[1:]) == 24 and sum(xb[1:10]) == 20
    ub = [0] * 11
    ub[9] = 1
    resb = [0] * 11
    offb = [0] * 11
    resb[9] = L1b - 1
    offb[9] = L1b
    assert (h1b * resb[9] + ub[9]) % L1b == 0
    assert (h1b * resb[9] + ub[9]) // L1b == offb[9]
    Gb = [0] + [L1b * xb[r] + resb[r] for r in range(1, 11)]
    Tb = [0] + [h1b * xb[r] + offb[r] for r in range(1, 11)]
    for r in range(1, 11):
        assert 0 <= Gb[r] <= 5 * L1b and 0 <= Tb[r] <= 5 * h1b
        assert L1b * Tb[r] - h1b * Gb[r] == ub[r]
    wb = [None] + [L1b if r <= 9 else L1b - 1 for r in range(1, 11)]
    assert sum(wb[r] * Gb[r] for r in range(1, 11)) == L1b * 5 * (5 * L1b - 1)
    assert sum((wb[r] + 1) * Tb[r] for r in range(1, 11)) == h1b * 5 * (5 * h1b - 1)
    # K^g_10 (tracked (1,1) entry xi=G_10/L1 = 4) equals diag entry 5 - M_9(1,1).
    assert Fraction(Gb[10], L1b) == 5 - ub[9] == 4
    assert Fraction(Tb[10], h1b) == 4
    print("[ok] [D] grouped total sums under PER + e=1 M_d=0/K_d=diag on "
          "periodic instances; nontrivial e=1 matrix instance of "
          "K^g_d=diag(k)-Sum_{r<d}M_r (exact)")


def check_E():
    # e=1 threshold arithmetic (exact Fractions).
    # D_int <= b/h1 bound needs 9*sqrt(L)/(980*h1) <= 1  <=> 81*L <= 960400*h1^2.
    # BND threshold: T <= floor(960400*10^9/(27*588490)) using (1+1/L1)^4>1.
    coeff = Fraction(960400 * 10**9, 27 * 588490)
    Tstar = coeff.numerator // coeff.denominator
    print(f"    NUMERIC-INT e1 BND-T coefficient floor T*={Tstar} "
          f"(coeff={coeff}) (exact)")
    assert Tstar > 60000000
    # 81*L <= 960400*h1^2  <=>  d <= 960400*(L1+1)^2/(81*L1) for e=1; sample checks.
    for (d, L1) in [(10, 4001), (100, 60), (10**7, 100)]:
        h1 = L1 + 1
        L = d * L1
        lhs = 81 * L
        rhs = 960400 * h1 * h1
        assert (lhs <= rhs) == (Fraction(d * L1) <= Fraction(960400 * h1 * h1, 81 * L1))
    # gamma bound squared form: K_def < 9*sqrt(L)/980  <=>  K_def^2 < 81*L/960400.
    for L in [11857, 2000010]:
        assert (Fraction(9, 980) ** 2 * L) == Fraction(81 * L, 960400)
    print("[ok] [E] e=1 thresholds: 81L<=960400 h1^2 form, BND T* floor, "
          "gamma squared form (exact Fractions)")


def Wclass(L, g0, r):
    """sum_{t=1}^{L-1, rho(t)=r} (L-t), exact integer (arithmetic series).

    rho(t)=((t-1) mod g0)+1. For r<g0: t=r, r+g0, ...; for r=g0: t=g0,2g0,...
    """
    t0 = r
    if t0 > L - 1:
        return 0
    n = (L - 1 - t0) // g0 + 1
    # sum_{q=0}^{n-1} (L - (t0+q*g0))
    return n * (L - t0) - g0 * n * (n - 1) // 2


def check_F():
    # Matrix-level obstruction instance (verified finite, NOT a word pair).
    alpha = 100000
    d, e, beta = 10, 2, 1
    L1 = 2 * alpha + 1          # 200001 = alpha*e+beta
    h1 = L1 + e                 # 200003
    assert gcd(L1, h1) == 1 and L1 == alpha * e + beta
    L, h = d * L1, d * h1
    g0 = d * e                  # 20
    R = d * beta - 1            # 9
    QL = alpha
    w = [None] + [QL + 1 if r <= R else QL for r in range(1, g0 + 1)]
    # x_r assignment (r=1..20): first9 sum 20, x10=4, x11=x12=0, rest sum 24.
    x = [None, 5, 5, 5, 5, 0, 0, 0, 0, 0, 4, 0, 0, 5, 5, 5, 5, 4, 0, 0, 0]
    assert sum(x[r] for r in range(1, 10)) == 20
    assert sum(x[r] for r in range(1, 21)) == 48
    assert x[10] == 4 and x[11] == 0 and x[12] == 0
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
    assert res[10] == L1 - 1 and off[10] == L1 + 1
    assert res[11] == alpha + 1 and off[11] == alpha + 2
    assert res[12] == alpha + 1 and off[12] == alpha + 2
    G = [0] + [L1 * x[r] + res[r] for r in range(1, 21)]
    T = [0] + [h1 * x[r] + off[r] for r in range(1, 21)]
    k1 = 5
    for r in range(1, 21):
        assert 0 <= G[r] <= 5 * L1 and 0 <= T[r] <= 5 * h1, r
        assert L1 * T[r] - h1 * G[r] == u[r], r
        cap = 4 if u[r] != 0 else 5
        assert x[r] <= cap
    mmax = max(abs(uu) for uu in u[1:])
    assert mmax == 2 and mmax * 50 < L1
    assert all(u[r] == 0 for r in range(1, 9))
    # Grouped equations (tracked letter-1 entry; full 4x4 follows by margins,
    # and the other independent entries are checked from the matrices below).
    lhsG = sum(w[r] * G[r] for r in range(1, 21))
    rhsG = L1 * k1 * (L1 * k1 - 1)
    assert lhsG == rhsG, (lhsG, rhsG)
    lhsS = sum((w[r] + 1) * T[r] for r in range(1, 21))
    rhsS = h1 * k1 * (h1 * k1 - 1)
    assert lhsS == rhsS, (lhsS, rhsS)
    # Full binary matrices from xi^g_r=G_r/L1, xi^s_r=T_r/h1 (letters 2,3 zero):
    def Kmat(xi):
        return [[xi, 5 - xi, 0, 0], [5 - xi, xi, 0, 0],
                [0, 0, 0, 0], [0, 0, 0, 0]]

    def grouped_ok(mats, scale_len, Q):
        # mats[r] = K_r; equation diag(k)+Q*sum K + sum_{r<=R}K = scale_len*kk^T
        # in K units, k=(5,5,0,0); checked entrywise with Fractions.
        kk = [[Fraction(25 if (a < 2 and b < 2) else 0) for b in range(4)]
              for a in range(4)]
        for a in range(4):
            for b in range(4):
                v = Fraction(5) if (a == b and a < 2) else Fraction(0)
                for r in range(1, 21):
                    v += Q * mats[r][a][b]
                    if r <= R:
                        v += mats[r][a][b]
                assert v == scale_len * kk[a][b], (a, b, v)
    Kg_mats = [None] + [Kmat(Fraction(G[r], L1)) for r in range(1, 21)]
    Ks_mats = [None] + [Kmat(Fraction(T[r], h1)) for r in range(1, 21)]
    grouped_ok(Kg_mats, L1, QL)
    grouped_ok(Ks_mats, h1, QL + 1)
    # Stable S1: sum K^S = e*kk^T - Err1, Err1=sum_r w_r*delta_r.
    for a in range(4):
        for b in range(4):
            ssum = sum(Ks_mats[r][a][b] for r in range(1, 21))
            err = sum(w[r] * (Ks_mats[r][a][b] - Kg_mats[r][a][b])
                      for r in range(1, 21))
            target = Fraction(e * 25 if (a < 2 and b < 2) else 0)
            assert ssum + err == target, (a, b)
    # Var / gamma (matrix level): S_w = sum_r u_r * Wclass(r); Var1=2*S_w/(L1*h)
    Sw = sum(u[r] * Wclass(L, g0, r) for r in range(1, 21))
    assert Sw == 300000, Sw
    Var1 = Fraction(2 * Sw, L1 * h)
    Wtot = 2 * Var1
    gamma = Fraction(196, 225) * Wtot
    assert gamma > 0 and gamma * gamma < Fraction(1, 62500 * L)
    Kdef = h * Wtot
    # Lag-L defect from r0 = d*beta = 10: P = offdiag count in G_10, Q=b.
    assert d * beta == 10
    P = 2 * (5 * L1 - G[10])
    Qb = 2 * (5 * h1 - T[10])
    assert P == 2 and Qb == 2
    assert abs(h1 * P - L1 * Qb) == 4 <= 12 * mmax
    assert Fraction(Qb) <= Kdef
    # LET fail and BND fail (m=2), exact Fractions.
    theta = Fraction(627200000, 20493)
    let_ratio = theta * Fraction(h ** 4, L ** 5)
    assert let_ratio < 1
    # T_B^max: ceil(log2(16L))
    c = 0
    while (1 << c) < 16 * L:
        c += 1
    TBmax = Fraction(7 + c, 3)
    bnd_lhs = mmax * mmax * d * h1 * h1 * 10**9
    bnd_rhs = Fraction(588490, 3) * TBmax * L1 ** 3
    assert bnd_lhs < bnd_rhs
    # Lag-period primitivity shadow: no shift 1..19 fixes K^S sequence (cyclic
    # mod g0), and K^S_20 != diag(k).
    seq = [Ks_mats[r] for r in range(1, 21)]  # index r-1
    for p in range(1, 20):
        assert any(seq[i] != seq[(i + p) % 20] for i in range(20)), p
    diagk = [[Fraction(5) if (a == b and a < 2) else Fraction(0)
              for b in range(4)] for a in range(4)]
    assert seq[19] != diagk
    print(f"    NUMERIC-INT matrix instance: d={d} L1={L1} h1={h1} L={L} h={h} "
          f"mmax={mmax} Sw={Sw} Kdef={Kdef} P=Qb=2 gamma^2<1/(62500L) (exact)")
    print(f"    NUMERIC-INT LET ratio<1 and BND fail (m=2, TBmax={TBmax}) (exact)")
    print("[ok] [F] matrix-level obstruction instance: PER/grouped/S1/margins/"
          "nonneg, mmax=2 tiny, u=0 for r<=8, gamma-small (Var), defect "
          "b=2<=Kdef, LET+BND fail, lag-period shadow primitive (exact finite)")


def check_G():
    # Constants used in note: lambda^2, 9/980 squared, B50-type ratios.
    assert Fraction(196, 225) == Fraction(14, 15) ** 2
    assert Fraction(225, 196) * Fraction(1, 250) == Fraction(9, 1960)
    assert 2 * Fraction(9, 1960) == Fraction(9, 980)
    # (588490/3) = (2402/75)*6125
    assert Fraction(2402, 75) * 6125 == Fraction(588490, 3)
    print("[ok] [G] constants: lambda^2=196/225, 9/1960, 9/980, 588490/3 (exact)")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()
    print("OK: all stable checks passed")


if __name__ == "__main__":
    main()
