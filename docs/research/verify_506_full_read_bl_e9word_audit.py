#!/usr/bin/env python3
"""Independent exact audit verifier for docs/research/full-read-bl-e9word-506.md
(branch research/506-s50-e9word-20261212, note 413da3b, verifier e83189b;
base origin/optimal-noisy at d3a473af).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

Checks (finite evidence for the instances listed; the all-parameter
statements are the proofs in the audited note, re-derived in the audit):
[A] Lemma SL (eps_t = delta_{L-t}^T), both scaled m-M identities, total
    sums, triangular window identity (binary and ternary), and the PER
    implication + equality-threshold diagnostic on all binary pairs at
    (4,6).
[B] Orbit/W identity by direct lag loops on an expanded parameter grid
    (both beta>=1 and beta=0, empty low group, low/high fixed points,
    g0=1 and g0=2): W_r=S_{r*}, r* involution and group formulas,
    n_r shapes, centre sums, sum_O W=(dL1/2)sum_O n, consequence for
    orbit-constant u.
[C] Exhaustive word search (binary and ternary, listed (L,h)): for every
    order-1 pair with max|Delta|<1/(2h) (PER threshold, strict), check
    both PER ranges, rho-reduction, SYM at every r (incl. r=g0 and fixed
    points), grouped sums, Emat integrality as (sum n_r M_r)/L1, the
    triangular variance formula, KEY K_a=dL1*Emat(a,a) with K_a computed
    directly from cyclic windows, and both dichotomy branches. Search
    for a primitive-S, gamma-small, tiny (and broader PER-threshold)
    survivor: asserted none.
[D] Independent reconstruction of the stable matrix shadow at
    (d,L1,h1)=(10,200001,200003), m_max=2, with n_r/W_r from a direct
    lag loop (not the shipped arithmetic-series shortcut): margins,
    M_r form, grouped equations, STAB-S1, Sw, gamma/Kdef, defect P=Q=2,
    (LET)/(BND) failure arithmetic, lag-period shadow, full-matrix word symmetry failing
    at 16/20 residues for both words, K0-vs-Emat diagnostic,
    symmetrised-u diagnostic, non-integer matrix Kdef diagnostic.
[E] Periodic instances S=B^h1, g=B^L1 (e=1 and e>=2, several d):
    Delta=0, M_r=0, K_a=0, Emat=0, period d, non-primitive; positive
    Bezout kL=d (mod h) to 400; the all-L gamma inequality encoded as
    a positive linear form in L; beta=0 iff e=1 on a finite grid.
"""

from fractions import Fraction
from math import gcd
from itertools import product
from collections import defaultdict


def rho(t, g0):
    return ((t - 1) % g0) + 1


def lag_flat(X, sigma):
    """C_X(t) flattened row-major, t=0..|X|-1, indices mod |X|."""
    N = len(X)
    out = []
    for t in range(N):
        C = [0] * (sigma * sigma)
        for i in range(N):
            C[X[i] * sigma + X[(i + t) % N]] += 1
        out.append(tuple(C))
    return out


def prim_rep(X):
    """Primitive in the repetition sense used in the notes: no proper
    divisor p of |X| with X the (|X|/p)-fold repetition of X[:p]."""
    N = len(X)
    for p in range(1, N):
        if N % p == 0 and X == X[:p] * (N // p):
            return False
    return True


def transpose_flat(C, sigma):
    return tuple(C[b * sigma + a] for a in range(sigma) for b in range(sigma))


# ---------------------------------------------------------------- [A]
def check_A():
    # All binary pairs at (4,6) and (5,7): SL, m-M identities, total sums.
    for (L, h) in ((4, 6), (5, 7)):
        d = gcd(L, h)
        L1, h1 = L // d, h // d
        g0 = h - L
        sigma = 2
        npairs = 0
        for gv in product(range(sigma), repeat=L):
            g = list(gv)
            Cg = lag_flat(g, sigma)
            cg = [g.count(a) for a in range(sigma)]
            for sv in product(range(sigma), repeat=h):
                S = list(sv)
                CS = lag_flat(S, sigma)
                cs = [S.count(a) for a in range(sigma)]
                npairs += 1
                for t in range(1, L):
                    s = L - t
                    for a in range(sigma):
                        for b in range(sigma):
                            eps = Fraction(CS[t][a * sigma + b], h) - Fraction(Cg[t][a * sigma + b], L)
                            delta = Fraction(CS[g0 + s][b * sigma + a], h) - Fraction(Cg[s][b * sigma + a], L)
                            assert eps == delta, (L, h, S, g, t, a, b)
                # m_t - M_{t+g0} = h1*(C_g(t+g0)-C_g(t)), entrywise
                for t in range(1, L - g0):
                    for idx in range(sigma * sigma):
                        m_t = L1 * CS[g0 + t][idx] - h1 * Cg[t][idx]
                        M_tg = L1 * CS[t + g0][idx] - h1 * Cg[t + g0][idx]
                        assert m_t - M_tg == h1 * (Cg[t + g0][idx] - Cg[t][idx])
                # m_t - M_t = L1*(C_S(t+g0)-C_S(t)), entrywise
                for t in range(1, L):
                    for idx in range(sigma * sigma):
                        m_t = L1 * CS[g0 + t][idx] - h1 * Cg[t][idx]
                        M_t = L1 * CS[t][idx] - h1 * Cg[t][idx]
                        assert m_t - M_t == L1 * (CS[t + g0][idx] - CS[t][idx])
                for X, C, c in ((g, Cg, cg), (S, CS, cs)):
                    N = len(X)
                    for a in range(sigma):
                        for b in range(sigma):
                            assert sum(C[t][a * sigma + b] for t in range(N)) == c[a] * c[b]
        print(f"[ok] [A1] SL + m-M identities + total sums on all {npairs} binary pairs at (L,h)=({L},{h}) (exact)")

    # PER implication on all binary pairs at (4,6) (no order-1 needed),
    # plus equality-threshold diagnostic (outside the strict hypothesis).
    L, h = 4, 6
    d = gcd(L, h)
    L1, h1 = L // d, h // d
    g0 = h - L
    below = eq = eq_per = 0
    for gv in product(range(2), repeat=L):
        g = list(gv)
        Cg = lag_flat(g, 2)
        for sv in product(range(2), repeat=h):
            S = list(sv)
            CS = lag_flat(S, 2)
            mmax = 0
            for s in range(1, L):
                for idx in range(4):
                    mmax = max(mmax, abs(L1 * CS[g0 + s][idx] - h1 * Cg[s][idx]))

            def per_ok():
                for t in range(1, L - g0):
                    if Cg[t + g0] != Cg[t]:
                        return False
                for t in range(1, L):
                    if CS[t + g0] != CS[t]:
                        return False
                for t in range(1, L):
                    if Cg[t] != Cg[rho(t, g0)]:
                        return False
                for t in range(1, h):
                    if CS[t] != CS[rho(t, g0)]:
                        return False
                return True

            if 2 * mmax < L1:  # tau < 1/(2h), strict
                below += 1
                assert per_ok(), (S, g, mmax)
            elif 2 * mmax == L1:  # tau = 1/(2h): diagnostic only
                eq += 1
                if per_ok():
                    eq_per += 1
    print(f"    NUMERIC-INT PER at (4,6) all binary pairs: below-threshold={below} (0 failures), "
          f"equality-threshold={eq} of which PER conclusion still holds={eq_per} (diagnostic, outside strict hypothesis) (exact)")

    # Triangular identity, cyclic windows: binary N=8 Lw=5, ternary N=6 Lw=4.
    for (N, Lw, sigma) in ((8, 5, 2), (6, 4, 3)):
        for wv in product(range(sigma), repeat=N):
            w = list(wv)
            C = lag_flat(w, sigma)
            for a in range(sigma):
                counts = [sum(1 for j in range(Lw) if w[(R0 + j) % N] == a) for R0 in range(N)]
                lhs = Fraction(sum(c * c for c in counts), N)
                rhs = Fraction(Lw * C[0][a * sigma + a], N) + 2 * sum(
                    Fraction((Lw - t) * C[t][a * sigma + a], N) for t in range(1, Lw))
                assert lhs == rhs, (w, a)
    print("[ok] [A] SL/m-M/total-sums (4,6),(5,7) all binary pairs; PER implication at (4,6); "
          "triangular identity binary N=8,Lw=5 and ternary N=6,Lw=4 (exact)")


# ---------------------------------------------------------------- [B]
def check_B():
    cases = 0
    cat = defaultdict(int)
    grid = []
    for d in range(1, 11):
        for e in range(1, 9):
            for L1 in range(e + 1, 91):
                if gcd(L1, L1 + e) == 1:
                    grid.append((d, e, L1))
    # Explicit edge cases (some already in grid; dedupe).
    grid += [(1, 1, 2), (1, 1, 3), (2, 1, 2), (1, 2, 3), (1, 2, 5),
             (2, 2, 3), (2, 3, 4), (4, 1, 3), (1, 3, 4), (3, 3, 5)]
    grid = sorted(set(grid))
    for (d, e, L1) in grid:
        h1 = L1 + e
        L = d * L1
        h = d * h1
        assert gcd(L1, h1) == 1 and L < h < 2 * L
        g0 = h - L
        assert g0 == d * e
        beta = L1 % e
        alpha = L1 // e
        assert alpha >= 1
        # Direct lag loop.
        n = {r: 0 for r in range(1, g0 + 1)}
        W = {r: 0 for r in range(1, g0 + 1)}
        Ss = {r: 0 for r in range(1, g0 + 1)}
        for t in range(1, L):
            r = rho(t, g0)
            n[r] += 1
            W[r] += L - t
            Ss[r] += t
        rstar = {r: rho(L - r, g0) for r in range(1, g0 + 1)}
        # r* via h agrees; involution; explicit group formulas.
        for r in range(1, g0 + 1):
            assert rstar[r] == rho(h - r, g0), (d, e, L1, r)
            assert rstar[rstar[r]] == r
            assert W[r] == Ss[rstar[r]]
            if beta >= 1:
                db = d * beta
                if r <= db - 1:
                    assert rstar[r] == db - r, (d, e, L1, r)
                elif r == db:
                    assert rstar[r] == g0
                elif r < g0:
                    assert rstar[r] == g0 + db - r
                else:
                    assert rstar[r] == db
            else:
                assert e == 1
                if r < g0:
                    assert rstar[r] == g0 - r
                else:
                    assert rstar[r] == g0
        # n shapes.
        if beta >= 1:
            db = d * beta
            for r in range(1, g0 + 1):
                assert n[r] == (alpha + 1 if r <= db - 1 else alpha), (d, e, L1, r, n[r])
            if db == 1:
                cat['empty_low'] += 1
        else:
            for r in range(1, g0 + 1):
                assert n[r] == (L1 if r < g0 else L1 - 1), (d, e, L1, r, n[r])
        if g0 == 1:
            cat['g0_1'] += 1
        if g0 == 2:
            cat['g0_2'] += 1
        # Orbits, centres, orbit identity.
        seen = set()
        orbits = []
        for r in range(1, g0 + 1):
            if r in seen:
                continue
            orb = sorted({r, rstar[r]})
            orbits.append(orb)
            seen.update(orb)
            lhs = sum(W[x] for x in orb)
            rhs = Fraction(d * L1, 2) * sum(n[x] for x in orb)
            assert lhs == rhs, (d, e, L1, orb, lhs, rhs)
            assert lhs == sum(Ss[x] for x in orb)
            centre = Fraction(sum(orb), len(orb))
            if beta >= 1:
                db = d * beta
                if orb[-1] <= db - 1:
                    assert centre == Fraction(db, 2), (d, e, L1, orb)
                    if len(orb) == 1:
                        cat['low_fixed'] += 1
                else:
                    assert orb[0] >= db, (d, e, L1, orb)
                    assert centre == Fraction(g0 + db, 2), (d, e, L1, orb)
                    if len(orb) == 1:
                        cat['high_fixed'] += 1
            else:
                if orb == [g0]:
                    cat['beta0_g0_orbit'] += 1
                else:
                    assert centre == Fraction(g0, 2), (d, e, L1, orb)
                    if len(orb) == 1:
                        cat['beta0_mid_fixed'] += 1
        # Orbit-constant consequences (three deterministic sequences).
        for (mult, mod, shift) in ((7, 5, 2), (3, 7, 3), (11, 9, 4)):
            u = {}
            for idx, orb in enumerate(orbits, start=1):
                val = (idx * mult) % mod - shift
                for r in orb:
                    u[r] = val
            assert sum(u[r] * W[r] for r in range(1, g0 + 1)) == \
                Fraction(d * L1, 2) * sum(n[r] * u[r] for r in range(1, g0 + 1)), (d, e, L1)
        # Orbit-constant sequence u_r = min(orbit) (a fourth pattern).
        u2 = {}
        for orb in orbits:
            for r in orb:
                u2[r] = orb[0]
        assert sum(u2[r] * W[r] for r in range(1, g0 + 1)) == \
            Fraction(d * L1, 2) * sum(n[r] * u2[r] for r in range(1, g0 + 1)), (d, e, L1)
        cases += 1
        cat['beta0' if beta == 0 else 'beta_pos'] += 1
    print(f"[ok] [B] orbit/W identity by direct loops on {cases} grid cases "
          f"d<=10,e<=8,L1<=90 (beta0={cat['beta0']}, beta>=1={cat['beta_pos']}, "
          f"empty-low={cat['empty_low']}, low-fixed={cat['low_fixed']}, "
          f"high-fixed={cat['high_fixed']}, beta0-mid-fixed={cat['beta0_mid_fixed']}, "
          f"g0=1:{cat['g0_1']}, g0=2:{cat['g0_2']}) (exact)")


# ---------------------------------------------------------------- [C]
def window_K(S, L, h, sigma, mu):
    K = []
    for a in range(sigma):
        tot = 0
        for R0 in range(h):
            cnt = 0
            for j in range(L):
                if S[(R0 + j) % h] == a:
                    cnt += 1
            tot += (cnt - mu[a]) ** 2
        K.append(tot)
    return K


def check_C():
    params = [  # (L, h, sigma)
        (4, 5, 2), (4, 6, 2), (4, 7, 2), (6, 8, 2), (6, 9, 2), (6, 10, 2),
        (6, 11, 2), (8, 10, 2), (8, 12, 2), (9, 12, 2),
        (3, 5, 3), (4, 6, 3), (6, 9, 3),
    ]
    total_per = total_case1 = total_case2 = total_surv = 0
    first_case1 = None
    for (L, h, sigma) in params:
        d = gcd(L, h)
        L1, h1 = L // d, h // d
        g0 = h - L
        e = h1 - L1
        assert L < h < 2 * L and gcd(L1, h1) == 1
        # n_r by direct loop (parameter level).
        nr = [0] * (g0 + 1)
        for t in range(1, L):
            nr[rho(t, g0)] += 1
        # S words grouped by order-1 frequency vector (exact Fractions).
        Sby = defaultdict(list)
        Scache = {}
        for sv in product(range(sigma), repeat=h):
            S = list(sv)
            key = tuple(Fraction(S.count(a), h) for a in range(sigma))
            Sby[key].append(S)
            Scache[tuple(S)] = lag_flat(S, sigma)
        Kcache = {}
        n_pairs = n_per = case1 = case2 = surv = 0
        for gv in product(range(sigma), repeat=L):
            g = list(gv)
            cg = [g.count(a) for a in range(sigma)]
            key = tuple(Fraction(cg[a], L) for a in range(sigma))
            cand = Sby.get(key)
            if not cand:
                continue
            Cg = lag_flat(g, sigma)
            # Order-1 margins: cg = L1*k.
            assert all(cg[a] % L1 == 0 for a in range(sigma))
            kvec = [cg[a] // L1 for a in range(sigma)]
            assert sum(kvec) == d
            for S in cand:
                n_pairs += 1
                CS = Scache[tuple(S)]
                # Boundary and same-lag scaled maxima (entrywise).
                mmax = 0
                for s in range(1, L):
                    for idx in range(sigma * sigma):
                        mmax = max(mmax, abs(L1 * CS[g0 + s][idx] - h1 * Cg[s][idx]))
                Mmax = 0
                for t in range(1, L):
                    for idx in range(sigma * sigma):
                        Mmax = max(Mmax, abs(L1 * CS[t][idx] - h1 * Cg[t][idx]))
                assert mmax == Mmax  # SL bijection s <-> L-t (checked in [A])
                if 2 * mmax >= L1:
                    continue  # tau >= 1/(2h): outside PER hypothesis
                n_per += 1
                # PER both ranges + rho reduction.
                for t in range(1, L - g0):
                    assert Cg[t + g0] == Cg[t], (S, g, t)
                for t in range(1, L):
                    assert CS[t + g0] == CS[t], (S, g, t)
                for t in range(1, L):
                    assert Cg[t] == Cg[rho(t, g0)]
                for t in range(1, h):
                    assert CS[t] == CS[rho(t, g0)]
                # SYM at every r, incl. r=g0 and fixed points.
                for r in range(1, g0 + 1):
                    rs = rho(L - r, g0)
                    assert Cg[rs] == transpose_flat(Cg[r], sigma), (S, g, r)
                    assert CS[rs] == transpose_flat(CS[r], sigma), (S, g, r)
                # Grouped sums + Emat integrality.
                for a in range(sigma):
                    for b in range(sigma):
                        idx = a * sigma + b
                        lhs_g = kvec[a] if a == b else 0
                        lhs_g = Fraction(lhs_g) + sum(
                            Fraction(nr[r] * Cg[r][idx], L1) for r in range(1, g0 + 1))
                        assert lhs_g == L1 * kvec[a] * kvec[b], (S, g, a, b)
                        lhs_s = kvec[a] if a == b else 0
                        lhs_s = Fraction(lhs_s) + sum(
                            Fraction((nr[r] + 1) * CS[r][idx], h1) for r in range(1, g0 + 1))
                        assert lhs_s == h1 * kvec[a] * kvec[b], (S, g, a, b)
                # Emat[a][b] = e*h1*k_a*k_b - sum_r C_S(r)[a][b] (integer),
                # and equals (sum_r n_r M_r)/L1 entrywise.
                Mcache = {}
                for r in range(1, g0 + 1):
                    Mcache[r] = tuple(L1 * CS[r][idx] - h1 * Cg[r][idx]
                                       for idx in range(sigma * sigma))
                Emat = [[0] * sigma for _ in range(sigma)]
                for a in range(sigma):
                    for b in range(sigma):
                        idx = a * sigma + b
                        Emat[a][b] = e * h1 * kvec[a] * kvec[b] - sum(
                            CS[r][idx] for r in range(1, g0 + 1))
                        ssum = sum(nr[r] * Mcache[r][idx] for r in range(1, g0 + 1))
                        assert ssum == L1 * Emat[a][b], (S, g, a, b, ssum, Emat[a][b])
                # Direct window K_a (cached per S; mu=cg fixed by the group).
                skey = tuple(S)
                if skey not in Kcache:
                    Kcache[skey] = window_K(S, L, h, sigma, cg)
                K = Kcache[skey]
                # Triangular variance formula per letter + KEY.
                for a in range(sigma):
                    var_direct = Fraction(K[a], h)
                    var_form = 2 * sum(
                        (L - t) * (Fraction(CS[t][a * sigma + a], h)
                                   - Fraction(Cg[t][a * sigma + a], L))
                        for t in range(1, L))
                    assert var_direct == var_form, (S, g, a)
                    assert K[a] == d * L1 * Emat[a][a], (S, g, a, K[a], Emat[a][a])
                    assert Emat[a][a] >= 0
                gamma = Fraction(196, 225) * Fraction(sum(K), h)
                if any(Emat[a][a] >= 1 for a in range(sigma)):
                    case1 += 1
                    assert gamma > Fraction(98, 225), (S, g, gamma)
                    assert first_case1 is None or True
                    if first_case1 is None and mmax > 0:
                        first_case1 = (list(S), list(g), L, h, mmax,
                                       [Emat[a][a] for a in range(sigma)], list(K), str(gamma))
                else:
                    assert all(Emat[a][a] == 0 for a in range(sigma))
                    case2 += 1
                    assert all(x == 0 for x in K), (S, g, K)
                    assert all(S[(i + L) % h] == S[i] for i in range(h))
                    assert all(S[(i + d) % h] == S[i] for i in range(h))
                # Survivor search: primitive S + gamma-small + tiny.
                gamma_small = gamma * gamma < Fraction(1, 62500 * L)
                tiny = 50 * mmax < L1
                if prim_rep(S) and gamma_small and tiny:
                    surv += 1
                    print("SURVIVOR (counterexample):", (S, g, mmax))
        assert surv == 0, (L, h, sigma, "survivor found")
        total_per += n_per
        total_case1 += case1
        total_case2 += case2
        total_surv += surv
        print(f"    NUMERIC-INT (L,h,sigma)=({L},{h},{sigma}) d={d} L1={L1} h1={h1} e={e}: "
              f"order1-pairs={n_pairs} PER-pairs={n_per} case1={case1} case2={case2} survivors=0 (exact)")
    assert total_surv == 0
    if first_case1:
        print(f"    NUMERIC-INT first nontrivial case-1 instance: S={first_case1[0]} g={first_case1[1]} "
              f"(L,h)=({first_case1[2]},{first_case1[3]}) mmax={first_case1[4]} "
              f"Emat-diag={first_case1[5]} K={first_case1[6]} gamma={first_case1[7]} (exact)")
    print(f"[ok] [C] exhaustive word search: {total_per} PER-threshold order-1 pairs "
          f"(case1 Emat>=1: {total_case1}, case2 all-zero: {total_case2}), KEY+SYM+PER+grouped "
          f"checked on each, 0 primitive gamma-small tiny survivors (exact, listed params only)")


# ---------------------------------------------------------------- [D]
def check_D():
    alpha, d, e, beta = 100000, 10, 2, 1
    L1, h1 = 200001, 200003
    assert gcd(L1, h1) == 1 and L1 == alpha * e + beta
    L, h = d * L1, d * h1
    g0 = d * e
    x = [None, 5, 5, 5, 5, 0, 0, 0, 0, 0, 4, 0, 0, 5, 5, 5, 5, 4, 0, 0, 0]
    u = [0] * 21
    u[10] = 2
    u[11] = -1
    u[12] = -1
    inv2 = pow(2, -1, L1)
    assert inv2 == 100001
    res = [0] * 21
    off = [0] * 21
    for r in range(1, 21):
        if u[r] != 0:
            res[r] = (-u[r] * inv2) % L1
            assert (h1 * res[r] + u[r]) % L1 == 0
            off[r] = (h1 * res[r] + u[r]) // L1
    G = [0] + [L1 * x[r] + res[r] for r in range(1, 21)]
    T = [0] + [h1 * x[r] + off[r] for r in range(1, 21)]
    # Integer lag-count matrices C^g_r = L1*K^g_r, C^S_r = h1*K^S_r.
    CgM = [None] + [[[G[r], 5 * L1 - G[r], 0, 0],
                     [5 * L1 - G[r], G[r], 0, 0],
                     [0, 0, 0, 0], [0, 0, 0, 0]] for r in range(1, 21)]
    CsM = [None] + [[[T[r], 5 * h1 - T[r], 0, 0],
                     [5 * h1 - T[r], T[r], 0, 0],
                     [0, 0, 0, 0], [0, 0, 0, 0]] for r in range(1, 21)]
    for r in range(1, 21):
        assert 0 <= G[r] <= 5 * L1 and 0 <= T[r] <= 5 * h1
        for a in range(4):
            assert sum(CgM[r][a]) == (5 * L1 if a < 2 else 0)
            assert sum(CsM[r][a]) == (5 * h1 if a < 2 else 0)
            for b in range(4):
                assert L1 * CsM[r][a][b] - h1 * CgM[r][a][b] == \
                    (u[r] if (a < 2 and b < 2 and a == b) else -u[r] if a < 2 and b < 2 else 0), (r, a, b)
    mmax = max(abs(uu) for uu in u[1:])
    assert mmax == 2 and 50 * mmax < L1
    assert all(u[r] == 0 for r in range(1, 9))
    # Direct lag loop for n_r, W_r, S_r (2,000,009 iterations, incremental residue).
    n = [0] * 21
    W = [0] * 21
    Ss = [0] * 21
    rr = 1
    for t in range(1, L):
        n[rr] += 1
        W[rr] += L - t
        Ss[rr] += t
        rr += 1
        if rr > g0:
            rr = 1
    for r in range(1, 21):
        assert n[r] == (alpha + 1 if r <= d * beta - 1 else alpha), (r, n[r])
    # Grouped equations entrywise (Fractions), direct n_r.
    kk = [5, 5, 0, 0]
    for a in range(4):
        for b in range(4):
            vg = Fraction(kk[a]) if a == b else Fraction(0)
            vg += sum(Fraction(n[r] * CgM[r][a][b], L1) for r in range(1, 21))
            assert vg == L1 * kk[a] * kk[b], (a, b, vg)
            vs = Fraction(kk[a]) if a == b else Fraction(0)
            vs += sum(Fraction((n[r] + 1) * CsM[r][a][b], h1) for r in range(1, 21))
            assert vs == h1 * kk[a] * kk[b], (a, b, vs)
            # STAB-S1: sum K^S + Err1 = e*kk^T.
            ssum = sum(Fraction(CsM[r][a][b], h1) for r in range(1, 21))
            err = sum(Fraction(n[r] * (CsM[r][a][b] * L1 - CgM[r][a][b] * h1), L1 * h1)
                      for r in range(1, 21))
            assert ssum + err == e * kk[a] * kk[b], (a, b)
    Sw = sum(u[r] * W[r] for r in range(1, 21))
    assert Sw == 300000, Sw
    Var1 = Fraction(2 * Sw, L1 * h)
    gamma = Fraction(196, 225) * 2 * Var1
    assert gamma > 0 and gamma * gamma < Fraction(1, 62500 * L)
    Kdef = h * 2 * Var1
    assert Kdef == Fraction(400000, 66667)
    assert Kdef.denominator != 1  # DEF(a) integrality diagnostic (shadow is not a word pair)
    P = sum(CgM[10][a][b] for a in range(4) for b in range(4) if a != b)
    Qb = sum(CsM[10][a][b] for a in range(4) for b in range(4) if a != b)
    assert P == 2 and Qb == 2 and abs(h1 * P - L1 * Qb) == 4 <= 12 * mmax
    assert Qb <= Kdef
    # Lag-period shadow (stable Section 7 list; not checked by shipped [C]):
    # no cyclic shift 1..19 fixes the K^S sequence (indices mod 20), and
    # K^S_20 != diag(k) in K units (C^S_20 != diag(c(S)) in count units).
    for shift in range(1, 20):
        assert any(CsM[((r + shift - 1) % 20) + 1] != CsM[r] for r in range(1, 21)), shift
    assert CsM[20] != [[5 * h1 if a == b and a < 2 else 0 for b in range(4)] for a in range(4)]
    # (LET) failure: theta derived from tiny3's displayed (LET) inequality
    # (98/225)^2*250*10^9*h^4 >= 253*6125*L^5  <=>  theta*h^4/L^5 >= 1,
    # with the 6125 cap (I-ln2) inside the constant, as in tiny3.
    theta = Fraction(98, 225) ** 2 * 250 * 10 ** 9 / (253 * 6125)
    assert theta == Fraction(627200000, 20493), theta
    assert theta * Fraction(h ** 4, L ** 5) < 1
    # (BND) failure at m_max=2, T_B^max=(7+ceil(log2(16L)))/3.
    c = (16 * L - 1).bit_length()
    assert (1 << c) >= 16 * L and (1 << (c - 1)) < 16 * L
    TBmax = Fraction(7 + c, 3)
    assert TBmax == Fraction(32, 3)
    assert mmax * mmax * d * h1 * h1 * 10 ** 9 < Fraction(588490, 3) * TBmax * L1 ** 3
    # Full-matrix word symmetry C_X(r*) = C_X(r)^T for both words.
    rstar = {r: rho(L - r, g0) for r in range(1, g0 + 1)}
    assert rstar[1] == 9 and rstar[5] == 5 and rstar[15] == 15 and rstar[10] == 20

    def transp(M):
        return [[M[b][a] for b in range(4)] for a in range(4)]

    fail_g = [r for r in range(1, 21) if CgM[rstar[r]] != transp(CgM[r])]
    fail_s = [r for r in range(1, 21) if CsM[rstar[r]] != transp(CsM[r])]
    expected_fail = [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20]
    assert fail_g == expected_fail, fail_g
    assert fail_s == expected_fail, fail_s
    assert 14 not in fail_g and 16 not in fail_g and 5 not in fail_g and 15 not in fail_g
    # u orbit-constancy failures and KEY diagnostic.
    ufail = sorted(r for r in range(1, 21) if u[r] != u[rstar[r]])
    assert ufail == [10, 11, 12, 18, 19, 20], ufail
    bracket = sum(n[r] * u[r] for r in range(1, 21))
    assert bracket == 0
    K0mat = Fraction(2 * Sw, L1)
    assert K0mat == Fraction(600000, 200001) and K0mat != d * bracket
    usym = u[:]
    usym[20] = 2
    usym[19] = -1
    usym[18] = -1
    assert sum(usym[r] * W[r] for r in range(1, 21)) == 0
    assert sum(n[r] * usym[r] for r in range(1, 21)) == 0
    print(f"    NUMERIC-INT shadow (direct loops): Sw={Sw} Kdef={Kdef} TBmax={TBmax} "
          f"theta={theta} symmetry-failures g={fail_g} s={fail_s} u-orbit-failures={ufail} (exact)")
    print("[ok] [D] shadow from stated parameters with direct n_r/W_r loops: grouped/S1/Var/defect hold, "
          "(LET)/(BND) fail (constants modulo (I-ln2) cap), lag-period shadow holds, "
          "full-matrix symmetry fails at 16/20 "
          "for both words; K0=600000/200001 != 0=d*sum(n_r u_r); symmetrised u gives Sw=0; "
          "matrix Kdef non-integer (exact)")


# ---------------------------------------------------------------- [E]
def check_E():
    # Periodic instances S=B^h1, g=B^L1, sigma=4.
    cases = [([0, 1, 2, 3, 1], 21, 23),   # d=5, e=2
             ([0, 1, 0, 2], 20, 21),       # d=4, e=1
             ([0, 2, 1, 3], 7, 10),        # d=4, e=3
             ([0, 1], 3, 5),               # d=2, e=2
             ([2], 4, 5)]                  # d=1, e=1, constant block
    for (B, L1, h1) in cases:
        dpar = len(B)
        assert gcd(L1, h1) == 1 and prim_rep(B)
        L, h = dpar * L1, dpar * h1
        assert gcd(L, h) == dpar
        g = B * L1
        S = B * h1
        g0 = h - L
        Cg = lag_flat(g, 4)
        CS = lag_flat(S, 4)
        for s in range(1, L):
            for idx in range(16):
                assert Fraction(CS[g0 + s][idx], h) == Fraction(Cg[s][idx], L)
        for r in range(1, g0 + 1):
            for idx in range(16):
                assert L1 * CS[r][idx] - h1 * Cg[r][idx] == 0
        mu = [g.count(a) for a in range(4)]
        K = window_K(S, L, h, 4, mu)
        assert K == [0, 0, 0, 0], K
        assert all(S[(i + L) % h] == S[i] for i in range(h))
        assert all(S[(i + dpar) % h] == S[i] for i in range(h))
        assert not prim_rep(S)
    print(f"[ok] [E1] periodic instances ({len(cases)} cases, e=1 and e>=2): Delta=0, M_r=0, "
          f"K_a=0, period d, non-primitive (exact)")
    # Positive Bezout to 400.
    for Lv in range(2, 400):
        for hv in range(Lv + 1, 401):
            dd = gcd(Lv, hv)
            L1v, h1v = Lv // dd, hv // dd
            if h1v == 1:
                continue
            kk = pow(L1v, -1, h1v)
            assert 1 <= kk < h1v and (kk * Lv) % hv == dd
    print("[ok] [E2] Bezout: k=L1^{-1} mod h1 in [1,h1), kL=d (mod h), all 2<=L<h<=400 (exact)")
    # All-L gamma inequality as a positive linear form:
    # (98/225)^2 > 1/(62500 L) for all L>=1  <=>  98^2*62500*L > 225^2,
    # linear in L with positive slope; check value+slope (all-L proof, not samples).
    slope = 98 * 98 * 62500
    assert slope > 0 and slope * 1 > 225 * 225
    assert Fraction(98, 225) > Fraction(1, 250)
    print("[ok] [E3] gamma: 98/225 > 1/250 >= 1/(250 sqrt L) for all L>=1 "
          "(squared: 98^2*62500*L-225^2 positive-slope linear form, value at L=1 checked) (exact)")
    # beta=0 iff e=1 on a finite grid (all-parameter proof is the gcd argument in the note).
    cnt = 0
    for e in range(1, 101):
        for L1 in range(e + 1, 301):
            if gcd(L1, L1 + e) != 1:
                continue
            assert (L1 % e == 0) == (e == 1)
            cnt += 1
    print(f"[ok] [E4] beta=0 iff e=1 on finite grid e<=100, L1<=300 ({cnt} coprime cases; exact)")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    print("OK: all e9word-audit checks passed")


if __name__ == "__main__":
    main()
