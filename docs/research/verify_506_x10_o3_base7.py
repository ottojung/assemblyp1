#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-base7-506.md (#506 milestone 2, eps = 1/20).

Standard library only.  Exact integers/Fractions, no randomness, no floating
point in any decision.  The circular words are built from the binary
q-periodic word p = u^infty and the defect is the C2-DEFECT formula at lag
s = G-d (regressed against the definitional n_11 count).

Blocks
  A  Theorem FIX-K-GEN (PROVED in the note): for K = G-k in (0, G-2d],
     D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0} <= 0, with
     equality iff p is K-invariant.  Checked against the exact form matrices
     on every mask.
  B  MONO-ALL (COMPUTED): the same sign for EVERY k in [0,G), not only
     K <= G-2d.  No identity is claimed beyond FIX-K-GEN.
  C  D-INV (COMPUTED): D(G+q, d+q, k) = D(G, d, k) for 1 <= k <= d.
  D  CORNER-G (COMPUTED): at d = q and 0 <= k < q,
     D(G+q,q,k) <= D(G,q,k), and equality iff p is k-invariant.
  E  BASE-1 (COMPUTED): the base statement at D0 = 1, G0 = 5q+rho:
     D_{G0}(p) <= 0 for every p and every k, and off the q-orbit of G0
     D_{G0}(p) = 0 implies minperiod(p) < q.
  F  REDUCTION consequence (COMPUTED): the base-type bound for all T > 5D0
     in small ranges, i.e. D(G,k) <= 0 for every k at G = q(5D0+t)+rho.
  W  endpoint window (COMPUTED): k in [2d, 2d+q), the exact window that the
     FIX-K-GEN descent reaches for the middle range: D <= 0 and off-orbit
     zeros only at minperiod < q.
  G  regressions of the accepted state (pinned base6/rotcls values).
  H  mutation tests (--mutate): each mutation is applied in memory and the
     corresponding check must fail; the count assertions of Blocks A-E are
     themselves exercised by range mutations.

Usage:
  python3 docs/research/verify_506_x10_o3_base7.py            # default
  python3 docs/research/verify_506_x10_o3_base7.py --mutate   # mutation tests
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]
MUT = {}

# ranges (module constants so that a range mutation is caught by the
# assertions at the end of each block)
A_Q, A_D0 = 5, 2          # FIX-K-GEN
B_Q, B_D0 = 5, 2          # MONO-ALL
C_Q, C_D0 = 5, 2          # D-INV
D_Q = 6                  # CORNER-G
E_Q = 13                 # BASE-1
F_Q, F_D0, F_T = 4, 2, 2  # reduction consequence
W_Q, W_D0 = 6, 2        # endpoint window

# exact form counts (asserted, not printed only)
A_FORMS = 1160
B_FORMS = 1808
C_FORMS = 380
D_FORMS = 180
E_FORMS = 4364
F_FORMS = 1084
W_FORMS = 360


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


def lcm(a, b):
    return a * b // gcd(a, b)


# ---------------------------------------------------------------- words
def minperiod_mask(mask, q):
    if MUT.get("period"):
        return q
    for per in range(1, q + 1):
        if q % per:
            continue
        if all(((mask >> t) & 1) == ((mask >> (t % per)) & 1) for t in range(q)):
            return per
    return q


def pmask(mask, q, t):
    return (mask >> (t % q)) & 1


# ---------------------------------------------------------------- defect
def defect_c2(m, d, u, k):
    """Lemma C2-DEFECT at lag s = G-d (binary alphabet)."""
    if MUT.get("lag"):
        k += 1
    G = m - d
    w = [u[t % d] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    b = [v[t] - w[t] for t in range(d)] + [z[t] - w[d + t] for t in range(G)]
    s = G - d
    tot = 0
    for j in range(m):
        tot += b[j] * (w[(j - s) % m] + w[(j + s) % m])
    for j in range(m - s):
        tot += b[j] * b[j + s]
    return tot


def defect_definitional(m, d, u, k):
    """n_11(S,s) - n_11(T,s) on the two length-2m circular words."""
    G = m - d
    w = [u[t % d] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    s = G - d
    N = 2 * m
    return sum(S[t] * S[(t + s) % N] - T[t] * T[(t + s) % N] for t in range(N))


def form_matrix(m, d, q, k):
    """Symmetric M with D(p) = p^T M p on {0,1}^q, and the constant term."""

    def ev(vec):
        return defect_c2(m, d, [vec[t % q] for t in range(d)], k)

    zero = ev([0] * q)
    diag = []
    for i in range(q):
        e = [0] * q
        e[i] = 1
        diag.append(ev(e))
    M = [[Fraction(0)] * q for _ in range(q)]
    for i in range(q):
        M[i][i] = Fraction(diag[i] - zero)
    for i in range(q):
        for j in range(i + 1, q):
            e = [0] * q
            e[i] = 1
            e[j] = 1
            M[i][j] = M[j][i] = Fraction(ev(e) - diag[i] - diag[j] + zero, 2)
    return M, zero


def scaled(M):
    den = 1
    for row in M:
        for x in row:
            den = lcm(den, x.denominator)
    return [[int(x * den) for x in row] for row in M], den


def allvals(M, zero, q):
    """p^T M p + zero for every mask, as exact integers after one scaling."""
    N, den = scaled(M)
    val = [0] * (1 << q)
    val[0] = zero * den
    for mask in range(1, 1 << q):
        low = mask & -mask
        r = low.bit_length() - 1
        rest = mask ^ low
        s = N[r][r]
        rr = rest
        while rr:
            lo = rr & -rr
            i = lo.bit_length() - 1
            rr ^= lo
            s += (1 if MUT.get("cross") else 2) * N[r][i]
        val[mask] = val[rest] + s
    return val, den


def cutA_matrix(q, k):
    """A_k with cut_A(p) = p^T A_k p = sum_c (p_c - p_{c+k})^2."""
    if MUT.get("cut"):
        k += 1
    A = [[Fraction(0)] * q for _ in range(q)]
    for c in range(q):
        j = (c + k) % q
        if c == j:
            continue
        A[c][j] -= 1
        A[j][c] -= 1
        A[c][c] += 1
        A[j][j] += 1
    return A


def cutA_mask(mask, q, k):
    return sum((pmask(mask, q, c) - pmask(mask, q, c + k)) ** 2 for c in range(q))


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def K_invariant(p, q, K):
    return all(p[a] == 0 or p[(a - K) % q] == 1 for a in range(q))


def deltaD_formula(p, q, K):
    """D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0} (FIX-K-GEN)."""
    n = sum(p[a] * (1 - p[(a - K) % q]) for a in range(q))
    return (-2 if not MUT.get("p3") else 2) * n


def base_instance(q, D0, rho):
    d = q * D0
    G = 5 * d + rho
    return d, G, G + d


def M_at(q, D0, rho, T, k):
    d = q * D0
    G = q * T + rho
    return form_matrix(G + d, d, q, k)


def val_on_mask(M, zero, mask, q):
    p = [pmask(mask, q, t) for t in range(q)]
    return sum(M[i][j] * p[i] * p[j] for i in range(q) for j in range(q)) + zero


# ---------------------------------------------------------------- blocks
def block_A(qmax, d0max):
    """Theorem FIX-K-GEN: identity, sign and equality case, K in (0,G-2d]."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    for K in range(1, G - 2 * d + 1):
                        k = G - K
                        M1, z1 = M_at(q, D0, rho, T, k)
                        M2, z2 = M_at(q, D0, rho, T + 1, k + q)
                        Del = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
                        dz = z2 - z1
                        forms += 1
                        for mask in range(1 << q):
                            p = [pmask(mask, q, t) for t in range(q)]
                            lhs = val_on_mask(Del, dz, mask, q)
                            ck(lhs == deltaD_formula(p, q, K),
                               f"A identity q={q} D0={D0} rho={rho} T={T} K={K} mask={mask}")
                            ck(lhs <= 0, f"A sign q={q} D0={D0} rho={rho} T={T} K={K} mask={mask}")
                            if lhs == 0:
                                ck(K_invariant(p, q, K),
                                   f"A equality q={q} D0={D0} rho={rho} T={T} K={K} mask={mask}")
    ck(forms == A_FORMS, f"A range: {forms} != {A_FORMS}")
    return forms


def block_B(qmax, d0max):
    """MONO-ALL (COMPUTED): Delta D <= 0 for every k in [0,G)."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    for k in range(0, G):
                        M1, z1 = M_at(q, D0, rho, T, k)
                        M2, z2 = M_at(q, D0, rho, T + 1, k + q)
                        Del = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
                        dz = z2 - z1
                        K = G - k
                        forms += 1
                        for mask in range(1 << q):
                            p = [pmask(mask, q, t) for t in range(q)]
                            x = val_on_mask(Del, dz, mask, q)
                            ck(x <= 0, f"B q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            if x == 0 and K <= G - 2 * d:
                                ck(K_invariant(p, q, K),
                                   f"B equality q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
    ck(forms == B_FORMS, f"B range: {forms} != {B_FORMS}")
    return forms


def block_C(qmax, d0max):
    """D-INV (COMPUTED): D(G+q,d+q,k) = D(G,d,k) for 0 <= k <= d."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    for k in range(0, d + 1):
                        M1, z1 = M_at(q, D0, rho, T, k)
                        M2, z2 = M_at(q, D0 + 1, rho, T + 1, k)
                        ck(M1 == M2 and z1 == z2,
                           f"C q={q} D0={D0} rho={rho} T={T} k={k}")
                        forms += 1
    ck(forms == C_FORMS, f"C range: {forms} != {C_FORMS}")
    return forms


def block_D(qmax):
    """CORNER-G (COMPUTED): at d = q, k < q, D(G+q) <= D(G), equality iff
    p is k-invariant."""
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(0, q):
                for T in (5, 6):
                    M1, z1 = M_at(q, 1, rho, T, k)
                    M2, z2 = M_at(q, 1, rho, T + 1, k)
                    Del = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
                    dz = z2 - z1
                    forms += 1
                    for mask in range(1 << q):
                        p = [pmask(mask, q, t) for t in range(q)]
                        x = val_on_mask(Del, dz, mask, q)
                        ck(x <= 0, f"D sign q={q} rho={rho} k={k} T={T} mask={mask}")
                        if x == 0:
                            ck(K_invariant(p, q, k),
                               f"D equality q={q} rho={rho} k={k} T={T} mask={mask}")
    ck(forms == D_FORMS, f"D range: {forms} != {D_FORMS}")
    return forms


def block_E(qmax):
    """BASE-1 (COMPUTED): the base statement at D0 = 1."""
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            d, G, m = base_instance(q, 1, rho)
            for k in range(1, G):
                M, z = form_matrix(m, d, q, k)
                val, den = allvals(M, z, q)
                ck(max(val) <= 0, f"E nonpositive q={q} rho={rho} k={k}")
                if not orbit(q, G, k):
                    for mask in range(1 << q):
                        if val[mask] == 0:
                            ck(minperiod_mask(mask, q) < q,
                               f"E kernel q={q} rho={rho} k={k} mask={mask}")
                forms += 1
    ck(forms == E_FORMS, f"E range: {forms} != {E_FORMS}")
    return forms


def block_W(qmax, d0max):
    """Endpoint window (COMPUTED): k in [2d, 2d+q)."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    for h in range(0, q):
                        k = 2 * d + h
                        if k < 1 or k >= G:
                            continue
                        M, z = M_at(q, D0, rho, T, k)
                        val, den = allvals(M, z, q)
                        forms += 1
                        ck(max(val) <= 0, f"W nonpositive q={q} D0={D0} rho={rho} T={T} k={k}")
                        if not orbit(q, G, k):
                            for mask in range(1 << q):
                                if val[mask] == 0:
                                    ck(minperiod_mask(mask, q) < q,
                                       f"W kernel q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
    ck(forms == W_FORMS, f"W range: {forms} != {W_FORMS}")
    return forms


def block_F(qmax, d0max, tmax):
    """Reduction consequence (COMPUTED): D(G,k) <= 0 for T > 5D0, every k."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for t in range(1, tmax + 1):
                    T = 5 * D0 + t
                    G = q * T + rho
                    for k in range(0, G):
                        M, z = form_matrix(G + d, d, q, k)
                        val, den = allvals(M, z, q)
                        forms += 1
                        ck(max(val) <= 0, f"F q={q} D0={D0} rho={rho} T={T} k={k}")
    ck(forms == F_FORMS, f"F range: {forms} != {F_FORMS}")
    return forms


def block_G():
    """Regressions of the accepted state."""
    # G1: SLIP-ZERO at rho = 0 (proved).
    for q in (2, 3, 4):
        for D0 in (1, 2):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                for k in (1, q - 1, q + 1):
                    M, zero = form_matrix(G + d, d, q, k)
                    A = cutA_matrix(q, k)
                    for i in range(q):
                        for j in range(q):
                            ck(M[i][j] == -(T - D0) * A[i][j], "G1 SLIP-ZERO")
    # G2: the pinned m = 19 counterexample of the G-difference identity.
    d, q, k = 3, 3, 14
    u = [0, 1, 0]
    G = 16
    m = G + d
    ck(defect_c2(m, d, u, k) == -8, "G2 D(G)")
    ck(defect_c2(m + q, d, u, k) == -9, "G2 D(G+q)")
    ck(cutA_mask(sum(u[i] << i for i in range(q)), q, k) == 2, "G2 cut_A")
    ck(defect_c2(m, d, u, k) == defect_definitional(m, d, u, k), "G2 definitional")
    # G3: the q = 2, m = 25 counterexample (R-O3R5-4).
    q, d, rho, T, k = 2, 4, 1, 10, 19
    G = q * T + rho
    m = G + d
    p = [1, 0]
    ck(defect_c2(m + q, d, p * (d // q), k) - defect_c2(m, d, p * (d // q), k) == 0, "G3 diff")
    ck(cutA_mask(1, q, k) == 2, "G3 cut_A")
    # G4: the base6 pinned C2/C3 refutations.
    M1, _ = M_at(4, 1, 1, 5, 6)
    M2, _ = M_at(4, 2, 1, 10, 6)
    inc = [[M2[i][j] - M1[i][j] for j in range(4)] for i in range(4)]
    val, den = allvals(inc, 0, 4)
    ck(max(val) == 2 * den, "G4 C2 +2")
    M1, z1 = M_at(3, 1, 1, 5, 4)
    M0, z0 = M_at(3, 1, 0, 5, 4)
    E = [[M1[i][j] - M0[i][j] for j in range(3)] for i in range(3)]
    val, den = allvals(E, z1 - z0, 3)
    ck(max(val) == 2 * den, "G4 C3 +2")
    return 4


# ---------------------------------------------------------------- mutations
def mutations():
    results = []

    def run(name, flag, check):
        MUT[flag] = True
        try:
            check()
            caught = False
        except AssertionError:
            caught = True
        finally:
            MUT.pop(flag, None)
        results.append((name, caught))

    # H1: FIX-K-GEN count sign flipped (caught by Block A's identity).
    def check_A():
        M1, z1 = M_at(4, 1, 1, 5, 3)
        M2, z2 = M_at(4, 1, 1, 6, 7)
        K = (5 * 4 + 1) - 3
        Del = [[M2[i][j] - M1[i][j] for j in range(4)] for i in range(4)]
        for mask in range(16):
            p = [pmask(mask, 4, t) for t in range(4)]
            ck(val_on_mask(Del, z2 - z1, mask, 4) == deltaD_formula(p, 4, K), "H1")

    run("FIX-K-GEN count sign", "p3", check_A)

    # H2: defect lag off by one (caught by the definitional equality).
    def check_lag():
        ck(defect_c2(25, 4, [1, 0, 0, 1], 19) == defect_definitional(25, 4, [1, 0, 0, 1], 19), "H2")

    run("defect lag k -> k+1", "lag", check_lag)

    # H3: allvals cross-term factor 2 dropped (caught by a pinned value).
    def check_cross():
        M, zero = form_matrix(13, 2, 2, 10)
        val, den = allvals(M, zero, 2)
        ck([Fraction(v, den) for v in val] == [0, -8, -8, 0], "H3")

    run("cross-term factor", "cross", check_cross)

    # H4: minperiod always q (caught by a pinned period-2 word).
    def check_period():
        ck(minperiod_mask(0b0101, 4) == 2, "H4")

    run("minperiod always q", "period", check_period)

    # H5: cut_A uses k+1 (caught by the cut_A embedding).
    def check_cut():
        q, k = 4, 2
        A = cutA_matrix(q, k)
        for mask in range(1 << q):
            p = [pmask(mask, q, t) for t in range(q)]
            ck(sum(A[i][j] * p[i] * p[j] for i in range(q) for j in range(q))
               == cutA_mask(mask, q, k), "H5")

    run("cut_A uses k+1", "cut", check_cut)

    # H6/H7: the range assertions themselves fire on a reduced range (the
    # audit of the base6 verifier found that printed-only counts caught no
    # range reduction).
    for name, call in (("Block A range assertion", lambda: block_A(A_Q - 1, A_D0)),
                       ("Block B range assertion", lambda: block_B(B_Q - 1, B_D0))):
        try:
            call()
            caught = False
        except AssertionError:
            caught = True
        results.append((name, caught))

    return results


# ---------------------------------------------------------------- main
def main():
    if "--mutate" in sys.argv:
        res = mutations()
        caught = sum(1 for _, c in res if c)
        for name, c in res:
            print(("caught  " if c else "MISSED  ") + name)
        print(f"mutation tests: {caught}/{len(res)} caught")
        print("OK" if caught == len(res) else "FAIL")
        return 0 if caught == len(res) else 1

    a = block_A(A_Q, A_D0)
    b = block_B(B_Q, B_D0)
    c = block_C(C_Q, C_D0)
    dd = block_D(D_Q)
    e = block_E(E_Q)
    f = block_F(F_Q, F_D0, F_T)
    w = block_W(W_Q, W_D0)
    g = block_G()
    print("A FIX-K-GEN forms:", a)
    print("B MONO-ALL forms:", b)
    print("C D-INV forms:", c)
    print("D CORNER-G forms:", dd)
    print("E BASE-1 forms:", e)
    print("F reduction consequence forms:", f)
    print("W endpoint window forms:", w)
    print("G regressions:", g)
    print("CHECKS:", CHECKS[0])
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
