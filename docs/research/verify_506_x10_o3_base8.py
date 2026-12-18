#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-base8-506.md (#506 milestone 2, eps = 1/20).

Standard library only.  Exact integers/Fractions, no randomness, no floating
point in any decision.  The c = 2 normal form: p is a binary q-periodic word,
d = q D0, G = q T + rho, m = G + d, w = the length-m prefix of p^inf,
P = w[:G], z = rot_k(P), S = w + v + z, T2 = w + w, and the defect at the lag
s = G - d is D = n_11(S,s) - n_11(T2,s).

Blocks (PROVED statements are checked as exact identities on the stated
finite ranges; COMPUTED statements are enumerated over every p):
  A  regressions: the C2-DEFECT formula equals the definitional n_11 count,
     and the zone identity equals both (m > 6d).
  B  Lemma COMP-INV (PROVED): D(complement p) = D(p), and the form matrix has
     zero row sums, so D(p) = -sum_{a<b} M_ab (p_a-p_b)^2 on the cube.
  C  Theorem CORNER-G (PROVED here from G-DIFF-POS): at d = q, 0 <= k < q,
     D(G+q)-D(G) = -cut_A exactly, with equality iff p is k-invariant.
  D  Theorem WINDOW-BASE (PROVED): the endpoint window at every T* reduces to
     T = 5D0+1; the window at 5D0+1 equals the base form minus cut_A; the
     fixed-K family is monotone; the scanned window and base are nonpositive
     in range (COMPUTED part).
  E  MONO-ALL in the band k < 2d (COMPUTED).
  F  D-INV (COMPUTED).
  G  BASE-1 (COMPUTED): the base statement at D0 = 1.
  H  base statement at T = 5D0 (COMPUTED), extended range.
  I  regressions of the accepted state (pinned witnesses).
  J  mutation tests (--mutate).

Usage:
  python3 docs/research/verify_506_x10_o3_base8.py            # default
  python3 docs/research/verify_506_x10_o3_base8.py --mutate   # mutation tests
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]
MUT = {}

# ranges (module constants, so a reduced range is caught by the count
# assertions at the end of every block)
A_Q, A_D0 = 4, 2          # regression c2 / zone / definitional
B_Q = 6                  # COMP-INV
C_Q = 8                  # CORNER-G
D_Q, D_D0 = 5, 2         # WINDOW-BASE
E_Q, E_D0 = 6, 2         # MONO-ALL in the band
F_Q, F_D0 = 6, 2         # D-INV
G_Q = 14                 # BASE-1
H_Q, H_D0 = 8, 3         # base at T = 5D0
J_M, J_Q = 18, 4         # E-ID

# exact form counts (asserted, not only printed)
A_FORMS = 324
B_FORMS = 2940
C_FORMS = 609
D_FORMS = 108
E_FORMS = 1620
F_FORMS = 1240
G_FORMS = 5421
H_FORMS = 6237
J_FORMS = 42936


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


def lcm(a, b):
    return a * b // gcd(a, b)


# ---------------------------------------------------------------- words
def pmask(mask, q, t):
    return (mask >> (t % q)) & 1


def minperiod(mask, q):
    if MUT.get("period"):
        return q
    for per in range(1, q + 1):
        if q % per:
            continue
        if all(pmask(mask, q, t) == pmask(mask, q, t % per) for t in range(q)):
            return per
    return q


def orbit(q, G, k):
    if MUT.get("orbit"):
        return k % q != 0 and (G - k) % q != 0
    return k % q == 0 or (G - k) % q == 0


def K_invariant(mask, q, K):
    return all(pmask(mask, q, a) == 0 or pmask(mask, q, a - K) == 1 for a in range(q))


def k_invariant(mask, q, k):
    return all(pmask(mask, q, a) == pmask(mask, q, a + k) for a in range(q))


# ---------------------------------------------------------------- defect
def defect_c2(m, d, q, k, mask):
    """Lemma C2-DEFECT at lag s = G-d (binary alphabet, imported audited)."""
    if MUT.get("lag"):
        k += 1
    G = m - d
    w = [pmask(mask, q, t) for t in range(m)]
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


def defect_definitional(m, d, q, k, mask):
    """n_11(S,s) - n_11(T2,s) on the two length-2m circular words."""
    G = m - d
    w = [pmask(mask, q, t) for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T2 = w + w
    s = G - d
    N = 2 * m
    return sum(S[t] * S[(t + s) % N] - T2[t] * T2[(t + s) % N] for t in range(N))


def zone_form(m, d, q, k, mask):
    """The zone identity of x10-o3-rotcls3 Sec. 4.1 (m > 6d, s = G-d)."""
    G = m - d
    rho = G % q
    P = [pmask(mask, q, t) for t in range(G)]
    z = [P[(t + k) % G] for t in range(G)]
    e = [z[t] - P[t] for t in range(G)]
    Delta = [pmask(mask, q, j + rho) - pmask(mask, q, j) for j in range(q)]
    R1 = sum(Delta[j % q] * e[G - 2 * d + j] for j in range(d))
    R2 = sum(e[t] * (pmask(mask, q, t) + pmask(mask, q, t + rho)) for t in range(d))
    R3 = sum(e[t] * e[G - d + t] for t in range(d))
    R4 = 2 * sum(e[t] * pmask(mask, q, t + d) for t in range(d, G - 2 * d))
    R5 = sum(e[t] * (pmask(mask, q, t - rho) + pmask(mask, q, t))
             for t in range(G - 2 * d, G))
    return R1 + R2 + R3 + R4 + R5


def form_matrix(m, d, q, k):
    """Symmetric M and constant term z0 with D(p) = p^T M p + z0."""
    def ev(vec):
        mask = sum(vec[t % q] << (t % q) for t in range(q))
        return defect_c2(m, d, q, k, mask)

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
    """p^T M p + zero for every mask, exact integers after one scaling."""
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


def val_on_mask(M, zero, mask, q):
    p = [pmask(mask, q, t) for t in range(q)]
    return sum(M[i][j] * p[i] * p[j] for i in range(q) for j in range(q)) + zero


def M_at(q, D0, rho, T, k):
    d = q * D0
    G = q * T + rho
    return form_matrix(G + d, d, q, k)


def base_instance(q, D0, rho):
    d = q * D0
    G = 5 * d + rho
    return d, G, G + d


def ceil_div(a, b):
    return -((-a) // b)


# ---------------------------------------------------------------- blocks
def block_A(qmax, d0max):
    """Regression: C2-DEFECT == definitional n_11, and zone identity == both."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    if m <= 6 * d:
                        continue
                    for k in range(0, min(G, 3 * q) + 1):
                        forms += 1
                        for mask in range(1 << q):
                            a = defect_c2(m, d, q, k, mask)
                            ck(a == defect_definitional(m, d, q, k, mask),
                               f"A definitional q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            ck(a == zone_form(m, d, q, k, mask),
                               f"A zone q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
    ck(forms == A_FORMS, f"A range: {forms} != {A_FORMS}")
    return forms


def block_B(qmax):
    """Lemma COMP-INV: D(1-p) = D(p), and zero row sums of the form matrix."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, 3):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    for k in range(1, G):
                        M, zero = M_at(q, D0, rho, T, k)
                        ck(zero == 0, f"B constant q={q} D0={D0} rho={rho} T={T} k={k}")
                        for a in range(q):
                            ck(sum(M[a]) == 0,
                               f"B row sum q={q} D0={D0} rho={rho} T={T} k={k} a={a}")
                        val, den = allvals(M, zero, q)
                        ck(len(val) == 1 << q, "B mask coverage")
                        comp = (1 << q) - 1
                        for mask in range(1 << q):
                            ck(val[mask] == val[mask ^ comp],
                               f"B COMP-INV q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                        forms += 1
    ck(forms == B_FORMS, f"B range: {forms} != {B_FORMS}")
    return forms


def block_C(qmax):
    """Theorem CORNER-G: at d = q, k < q, D(G+q)-D(G) = -cut_A, equality
    iff p is k-invariant (both directions)."""
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(0, q):
                for T in (5, 6, 7):
                    M1, z1 = M_at(q, 1, rho, T, k)
                    M2, z2 = M_at(q, 1, rho, T + 1, k)
                    Del = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
                    dz = z2 - z1
                    A = cutA_matrix(q, k)
                    forms += 1
                    for a in range(q):
                        for b in range(q):
                            ck(Del[a][b] == -A[a][b],
                               f"C cut form q={q} rho={rho} k={k} T={T} ({a},{b})")
                    ck(dz == 0, f"C constant q={q} rho={rho} k={k} T={T}")
                    masks = 0
                    for mask in range(1 << q):
                        masks += 1
                        lhs = val_on_mask(Del, dz, mask, q)
                        ck(lhs == -cutA_mask(mask, q, k),
                           f"C identity q={q} rho={rho} k={k} T={T} mask={mask}")
                        ck((lhs == 0) == k_invariant(mask, q, k),
                           f"C equality q={q} rho={rho} k={k} T={T} mask={mask}")
                    ck(masks == 1 << q, "C mask coverage")
    ck(forms == C_FORMS, f"C range: {forms} != {C_FORMS}")
    return forms


def block_D(qmax, d0max):
    """Theorem WINDOW-BASE: (i) the fixed-K family is monotone; (ii) the
    endpoint window at every T* is bounded by its value at T = 5D0+1;
    (iii) the window at 5D0+1 is the base form minus cut_A; (iv) the scanned
    window and base points are nonpositive (COMPUTED part)."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                G0 = 5 * d + rho
                for j in range(0, q):
                    k = 2 * d + j
                    if k >= G0 or k <= 0:
                        continue
                    forms += 1
                    # (iii) window at T = 5D0+1 equals base - cut_A
                    Mw, zw = M_at(q, D0, rho, 5 * D0 + 1, k)
                    Mb, zb = M_at(q, D0, rho, 5 * D0, k)
                    Del = [[Mw[i][j] - Mb[i][j] for j in range(q)] for i in range(q)]
                    dz = zw - zb
                    # (iv-a) the base point is nonpositive (COMPUTED)
                    valb, _ = allvals(Mb, zb, q)
                    ck(max(valb) <= 0, f"D base nonpositive q={q} D0={D0} rho={rho} k={k}")
                    # (iv-b) the window at 5D0+1 is nonpositive (COMPUTED)
                    valw, _ = allvals(Mw, zw, q)
                    ck(max(valw) <= 0, f"D window nonpositive q={q} D0={D0} rho={rho} k={k}")
                    for mask in range(1 << q):
                        ck(val_on_mask(Del, dz, mask, q) == -cutA_mask(mask, q, k),
                           f"D window base-cutA q={q} D0={D0} rho={rho} k={k} mask={mask}")
                    # (i) the fixed-K family is monotone from T* upward
                    K = G0 - k
                    Ts = max(5 * D0, ceil_div(K + 2 * d - rho, q))
                    prev = None
                    for T in range(Ts, Ts + 4):
                        G = q * T + rho
                        kk = G - K
                        if kk < 0 or kk >= G:
                            break
                        M, z = M_at(q, D0, rho, T, kk)
                        if prev is not None:
                            Del = [[M[i][j] - prev[0][i][j] for j in range(q)] for i in range(q)]
                            dz = z - prev[1]
                            for mask in range(1 << q):
                                ck(val_on_mask(Del, dz, mask, q) <= 0,
                                   f"D fixed-K monotone q={q} D0={D0} rho={rho} K={K} T={T} mask={mask}")
                        prev = (M, z)
                    # (ii) every T* window point is bounded by T = 5D0+1 at the same k
                    if Ts > 5 * D0:
                        Gs = q * Ts + rho
                        ks = Gs - K
                        ck(2 * d <= ks < 2 * d + q,
                           f"D T* in window q={q} D0={D0} rho={rho} K={K} ks={ks}")
                        M1, z1 = M_at(q, D0, rho, Ts, ks)
                        M2, z2 = M_at(q, D0, rho, 5 * D0 + 1, ks)
                        Del = [[M1[i][j] - M2[i][j] for j in range(q)] for i in range(q)]
                        dz = z1 - z2
                        for mask in range(1 << q):
                            ck(val_on_mask(Del, dz, mask, q) <= 0,
                               f"D T*-bounded q={q} D0={D0} rho={rho} K={K} Ts={Ts} mask={mask}")
    ck(forms == D_FORMS, f"D range: {forms} != {D_FORMS}")
    return forms


def block_E(qmax, d0max):
    """MONO-ALL in the band k < 2d (COMPUTED)."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1, 5 * D0 + 2):
                    G = q * T + rho
                    for k in range(0, min(2 * d, G)):
                        M1, z1 = M_at(q, D0, rho, T, k)
                        M2, z2 = M_at(q, D0, rho, T + 1, k + q)
                        Del = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
                        dz = z2 - z1
                        forms += 1
                        for mask in range(1 << q):
                            ck(val_on_mask(Del, dz, mask, q) <= 0,
                               f"E band MONO q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
    ck(forms == E_FORMS, f"E range: {forms} != {E_FORMS}")
    return forms


def block_F(qmax, d0max):
    """D-INV (COMPUTED): D(G+q,d+q,k) = D(G,d,k) for 0 <= k <= d."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1, 5 * D0 + 2, 5 * D0 + 3):
                    for k in range(0, d + 1):
                        M1, z1 = M_at(q, D0, rho, T, k)
                        M2, z2 = M_at(q, D0 + 1, rho, T + 1, k)
                        ck(M1 == M2 and z1 == z2,
                           f"F D-INV q={q} D0={D0} rho={rho} T={T} k={k}")
                        forms += 1
    ck(forms == F_FORMS, f"F range: {forms} != {F_FORMS}")
    return forms


def block_G(qmax):
    """BASE-1 (COMPUTED): the base statement at D0 = 1."""
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            d, G, m = base_instance(q, 1, rho)
            for k in range(1, G):
                M, zero = form_matrix(m, d, q, k)
                val, den = allvals(M, zero, q)
                ck(len(val) == 1 << q, "G mask coverage")
                ck(max(val) <= 0, f"G nonpositive q={q} rho={rho} k={k}")
                if not orbit(q, G, k):
                    for mask in range(1 << q):
                        if val[mask] == 0:
                            ck(minperiod(mask, q) < q,
                               f"G kernel q={q} rho={rho} k={k} mask={mask}")
                forms += 1
    ck(forms == G_FORMS, f"G range: {forms} != {G_FORMS}")
    return forms


def block_H(qmax, d0max):
    """Base statement at T = 5D0 (COMPUTED), every k < G0."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            for rho in range(q):
                d, G, m = base_instance(q, D0, rho)
                for k in range(1, G):
                    M, zero = form_matrix(m, d, q, k)
                    val, den = allvals(M, zero, q)
                    ck(len(val) == 1 << q, "H mask coverage")
                    ck(max(val) <= 0, f"H nonpositive q={q} D0={D0} rho={rho} k={k}")
                    if not orbit(q, G, k):
                        for mask in range(1 << q):
                            if val[mask] == 0:
                                ck(minperiod(mask, q) < q,
                                   f"H kernel q={q} D0={D0} rho={rho} k={k} mask={mask}")
                    forms += 1
    ck(forms == H_FORMS, f"H range: {forms} != {H_FORMS}")
    return forms


def block_J(mmax, qmax):
    """E-ID (COMPUTED, x10-o3-rotcls2 Sec. 2.1): for every lag 0 <= s <= G-q,
    D_{s+q} - D_s = sum_{t<G-s-q} e_t e_{t+s+q} - sum_{t<G-s} e_t e_{t+s}
                  + sum_{j<q} Delta_j (e_{s+j} - e_{G-s-q+j})."""
    forms = 0
    for m in range(7, mmax + 1):
        for q in range(2, qmax + 1):
            for D0 in range(1, (m - 1) // q + 1):
                d = q * D0
                G = m - d
                for k in range(0, G):
                    for s in range(0, G - q + 1):
                        for mask in range(1 << q):
                            forms += 1
                            w = [pmask(mask, q, t) for t in range(m)]
                            P = w[:G]
                            v = w[G:m]
                            z = [P[(t + k) % G] for t in range(G)]
                            e = [z[t] - P[t] for t in range(G)]
                            Delta = [pmask(mask, q, j + G % q) - pmask(mask, q, j)
                                     for j in range(q)]
                            b = [v[t] - w[t] for t in range(d)] + e

                            def Dlag(lag):
                                tot = sum(b[j] * (w[(j - lag) % m] + w[(j + lag) % m])
                                          for j in range(m))
                                tot += sum(b[j] * b[j + lag] for j in range(m - lag))
                                return tot

                            lhs = Dlag(s + q) - Dlag(s)
                            rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
                            rhs -= sum(e[t] * e[t + s] for t in range(G - s))
                            rhs += sum(Delta[j % q] * (e[(s + j) % G] - e[(G - s - q + j) % G])
                                       for j in range(q))
                            ck(lhs == rhs,
                               f"J E-ID m={m} q={q} D0={D0} k={k} s={s} mask={mask}")
    ck(forms == J_FORMS, f"J range: {forms} != {J_FORMS}")
    return forms


def block_I():
    """Regressions of the accepted state."""
    checks = 0
    # I1: SLIP-ZERO at rho = 0 (proved): D = -(T-D0) cut_A.
    for q in (2, 3, 4, 5):
        for D0 in (1, 2):
            for T in (5 * D0 + 1, 5 * D0 + 2):
                for k in (1, q - 1, q + 1):
                    M, zero = M_at(q, D0, 0, T, k)
                    A = cutA_matrix(q, k)
                    for i in range(q):
                        for j in range(q):
                            ck(M[i][j] == -(T - D0) * A[i][j], "I1 SLIP-ZERO")
                            checks += 1
    # I2: the pinned m = 19 counterexample of the G-difference identity.
    q, d, k = 3, 3, 14
    G, m = 16, 19
    mask = 2  # p = 010, bit t = p_t
    ck(defect_c2(m, d, q, k, mask) == -8, "I2 D(G)")
    ck(defect_c2(m + q, d, q, k, mask) == -9, "I2 D(G+q)")
    ck(cutA_mask(mask, q, k) == 2, "I2 cut_A")
    ck(defect_c2(m, d, q, k, mask) == defect_definitional(m, d, q, k, mask), "I2 definitional")
    # I3: the band equality witness (repair R-O3B7-6): q=4, D0=1, rho=2,
    # T=5, k=1, p=1100: the step is 0 while K = 21 is not a period.
    q, D0, rho, T, k = 4, 1, 2, 5, 1
    M1, z1 = M_at(q, D0, rho, T, k)
    M2, z2 = M_at(q, D0, rho, T + 1, k + q)
    Del = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
    mask = 3
    ck(val_on_mask(Del, z2 - z1, mask, q) == 0, "I3 band witness zero step")
    ck(not K_invariant(mask, q, q * T + rho - k), "I3 band witness not K-invariant")
    # I4: the window form depends on T (R-O3B7-3): q=2, D0=1, rho=0, p=10,
    # window k = 2d+1 = 5.
    q, D0, rho, mask = 2, 1, 0, 1
    vals = []
    for T in (5, 6, 7):
        M, zero = M_at(q, D0, rho, T, 2 * q * D0 + 1)
        vals.append(val_on_mask(M, zero, mask, q))
    ck(vals == [-8, -10, -12], f"I4 window T-dependence {vals}")
    return checks


# ---------------------------------------------------------------- mutations
MUTATIONS = {
    "lag": "defect lag k -> k+1",
    "cross": "cross-term factor 2 -> 1",
    "cut": "cut_A uses k+1",
    "period": "minperiod forced to q",
    "orbit": "orbit condition inverted",
}


def run_mutations():
    base_blocks = [
        ("A", lambda: block_A(A_Q, A_D0)),
        ("B", lambda: block_B(B_Q)),
        ("C", lambda: block_C(C_Q)),
        ("E", lambda: block_E(E_Q, E_D0)),
        ("G", lambda: block_G(min(G_Q, 8))),
    ]
    caught = 0
    for key in MUTATIONS:
        MUT.clear()
        MUT[key] = True
        hit = False
        for name, fn in base_blocks:
            try:
                fn()
            except AssertionError:
                hit = True
                CHECKS[0] = 0
                break
        if not hit:
            raise AssertionError(f"mutation not caught: {key} ({MUTATIONS[key]})")
        caught += 1
    MUT.clear()
    # range assertions are mutations themselves: a reduced range must fail
    for name, fn in [
        ("A range", lambda: block_A(A_Q - 1, A_D0)),
        ("B range", lambda: block_B(B_Q - 1)),
        ("C range", lambda: block_C(C_Q - 1)),
        ("E range", lambda: block_E(E_Q - 1, E_D0)),
        ("G range", lambda: block_G(min(G_Q, 8) - 1)),
    ]:
        hit = False
        try:
            fn()
        except AssertionError:
            hit = True
            CHECKS[0] = 0
        if not hit:
            raise AssertionError(f"reduced range not caught: {name}")
        caught += 1
    # mask coverage: a mask loop that drops one mask must fail
    old_allvals = allvals

    def short_allvals(M, zero, q):
        val, den = old_allvals(M, zero, q)
        val[-1] = val[-2]
        return val, den

    globals()["allvals"] = short_allvals
    hit = False
    try:
        block_B(3)
    except AssertionError:
        hit = True
        CHECKS[0] = 0
    globals()["allvals"] = old_allvals
    if not hit:
        raise AssertionError("reduced mask coverage not caught")
    caught += 1
    print(f"mutations caught: {caught}/{caught}")
    return caught


# ---------------------------------------------------------------- main
def main(argv):
    if "--mutate" in argv:
        run_mutations()
        print("OK")
        return 0
    a = block_A(A_Q, A_D0)
    b = block_B(B_Q)
    c = block_C(C_Q)
    e = block_D(D_Q, D_D0)
    f = block_E(E_Q, E_D0)
    h = block_F(F_Q, F_D0)
    i = block_G(G_Q)
    j = block_H(H_Q, H_D0)
    eid = block_J(J_M, J_Q)
    block_I()
    print(f"A {a}  B {b}  C {c}  D {e}  E {f}  F {h}  G {i}  H {j}  J {eid}")
    print(f"{CHECKS[0]} checks")
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
