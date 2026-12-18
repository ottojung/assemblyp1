#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-base10-506.md.

Written from scratch for the audit, with no code shared with the packet
verifier verify_506_x10_o3_base10.py.  Different representation (integer
bitsets, popcount of masked rotations), different primitives, standard
library only, exact integers (Fractions only in the negative-
semidefiniteness block), no randomness, no floating point in any decision.

The c = 2 normal form (imported audited statements, used at their scope):
p is a binary q-periodic word, d = q D0, G = q T + rho, m = G + d,
w = the length-m prefix of p^inf, P = w[:G], v = w[G:m], z = rot_k(P),
S = w + v + z, T2 = w + w, and the defect at lag s = G - d is
D = n_11(S, s) - n_11(T2, s), where n_11 counts ordered pairs at distance s
on the circular word.  The base is T = 5 D0.

Blocks:
  A  Theorem WIN-BASE at the window k = 2d+j (q <= A_Q, D0 <= A_D0, every
     rho, j, every p): the anagram identity, cut(T2) = 4 D0 Q(rho), the
     four-block identity with R3 = 0, the weight chain
     R2 + R4 >= 3 D0 (E_F + E_H) >= 3 D0 Q(rho), D <= -D0 Q(rho), and the
     kernel both ways.
  B  Theorem WIN-BASE-EXT on every k in [2d, 3d+rho] (value and kernel,
     both ways).
  C  The kernel characterisation at the window for a wider q.
  D  Pinned regressions: the closed forms j = 0, j = rho, rho = 0; the
     outside-window sharpness witness; the base9 witnesses.
  E  Consequences and open ranges, definitional: the endpoint window at
     T > 5 D0 (value and kernel), the middle-range chain of MID-CLOSED
     including the descent bookkeeping, and the base statement scan on
     every k in [1, G0) (the ranges [1,2d) and (3d+rho,G0) are OPEN in the
     note; this scan is evidence, not proof).
  F  The bound D <= -D0 Q(rho) at the window on a wider (q, D0) range
     (fast path only; the full battery is block A).
  G  Failed approaches, checked as stated: the form matrix of D(1) at the
     window is negative semidefinite (exact, q <= G_Q), Y is not negative
     semidefinite on the cube, M + L_rho is not negative semidefinite as a
     form (a found case), and D is not rotation invariant.
  H  The arc-multiplicity weights: w_a, w'_a >= 3 D0 for every K in
     [2d, 3d+rho] (the repaired step of the proof), with the O(1) count
     cross-checked against a direct walk, and the note's false upper bound
     lines w_a <= 3D0+2 and w'_a >= 5D0-2 pinned as false.
  I  The base statement at T = 5 D0 on every k in [1, G0) (the ranges
     [1,2d) and (3d+rho,G0) are OPEN in the note), by Gray-code
     enumeration of the doubled form matrix: q <= I_Q, D0 <= I_D0, every
     rho, every p.  The Gray-code walk is cross-checked against the direct
     defect on a small range.  Evidence only, not a proof.

Usage:
  python3 docs/research/verify_506_x10_o3_base10_audit.py
  python3 docs/research/verify_506_x10_o3_base10_audit.py --wide
"""

import sys
from fractions import Fraction
from math import gcd

CHK = [0]


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHK[0] += 1


# ---------------------------------------------------------------- words
def bit(mask, q, t):
    return (mask >> (t % q)) & 1


def periodic(mask, q, length):
    """length-bit word of the q-periodic mask, from index 0."""
    full = mask
    flen = q
    while flen < length:
        take = min(flen, length - flen)
        full |= (full & ((1 << take) - 1)) << flen
        flen += take
    return full & ((1 << length) - 1)


def rot(x, s, n):
    """Circular left shift of the n-bit word x by s."""
    s %= n
    if s == 0:
        return x
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def n11(X, s, N):
    return (X & rot(X, s, N)).bit_count()


def cut(X, s, N):
    return (X ^ rot(X, s, N)).bit_count()


def Q(mask, q, l):
    return (mask ^ rot(mask, l, q)).bit_count()


def minperiod(mask, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(bit(mask, q, t) == bit(mask, q, t % per)
                               for t in range(q)):
            return per
    return q


def gcd3(q, rho, j):
    return gcd(gcd(q, rho), j)


def instance(mask, q, D0, rho, T, k):
    """The c = 2 normal-form words as bitsets (lengths d, G, m)."""
    d = q * D0
    G = q * T + rho
    m = G + d
    w = periodic(mask, q, m)
    P = w & ((1 << G) - 1)
    v = (w >> G) & ((1 << d) - 1)
    z = rot(P, k % G, G)
    S = w | (v << m) | (z << (m + d))
    T2 = w | (w << m)
    return d, G, m, w, S, T2, z


def defect(mask, q, D0, rho, T, k):
    d, G, m, w, S, T2, z = instance(mask, q, D0, rho, T, k)
    s = G - d
    N = 2 * m
    return n11(S, s, N) - n11(T2, s, N)


def pieces(mask, q, D0, rho, T, k):
    """(D, cut_T, cut_S, R2, R3, R4, E_F, E_H, Q(rho)) at the lag s = G-d."""
    d, G, m, w, S, T2, z = instance(mask, q, D0, rho, T, k)
    s = G - d
    N = 2 * m
    cutT = cut(T2, s, N)
    cutS = cut(S, s, N)
    D = n11(S, s, N) - n11(T2, s, N)
    K = G - k
    W0 = w & ((1 << G) - 1)
    Fb = (periodic(mask, q, G + k) >> k) ^ W0
    Hb = (periodic(mask, q, G + k - rho) >> (k - rho)) ^ W0
    lowK = (1 << K) - 1
    e = (Fb & lowK) | (Hb & (((1 << G) - 1) ^ lowK))
    R2 = (e & ((1 << (G - d)) - 1)).bit_count()
    R4 = (e >> d).bit_count()
    R3 = ((z ^ rot(z, s, G)) & ((1 << d) - 1)).bit_count()
    j = k % q
    EF = (mask ^ rot(mask, j, q)).bit_count()
    EH = (mask ^ rot(mask, k - rho, q)).bit_count()
    Qr = Q(mask, q, rho)
    return D, cutT, cutS, R2, R3, R4, EF, EH, Qr


# ------------------------------------------------------------- weights
def count_res(a, q, lo, hi):
    """#{x in [lo,hi) : x = a (mod q)}."""
    if hi <= lo:
        return 0
    first = lo + ((a - lo) % q)
    if first >= hi:
        return 0
    return (hi - first - 1) // q + 1


def weights_fast(q, D0, rho, K):
    """The arc-multiplicity weights w_a, w'_a, counted in closed form."""
    d = q * D0
    G = 5 * d + rho
    wa = []
    wpa = []
    for a in range(q):
        ntot = count_res(a, q, 0, G)
        nt = count_res(a, q, 0, K)
        wa.append(nt + count_res(a, q, d, min(K, G - d)))
        wpa.append((ntot - nt) + count_res(a, q, max(K, d), G - d))
    return wa, wpa


def weights_walk(q, D0, rho, K):
    """The same weights by a direct walk of the c-sequence."""
    d = q * D0
    G = 5 * d + rho
    wa = []
    wpa = []
    for a in range(q):
        low = tot = 0
        x = a
        while x < G:
            c = 2 if d <= x < G - d else 1
            tot += c
            if x < K:
                low += c
            x += q
        wa.append(low)
        wpa.append(tot - low)
    return wa, wpa


# ---------------------------------------------------------------- counts
# every scan block asserts its exact form count, computed by a closed-form
# count written independently of the loops (a reduced loop range fails)

A_Q, A_D0 = 10, 2
B_Q, B_D0 = 9, 2
C_Q, C_D0 = 12, 2
E_Q, E_D0, E_T = 6, 2, 2
EB_Q, EB_D0 = 7, 2
F_Q, F_D0 = 11, 2
G_Q = 8
H_Q, H_D0 = 12, 3
I_Q, I_D0 = 9, 2


def sum_q2(qmax):
    return sum(q * q * (1 << q) for q in range(2, qmax + 1))


def expected_counts():
    A = A_D0 * sum_q2(A_Q)
    B = sum((q * q * B_D0 * (B_D0 + 1) // 2
             + B_D0 * q * (q + 1) // 2) * (1 << q)
            for q in range(2, B_Q + 1))
    C = C_D0 * sum_q2(C_Q)
    E = (E_T + 1) * E_D0 * sum_q2(E_Q)
    EM = E_D0 * (E_T * (E_T + 1) // 2) * sum_q2(E_Q)
    EB = sum((1 << q) * sum(q * (5 * q * D0 - 1) + q * (q - 1) // 2
                            for D0 in range(1, EB_D0 + 1))
             for q in range(2, EB_Q + 1))
    F = F_D0 * sum_q2(F_Q)
    H = sum((q * D0 + rho + 1)
            for q in range(2, H_Q + 1)
            for D0 in range(1, H_D0 + 1)
            for rho in range(q))
    I = sum(q * (5 * q * D0 - 1) + q * (q - 1) // 2
            for q in range(2, I_Q + 1)
            for D0 in range(1, I_D0 + 1))
    return A, B, C, E, EM, EB, F, H, I


A_FORMS, B_FORMS, C_FORMS, E_FORMS, EM_FORMS, EB_FORMS, F_FORMS, H_FORMS, \
    I_FORMS = expected_counts()


# ---------------------------------------------------------------- blocks
def block_A():
    forms = 0
    for q in range(2, A_Q + 1):
        for D0 in range(1, A_D0 + 1):
            for rho in range(q):
                for j in range(q):
                    k = 2 * q * D0 + j
                    for mask in range(1 << q):
                        D, cutT, cutS, R2, R3, R4, EF, EH, Qr = \
                            pieces(mask, q, D0, rho, 5 * D0, k)
                        ck(2 * D == cutT - cutS, "2D = cutT - cutS")
                        ck(cutT == 4 * D0 * Qr, "cutT = 4 D0 Q")
                        ck(cutS == 3 * D0 * Qr + R2 + R3 + R4,
                           "cutS = 3D0Q + R2 + R3 + R4")
                        ck(R3 == 0, "R3 = 0 at the window")
                        ck(R2 + R4 >= 3 * D0 * (EF + EH), "weight chain")
                        ck(EF + EH >= Qr, "E_F + E_H >= Q")
                        ck(D <= -D0 * Qr <= 0, "D <= -D0 Q <= 0")
                        mp = minperiod(mask, q)
                        g = gcd3(q, rho, j)
                        ck(D == 0 or g % mp != 0, "kernel: zero => mp | gcd")
                        ck(g % mp != 0 or D == 0, "kernel: mp | gcd => zero")
                        forms += 1
    ck(forms == A_FORMS, "block A form count %d" % forms)
    return forms


def block_B():
    forms = 0
    for q in range(2, B_Q + 1):
        for D0 in range(1, B_D0 + 1):
            d = q * D0
            for rho in range(q):
                for k in range(2 * d, 3 * d + rho + 1):
                    j = k % q
                    for mask in range(1 << q):
                        D, cutT, cutS, R2, R3, R4, EF, EH, Qr = \
                            pieces(mask, q, D0, rho, 5 * D0, k)
                        ck(R3 == 0, "ext R3 = 0")
                        ck(R2 + R4 >= 3 * D0 * (EF + EH), "ext weight chain")
                        ck(EF + EH >= Qr, "ext E_F+E_H >= Q")
                        ck(D <= -D0 * Qr <= 0, "ext D <= -D0 Q")
                        mp = minperiod(mask, q)
                        g = gcd3(q, rho, j)
                        ck(D == 0 or g % mp != 0, "ext kernel: zero => mp | gcd")
                        ck(g % mp != 0 or D == 0, "ext kernel: mp | gcd => zero")
                        forms += 1
    ck(forms == B_FORMS, "block B form count %d" % forms)
    return forms


def block_C():
    forms = 0
    zeros = 0
    for q in range(2, C_Q + 1):
        for D0 in range(1, C_D0 + 1):
            for rho in range(q):
                for j in range(q):
                    for mask in range(1 << q):
                        D = defect(mask, q, D0, rho, 5 * D0, 2 * q * D0 + j)
                        mp = minperiod(mask, q)
                        g = gcd3(q, rho, j)
                        if D == 0:
                            zeros += 1
                            ck(g % mp == 0, "kernel: minperiod | gcd")
                        if g % mp == 0:
                            ck(D == 0, "kernel converse")
                        forms += 1
    ck(forms == C_FORMS, "block C form count %d" % forms)
    ck(zeros > 0, "block C exercises the kernel")
    return forms


def block_D():
    # closed forms at pinned instances
    for (q, D0, rho, mask) in [(7, 2, 3, 0b1011010), (6, 3, 1, 0b110100),
                              (9, 1, 4, 0b101011010), (5, 1, 2, 0b10110)]:
        ck(defect(mask, q, D0, rho, 5 * D0, 2 * q * D0) == -D0 * Q(mask, q, rho),
           "j = 0 closed form")
        ck(defect(mask, q, D0, rho, 5 * D0, 2 * q * D0 + rho)
           == -2 * D0 * Q(mask, q, rho), "j = rho closed form")
        jj = (2 * q + 5) % q
        ck(defect(mask, q, D0, 0, 5 * D0, 2 * q * D0 + jj)
           == -4 * D0 * Q(mask, q, jj), "rho = 0 closed form")
    # outside-window sharpness witness (note Sec. 6): q = 8, rho = 1, k = 2,
    # alternating p: D = 0 while Q = 8
    mask = 0b10101010
    ck(defect(mask, 8, 1, 1, 5, 2) == 0, "sharpness witness D = 0")
    ck(Q(mask, 8, 1) == 8, "sharpness witness Q = 8")
    # at the same point the weight bound fails: a = 0 has w' = 1 < 3 D0
    wa, wpa = weights_fast(8, 1, 1, 5 * 8 + 1 - 2)
    ck(wpa[0] == 1 and wpa[0] < 3, "sharpness witness weight bound fails")
    # the note's Sec. 4.2 lines are false: w_a <= 3D0+2 at q = 2, D0 = 1,
    # rho = 1, K = 7 (w_0 = 7), and w'_a >= 5D0-2 at q = 2, D0 = 2, rho = 0,
    # K = 11 (w'_0 = 6 < 8); the repaired bounds hold.
    wa, wpa = weights_fast(2, 1, 1, 7)
    ck(wa[0] == 7 and wa[0] > 3 * 1 + 2, "pinned w_a > 3D0+2")
    ck(min(wpa) >= 3, "repaired w'_a >= 3D0 at the pin")
    wa, wpa = weights_fast(2, 2, 0, 11)
    ck(min(wpa) == 6 and min(wpa) < 5 * 2 - 2, "pinned w'_a < 5D0-2")
    ck(min(wpa) >= 3 * 2, "repaired w'_a >= 3D0 at the pin")
    # base9 witnesses (R-O3B9-2)
    ck(defect(0b10, 2, 1, 1, 5, 2 * 2 + 1) == -4, "q=2 rho=1 j=1 p=10 -> -4")
    ck(defect(0b10, 2, 1, 0, 5, 2 * 2 + 1) == -8, "q=2 rho=0 j=1 p=10 -> -8")
    # the O(1) weight count equals the direct walk
    for q in range(2, 7):
        for D0 in range(1, 3):
            for rho in range(q):
                for K in range(2 * q * D0, 3 * q * D0 + rho + 1):
                    ck(weights_fast(q, D0, rho, K) == weights_walk(q, D0, rho, K),
                       "weight count cross-check")
    return 0


def block_E():
    forms = 0
    for q in range(2, E_Q + 1):
        for D0 in range(1, E_D0 + 1):
            d = q * D0
            for rho in range(q):
                for k in range(2 * d, 2 * d + q):
                    for mask in range(1 << q):
                        for T in range(5 * D0, 5 * D0 + E_T + 1):
                            D = defect(mask, q, D0, rho, T, k)
                            Db = defect(mask, q, D0, rho, 5 * D0, k)
                            ck(D <= Db, "endpoint window domination")
                            if D == 0 and k % q != 0 and (q * T + rho - k) % q != 0:
                                ck(minperiod(mask, q) < q,
                                   "endpoint window kernel")
                            forms += 1
    ck(forms == E_FORMS, "block E endpoint form count %d" % forms)

    # middle range: the MID-CLOSED chain, including the descent
    forms = 0
    for q in range(2, E_Q + 1):
        for D0 in range(1, E_D0 + 1):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0 + 1, 5 * D0 + E_T + 1):
                    G = q * T + rho
                    for k in range(4 * d + rho + 1, G - d + 1):
                        K = G - k
                        Ts = max(5 * D0, -(-(K + 2 * d - rho) // q))
                        ks = q * Ts + rho - K
                        if Ts > 5 * D0:
                            ck(2 * d <= ks < 2 * d + q,
                               "descent lands in the window")
                        for mask in range(1 << q):
                            D = defect(mask, q, D0, rho, T, k)
                            if Ts > 5 * D0:
                                Dm = defect(mask, q, D0, rho, Ts, ks)
                                ck(D <= Dm, "fixed-K descent")
                                Dp = defect(mask, q, D0, rho, 5 * D0 + 1, ks)
                                ck(Dm <= Dp, "fixed-k T-difference")
                                ck(Dp <= defect(mask, q, D0, rho, 5 * D0, ks),
                                   "window at the base")
                                ck(D <= 0, "middle value (T* > base)")
                                if D == 0 and k % q != 0 and (G - k) % q != 0:
                                    ck(minperiod(mask, q) < q,
                                       "middle kernel (T* > base)")
                            else:
                                k0 = ks
                                if k0 <= 3 * d + rho:
                                    ck(D <= defect(mask, q, D0, rho, 5 * D0,
                                                   k0), "descent to the base")
                                    ck(defect(mask, q, D0, rho, 5 * D0,
                                              k0) <= 0, "base value (EXT)")
                                    ck(D <= 0, "middle value (base, closed)")
                                    if D == 0 and k % q != 0 and (G - k) % q != 0:
                                        ck(minperiod(mask, q) < q,
                                           "middle kernel (base, closed)")
                            forms += 1
    ck(forms == EM_FORMS, "block E middle form count %d" % forms)

    # the base statement scan on every k in [1,G0): the note's OPEN ranges
    # [1,2d) and (3d+rho,G0) are included; evidence only.
    forms = 0
    for q in range(2, EB_Q + 1):
        for D0 in range(1, EB_D0 + 1):
            for rho in range(q):
                G0 = 5 * q * D0 + rho
                for k in range(1, G0):
                    for mask in range(1 << q):
                        D = defect(mask, q, D0, rho, 5 * D0, k)
                        ck(D <= 0, "base value scan")
                        if D == 0 and k % q != 0 and (G0 - k) % q != 0:
                            ck(minperiod(mask, q) < q, "base kernel scan")
                        forms += 1
    ck(forms == EB_FORMS, "block E base form count %d" % forms)
    return forms


def block_F():
    forms = 0
    for q in range(2, F_Q + 1):
        for D0 in range(1, F_D0 + 1):
            for rho in range(q):
                for j in range(q):
                    k = 2 * q * D0 + j
                    for mask in range(1 << q):
                        D = defect(mask, q, D0, rho, 5 * D0, k)
                        ck(D <= -D0 * Q(mask, q, rho), "wide window bound")
                        forms += 1
    ck(forms == F_FORMS, "block F form count %d" % forms)
    return forms


def block_H():
    forms = 0
    for q in range(2, H_Q + 1):
        for D0 in range(1, H_D0 + 1):
            for rho in range(q):
                for K in range(2 * q * D0, 3 * q * D0 + rho + 1):
                    wa, wpa = weights_fast(q, D0, rho, K)
                    ck(min(wa) >= 3 * D0, "w_a >= 3D0")
                    ck(min(wpa) >= 3 * D0, "w'_a >= 3D0")
                    for a in range(q):
                        ck(wa[a] <= (5 * D0 + 2 if a < rho else 5 * D0),
                           "repaired w_a upper bound")
                    forms += 1
    ck(forms == H_FORMS, "block H form count %d" % forms)
    return forms


# ---------------------------------------------------------------- forms
def is_psd(M):
    """Exact decision of positive semidefiniteness (symmetric, Fractions)."""
    n = len(M)
    A = [row[:] for row in M]
    for i in range(n):
        if A[i][i] < 0:
            return False
        if A[i][i] == 0:
            if any(A[i][l] != 0 for l in range(i + 1, n)):
                return False
            continue
        for l in range(i + 1, n):
            if A[l][i] != 0:
                f = A[l][i] / A[i][i]
                for c in range(i, n):
                    A[l][c] -= f * A[i][c]
    return True


def form_matrix(fn, q):
    """The symmetric matrix of a quadratic form fn on {0,1}^q, from its
    values on the basis vectors and the pairs (polarisation)."""
    ev = [fn(tuple(1 if t == a else 0 for t in range(q))) for a in range(q)]
    M = [[Fraction(0)] * q for _ in range(q)]
    for a in range(q):
        M[a][a] = Fraction(ev[a])
        for b in range(a + 1, q):
            e = [0] * q
            e[a] = e[b] = 1
            val = fn(tuple(e))
            M[a][b] = M[b][a] = Fraction(val - ev[a] - ev[b], 2)
    return M


def Yval(mask, q, rho, j):
    Y = 2 * sum((bit(mask, q, a + j) - bit(mask, q, a)) * bit(mask, q, a)
                for a in range(rho))
    Y += 2 * sum((bit(mask, q, i) - bit(mask, q, rho + i)) * bit(mask, q, rho - j + i)
                 for i in range(j))
    return Y


def block_G():
    cases = 0
    nsd = 0
    ml_nsd = 0
    y_pos = 0
    for q in range(2, G_Q + 1):
        for rho in range(q):
            for j in range(q):
                k = 2 * q + j

                def Dvec(p, q=q, rho=rho, k=k):
                    mask = sum(p[a] << a for a in range(q))
                    return defect(mask, q, 1, rho, 5, k)

                M = form_matrix(Dvec, q)
                cases += 1
                if is_psd([[-x for x in row] for row in M]):
                    nsd += 1
                L = [[Fraction(0)] * q for _ in range(q)]
                for a in range(q):
                    L[a][a] += 2
                    L[a][(a - rho) % q] -= 1
                    L[a][(a + rho) % q] -= 1
                S = [[M[a][b] + L[a][b] for b in range(q)] for a in range(q)]
                if is_psd([[-x for x in row] for row in S]):
                    ml_nsd += 1
                if max(Yval(mask, q, rho, j) for mask in range(1 << q)) > 0:
                    y_pos += 1
    ck(nsd == cases, "D(1) form matrix NSD (%d/%d)" % (nsd, cases))
    ck(y_pos > 0, "Y takes a positive value on the cube")
    ck(ml_nsd < cases, "M + L_rho not NSD in some case (%d/%d)"
       % (ml_nsd, cases))

    # D is not rotation invariant: pinned counterexample q = 3, D0 = 1,
    # rho = 1, j = 2, p = 001 (D = -9) against its rotation 010 (D = -7)
    q, D0, rho, j = 3, 1, 1, 2
    k = 2 * q * D0 + j
    p = 0b001
    r = rot(p, 1, q)
    ck(defect(p, q, D0, rho, 5 * D0, k) == -9, "rotation witness D")
    ck(defect(r, q, D0, rho, 5 * D0, k) == -7, "rotation witness D rotated")
    ck(defect(p, q, D0, rho, 5 * D0, k) != defect(r, q, D0, rho, 5 * D0, k),
       "D is not rotation invariant")
    return cases


def doubled_matrix(q, D0, rho, k):
    """M2 = 2M for the quadratic form D(p) = p^T M p at the base."""
    def f(p):
        mask = sum(p[a] << a for a in range(q))
        return defect(mask, q, D0, rho, 5 * D0, k)
    ev = [f([1 if t == a else 0 for t in range(q)]) for a in range(q)]
    M = [[0] * q for _ in range(q)]
    for a in range(q):
        M[a][a] = 2 * ev[a]
        for b in range(a + 1, q):
            e = [0] * q
            e[a] = e[b] = 1
            val = f(e)
            M[a][b] = M[b][a] = val - ev[a] - ev[b]
    return M


def gray_scan(q, D0, rho, k, M):
    """(min D, max D, bad zeros) over every mask, Gray-code walk of 2D."""
    p = [0] * q
    Mp = [0] * q
    D2 = 0
    bad = 0
    dmin = dmax = 0
    for step in range(1 << q):
        if step:
            a = (step & -step).bit_length() - 1
            if p[a]:
                p[a] = 0
                D2 -= M[a][a] + 2 * (Mp[a] - M[a][a])
                for b in range(q):
                    Mp[b] -= M[b][a]
            else:
                p[a] = 1
                D2 += M[a][a] + 2 * Mp[a]
                for b in range(q):
                    Mp[b] += M[b][a]
        ck(D2 % 2 == 0, "doubled form is even")
        D = D2 // 2
        dmin = min(dmin, D)
        dmax = max(dmax, D)
        if D == 0:
            mask = sum(p[a] << a for a in range(q))
            if k % q != 0 and (5 * q * D0 + rho - k) % q != 0:
                ck(minperiod(mask, q) < q, "gray base kernel")
            bad += 1
    return dmin, dmax, bad


def block_I():
    # the Gray-code walk reproduces the direct defect on a small range
    for q in range(2, 6):
        for D0 in (1, 2):
            for rho in range(q):
                for k in (1, 2 * q * D0, 3 * q * D0 + rho, 5 * q * D0 - 1):
                    if k < 1:
                        continue
                    M = doubled_matrix(q, D0, rho, k)
                    dmin, dmax, bad = gray_scan(q, D0, rho, k, M)
                    vals = [defect(mask, q, D0, rho, 5 * D0, k)
                            for mask in range(1 << q)]
                    ck(min(vals) == dmin and max(vals) == dmax,
                       "gray walk matches the direct defect")
    forms = 0
    zeros = 0
    for q in range(2, I_Q + 1):
        for D0 in range(1, I_D0 + 1):
            for rho in range(q):
                for k in range(1, 5 * q * D0 + rho):
                    M = doubled_matrix(q, D0, rho, k)
                    dmin, dmax, bad = gray_scan(q, D0, rho, k, M)
                    ck(dmax <= 0, "base value on [1,G0) by Gray code")
                    zeros += bad
                    forms += 1
    ck(forms == I_FORMS, "block I form count %d" % forms)
    ck(zeros > 0, "block I exercises the base kernel")
    return forms


def run():
    CHK[0] = 0
    a = block_A()
    b = block_B()
    c = block_C()
    block_D()
    e = block_E()
    f = block_F()
    h = block_H()
    i = block_I()
    g = block_G()
    return a, b, c, e, f, h, i, g


def widen():
    global A_Q, A_D0, B_Q, B_D0, C_Q, C_D0, E_Q, E_D0, E_T, EB_Q, EB_D0
    global F_Q, F_D0, G_Q, H_Q, H_D0, I_Q, I_D0
    global A_FORMS, B_FORMS, C_FORMS, E_FORMS, EM_FORMS, EB_FORMS, F_FORMS
    global H_FORMS, I_FORMS
    A_Q, A_D0 = 11, 2
    B_Q, B_D0 = 10, 2
    C_Q, C_D0 = 13, 3
    E_Q, E_D0, E_T = 7, 2, 2
    EB_Q, EB_D0 = 8, 2
    F_Q, F_D0 = 12, 2
    G_Q = 10
    H_Q, H_D0 = 14, 4
    I_Q, I_D0 = 11, 2
    (A_FORMS, B_FORMS, C_FORMS, E_FORMS, EM_FORMS, EB_FORMS, F_FORMS,
     H_FORMS, I_FORMS) = expected_counts()


def main():
    if "--wide" in sys.argv:
        widen()
    a, b, c, e, f, h, i, g = run()
    print("forms: A=%d B=%d C=%d E=%d F=%d H=%d I=%d G=%d"
          % (a, b, c, e, f, h, i, g))
    print("checks:", CHK[0])
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
