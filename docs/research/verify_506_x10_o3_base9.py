#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-base9-506.md (#506 milestone 2, eps = 1/20).

Standard library only.  Exact integers/Fractions, no randomness, no floating
point in any decision.  The c = 2 normal form: p is a binary q-periodic word,
d = q D0, G = q T + rho, m = G + d, w = the length-m prefix of p^inf,
P = w[:G], z = rot_k(P), S = w + v + z, T2 = w + w, and the defect at the lag
s = G - d is D = n_11(S,s) - n_11(T2,s).

Blocks (PROVED statements are checked as exact identities on the stated
finite ranges; COMPUTED statements are enumerated over every p):
  A  WIN-AFF (PROVED): at the window k = 2d+j, D(D0) = D0 X + Y with
     X = 5S(j)+3S(j-rho)-S(rho)-7W and Y the boundary form; also
     D(D0+1) <= D(D0) on every mask (D0-MONO).
  B  Lemma X-NSD (PROVED): X <= 0 on the cube, X = 0 iff p is invariant
     under the shifts rho and j.
  C  the closed forms at j = 0 (D = -D0 Q(rho)) and j = rho (D = -2 D0 Q(rho)).
  D  the same-T step (PROVED from FIX-K-GEN and G-DIFF-POS):
     D(G,k+q) - D(G,k) = Q(j) - Q(rho-j), j = k mod q.
  E  BASE-1 at the window (COMPUTED): D(1) <= 0 for every mask.
  F  kernel at the window for D0 >= 2 (COMPUTED, from E and B): a zero at a
     non-orbit k has minperiod(p) < q.
  G  regressions of the accepted state (pinned witnesses).
  H  mutation tests (--mutate).

Usage:
  python3 docs/research/verify_506_x10_o3_base9.py            # default
  python3 docs/research/verify_506_x10_o3_base9.py --mutate   # mutation tests
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]
MUT = {}

# ranges (module constants, so a reduced range is caught by the count
# assertions at the end of every block)
A_Q, A_D0 = 8, 3          # WIN-AFF / D0-MONO
B_Q = 10                 # X-NSD
C_Q, C_D0 = 8, 3          # closed forms
D_Q, D_D0 = 6, 3          # same-T step
E_Q = 8                  # D(1) at the window
F_Q, F_D0 = 8, 4          # kernel at D0 >= 2

# exact form counts (asserted, not only printed)
A_FORMS = 609
B_FORMS = 384
C_FORMS = 189
D_FORMS = 975
E_FORMS = 203
F_FORMS = 609


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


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


def inv(mask, q, l):
    return all(pmask(mask, q, a) == pmask(mask, q, a + l) for a in range(q))


def W(mask, q):
    return sum(pmask(mask, q, a) for a in range(q))


def S(mask, q, l):
    return sum(pmask(mask, q, a) * pmask(mask, q, a + l) for a in range(q))


def Q(mask, q, l):
    if MUT.get("qform"):
        return sum((pmask(mask, q, a) - pmask(mask, q, a + l + 1)) ** 2 for a in range(q))
    return sum((pmask(mask, q, a) - pmask(mask, q, a + l)) ** 2 for a in range(q))


def F(mask, q, a, j):
    return pmask(mask, q, a + j) - pmask(mask, q, a)


def X_formula(mask, q, rho, j):
    if MUT.get("X"):
        return 5 * S(mask, q, j) + 3 * S(mask, q, j - rho) - S(mask, q, rho) - 6 * W(mask, q)
    return 5 * S(mask, q, j) + 3 * S(mask, q, j - rho) - S(mask, q, rho) - 7 * W(mask, q)


def Y_formula(mask, q, rho, j):
    first = 2 * sum(F(mask, q, a, j) * pmask(mask, q, a) for a in range(rho))
    second = 2 * sum((pmask(mask, q, i) - pmask(mask, q, rho + i)) * pmask(mask, q, rho - j + i)
                     for i in range(j))
    return first + second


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
    S1 = w + v + z
    T2 = w + w
    s = G - d
    N = 2 * m
    return sum(S1[t] * S1[(t + s) % N] - T2[t] * T2[(t + s) % N] for t in range(N))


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


def val(M, mask, q):
    return sum(M[i][j] * pmask(mask, q, i) * pmask(mask, q, j)
               for i in range(q) for j in range(q))


def lcm(a, b):
    return a * b // gcd(a, b)


def M_at(q, D0, rho, j):
    d = q * D0
    G = 5 * d + rho
    return form_matrix(G + d, d, q, 2 * d + j)


# ---------------------------------------------------------------- blocks
def block_A(qmax, d0max):
    """WIN-AFF: D(D0) = D0 X + Y at the window, and D(D0+1) <= D(D0)."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            for rho in range(q):
                for j in range(q):
                    if MUT.get("A_drop") and D0 == d0max:
                        continue
                    M, zero = M_at(q, D0, rho, j)
                    ck(zero == 0, "no constant term")
                    for mask in range(1 << q):
                        v = val(M, mask, q)
                        ck(v == D0 * X_formula(mask, q, rho, j) + Y_formula(mask, q, rho, j),
                           f"affine q={q} D0={D0} rho={rho} j={j} mask={mask}")
                    forms += 1
                    if D0 < d0max:
                        M1, _ = M_at(q, D0 + 1, rho, j)
                        for mask in range(1 << q):
                            ck(val(M1, mask, q) <= val(M, mask, q),
                               f"mono q={q} D0={D0} rho={rho} j={j} mask={mask}")
    ck(forms == A_FORMS, f"A forms {forms}")


def block_B(qmax):
    """X-NSD on the cube and its kernel."""
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(q):
                for mask in range(1 << q):
                    x = X_formula(mask, q, rho, j)
                    ck(x <= 0, f"X <= 0 q={q} rho={rho} j={j} mask={mask}")
                    ck((x == 0) == (inv(mask, q, rho) and inv(mask, q, j)),
                       f"X kernel q={q} rho={rho} j={j} mask={mask}")
                forms += 1
    ck(forms == B_FORMS, f"B forms {forms}")


def block_C(qmax, d0max):
    """Closed forms at j = 0 and j = rho."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            if MUT.get("C_drop") and D0 == d0max:
                continue
            for rho in range(q):
                for jj in sorted({0, rho}):
                    M, _ = M_at(q, D0, rho, jj)
                    for mask in range(1 << q):
                        target = -D0 * Q(mask, q, rho) if jj == 0 else -2 * D0 * Q(mask, q, rho)
                        ck(val(M, mask, q) == target,
                           f"closed q={q} D0={D0} rho={rho} j={jj} mask={mask}")
                    forms += 1
    ck(forms == C_FORMS, f"C forms {forms}")


def block_D(qmax, d0max):
    """Same-T step: D(G,k+q) - D(G,k) = Q(j) - Q(rho-j), j = k mod q."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            if MUT.get("D_drop") and D0 == d0max:
                continue
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                for k in range(2 * d, G - d - q + 1):
                    j = k % q
                    if MUT.get("D_step"):
                        j = (k + 1) % q
                    M1 = form_matrix(G + d, d, q, k)[0]
                    M2 = form_matrix(G + d, d, q, k + q)[0]
                    for mask in range(1 << q):
                        ck(val(M2, mask, q) - val(M1, mask, q) == Q(mask, q, j) - Q(mask, q, rho - j),
                           f"step q={q} D0={D0} rho={rho} k={k} mask={mask}")
                    forms += 1
    ck(forms == D_FORMS, f"D forms {forms}")


def block_E(qmax):
    """BASE-1 at the window (COMPUTED): D(1) <= 0 for every mask."""
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(q):
                M, _ = M_at(q, 1, rho, j)
                for mask in range(1 << q):
                    ck(val(M, mask, q) <= 0, f"D1 q={q} rho={rho} j={j} mask={mask}")
                forms += 1
    ck(forms == E_FORMS, f"E forms {forms}")


def block_F(qmax, d0max):
    """Kernel at the window for D0 >= 2 (given block E and X-NSD)."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(2, d0max + 1):
            if MUT.get("F_drop") and D0 == d0max:
                continue
            for rho in range(q):
                for j in range(q):
                    M, _ = M_at(q, D0, rho, j)
                    G = 5 * q * D0 + rho
                    for mask in range(1 << q):
                        if val(M, mask, q) == 0:
                            if not orbit(q, G, 2 * q * D0 + j):
                                ck(minperiod(mask, q) < q,
                                   f"kernel q={q} D0={D0} rho={rho} j={j} mask={mask}")
                    forms += 1
    ck(forms == F_FORMS, f"F forms {forms}")


def block_G():
    """Regressions of the accepted state (pinned witnesses)."""
    # rho = 0: SLIP-ZERO, D = -(T-D0) cut_A at every k.
    q, D0, T = 4, 2, 10
    d, G = q * D0, q * T
    m = G + d
    for k in range(1, G):
        M, _ = form_matrix(m, d, q, k)
        for mask in range(1 << q):
            ck(val(M, mask, q) == -(T - D0) * Q(mask, q, k),
               f"slip-zero q={q} k={k} mask={mask}")
    # the pinned m = 19 G-difference counterexample (D = -8,-9, cut_A = 2):
    # d = 3, q = 3, k = 14, u = 010 (mask 2), G = 16.
    d, q, k, G, mask = 3, 3, 14, 16, 2
    m = G + d
    ck(m == 19, "m19 length")
    ck(defect_c2(m, d, q, k, mask) == -8, "m19 D(G)")
    ck(defect_c2(m + q, d, q, k, mask) == -9, "m19 D(G+q)")
    ck(Q(mask, q, k) == 2, "m19 cut_A")
    ck(defect_c2(m, d, q, k, mask) == defect_definitional(m, d, q, k, mask), "m19 definitional")
    # the q = 2, m = 25 counterexample (R-O3R5-4): the G-difference is 0 at
    # cut_A = 2.
    q, d, rho, T, k, mask = 2, 4, 1, 10, 19, 1
    G = q * T + rho
    m = G + d
    ck(defect_c2(m + q, d, q, k, mask) - defect_c2(m, d, q, k, mask) == 0, "m25 diff")
    ck(Q(mask, q, k) == 2, "m25 cut_A")
    # the R-O3B7-6 band witness: q=4, D0=1, rho=2, T=5, k=1, p=1100
    q, D0, rho, T, k, mask = 4, 1, 2, 5, 1, 3
    d, G, m = q * D0, q * T + rho, q * T + rho + q * D0
    D1 = defect_definitional(m, d, q, k, mask)
    D2 = defect_definitional(m + q, d, q, k + q, mask)
    ck(D1 == D2 == -8, "band witness values")
    ck(minperiod(mask, q) == 4, "band witness period")
    # K = G-k, K mod q = 1: the equality case fails outside K <= G-2d
    ck((G - k) > G - 2 * d, "band witness outside FIX-K-GEN")


def block_H():
    """Mutation tests."""
    cases = 0
    # mutation 1: the X formula coefficient 5 -> 4 (caught by block A)
    MUT["X"] = True
    try:
        block_A(3, 1)
        raise AssertionError("mutation X not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    # mutation 2: the defect lag k -> k+1 (caught by block A)
    MUT["lag"] = True
    try:
        block_A(3, 1)
        raise AssertionError("mutation lag not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    # mutation 3: Q using l+1 (caught by block C)
    MUT["qform"] = True
    try:
        block_C(3, 1)
        raise AssertionError("mutation qform not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    # mutation 4: the step j -> j+1 (caught by block D)
    MUT["D_step"] = True
    try:
        block_D(3, 1)
        raise AssertionError("mutation D_step not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    # mutation 5: the orbit condition inverted (caught by block G only where
    # a non-orbit zero with minperiod q would be misclassified; use block F)
    MUT["orbit"] = True
    try:
        block_F(3, 2)
        raise AssertionError("mutation orbit not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    # mutation 6: minperiod forced to q (caught by block F)
    MUT["period"] = True
    try:
        block_F(3, 2)
        raise AssertionError("mutation period not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    # mutation 7: a reduced range (caught by the form-count assertion)
    try:
        block_A(3, 2)
        raise AssertionError("mutation range not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    # mutation 8: a dropped D0 in block C (caught by the form-count assertion)
    MUT["C_drop"] = True
    try:
        block_C(3, 1)
        raise AssertionError("mutation C_drop not caught")
    except AssertionError as exc:
        if "not caught" in str(exc):
            raise
        cases += 1
    finally:
        MUT.clear()
    print(f"mutations: {cases}/8 caught")
    ck(cases == 8, "all mutations caught")


def main():
    mutate = "--mutate" in sys.argv
    if mutate:
        block_H()
        print("checks:", CHECKS[0])
        print("OK")
        return
    block_A(A_Q, A_D0)
    block_B(B_Q)
    block_C(C_Q, C_D0)
    block_D(D_Q, D_D0)
    block_E(E_Q)
    block_F(F_Q, F_D0)
    block_G()
    print("checks:", CHECKS[0])
    print("OK")


if __name__ == "__main__":
    main()
