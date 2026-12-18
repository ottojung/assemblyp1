#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-base10-506.md (#506 milestone 2, eps = 1/20).

Standard library only.  Exact integers, no randomness, no floating point in
any decision.  The c = 2 normal form: p is a binary q-periodic word,
d = q D0, G = q T + rho, m = G + d, w = the length-m prefix of p^inf,
P = w[:G], z = rot_k(P), v = w[G:m], S = w + v + z, T2 = w + w, and the
defect at the lag s = G - d is D = n_11(S,s) - n_11(T2,s).

Blocks (PROVED statements are checked as exact identities on the stated
finite ranges; the scans are complete for their ranges, not proofs):
  A  Theorem WIN-BASE (PROVED): at the window k = 2d+j, every D0 >= 1,
     every rho, j and every binary q-periodic p:
       D <= -D0 Q(rho) <= 0,  D = 0 iff minperiod(p) | gcd(q,rho,j),
     via the cut decomposition
       cut(T2,s) = 4 D0 Q(rho),
       cut(S,s) = 3 D0 Q(rho) + R2 + R3 + R4,  R3 = 0,
       R2 + R4 >= 3 D0 (E_F + E_H) >= 3 D0 Q(rho),
     and the definitional defect equals the audited form X + Y.
  B  Theorem WIN-BASE-EXT (PROVED): the same bound and kernel for every
     k in [2d, 3d+rho] (beyond the window).
  C  the kernel characterisation D = 0 iff minperiod(p) | gcd(q,rho,j)
     (a wider range, definitional).
  D  sharpness and regressions: the closed forms j = 0, j = rho, rho = 0;
     the failure of D <= -D0 Q outside the window; pinned earlier witnesses.
  F  the bound D <= -D0 Q(rho) at the window on a wider (q, D0) range
     (the fast form only; the full battery is Block A).
  E  mutation tests (--mutate).

Usage:
  python3 docs/research/verify_506_x10_o3_base10.py            # default
  python3 docs/research/verify_506_x10_o3_base10.py --mutate   # mutation tests
"""

import sys
from math import gcd

CHECKS = [0]
MUT = {}

# ranges (module constants; every block asserts its exact form count, so a
# reduced range fails the run)
A_Q, A_D0 = 8, 2          # cut blocks and Theorem WIN-BASE at the window
B_Q, B_D0 = 7, 2          # Theorem WIN-BASE-EXT on [2d, 3d+rho]
C_Q, C_D0 = 10, 2         # kernel characterisation (definitional)
F_Q, F_D0 = 9, 3          # A extended one q/D0 by the fast form only

A_FORMS = 52208
B_FORMS = 40416
C_FORMS = 339952
F_FORMS = 0  # filled at import time below the helpers; asserted in the block


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- words
def pbit(mask, q, t):
    return (mask >> (t % q)) & 1


def Qmask(mask, q, l):
    if MUT.get("Qshift"):
        l += 1
    return sum((pbit(mask, q, a) - pbit(mask, q, a + l)) ** 2 for a in range(q))


def minperiod(mask, q):
    if MUT.get("period"):
        return q
    for per in range(1, q + 1):
        if q % per == 0 and all(pbit(mask, q, t) == pbit(mask, q, t % per) for t in range(q)):
            return per
    return q


def cut(word, s):
    if MUT.get("cutlag"):
        s += 1
    n = len(word)
    return sum(abs(word[t] - word[(t + s) % n]) for t in range(n))


def words(mask, q, D0, rho, j, k_override=None):
    """Return (p, S, T2, G, m, k, s, K) for the c = 2 normal form."""
    d = q * D0
    G = 5 * d + rho
    m = G + d
    k = 2 * d + j if k_override is None else k_override
    if MUT.get("lag"):
        k += 1
    s = G - d
    K = G - k
    if MUT.get("threshold"):
        K += 1
    p = [pbit(mask, q, x) for x in range(m)]
    P = p[:G]
    v = p[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = p[:m] + v + z
    T2 = p[:m] + p[:m]
    return p, S, T2, G, m, k, s, K, z


def n11(word, s):
    n = len(word)
    return sum(word[t] * word[(t + s) % n] for t in range(n))


def Ddef(mask, q, D0, rho, j, k_override=None):
    p, S, T2, G, m, k, s, K, z = words(mask, q, D0, rho, j, k_override)
    return n11(S, s) - n11(T2, s)


def Xval(mask, q, rho, j):
    W = sum(pbit(mask, q, a) for a in range(q))
    return 5 * sum(pbit(mask, q, a) * pbit(mask, q, a + j) for a in range(q)) \
        + 3 * sum(pbit(mask, q, a) * pbit(mask, q, a + j - rho) for a in range(q)) \
        - sum(pbit(mask, q, a) * pbit(mask, q, a + rho) for a in range(q)) - 7 * W


def Yval(mask, q, rho, j):
    Y = 2 * sum((pbit(mask, q, a + j) - pbit(mask, q, a)) * pbit(mask, q, a) for a in range(rho))
    Y += 2 * sum((pbit(mask, q, i) - pbit(mask, q, rho + i)) * pbit(mask, q, rho - j + i) for i in range(j))
    return Y


def gcd3(q, rho, j):
    if MUT.get("gcd"):
        return gcd(q, rho)
    return gcd(gcd(q, rho), j)


# ---------------------------------------------------------------- blocks
def block_A():
    forms = 0
    for q in range(2, A_Q + 1):
        for D0 in range(1, A_D0 + 1):
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                for j in range(q):
                    k = 2 * d + j
                    for mask in range(1 << q):
                        p, S, T2, G2, m, k2, s, K, z = words(mask, q, D0, rho, j)
                        D = n11(S, s) - n11(T2, s)
                        ck(D == (cut(T2, s) - cut(S, s)) // 2, "D = (cutT-cutS)/2")
                        ck(cut(T2, s) == 4 * D0 * Qmask(mask, q, rho), "cutT = 4D0 Q")
                        # e at x is F(x) for x < K and H(x) for x >= K (q-periodic factors)
                        e = []
                        for x in range(G):
                            if x < K:
                                e.append(pbit(mask, q, x + k) - pbit(mask, q, x))
                            else:
                                e.append(pbit(mask, q, x + k - rho) - pbit(mask, q, x))
                        R2 = sum(abs(e[x]) for x in range(G - d))
                        R3 = sum(abs(z[x] - z[(x + s) % G]) for x in range(d))
                        R4 = sum(abs(e[x]) for x in range(d, G))
                        blocksum = 3 * D0 * Qmask(mask, q, rho) + R2 + R3 + R4
                        if MUT.get("blockcoef"):
                            blocksum += 2
                        ck(cut(S, s) == blocksum, "cutS blocks")
                        ck(R3 == 0, "R3 = 0 at the window")
                        EF = sum(abs(pbit(mask, q, a + j) - pbit(mask, q, a)) for a in range(q))
                        EH = sum(abs(pbit(mask, q, a + j - rho) - pbit(mask, q, a)) for a in range(q))
                        need = 3 * D0 * (EF + EH)
                        if MUT.get("coef"):
                            need += 1
                        ck(R2 + R4 >= need, "R2+R4 >= 3D0(E_F+E_H)")
                        need2 = Qmask(mask, q, rho)
                        if MUT.get("sum"):
                            need2 += 1
                        ck(EF + EH >= need2, "E_F+E_H >= Q")
                        bound = -D0 * Qmask(mask, q, rho)
                        if MUT.get("bound"):
                            bound += 1
                        ck(D <= bound, "D <= -D0 Q")
                        ck(D == D0 * Xval(mask, q, rho, j) + Yval(mask, q, rho, j), "D = D0 X + Y")
                        forms += 1
    ck(forms == A_FORMS, "block A form count %d" % forms)
    return forms


def block_B():
    forms = 0
    for q in range(2, B_Q + 1):
        for D0 in range(1, B_D0 + 1):
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                for k in range(2 * d, 3 * d + rho + 1):
                    j = k % q
                    for mask in range(1 << q):
                        p, S, T2, G2, m, k2, s, K, z = words(mask, q, D0, rho, j, k_override=k)
                        D = n11(S, s) - n11(T2, s)
                        e = []
                        for x in range(G):
                            if x < K:
                                e.append(pbit(mask, q, x + k) - pbit(mask, q, x))
                            else:
                                e.append(pbit(mask, q, x + k - rho) - pbit(mask, q, x))
                        R2 = sum(abs(e[x]) for x in range(G - d))
                        R3 = sum(abs(z[x] - z[(x + s) % G]) for x in range(d))
                        R4 = sum(abs(e[x]) for x in range(d, G))
                        ck(R3 == 0, "R3 = 0 on the extended range")
                        EF = sum(abs(pbit(mask, q, a + j) - pbit(mask, q, a)) for a in range(q))
                        EH = sum(abs(pbit(mask, q, a + j - rho) - pbit(mask, q, a)) for a in range(q))
                        ck(R2 + R4 >= 3 * D0 * (EF + EH), "extended weight chain")
                        ck(D <= -D0 * Qmask(mask, q, rho), "extended D <= -D0 Q")
                        if D == 0:
                            ck(gcd3(q, rho, j) % minperiod(mask, q) == 0, "extended kernel")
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
                        D = Ddef(mask, q, D0, rho, j)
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
    # closed forms at the boundary values of j (pinned exact values)
    for (q, D0, rho, mask) in [(7, 2, 3, 0b1011010), (6, 3, 1, 0b110100), (9, 1, 4, 0b101011010)]:
        d = q * D0
        ck(Ddef(mask, q, D0, rho, 0) == -D0 * Qmask(mask, q, rho), "j = 0 closed form")
        ck(Ddef(mask, q, D0, rho, rho) == -2 * D0 * Qmask(mask, q, rho), "j = rho closed form")
        ck(Ddef(mask, q, D0, 0, (2 * q + 5) % q) == -4 * D0 * Qmask(mask, q, (2 * q + 5) % q), "rho = 0 closed form")
    # the stronger bound is window-specific: q = 8, rho = 1, D0 = 1, k = 2,
    # p = alternating: D = 0 while Q(rho) = 8.
    mask = 0b10101010
    D = Ddef(mask, 8, 1, 1, 2 % 8, k_override=2)
    ck(D == 0, "outside-window witness value")
    ck(Qmask(mask, 8, 1) == 8, "outside-window witness Q")
    # earlier pinned witness (base9, R-O3B9-2 / failed rho-monotonicity)
    ck(Ddef(0b10, 2, 1, 1, 1) == -4, "q = 2, rho = 1, j = 1, p = 10 -> -4")
    ck(Ddef(0b10, 2, 1, 0, 1) == -8, "q = 2, rho = 0, j = 1, p = 10 -> -8")
    return 0


def block_F():
    forms = 0
    for q in range(2, F_Q + 1):
        for D0 in range(1, F_D0 + 1):
            for rho in range(q):
                for j in range(q):
                    for mask in range(1 << q):
                        D = Ddef(mask, q, D0, rho, j)
                        ck(D <= -D0 * Qmask(mask, q, rho), "fast scan D <= -D0 Q")
                        forms += 1
    ck(forms == F_FORMS, "block F form count %d" % forms)
    return forms


def total_forms():
    return sum(q * q * (1 << q) for q in range(2, F_Q + 1)) * F_D0


F_FORMS = total_forms()


def run():
    CHECKS[0] = 0
    a = block_A()
    b = block_B()
    c = block_C()
    block_D()
    f = block_F()
    return a, b, c, f


MUTATIONS = [
    ("lag", "defect lag k -> k+1"),
    ("cutlag", "cut lag s -> s+1"),
    ("threshold", "slip threshold K -> K+1"),
    ("coef", "weight chain weakened by 1"),
    ("sum", "E_F+E_H >= Q weakened by 1"),
    ("blockcoef", "cutS block coefficient off by 2"),
    ("Qshift", "Q using l+1"),
    ("gcd", "gcd(q,rho,j) -> gcd(q,rho)"),
    ("period", "minperiod forced to q"),
]


def main():
    mutate = "--mutate" in sys.argv
    run()
    checks = CHECKS[0]
    if mutate:
        caught = 0
        for key, label in MUTATIONS:
            MUT.clear()
            MUT[key] = True
            try:
                run()
            except AssertionError:
                caught += 1
            else:
                print("MUTATION NOT CAUGHT:", key, label)
        MUT.clear()
        print("mutations caught: %d/%d" % (caught, len(MUTATIONS)))
        print("checks:", checks)
        return 0 if caught == len(MUTATIONS) else 1
    print("checks:", checks)
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
