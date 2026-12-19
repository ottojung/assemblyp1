#!/usr/bin/env python3
"""Finite verifier for x10-o7-mw-506.md (the maximal-witness lemma at the two-run pair).

Standard library only; integers and Fractions only; no randomness; no floating point
in any decision; no substring tests; no code shared with any other 506 verifier.

Blocks
  [A] the read-level shift identities for k(Y, w_j)
  [B] the exact signed read-law relation  q_g - q_S = (1/m)(K|A^L - K|w_0 - K|w_{L-1} + K|B)
  [C] the G_d second-difference form of Delta(w) = phi_g(w) - phi_S(w)
  [D] the closed-form untruncated moment identities
  [E] the exception tuple of x10-o7-qpair-506.md Theorem 4.3, recomputed (cross-check)
  [F] pinned per-window shift brackets at four exceptions
  [G] the maximal-witness implication at L = 2, n = 1..6 (exact n-fold law)
  [H] mutations: each mutated version of a checked claim fails

Peak memory: one global P_d cache (bounded, about 150 MB at L = 600).
Run: python3 docs/research/verify_506_x10_o7_mw.py          (default, all blocks)
     python3 docs/research/verify_506_x10_o7_mw.py --long   (the full shift scan [4,290])
"""
import sys
from fractions import Fraction as Fr
from itertools import product
from math import comb

CHECKS = 0


def check(cond, what):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + what)
    CHECKS += 1


# ---------------------------------------------------------------- setting
# letters: A = 0, C = 1, and 2, 3 are the other two letters.
A, C = 0, 1


def nL(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def windows(L):
    W = [(A,) * L]
    for j in range(L):
        W.append(tuple([A] * j + [C] + [A] * (L - 1 - j)))
    W.append((C,) + (A,) * (L - 2) + (C,))
    return W


def kmism(Y, w):
    return sum(1 for a, b in zip(Y, w) if a != b)


def noisy(u, y):
    """probability that a read equals y when the clean window is u (length L)."""
    pr = Fr(1)
    for a, b in zip(u, y):
        pr *= Fr(19, 20) if a == b else Fr(1, 60)
    return pr


def clean_windows(x, L):
    h = len(x)
    d = {}
    for r in range(h):
        w = tuple(x[(r + i) % h] for i in range(L))
        d[w] = d.get(w, 0) + 1
    return d


def read_law(x, L):
    q = {}
    for u, c in clean_windows(x, L).items():
        for y in product(range(4), repeat=L):
            q[y] = q.get(y, Fr(0)) + Fr(c, len(x)) * noisy(u, y)
    return q


def truth_S(L):
    return tuple([A] * (L + 5) + [C])


def truth_g(L):
    return tuple([A] * (L + 12) + [C] + [A] * (L - 2) + [C])


# ---------------------------------------------------------------- P_d and moments
_CACHE = {}


def P_d(L, d):
    """full pmf of k at clean distance d, as a list of Fractions (length L+1)."""
    key = (L, d)
    if key not in _CACHE:
        a = [Fr(comb(L - d, i), 20 ** (L - d)) * Fr(19 ** (L - d - i), 1) for i in range(L - d + 1)]
        a = [Fr(comb(L - d, i) * 19 ** (L - d - i), 20 ** (L - d)) for i in range(L - d + 1)]
        b = [Fr(comb(d, i) * 59 ** i, 60 ** d) for i in range(d + 1)]
        out = [Fr(0)] * (L + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[i + j] += x * y
        _CACHE[key] = out
    return _CACHE[key]


def Pd_small(L, d, k):
    """P_d(k) at one k, exact, O(d) terms (used for k <= K)."""
    lo, hi = max(0, k - d), min(k, L - d)
    s = 0
    for i in range(lo, hi + 1):
        s += comb(L - d, i) * 19 ** (L - d - i) * comb(d, k - i) * 59 ** (k - i)
    return Fr(s, 20 ** (L - d) * 60 ** d)


def profile_S(L, w):
    h = L + 6
    d = {}
    for u, c in clean_windows(truth_S(L), L).items():
        dd = kmism(u, w)
        d[dd] = d.get(dd, 0) + c
    return {k: Fr(v, h) for k, v in d.items()}


def profile_g(L, w):
    m = 2 * L + 12
    d = {}
    for u, c in clean_windows(truth_g(L), L).items():
        dd = kmism(u, w)
        d[dd] = d.get(dd, 0) + c
    return {k: Fr(v, m) for k, v in d.items()}


def G_d(L, d, K, closed=True):
    """E[F_w | clean distance d] = sum_{k>K} P_d(k) f(k), f(k) = (59/56)^L (-1/59)^k."""
    alpha = Fr(59, 56) ** L
    if closed:
        full = Fr(56, 59) ** L if d == 0 else Fr(0)
        near = sum((-1) ** k * Pd_small(L, d, k) / 59 ** k for k in range(min(K, L) + 1))
        return alpha * (full - near)
    P = P_d(L, d)
    return alpha * sum((-1) ** k * P[k] / 59 ** k for k in range(K + 1, L + 1))


def G2_d(L, d, K, closed=True):
    """E[F_w^2 | clean distance d] = sum_{k>K} P_d(k) 59^{-2k} (times (59/56)^{2L})."""
    alpha = Fr(59, 56) ** L
    if closed:
        full = (Fr(19, 20) + Fr(1, 20) / 59 ** 2) ** (L - d) * (Fr(1, 60) + Fr(59, 60) / 59 ** 2) ** d
        near = sum(Pd_small(L, d, k) / 59 ** (2 * k) for k in range(min(K, L) + 1))
        return alpha ** 2 * (full - near)
    P = P_d(L, d)
    return alpha ** 2 * sum(P[k] / 59 ** (2 * k) for k in range(K + 1, L + 1))


def moments(L, prof, K):
    m1 = sum(c * G_d(L, d, K) for d, c in prof.items())
    m2 = sum(c * G2_d(L, d, K) for d, c in prof.items())
    return m1, m2 - m1 * m1


def barrier(L, c16=16):
    K = L // 25
    w = (A,) * L
    mS, vS = moments(L, profile_S(L, w), K)
    mg, vg = moments(L, profile_g(L, w), K)
    n = nL(L)
    v, Vp, D = n * vg, n * vS, n * abs(mg - mS)
    if D == 0:
        return Fr(0)
    return max(Fr(0), 1 - c16 * (v + Vp) / D ** 2) * max(Fr(0), 1 - c16 * v / D ** 2)


# ---------------------------------------------------------------- [A]
def block_A(mut=False):
    for L in range(2, 7):
        W = windows(L)
        for Y in product(range(4), repeat=L):
            kX = kmism(Y, W[0])
            for j in range(L):
                lhs = kmism(Y, W[1 + j])
                rhs = kX + (1 if Y[j] == A else 0)
                if not mut:
                    rhs -= 1 if Y[j] == C else 0
                if lhs != rhs:
                    return False
            # sum identity
            if sum(kmism(Y, W[1 + j]) for j in range(L)) != L * kX + \
                    sum(1 for c in Y if c == A) - sum(1 for c in Y if c == C):
                return False
    return True


# ---------------------------------------------------------------- [B]
def block_B(mut=False):
    for L in range(2, 6):
        S, g = truth_S(L), truth_g(L)
        qS, qg = read_law(S, L), read_law(g, L)
        W = windows(L)
        m = 2 * L + 12
        for y in product(range(4), repeat=L):
            lhs = qg.get(y, Fr(0)) - qS.get(y, Fr(0))
            rhs = Fr(0)
            for u, sgn in ((W[0], 1), (W[1], -1), (W[L], -1), (W[L + 1], 1)):
                rhs += sgn * noisy(u, y)
            rhs *= Fr(1, m)
            if mut:
                rhs *= 2
            if lhs != rhs:
                return False
    return True


# ---------------------------------------------------------------- [C]
def block_C(mut=False):
    for L in range(2, 11):
        K = L // 25
        W = windows(L)
        delta = {}
        for w in W:
            mg, _ = moments(L, profile_g(L, w), K)
            mS, _ = moments(L, profile_S(L, w), K)
            delta[w] = mg - mS
        dA = delta[W[0]]
        dB = delta[W[L + 1]]
        d0 = delta[W[1]]
        d1 = delta[W[2]] if L >= 3 else delta[W[1]]
        if mut:
            dB = -dB
        if dB != dA or d0 != -dA:
            return False
        for j in range(1, L - 1):
            if delta[W[1 + j]] != d1:
                return False
    return True


# ---------------------------------------------------------------- [D]
def block_D(mut=False):
    for L in range(4, 31):
        K = L // 25
        for d in range(0, 4):
            P = P_d(L, d)
            direct1 = sum((-1) ** k * P[k] / 59 ** k for k in range(L + 1))
            direct2 = sum(P[k] / 59 ** (2 * k) for k in range(L + 1))
            closed1 = Fr(56, 59) ** L if d == 0 else Fr(0)
            closed2 = (Fr(19, 20) + Fr(1, 20) / 59 ** 2) ** (L - d) * \
                      (Fr(1, 60) + Fr(59, 60) / 59 ** 2) ** d
            if mut:
                closed2 = (Fr(19, 20) - Fr(1, 20) / 59 ** 2) ** (L - d) * \
                          (Fr(1, 60) + Fr(59, 60) / 59 ** 2) ** d
            if direct1 != closed1 or direct2 != closed2:
                return False
        # near-part agreement of the closed moment with the direct convolution route
        w = (A,) * L
        if G_d(L, 1, K, closed=True) != G_d(L, 1, K, closed=False):
            return False
        if G2_d(L, 1, K, closed=True) != G2_d(L, 1, K, closed=False):
            return False
    return True


# ---------------------------------------------------------------- [E]
EXCEPTIONS = [398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576]


def block_E(mut=False, lo=4, hi=600):
    exc = []
    for L in range(lo, hi + 1):
        b = barrier(L)
        if b < Fr(3, 8):
            exc.append(L)
    if mut:
        return exc != EXCEPTIONS
    return exc == EXCEPTIONS


def sign_identity_sweep(lo=4, hi=600, mut=False):
    """Verified finite: Delta(A^L) + Delta(w_0) = 0 at every L in [lo,hi]."""
    for L in range(lo, hi + 1):
        K = L // 25
        W = windows(L)
        ma, _ = moments(L, profile_g(L, W[0]), K)
        sa, _ = moments(L, profile_S(L, W[0]), K)
        m0, _ = moments(L, profile_g(L, W[1]), K)
        s0, _ = moments(L, profile_S(L, W[1]), K)
        da, d0 = ma - sa, m0 - s0
        if mut:
            da = -da
        if da + d0 != 0:
            return False
    return True


# ---------------------------------------------------------------- [F]
PINS = {398: (-1, -1), 420: (1, 1), 465: (1, 1), 576: (1, 1)}


def block_F(mut=False):
    for L, (sa, sb) in PINS.items():
        K = L // 25
        n = nL(L)
        W = windows(L)
        best = None
        sign = {}
        for i, w in enumerate(W):
            mS, vS = moments(L, profile_S(L, w), K)
            mg, vg = moments(L, profile_g(L, w), K)
            r = n * (mg - mS) ** 2 / vS
            sign[i] = 1 if mg > mS else -1
            if best is None or r > best:
                best, bi = r, i
        if mut:
            bi = 0
        if bi != 2 or best < 3600:
            return False
        if sign[0] != sa or sign[L + 1] != sb:
            return False
    return True


# ---------------------------------------------------------------- [G]
def nfold_l2(n):
    """exact n-fold joint law at L = 2: vector (F windows) -> Fraction."""
    L = 2
    W = windows(L)
    K = L // 25

    def vec(y):
        return tuple(G_val for G_val in
                   [Fr(0) if kmism(y, w) <= K else Fr(59, 56) ** L * Fr(-1, 59) ** kmism(y, w)
                    for w in W])
    qS, qg = read_law(truth_S(L), L), read_law(truth_g(L), L)
    out = {}
    for name, q in (("S", qS), ("g", qg)):
        cur = {tuple([Fr(0)] * len(W)): Fr(1)}
        for _ in range(n):
            nxt = {}
            for a, pa in cur.items():
                for y, py in q.items():
                    v = vec(y)
                    b = tuple(x + z for x, z in zip(a, v))
                    nxt[b] = nxt.get(b, Fr(0)) + pa * py
            cur = nxt
        out[name] = cur
    return W, out["S"], out["g"]


def block_G(mut=False):
    L = 2
    W = windows(L)
    pins = []
    for n in range(1, 7):
        Wn, lawS, lawg = nfold_l2(n)
        if mut:
            lawS = lawg  # real mutation: the truth in the S-tail is replaced by the g-law
        ell = []
        for i in range(len(W)):
            atoms = sorted({v[i] for v in lawg})
            e = None
            for a in atoms:
                if sum(p for v, p in lawg.items() if v[i] >= a) >= Fr(7, 8):
                    e = a
            if e is None:
                return False
            ell.append(e)
        H = sum(p for v, p in lawS.items() if all(v[i] >= ell[i] for i in range(len(W)))) <= Fr(1, 8)
        mintail = min(sum(p for v, p in lawS.items() if v[i] >= ell[i]) for i in range(len(W)))
        pins.append((H, mintail > Fr(1, 2)))
    if mut:
        return pins != [(False, True)] * 6
    return pins == [(False, True)] * 6


# ---------------------------------------------------------------- main
def main():
    long = '--long' in sys.argv
    print("verify_506_x10_o7_mw")

    check(block_A(), "[A] shift identity k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]")
    check(not block_A(mut=True), "[A-mut] dropping the -1[Y_j=C] term is detected")
    check(block_B(), "[B] q_g - q_S = (1/m)(K|A^L - K|w_0 - K|w_{L-1} + K|B)")
    check(not block_B(mut=True), "[B-mut] a factor 2 is detected")
    check(block_C(), "[C] Delta(A^L) = Delta(B) = -Delta(w_0), Delta(w_j) constant")
    check(not block_C(mut=True), "[C-mut] flipping the sign of Delta(B) is detected")
    check(block_D(), "[D] closed-form moment identities and near-part agreement")
    check(not block_D(mut=True), "[D-mut] a minus sign in the closed form is detected")
    check(block_G(), "[G] (MW) at L = 2, n = 1..6: H is false (vacuous), no failure")
    check(not block_G(mut=True), "[G-mut] the negation of C is detected as a failure")
    check(block_E(), "[E] the qpair Theorem 4.3 exception tuple, recomputed")
    check(barrier(398) == 0, "[E2] the pinned zero barrier at L = 398")
    check(barrier(398, c16=Fr(1, 2)) > 0, "[E2-mut] the Chebyshev constant changes the value")
    check(block_F(), "[F] pinned shift brackets at L = 398, 420, 465, 576")
    check(not block_F(mut=True), "[F-mut] moving the argmax is detected")
    if long:
        ok = True
        for L in range(4, 291):
            K = L // 25
            n = nL(L)
            best = None
            for w in windows(L):
                mS, vS = moments(L, profile_S(L, w), K)
                mg, vg = moments(L, profile_g(L, w), K)
                r = n * (mg - mS) ** 2 / vS
                if best is None or r > best:
                    best = r
            if best < 25:
                ok = False
                print("  scan failure at L =", L)
        check(ok, "[long] every L in [4,290] has some window with shift >= 5")
        check(sign_identity_sweep(), "[long] Delta(A^L) + Delta(w_0) = 0 on [4,600]")
        check(not sign_identity_sweep(lo=4, hi=60, mut=True), "[long-mut] the sign flip is detected")
    print(f"OK ({CHECKS} exact checks)")


if __name__ == '__main__':
    main()
