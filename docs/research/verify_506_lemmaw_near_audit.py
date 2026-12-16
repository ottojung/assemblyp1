#!/usr/bin/env python3
"""Independent audit verifier for docs/research/lemmaw-near-506.md (#506 M2, O7).

Written from scratch for the `o7nearaudit` packet; it shares no code with
docs/research/verify_506_lemmaw_near.py.  Standard library only, integers and
Fractions only, no randomness, no floating point in any decision.

It re-derives the finite content of the note independently:
  [1] channel algebra, per-position second moments and the sum-zero
      contraction of K (x) K;
  [2] the integrality Gap Lemma by exhaustive pairs of circular words,
      including the noisy cell gap;
  [3] the two-run / same-length partner instances and the exact noisy pair
      cells;
  [4] the obstruction parameters n_L, header, (T-N), (T-D) at explicit
      finite sizes;
  [5] the NearPos (COND)/Lambda/h_min inequalities and the C1 scale;
  [6] the runtime implications;
  [7] the DF-floor sufficient conditions;
  [8] dispatch/delta conversion;
  [9] text/scope checks for the audit repairs and the required labels.
"""
import pathlib
import sys
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd

COUNT = 0


def check(cond, what):
    global COUNT
    COUNT += 1
    if not cond:
        print("AUDIT FAIL:", what)
        sys.exit(1)


LETTERS = "ACGT"
K = [[Fraction(19, 20) if x == y else Fraction(1, 60) for y in LETTERS]
     for x in LETTERS]
M = [[Fraction(59, 56) if x == y else Fraction(-1, 56) for y in LETTERS]
     for x in LETTERS]


def mm(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(4)) for j in range(4)]
            for i in range(4)]


def mv(A, v):
    return [sum(A[i][t] * v[t] for t in range(4)) for i in range(4)]


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def windows(word, k):
    out = {}
    h = len(word)
    for i in range(h):
        w = "".join(word[(i + j) % h] for j in range(k))
        out[w] = out.get(w, 0) + 1
    return out


def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def pair_counts(word, k):
    """Counts of (word_i, word_{i+k}) over i in Z_|word|, as a dict."""
    h = len(word)
    out = {}
    for i in range(h):
        cell = (word[i], word[(i + k) % h])
        out[cell] = out.get(cell, 0) + 1
    return out


def ceil_log2(x):
    return 0 if x <= 1 else (x - 1).bit_length()


def z0(L, u):
    return u + ceil_log2(64 * (L - 1)) + 1


# ------------------------------------------------------------------ [1]
def block_channel():
    ident = [[Fraction(1) if i == j else Fraction(0) for j in range(4)]
             for i in range(4)]
    check(mm(K, M) == ident, "K M = I")
    check(mm(M, K) == ident, "M K = I")
    for i in range(4):
        for j in range(4):
            check(K[i][j] == Fraction(14, 15) * (1 if i == j else 0) + Fraction(1, 60),
                  "K decomposition at (%d,%d)" % (i, j))
    one = [Fraction(1)] * 4
    check(mv(K, one) == one, "K 1 = 1")
    for i in range(3):
        v = [Fraction(0)] * 4
        v[0], v[i + 1] = Fraction(1), Fraction(-1)
        check(dot(v, one) == 0, "basis vector sum zero")
        check(mv(K, v) == [Fraction(14, 15) * x for x in v], "K v = 14/15 v")
    # Per-position moments V and U0 of Lemma F2, recomputed from K and M.
    V = sum(M[0][a] * M[0][a] * K[0][a] for a in range(4))
    U0 = sum(M[0][a] * M[0][a] * K[1][a] for a in range(4))
    check(V == Fraction(3307, 3136), "V = 3307/3136")
    check(U0 == Fraction(59, 3136), "U0 = 59/3136")
    check(V >= Fraction(21, 20), "V >= 21/20")
    # Lemma F2 identity exhaustively at L = 2 and L = 3.
    for L in (2, 3):
        for wt in product(LETTERS, repeat=L):
            w = "".join(wt)
            for vt in product(LETTERS, repeat=L):
                v = "".join(vt)
                lhs = Fraction(1)
                for i in range(L):
                    lhs *= sum(M[LETTERS.index(w[i])][a] ** 2
                               * K[LETTERS.index(v[i])][a] for a in range(4))
                rhs = Fraction(1)
                for i in range(L):
                    rhs *= V if v[i] == w[i] else U0
                check(lhs == rhs, "F2 per-read second moment L=%d" % L)

    def contraction(D, tag):
        rows = [sum(D[i][j] for j in range(4)) for i in range(4)]
        cols = [sum(D[i][j] for i in range(4)) for j in range(4)]
        check(sum(rows) == 0 and sum(cols) == 0, "sum-zero D " + tag)
        a = [r / 4 for r in rows]
        b = [c / 4 for c in cols]
        E = [[D[i][j] - a[i] - b[j] for j in range(4)] for i in range(4)]
        for i in range(4):
            check(sum(E[i][j] for j in range(4)) == 0, "E row sum zero " + tag)
        for j in range(4):
            check(sum(E[i][j] for i in range(4)) == 0, "E col sum zero " + tag)
        a1 = [[a[i] for _ in range(4)] for i in range(4)]
        oneb = [[b[j] for j in range(4)] for _ in range(4)]
        check([[a1[i][j] + oneb[i][j] + E[i][j] for j in range(4)]
               for i in range(4)] == D, "D decomposition " + tag)
        check(sum(a1[i][j] * oneb[i][j] for i in range(4) for j in range(4)) == 0,
              "a1 perp 1b " + tag)
        check(sum(a1[i][j] * E[i][j] for i in range(4) for j in range(4)) == 0,
              "a1 perp E " + tag)
        check(sum(oneb[i][j] * E[i][j] for i in range(4) for j in range(4)) == 0,
              "1b perp E " + tag)
        KD = [[sum(K[i][t] * D[t][j] for t in range(4)) for j in range(4)]
              for i in range(4)]
        KDK = [[sum(KD[i][t] * K[t][j] for t in range(4)) for j in range(4)]
               for i in range(4)]
        expect = [[Fraction(14, 15) * a1[i][j] + Fraction(14, 15) * oneb[i][j]
                   + Fraction(14, 15) ** 2 * E[i][j] for j in range(4)]
                  for i in range(4)]
        check(KDK == expect, "K(x)K decomposition " + tag)
        nD = sum(D[i][j] ** 2 for i in range(4) for j in range(4))
        nKDK = sum(KDK[i][j] ** 2 for i in range(4) for j in range(4))
        check(nKDK >= Fraction(14, 15) ** 4 * nD, "sum-zero contraction " + tag)

    # Feed the contraction with genuine pair-marginal differences.
    for x, y, k in [("AC", "ACAC", 1), ("AAC", "ACA", 1), ("AACC", "ACAC", 2),
                    ("AAAC", "AAC", 1), ("ACGT", "AGCT", 3), ("AAAA", "AAC", 2)]:
        hx, hy = len(x), len(y)
        cx, cy = pair_counts(x, k), pair_counts(y, k)
        D = [[Fraction(cx.get((LETTERS[i], LETTERS[j]), 0), hx)
              - Fraction(cy.get((LETTERS[i], LETTERS[j]), 0), hy)
              for j in range(4)] for i in range(4)]
        if any(any(row) for row in D):
            contraction(D, "%s/%s@%d" % (x, y, k))
    # Constants of the Gap Lemma.
    G2 = Fraction(49, 225) ** 2
    Kstar = Fraction(441) / (4 * G2)
    check(Kstar == Fraction(22325625, 9604), "K_* exact")
    check(Kstar <= 2400, "K_* <= 2400")
    check(Fraction(6075, 49) <= Kstar, "6075/49 <= K_*")
    # Lag-b' constant forms (squared, exact).
    check(Fraction(2) <= Fraction(9, 4), "sqrt2 <= 3/2")
    check(Fraction(48) <= 49, "sqrt48 <= 7")
    check(Fraction(96) <= Fraction(2401, 25), "sqrt96 <= 49/5")
    check(Fraction(2, 3) + Fraction(49, 5) + 3 == Fraction(202, 15), "202/15 exact")
    check(Fraction(202, 15) < Fraction(27, 2), "202/15 < 27/2")
    check(Fraction(3, 2) + 7 == Fraction(17, 2), "17/2 exact")
    check(Fraction(17, 2) < Fraction(21, 2), "17/2 < 21/2")
    # e >= 65/24 by the degree-4 partial sum, hence 2 < e and ln 2 < 1.
    e4 = sum(Fraction(1, factorial(j)) for j in range(5))
    check(e4 == Fraction(65, 24), "e partial sum 65/24")
    check(Fraction(2) < e4, "2 < e")
    # z0 >= ln(4 M 2^u) reduces to ln2 < 1 and ln t <= log2 t.
    for L in list(range(2, 200)) + [1000, 10 ** 6]:
        c = ceil_log2(64 * (L - 1))
        check(2 ** c >= 64 * (L - 1), "ceil_log2 upper")
        check(c == 0 or 2 ** (c - 1) < 64 * (L - 1), "ceil_log2 lower")
        check(z0(L, 3) == 3 + c + 1, "z0 definition")


# ------------------------------------------------------------------ [2]
def gap_instances():
    """Exhaustive Gap Lemma over short binary circular words."""
    words = {}
    for h in range(2, 7):
        words[h] = []
        for bits in range(1 << h):
            w = "".join("AC"[(bits >> i) & 1] for i in range(h))
            if len(rotations(w)) == h:
                words[h].append(w)
    cells = [(a, b) for a in range(4) for b in range(4)]
    K2 = [[K[i][t] * K[j][s] for (t, s) in cells] for (i, j) in cells]
    for h in words:
        for m in words:
            lcm = h * m // gcd(h, m)
            for S in words[h]:
                for g in words[m]:
                    for k in range(1, min(h, m)):
                        cS, cg = pair_counts(S, k), pair_counts(g, k)
                        Delta = []
                        for i in range(4):
                            for j in range(4):
                                Delta.append(
                                    Fraction(cS.get((LETTERS[i], LETTERS[j]), 0), h)
                                    - Fraction(cg.get((LETTERS[i], LETTERS[j]), 0), m))
                        if not any(Delta):
                            continue
                        check(max(abs(x) for x in Delta) >= Fraction(1, lcm),
                              "clean cell gap >= 1/lcm")
                        check(sum(x * x for x in Delta) >= Fraction(1, lcm) ** 2,
                              "clean L2 gap >= 1/lcm")
                        Dp = [sum(K2[r][c] * Delta[c] for c in range(16))
                              for r in range(16)]
                        check(max(abs(x) for x in Dp) >= Fraction(49, 225 * lcm),
                              "noisy cell gap >= 49/(225 lcm)")
                        if h == m:
                            check(max(abs(x) for x in Dp) >= Fraction(49, 225 * h),
                                  "same-length noisy gap >= 49/(225h)")
    # Sharpness of 1/lcm (and 1/h same-length): explicit pairs attaining it.
    for S, g, k in (("CA", "CCAA", 1), ("CCAA", "CA", 1), ("CAAAA", "CCAAA", 1),
                    ("CAA", "CCA", 1)):
        h, m = len(S), len(g)
        lcm = h * m // gcd(h, m)
        cS, cg = pair_counts(S, k), pair_counts(g, k)
        best = max(abs(Fraction(cS.get((LETTERS[i], LETTERS[j]), 0), h)
                       - Fraction(cg.get((LETTERS[i], LETTERS[j]), 0), m))
                   for i in range(4) for j in range(4))
        check(best == Fraction(1, lcm), "1/lcm attained %s/%s" % (S, g))
        if h == m:
            check(best == Fraction(1, h), "1/h attained same length %s/%s" % (S, g))


# ------------------------------------------------------------------ [3]
def noisy_cc(word, lag):
    h = len(word)
    tot = Fraction(0)
    for i in range(h):
        a = LETTERS.index(word[i])
        b = LETTERS.index(word[(i + lag) % h])
        tot += K[a][1] * K[b][1]  # observed C has index 1 in "ACGT"
    return tot / h


def block_pairs():
    for L in range(10, 17):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        gp = "A" * (L + 5) + "G"
        h, m = len(S), len(g)
        check(h == L + 6 and m == 2 * L + 12 and len(gp) == h, "lengths")
        check(len(rotations(S)) == h, "S primitive")
        check(len(rotations(g)) == m, "g primitive")
        check(len(rotations(gp)) == h, "g' primitive")
        check(h * m // gcd(h, m) == m, "lcm(h,m) = m for the two-run pair")
        d9S, d9g = windows(S, 9), windows(g, 9)
        check(all(d9g.get(w, 0) == 2 * d9S.get(w, 0) for w in set(d9S) | set(d9g)),
              "D9(g) = 2 D9(S)")
        wS, wg = windows(S, L), windows(g, L)
        check(wS["A" * L] == 6, "S A^L count 6")
        check(wg["A" * L] == 13, "g A^L count 13")
        check(abs(Fraction(wS["A" * L], h) - Fraction(wg["A" * L], m)) == Fraction(1, m),
              "width-L gap 1/m")
        check(noisy_cc(S, L - 1) == Fraction(L + 118, 3600 * (L + 6)), "qS CC cell")
        check(noisy_cc(g, L - 1) == Fraction(L + 1686, 3600 * (L + 6)), "qg CC cell")
        check(noisy_cc(g, L - 1) - noisy_cc(S, L - 1) == Fraction(98, 225 * (L + 6)),
              "noisy CC gap")
        check(pair_counts(S, L - 1).get(("C", "C"), 0) == 0, "S clean CC = 0")
        check(Fraction(pair_counts(g, L - 1).get(("C", "C"), 0), m) == Fraction(1, m),
              "g clean CC = 1/m")
        wgp = windows(gp, L)
        check(wgp != wS, "g' width-L spectrum differs from S")
        pos_words = set()
        for p in range(h):
            w = ["A"] * h
            w[p] = "G"
            pos_words.add("".join(w))
        check(pos_words == rotations(gp), "g' Parikh class = rotations")
        check(max(abs(wS.get(w, 0) - wgp.get(w, 0)) for w in set(wS) | set(wgp)) >= 1,
              "same-length count gap >= 1")
        found = False
        for k in range(1, L):
            pS, pG = pair_counts(S, k), pair_counts(gp, k)
            if any(abs(Fraction(pS.get(c, 0), h) - Fraction(pG.get(c, 0), h))
                   >= Fraction(1, h) for c in set(pS) | set(pG)):
                found = True
        check(found, "order-2 same-length separation >= 1/h")


# ------------------------------------------------------------------ [4]
def block_obstruction():
    check(4 * 4 ** 4 * 5 == 5120, "4*(4L)^4*(5L)/L^5 = 5120")
    check(5120 + 1 == 5121, "nbound coefficient 5121")
    check(4 * 5121 == 20484, "n_L m' coefficient 20484")
    check(8 * 20484 == 163872, "(T-N)/(T-D) coefficient 163872")
    for L in range(10, 200):
        B = 2 * L + 12
        check(B <= 4 * L, "B <= 4L")
        check(B + 3 <= 5 * L, "B+3 <= 5L")
    for C0 in (1, 7, 10 ** 6):
        for L in (10, 11, 37, 100, 400):
            B = 2 * L + 12
            nL = 4 * C0 * B ** 4 * (B + 3)  # integer C0: ceil = itself
            check(nL <= 5121 * max(C0, 1) * L ** 5, "n_L <= nbound")
    for C0, L in ((1, 20000), (1, 10 ** 5), (10 ** 6, 10 ** 6)):
        B = 2 * L + 12
        nL = 4 * C0 * B ** 4 * (B + 3)
        for mp in (L + 6, B):
            check(3 * 10 ** 9 * mp ** 4 <= nL * L, "header G m^4 u <= nL")
    # (T-N) directly at explicit L (C0 = 1), exact big integers.
    for L in (3000, 4000, 8000):
        B = 2 * L + 12
        nL = 4 * B ** 4 * (B + 3)
        check(20 ** L > 8 * nL * (2 * L + 12) * 19 ** L, "(T-N) direct at L=%d" % L)
    # (T-N) binomial sufficient form: minimal threshold, exact comb.
    for C0 in (1, 10 ** 6):
        target = 163872 * max(C0, 1) * 19 ** 9

        def ok(L):
            return comb(L, 9) >= target * L ** 6

        lo, hi = 10, 10 ** 6
        check(not ok(lo), "L=10 below (T-N) threshold")
        while not ok(hi):
            hi *= 4
            check(hi <= 10 ** 20, "search bound")
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        check(ok(hi), "(T-N) threshold attained")
        check(not ok(hi - 1), "(T-N) threshold minimal")
    # (T-D): at L_T the required n_L m' e^{-L/1250} <= 1/8 is exactly 1/8.
    for C0 in (1, 10 ** 6):
        LT = 163872 * 5040 * 1250 ** 7 * max(C0, 1)
        check(Fraction(20484 * 5040 * 1250 ** 7 * max(C0, 1), LT) == Fraction(1, 8),
              "(T-D) threshold exact")
        check(LT > 10 ** 20, "(T-D) threshold is huge (not a typo)")
        target = 163872 * max(C0, 1) * 19 ** 9
        check(comb(LT, 9) >= target * LT ** 6, "(T-N) at the (T-D) threshold")


# ------------------------------------------------------------------ [5]
def block_nearpos():
    G2 = Fraction(49, 225) ** 2
    Kstar = Fraction(441) / (4 * G2)
    C1 = 8 * 10 ** 13
    for L in range(2, 65):
        check(Fraction(60000) * Kstar * z0(L, 3) / (L * 3) <= C1,
              "(COND) grid L=%d" % L)
    for L in range(64, 20001):
        check(4 * (ceil_log2(64 * (L - 1)) + 1) <= L, "ceil-log L/4 grid")
    for L in (10 ** 6, 10 ** 9, 10 ** 12):
        check(4 * (ceil_log2(64 * (L - 1)) + 1) <= L, "ceil-log L/4 large")
    check(Fraction(60000) * Kstar * (Fraction(1, 64) + Fraction(1, 12)) <= C1,
          "(COND) L >= 64")
    for L in list(range(2, 501)) + [10 ** 4, 10 ** 5, 10 ** 6]:
        check(Fraction(C1 * (L + 1) ** 2 * 3) >= 60000 * Kstar * L * z0(L, 3),
              "(COND) same length B=L+1, L=%d" % L)
    for L in list(range(10, 501)) + [1000, 2000]:
        B = 2 * L + 12
        Lam2 = Fraction(C1 * B ** 4 * 3) / (60000 * Kstar * L * z0(L, 3))
        check(Fraction(B ** 2) <= Lam2, "lcm two-run <= Lambda")
        check(Fraction(B ** 4) / Lam2 == Fraction(60000 * Kstar * L * z0(L, 3), C1 * 3),
              "h_min threshold identity")
    # h_min >= 1 suffices at moderate L, and is a genuine restriction later.
    for L in (10, 100, 1000, 10 ** 4, 5 * 10 ** 4):
        check(Fraction(60000 * Kstar * L * z0(L, 3)) <= C1 * 3,
              "h_min >= 1 suffices at L=%d" % L)
    for L in (10 ** 7, 10 ** 10):
        check(Fraction(60000 * Kstar * L * z0(L, 3)) > C1 * 3,
              "h_min restriction at L=%d" % L)
    check(Fraction(4, 3) * 10 ** 9 * 60000 == C1, "C1 = (4/3) G 60000")
    check(4 * 10 ** 9 * 60000 // 3 == C1, "C1 integer form")


# ------------------------------------------------------------------ [6]
def block_runtime():
    for L in range(2, 60):
        for n in (L ** 3, L ** 3 + 1, 10 ** 6):
            for m in range(L, min(2 * L, 80)):
                if 10 ** 9 * m ** 4 * 3 <= n * L:
                    check(L ** 3 <= n, "L^3 <= n")
                    check(L <= n, "L <= n")
                    check(m ** 2 <= n, "m^2 <= n hence m <= n")
                    check(m * L <= n * L, "mL <= nL")
    for C0, L in ((1, 20000), (10 ** 6, 10 ** 6)):
        B = 2 * L + 12
        nL = 4 * C0 * B ** 4 * (B + 3)
        check(L ** 3 <= nL, "runtime L^3 <= n at explicit size")
    for L in range(2, 200):
        check(16 * (L - 1) <= 16 * L, "coordinate count")
        check((L - 1) * 16 * L <= 16 * L * L, "per-read update count")


# ------------------------------------------------------------------ [7]
def find_threshold(ok, lo=10):
    hi = 10 ** 6
    while not ok(hi):
        hi *= 4
        check(hi <= 10 ** 18, "threshold search bound")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    check(ok(hi), "threshold attained")
    check(not ok(hi - 1), "threshold minimal")
    return hi


def block_df_floors():
    def nb(L):
        return 5121 * L ** 5

    LA1 = find_threshold(lambda L: 6 * comb(L, 9) * 3 ** 9 >= nb(L) * 28 ** 9)
    for L in (LA1, 2 * LA1):
        check(6 * comb(L, 9) * 3 ** 9 >= nb(L) * 28 ** 9, "(A1) instance")
    for cf, c in ((Fraction(1, 100), Fraction(1, 10)), (Fraction(1), Fraction(1)),
                  (Fraction(100), Fraction(10))):
        LA2 = find_threshold(lambda L, cf=cf: cf * comb(L, 10) >= 8 * L * nb(L) * 20 ** 10)
        for L in (LA2, 2 * LA2):
            check(cf * comb(L, 10) >= 8 * L * nb(L) * 20 ** 10, "(A2) instance c=%s" % c)


# ------------------------------------------------------------------ [8]
def block_dispatch():
    for delta in [Fraction(1, 8), Fraction(1, 9), Fraction(3, 32), Fraction(1, 100),
                  Fraction(1, 1000), Fraction(7, 100), Fraction(1, 2 ** 20),
                  Fraction(5, 2 ** 12)]:
        u = 3
        while Fraction(1, 2 ** u) > delta:
            u += 1
        check(Fraction(1, 2 ** u) <= delta, "2^-u <= delta")
        check(Fraction(1, 2 ** (u - 1)) > delta, "u minimal")
        check(u >= 3, "u >= 3")
    for num in range(0, 20):
        sp = Fraction(num, 20)
        half = sp / 2
        cc = -(-half.numerator // half.denominator) if half > 0 else 0
        check(cc <= 1, "ceil(s'/2) <= 1")
        check(5 ** cc <= 5, "5^ceil(s'/2) <= 5")


# ------------------------------------------------------------------ [9]
def block_text():
    here = pathlib.Path(__file__).resolve().parent
    note = (here / "lemmaw-near-506.md").read_text()
    review = (here / "lemmaw-near-506-review.md").read_text()
    gap = (here / "m2-gap-map-506.md").read_text()
    for tag in ("R-NEAR-1", "R-NEAR-2", "R-NEAR-3", "R-NEAR-4", "R-NEAR-5"):
        check(tag in note, "repair tag %s in the note" % tag)
    check("Lemma W in general and O7 remain **OPEN**" in note, "note scope line")
    check("E27 keeps its label" in note, "note E27 line")
    check("o7nearaudit" in gap, "gap map names the audit packet")
    check("AUDIT-STATUS: <<item 1 **PASS with repairs**" in gap, "gap map AUDIT-STATUS")
    check("lemmaw-near-506-review.md" in gap, "gap map cites the review")
    check(review.rstrip().endswith(
        "Overall for merge into `optimal-noisy`: **PASS with repairs**"),
        "review final line")
    check("AUDIT-STATUS: <<item 1 **PASS with repairs**" in review, "review AUDIT-STATUS")
    check("ENTRY E27\nNODE: shared (P-sound) certificate self-check\nLABEL: OPEN" in gap,
          "E27 stays OPEN")


def main():
    block_channel()
    print("block [1] channel/constant checks ok (%d)" % COUNT)
    gap_instances()
    print("block [2] Gap Lemma instances ok (%d)" % COUNT)
    block_pairs()
    print("block [3] pair instances ok (%d)" % COUNT)
    block_obstruction()
    print("block [4] obstruction parameters ok (%d)" % COUNT)
    block_nearpos()
    print("block [5] NearPos inequalities ok (%d)" % COUNT)
    block_runtime()
    print("block [6] runtime ok (%d)" % COUNT)
    block_df_floors()
    print("block [7] DF floors ok (%d)" % COUNT)
    block_dispatch()
    print("block [8] dispatch/delta ok (%d)" % COUNT)
    block_text()
    print("block [9] text/scope ok (%d)" % COUNT)
    print("OK: %d independent audit checks" % COUNT)


if __name__ == "__main__":
    main()
