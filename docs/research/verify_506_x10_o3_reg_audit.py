#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-o3-reg-506.md (#506, O3).

Written from scratch for the independent audit; it does not import, copy or
run the branch's verifier verify_506_x10_o3_reg.py.  Standard library only,
exact integer/Fraction arithmetic, no randomness, no floating point in any
decision.  Finite checks are evidence for the listed instances only; the
universal statements are the proofs in the audited note and in the review
x10-o3-reg-review-506.md.

Blocks:
  [A] channel algebra  K*M = I, exact second/cross moments, elementary bounds;
  [B] the obstruction pair g = A^L C, S_P = A^x C A^y C: construction
      arithmetic for every (shape, C-position) at L = 400, direct marker and
      9-mer counts, singleton-fibre brute force on small analogues;
  [C] variance bounds: exact algebraic reductions, independent brute-force
      variances at small L, negative-covariance-pair census;
  [D] Berry-Esseen forcing arithmetic (Gaussian tail, denominators, union
      bound at U0 = 2*10^9);
  [E] review arithmetic: cross-length legitimacy, the wider-spectrum rule
      that shows class M as defined is too broad, the u-quantifier threshold.

Run: python3 docs/research/verify_506_x10_o3_reg_audit.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

DNA = "ACGT"
CHECKS = 0


def chk(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# ------------------------------------------------------------------ channel
def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def M(a, b):
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


def e2(s, a):
    """E[M(a,Y)^2 | latent s]."""
    return sum(K(s, y) * M(a, y) ** 2 for y in DNA)


def cross(s, a, b):
    """E[M(a,Y) M(b,Y) | latent s] for a != b."""
    return sum(K(s, y) * M(a, y) * M(b, y) for y in DNA)


# ------------------------------------------------------------------ words
def windows(word, L):
    h = len(word)
    return [tuple(word[(s + i) % h] for i in range(L)) for s in range(h)]


def count_pattern(word, offsets, letters):
    h = len(word)
    return sum(1 for s in range(h)
               if all(word[(s + d) % h] == a for d, a in zip(offsets, letters)))


def rotations(word):
    h = len(word)
    return {tuple(word[(s + i) % h] for i in range(h)) for s in range(h)}


def g_L(L):
    return tuple("A" * L + "C")


def rival(L, x):
    y = 2 * L - x
    return tuple("A" * x + "C" + "A" * y + "C")


def rival_params(L, offsets, dstar_idx):
    span = offsets[-1]
    dstar = offsets[dstar_idx]
    m = max(dstar, span - dstar, 9)
    x = m + 1 if m + 1 != L else m + 2
    return m, x, 2 * L - x


# ------------------------------------------------------------------ [A]
def block_A():
    n0 = CHECKS
    for a in DNA:
        for b in DNA:
            chk(sum(K(a, t) * M(t, b) for t in DNA) == (1 if a == b else 0),
                "K*M = I at (%s,%s)" % (a, b))
    for a in DNA:
        chk(e2(a, a) == Fraction(3307, 3136), "e2 match = 3307/3136")
        for s in DNA:
            if s != a:
                chk(e2(s, a) == Fraction(59, 3136), "e2 mismatch = 59/3136")
                chk(e2(s, a) >= Fraction(1, 54), "e2 mismatch >= 1/54")
    for a in DNA:
        for b in DNA:
            if a == b:
                continue
            for s in DNA:
                c = cross(s, a, b)
                if s in (a, b):
                    chk(c == Fraction(-57, 3136), "cross s in {a,b} = -57/3136")
                else:
                    chk(c == Fraction(-1, 3136), "cross s other = -1/3136")
                chk(Fraction(-1, 50) <= c <= 0, "cross in [-1/50, 0]")
    chk(abs(cross("A", "A", "C")) * e2("A", "A") ** 5 <= Fraction(1, 40),
        "|cross| * e2match^5 <= 1/40")
    for r, bound in ((3, Fraction(6, 5)), (6, 2), (9, 2), (18, 4), (24, 4)):
        chk(Fraction(59, 56) ** r < bound, "(59/56)^%d < %s" % (r, bound))
    chk(Fraction(3307, 3136) ** 9 >= Fraction(8, 5), "e2match^9 >= 8/5")
    # e bounds used for ln 2
    from math import factorial
    partial5 = sum(Fraction(1, factorial(k)) for k in range(6))
    partial7 = sum(Fraction(1, factorial(k)) for k in range(8))
    chk(partial7 == Fraction(685, 252), "sum_{k<=7} 1/k! = 685/252")
    chk(Fraction(685, 252) ** 7 > 2 ** 10, "e^7 > 2^10 (ln 2 < 7/10)")
    chk(partial5 + Fraction(1, 720) * Fraction(7, 6) < Fraction(11, 4),
        "e < 11/4")
    chk(Fraction(11, 4) < 4, "e < 4 (ln 2 > 1/2)")
    chk(Fraction(22, 7) < Fraction(9, 2), "2*pi < 9 from pi < 22/7")
    print("[A] channel algebra: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ [B]
def block_B():
    n0 = CHECKS
    # (B1) construction arithmetic for every (r<=3 shape, C-position) at L=400.
    L = 400
    smax = 19 * L // 20
    pairs = 0
    for r in (1, 2, 3):
        for tail in combinations(range(1, smax + 1), r - 1):
            offsets = (0,) + tail
            for idx in range(r):
                m, x, y = rival_params(L, offsets, idx)
                chk(m <= smax, "m_P <= 19L/20")
                chk(x >= m and y >= m, "x,y >= m_P")
                chk(x >= 9 and y >= 9, "x,y >= 9")
                chk(x != y and x != L, "x != y (x != L)")
                chk(x < L - 1, "x < L-1")
                chk(x < y, "x < y")
                chk(y >= 21 * L // 20 - 2, "y >= 21L/20 - 2")
                pairs += 1
    chk(pairs == 216791, "216791 (shape, C-position) pairs at L=400 (got %d)" % pairs)
    # same arithmetic at a second length, fewer checks of the same kind
    for L2 in (401, 1000):
        smax2 = 19 * L2 // 20
        for r in (1, 2, 3):
            for tail in combinations(range(1, smax2 + 1, max(1, smax2 // 40)), r - 1):
                offsets = (0,) + tail
                for idx in range(r):
                    m, x, y = rival_params(L2, offsets, idx)
                    chk(m <= smax2 and x >= m and y >= m and x >= 9 and y >= 9,
                        "construction at L=%d" % L2)
                    chk(x != y and x != L2 and x < L2 - 1 and x < y,
                        "construction inequalities at L=%d" % L2)
    print("[B1] rival construction arithmetic: %d checks" % (CHECKS - n0))

    # (B2) direct marker/9-mer counts on selected patterns.
    n0 = CHECKS
    selected = []
    for L2 in (400, 401, 1000):
        g = g_L(L2)
        smax2 = 19 * L2 // 20
        # r = 1
        for idx in (0,):
            selected.append((L2, (0,), idx))
        # r = 2
        for d in (1, 2, 9, 10, smax2 // 2, smax2):
            for idx in (0, 1):
                selected.append((L2, (0, d), idx))
        # r = 3
        for offs in ((0, 1, 2), (0, 5, 10), (0, smax2 // 3, smax2)):
            for idx in range(3):
                selected.append((L2, offs, idx))
    for L2, offsets, idx in selected:
        g = g_L(L2)
        # letters of the unique occurrence of the shape in g
        dstar = offsets[idx]
        start = (L2 - dstar) % (L2 + 1)
        letters = "".join(g[(start + d) % (L2 + 1)] for d in offsets)
        chk(count_pattern(g, offsets, letters) == 1, "pattern unique in g_L")
        chk(sum(1 for a in letters if a == "C") == 1, "unique pattern has one C")
        m, x, y = rival_params(L2, offsets, idx)
        S = rival(L2, x)
        chk(len(S) == 2 * L2 + 2, "|S_P| = 2L+2")
        chk(count_pattern(S, offsets, letters) == 2, "count_S(P) = 2")
        # equal placement-averaged marker means
        chk(Fraction(1, L2 + 1) == Fraction(2, 2 * L2 + 2), "marker means equal")
        # exact 9-mer proportionality (compare the two multisets)
        cg = Counter(windows(g, 9))
        cS = Counter(windows(S, 9))
        keys = set(cg) | set(cS)
        chk(all(cS.get(w, 0) == 2 * cg.get(w, 0) for w in keys),
            "9-mer counts proportional x2")
        # #C per relative position and the no-C window formula
        for j in (0, 1, 7, L2 // 2, L2 - 1):
            chk(sum(1 for s in range(len(S)) if S[(s + j) % len(S)] == "C") == 2,
                "relative-position C count = 2")
        noc = sum(1 for w in windows(S, L2) if "C" not in w)
        chk(noc == L2 - x + 1, "no-C windows = L-x+1")
        chk(L2 - x + 1 >= 20, "L-x+1 >= 20 at L >= 400")
        # primitivity: no nonzero rotation fixes S
        chk(all(tuple(S[(s + i) % len(S)] for i in range(len(S))) != S
                for s in range(1, len(S))), "S primitive (rotation scan)")
    print("[B2] pair counts and proportional spectra (%d patterns): %d checks"
          % (len(selected), CHECKS - n0))

    # (B3) singleton-fibre brute force on small analogues over {A,C}.
    n0 = CHECKS
    for L3, x3, y3 in ((5, 3, 5), (6, 4, 6), (7, 5, 7), (6, 5, 5)):
        S = tuple("A" * x3 + "C" + "A" * y3 + "C")
        target = Counter(windows(S, L3))
        letters = sorted({a for w in target for a in w})
        hits = []
        for t in product(letters, repeat=len(S)):
            if Counter(windows(t, L3)) == target:
                hits.append(t)
        rots = rotations(S)
        chk(set(hits) == rots, "fibre at (L,x,y)=(%d,%d,%d) is the rotation set"
            % (L3, x3, y3))
        if x3 != y3:
            chk(len(rots) == len(S), "primitive analogue has |S| rotations")
            chk(len(hits) == len(S), "singleton fibre has |S| elements")
        print("[B3] (L,x,y)=(%d,%d,%d): %d fibre hits" % (L3, x3, y3, len(hits)))
    print("[B3] fibre brute force: %d checks" % (CHECKS - n0))

    # (B4) negative-covariance-pair census, exact E[W_j W_j' | X].
    n0 = CHECKS
    for L4 in (10, 12):
        g = g_L(L4)
        smax4 = L4 - 2
        shapes = 0
        for r in (1, 2, 3):
            for tail in combinations(range(1, smax4 + 1), r - 1):
                offsets = (0,) + tail
                span = offsets[-1]
                q = L4 - span
                for idx in range(r):
                    dstar = offsets[idx]
                    start = (L4 - dstar) % (L4 + 1)
                    letters = [g[(start + d) % (L4 + 1)] for d in offsets]
                    worst = 0
                    for X in range(L4 + 1):
                        lat = [g[(X + t) % (L4 + 1)] for t in range(L4)]
                        neg = 0
                        for j in range(q):
                            for jp in range(j + 1, q):
                                pos = {}
                                for jj in (j, jp):
                                    for d, a in zip(offsets, letters):
                                        pos.setdefault(jj + d, []).append(a)
                                prod = Fraction(1)
                                for p, ls in pos.items():
                                    if len(ls) == 1:
                                        prod *= (1 if lat[p] == ls[0] else 0)
                                    elif ls[0] == ls[1]:
                                        prod *= e2(lat[p], ls[0])
                                    else:
                                        prod *= cross(lat[p], ls[0], ls[1])
                                    if prod == 0:
                                        break
                                if prod < 0:
                                    neg += 1
                        worst = max(worst, neg)
                    chk(worst <= 4, "at most 4 negative covariance pairs (L=%d)" % L4)
                    shapes += 1
        print("[B4] L=%d: %d (shape, C-position) pairs, max negative pairs <= 4"
              % (L4, shapes))
    print("[B4] negative-pair census: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ [C]
def var_Z(L, word, offsets, letters):
    """Exact per-read Var(Z_P) by averaging over the latent start."""
    h = len(word)
    q = L - offsets[-1]
    mean = Fraction(count_pattern(word, offsets, letters), h)
    total = Fraction(0)
    for X in range(h):
        lat = [word[(X + t) % h] for t in range(L)]
        s = Fraction(0)
        for j in range(q):
            for jp in range(q):
                pos = {}
                for jj in (j, jp):
                    for d, a in zip(offsets, letters):
                        pos.setdefault(jj + d, []).append(a)
                prod = Fraction(1)
                for p, ls in pos.items():
                    if len(ls) == 1:
                        prod *= (1 if lat[p] == ls[0] else 0)
                    elif ls[0] == ls[1]:
                        prod *= e2(lat[p], ls[0])
                    else:
                        prod *= cross(lat[p], ls[0], ls[1])
                    if prod == 0:
                        break
                s += prod
        total += s / (q * q)
    return total / h - mean * mean


def var_F(L, word, w):
    """Exact per-read Var(F_w) for a 9-mer w."""
    h = len(word)
    q9 = L - 8
    mean = Fraction(sum(1 for x in windows(word, 9) if x == tuple(w)), h)
    total = Fraction(0)
    for X in range(h):
        lat = [word[(X + t) % h] for t in range(L)]
        s = Fraction(0)
        for j in range(q9):
            for jp in range(q9):
                pos = {}
                for jj in (j, jp):
                    for i, a in enumerate(w):
                        pos.setdefault(jj + i, []).append(a)
                prod = Fraction(1)
                for p, ls in pos.items():
                    if len(ls) == 1:
                        prod *= (1 if lat[p] == ls[0] else 0)
                    elif ls[0] == ls[1]:
                        prod *= e2(lat[p], ls[0])
                    else:
                        prod *= cross(lat[p], ls[0], ls[1])
                    if prod == 0:
                        break
                s += prod
        total += s / (q9 * q9)
    return total / h - mean * mean


def block_C():
    n0 = CHECKS
    # (C1) Z lower bound reduction: q >= 19 => 200((q-3)/54 - 1/5) >= q.
    for q in range(19, 4001):
        chk(200 * (Fraction(q - 3, 54) - Fraction(1, 5)) >= q,
            "Z lower-bound quadratic at q=%d" % q)
    # (C2) spectrum lower bound reduction: q9 >= 24 => (3/5)(q9-9)/q9^2 >= 1/(2(q9+8)).
    for q9 in range(24, 4001):
        chk(Fraction(3, 5) * (q9 - 9) >= Fraction(q9 * q9, 2 * (q9 + 8)),
            "spectrum lower-bound quadratic at q9=%d" % q9)
    # (C3) upper-bound arithmetic at every L in a long range (q >= L/20, q9 = L-8).
    for L in range(400, 2001):
        q = L - (19 * L) // 20
        chk(q >= 20, "q >= 20 at L=%d" % L)
        chk(Fraction(28, q) <= Fraction(560, L), "28/q <= 560/L")
        q9 = L - 8
        chk(Fraction(85, q9) + Fraction(162, q9 * q9) <= Fraction(88, L),
            "85/q9 + 162/q9^2 <= 88/L")
    chk(Fraction(59, 56) ** 6 + 1 < 3, "(59/56)^6 + 1 < 3")
    chk(Fraction(59, 56) ** 18 + 1 < 5, "(59/56)^18 + 1 < 5")
    print("[C1-C3] variance-bound reductions: %d checks" % (CHECKS - n0))

    # (C4) independent brute-force variances at small L (finite evidence).
    n0 = CHECKS
    for L in (20, 21):
        g = g_L(L)
        vg = var_Z(L, g, (0, 1, 2), "CAA")
        chk(vg >= Fraction(1, 200 * L), "Var_g(Z_CAA) >= 1/(200L) at L=%d" % L)
        S = rival(L, 10)  # x = 10 = m_P + 1 for P = C
        vs = var_Z(L, S, (0,), "C")
        chk(vs <= Fraction(560, L), "Var_S(Z_C) <= 560/L at L=%d" % L)
        v9 = var_F(L, g, "AAAAAAAAA")
        chk(v9 >= Fraction(1, 2 * L), "Var_g(F_A9) >= 1/(2L) at L=%d" % L)
        for w in ("AAAAAAAAA", "CAAAAAAAA", "ACAAAAAAA"):
            vw = var_F(L, S, w)
            chk(vw <= Fraction(88, L), "Var_S(F_w) <= 88/L at L=%d w=%s" % (L, w))
        print("[C4] L=%d: Var_g(Z)=%s Var_S(Z)=%s Var_g(F_A9)=%s"
              % (L, vg, vs, v9))
    print("[C4] brute-force variances: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ [D]
def block_D():
    n0 = CHECKS
    # Berry-Esseen denominators.
    chk(51200 * 200 == 256 * 40000, "51200/200 = 256 = 16^2")
    chk(51200 // 2 == 25600 == 160 * 160, "51200/2 = 160^2")
    chk(Fraction(2, 16) == Fraction(1, 8), "2/(16 2^u) = 2^{-(u+3)}")
    chk(3 * 8 <= 160, "3/(160 2^u) <= 2^{-(u+3)}")
    # Gaussian-tail sufficient inequality, squared: 2^{3u} >= ((315/64) u)^2.
    chk(2 ** 24 * 4096 >= 315 ** 2 * 64, "tail base case u=8")
    for u in range(8, 201):
        chk(4096 * 2 ** (3 * u) >= 315 ** 2 * u * u, "tail at u=%d" % u)
    # monotonicity 8u^2 >= (u+1)^2 (all u >= 1; checked on a grid plus the
    # increasing quadratic 7u^2 - 2u - 1).
    for u in range(1, 201):
        chk(8 * u * u >= (u + 1) ** 2, "tail monotonicity at u=%d" % u)
    # union bound at U0
    total = 448000 + 4 ** 9 * 704
    chk(total == 184997376, "union total = 184997376")
    chk(8 * total < 2 * 10 ** 9, "union bound < 1/8 at U0 = 2e9")
    # Mill's bound rational core: t/(t^2+1) >= 1/(2t) for t >= 1, and
    # (1/sqrt(2 pi))/2 >= 1/6 follows from 2 pi <= 9.
    for t in (1, 2, 3, 10):
        chk(Fraction(t, t * t + 1) >= Fraction(1, 2 * t), "t/(t^2+1) >= 1/(2t)")
    # Bernstein range improvement R-O2: Z exponent denominator
    # 800*(1120+1) = 896800, spectrum 8*(176+2) = 1424, and
    # 896800*(7/2) = 3138800 < 3200000 (ln 32 < 7/2 from 32^2 < e^7).
    chk(800 * 1121 == 896800, "Z Bernstein denominator")
    chk(8 * 178 == 1424, "spectrum Bernstein denominator")
    chk(896800 * 7 <= 2 * 3200000, "896800*(7/2) <= 3.2e6")
    chk(32 * 32 == 1024, "32^2 = 1024")
    print("[D] forcing arithmetic: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ [E]
def block_E():
    n0 = CHECKS
    # (E1) cross-length: g_L is in R1reg, S_P is not, but both are in C_506's
    # benchmark (h >= L) and (P-sound) quantifies over every |S| <= B.
    for L in (400, 401, 1000, 10 ** 6):
        chk(L + 1 > L and 5 * (L + 1) < 6 * L, "g_L in R1reg at L=%d" % L)
        chk(2 * L + 2 >= L, "|S_P| >= L")
        chk(2 * L + 2 > 6 * L // 5, "S_P outside R1reg at L=%d" % L)
    # (E2) the wider-spectrum rule: w = C A^10 C has frequency 0 in g_L and
    # 1/(2L+2) in S_P (P = C, x = 10).  The test |F_w| <= tau with
    # tau^2 = 2^u * (10/L) / n passes under g_L (Chebyshev) but fails under
    # S_P; it is an extra necessary condition, hence allowed by class M.
    for L in (400, 401, 1000, 10 ** 6):
        g = g_L(L)
        S = rival(L, 10)
        w = "C" + "A" * 10 + "C"
        cg = sum(1 for x in windows(g, len(w)) if x == tuple(w))
        cS = sum(1 for x in windows(S, len(w)) if x == tuple(w))
        chk(cg == 0, "count_g(C A^10 C) = 0")
        chk(cS == 1, "count_S(C A^10 C) = 1")
        chk(Fraction(1, 2 * L + 2) > 0, "positive mean gap")
    # tau at n >= 51200 L 4^u: tau <= 2^{-u/2} sqrt(10/51200)/L <= 1/(4(L+1))
    chk(10 * 64 <= 51200, "sqrt(10/51200) <= 1/8")
    chk(2 ** -2 <= Fraction(1, 2), "2^{-u/2} <= 1/2 at u >= 2")
    chk(Fraction(1, 8 * 2) <= Fraction(1, 4), "tau < mean/4 bookkeeping")
    # (E3) the u threshold: one counterexample exponent refutes (P-sound),
    # which is universal in u >= 3; the union bound is strict only above
    # 8*total.
    chk(8 * (448000 + 4 ** 9 * 704) == 1479979008, "threshold numerator")
    chk(1479979008 < 2 * 10 ** 9, "U0 above the union-bound threshold")
    print("[E] review arithmetic: %d checks" % (CHECKS - n0))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print("TOTAL checks: %d  ALL OK" % CHECKS)


if __name__ == "__main__":
    main()
