#!/usr/bin/env python3
"""Independent finite verifier for the audit of `r2-residual-band-506.md` (#506).

Standard library only; exact integer/Fraction arithmetic.  It imports neither
the audited verifier nor any shipped verifier and re-implements every check.
Blocks:

  A  K(L) exact for L = 2..500: R2 emptiness iff L <= 8, 2L < K iff L >= 27,
     spot values, and the strict margin used to repair the L >= 400 step;
  B  the family F_L at L = 9,27,30,50,100,400: distinct windows and
     (L-1)-mers, partner distance 2, min window distance 2, primitivity,
     the delta pattern against A^{L-1}C, and R2 / not-W_band membership;
  C  exact nearest-distance gaps at L = 6,8 by full 4^L enumeration, plus
     the window separation of S_6/S_8 (so the WinSep-free label is assessed);
  D  the gamma = 7/20 gap-lemma constants: increment, P(P+1)/2, bad
     coefficient, mgf margin, eps_L and range endpoints, the corrected TV
     exponent 19/75 (not 17/50), gap >= 1/12, the 61/240 boundary, the guard
     1000 conversion, and the |S| threshold 130 of the 3*tau <= delta-bar/24
     margin;
  E  the finite gamma-feasibility grid at L = 400, including the
     asymptotically-feasible-but-finite-infeasible point (0.26, 0.102);
  F  the Clust seed tails at gamma = 0.35, L = 400: the four displayed
     thresholds, and the full scan over integer thresholds showing where
     both audited inequalities hold (so the four-point grid is not an
     obstruction in the displayed form);
  G  the bounded-L P1 ratio bracket: maximum at L = 399, bit lengths, and
     domination of the actual ratio on a grid.

Finite checks are evidence for the finite instances only; the universal
statements are the arguments in the audit note.
"""
from fractions import Fraction
from math import ceil, comb
from itertools import product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ----------------------------------------------------------------- A: K(L)
def K_exact(L):
    """ceil(L sqrt((3307/3136)^L)) by exact integer binary search."""
    target = L * L * pow(3307, L)
    lo, hi = 0, 4 * L + 10
    while hi * hi * pow(3136, L) < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * pow(3136, L) >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


Ks = {L: K_exact(L) for L in range(2, 501)}
for L in range(2, 501):
    check((Ks[L] <= ceil(Fraction(6 * L, 5))) == (L <= 8),
          f"R2 emptiness iff L<=8 at L={L}")
    check((2 * L < Ks[L]) == (L >= 27), f"2L<K iff L>=27 at L={L}")
check(Ks[8] == 10 and Ks[9] == 12 and Ks[26] == 52 and Ks[27] == 56
      and Ks[30] == 67 and Ks[400] == 16356417, "K spot values")
# The audited proof infers K >= ceil(6L/5)+1 from K > 6L/5 alone, which is
# invalid in general (L=2 is a counterexample).  For L >= 400 the margin
# L*sqrt(V^L) > 6L/5 + 1 repairs it:
# sqrt(V^400) = V^200; check 400*V^200 > 6*400/5 + 1 exactly
check(Fraction(400 * 3307 ** 200, 3136 ** 200) > Fraction(6 * 400, 5) + 1,
      "L=400 margin 400*sqrt(V^400) > 6L/5+1")
check(Fraction(2 * 3307 ** 9, 3136 ** 9) >= Fraction(6, 5),
      "sqrt(V^9) >= 6/5 (margin grows with L)")
check(Ks[2] == ceil(Fraction(6 * 2, 5)),
      "L=2 shows K > 6L/5 does not imply K >= ceil(6L/5)+1")


# ----------------------------------------------------------------- B: F_L
def family(L):
    X = bytes([0] * (L - 1) + [1])          # A^{L-1} C
    Xp = bytes([2, 3] + [0] * (L - 3) + [1])  # G T A^{L-3} C
    return X + Xp, X


def cyclic_windows(S, w):
    h = len(S)
    SS = S + S
    return [SS[x:x + w] for x in range(h)]


def ham(a, b):
    return sum(x != y for x, y in zip(a, b))


for L in (9, 27, 30, 50, 100, 400):
    S, X = family(L)
    W = cyclic_windows(S, L)
    M = cyclic_windows(S, L - 1)
    check(len(set(W)) == 2 * L and len(set(M)) == 2 * L,
          f"F_{L}: all windows and (L-1)-mers distinct")
    check(all(ham(W[x], W[(x + L) % (2 * L)]) == 2 for x in range(2 * L)),
          f"F_{L}: partner distance 2")
    check(all(S[i:] + S[:i] != S for i in range(1, 2 * L)),
          f"F_{L}: primitive")
    WT = cyclic_windows(X, L)
    ds = [min(ham(w, v) for v in W) for w in WT]
    check(sum(ds) == 1 and ds[1] == 1 and all(d == 0 for i, d in enumerate(ds)
                                             if i != 1),
          f"F_{L}: delta pattern (sum 1, only z=1 nonzero)")
    if L >= 27:
        check(2 * L < Ks[L], f"F_{L}: in R2 (2L<K)")
    else:
        check(2 * L >= Ks[L], f"F_{L}: not in R2 at L<27")
    check(ham(W[0], W[L]) <= 2 and 2 < Fraction(2 * L, 5) - 1,
          f"F_{L}: not WinSep (partner distance 2 < 2L/5-1)")
    if L <= 100:
        minpair = min(ham(a, b) for i, a in enumerate(W) for b in W[i + 1:])
        check(minpair == 2, f"F_{L}: min window distance 2")
# L=400: no distance-1 pair by neighbour generation (so dmin = 2 exactly)
L = 400
S, X = family(L)
W = cyclic_windows(S, L)
Wset = set(W)
no_nb = True
for w in W:
    bw = bytearray(w)
    for i in range(L):
        old = bw[i]
        for a in range(4):
            if a != old:
                bw[i] = a
                if bytes(bw) in Wset:
                    no_nb = False
        bw[i] = old
check(no_nb, "F_400: no distance-1 pair (dmin = 2)")


# ----------------------------------------------------------------- C: gap
def exact_gap(L):
    S, X = family(L)
    Wg = cyclic_windows(S, L)
    WT = cyclic_windows(X, L)
    p57 = [57 ** j for j in range(L + 1)]
    den = 60 ** L
    EG_num = ET_num = 0
    for tup in product(range(4), repeat=L):
        y = bytes(tup)
        dg = min(ham(y, w) for w in Wg)
        wg = sum(p57[L - ham(y, w)] for w in Wg)
        wt = sum(p57[L - ham(y, w)] for w in WT)
        EG_num += wg * dg
        ET_num += wt * dg
    return Fraction(ET_num, den * L) - Fraction(EG_num, den * 2 * L)


for L in (6, 8):
    gap = exact_gap(L)
    S, X = family(L)
    W = cyclic_windows(S, L)
    minpair = min(ham(a, b) for i, a in enumerate(W) for b in W[i + 1:])
    winsep = Fraction(minpair) >= Fraction(2 * L, 5) - 1
    print(f"  exact gap L={L}: {float(gap):.6f} (WinSep(S_L): {winsep})")
    check(gap > 0 and gap < Fraction(1, 4),
          f"L={L}: exact gap in (0, 1/4) = L/(4|S|)")
    check((L == 6) == winsep,
          "S_6 is WinSep; S_8 is not (so only L=8 is WinSep-free)")


# ------------------------------------------------------- D: gamma constants
gamma = Fraction(7, 20)
theta = Fraction(11, 100)
check(400 * (gamma - 2 * theta) > 1, "uniqueness/increment margin at L=400")
check(theta * theta * 400 + theta >= 2, "P(P+1)/2 >= L at L=400")
check(1 - 1 / (10 * theta) == Fraction(1, 11), "bad-index coefficient 1/11")
check(Fraction(6, 5) * gamma - Fraction(53, 20) * theta - Fraction(1, 25)
      == Fraction(177, 2000), "mgf margin 177/2000")
check(-Fraction(177, 2000) * 400 + Fraction(11, 5) == Fraction(-166, 5),
      "eps exponent at 400")
check((4 * 400 * 400 * 50) ** 5 <= 2 ** 166, "eps_L(400) <= 1/50")
check(401 ** 4000 <= 400 ** 4000 * 2 ** 177, "eps monotone ratio")
check(-Fraction(19, 50) * 400 + Fraction(11, 5) == Fraction(-749, 5),
      "range exponent")
check((4 * 400 * 400 * 100) ** 5 <= 2 ** 749, "range(400) <= 1/100")
check(401 ** 100 <= 400 ** 100 * 2 ** 38, "range monotone ratio")
# TV term: with J^2 <= 16 L^2 2^{2L/25+2} the exponent is
# -(1/3-2/25)L+2 = -(19/75)L+2, NOT -(17/50)L+16/5.
check(Fraction(-1, 3) + Fraction(2, 25) == Fraction(-19, 75),
      "TV exponent is 19/75")
check(Fraction(-19, 75) != Fraction(-17, 50), "17/50 is a different exponent")
# (16 L^2/theta) 2^{-(19/75)L+2} <= 1/1000 at L=400, exactly:
# (256000000/11) * 2^{-298/3} <= 1/1000  <=>  (2.56e11)^3 <= 11^3 2^298
check((16 * 400 * 400 * 100) ** 3 * 1000 ** 3 <= 11 ** 3 * 2 ** 298,
      "TV coefficient at 400 <= 1/1000 with the correct exponent")
check(Fraction(1, 11) - Fraction(1, 1000) >= Fraction(1, 12),
      "gap constant >= 1/12")
# 61/240 boundary: M = (6/5)gamma - (53/20)theta - 1/25 with theta > 1/10
check((Fraction(6, 5)) * Fraction(61, 240) - Fraction(53, 20) * Fraction(1, 10)
      - Fraction(1, 25) == 0, "M(61/240, 1/10) = 0")
check(Fraction(5, 6) * Fraction(61, 200) == Fraction(61, 240),
      "gamma boundary 61/240")
# guard 1000 conversion
check(Fraction(1000, 288) >= Fraction(10, 3), "1000/288 >= 10/3")
check(Fraction(27, 10) ** 10 >= 22 ** 3, "e^{10/3} >= 22 via e >= 27/10")
# 3 tau <= delta-bar/24 needs |S| >= 72^2/40 = 129.6, hence 130
check(72 * 72 > 40 * 129, "|S|=129 does not suffice")
check(72 * 72 <= 40 * 130, "|S|=130 suffices")
check(400 >= 130, "the benchmark range L>=400 satisfies it")


# ---------------------------------------------------------- E: gamma grid
def eps_le(L, g, th, rhs):
    """Exact 4L^2 2^{-M L + 11/5} <= rhs, M=(6/5)g-(53/20)th-1/25."""
    M = Fraction(6, 5) * g - Fraction(53, 20) * th - Fraction(1, 25)
    e = -M * L + Fraction(11, 5)
    q, p = e.denominator, e.numerator
    lhs = Fraction(4 * L * L) ** q
    if p >= 0:
        lhs *= 2 ** p
        return lhs <= rhs ** q
    return lhs <= rhs ** q * 2 ** (-p)


def feasible(g, th):
    if not (Fraction(1, 10) < th < g / 2):
        return False
    cb = 1 - Fraction(1, 1) / (10 * th)
    if cb <= 0:
        return False
    return eps_le(400, g, th, min(Fraction(1, 50), cb / 2))


check(feasible(Fraction(7, 20), Fraction(11, 100)), "(0.35, 0.11) feasible")
check(feasible(Fraction(2, 5), Fraction(7, 50)), "(0.40, 0.14) feasible")
grid_g = [Fraction(k, 100) for k in (26, 28, 30, 32)]
grid_th = [Fraction(k, 200) for k in range(21, 32)]
for g in grid_g:
    check(not any(feasible(g, th) for th in grid_th),
          f"no grid theta feasible at gamma={float(g)}")
# asymptotic conditions at (0.26, 0.102): M > 0 and theta < gamma/2, but the
# L=400 endpoint check fails -- so the grid statement is finite-L only.
g0, th0 = Fraction(26, 100), Fraction(102, 1000)
M0 = Fraction(6, 5) * g0 - Fraction(53, 20) * th0 - Fraction(1, 25)
check(M0 > 0 and th0 < g0 / 2, "(0.26, 0.102) passes the asymptotic conditions")
check(not feasible(g0, th0), "(0.26, 0.102) fails the L=400 endpoint")
# the grid begins at theta=0.105, but at gamma=0.32 theta=0.102 is feasible:
# the four-point gamma grid does not locate the finite-L boundary.
check(feasible(Fraction(32, 100), Fraction(102, 1000)),
      "(0.32, 0.102) is feasible outside the theta grid")
check(not feasible(Fraction(32, 100), Fraction(105, 1000)),
      "(0.32, 0.105) is infeasible on the grid")


# ---------------------------------------------------------- F: Clust scan
L = 400
d = int(L * Fraction(7, 20))
p_diff = Fraction((L - d) * 29, 300 * L) + Fraction(d * 871, 900 * L)
p_same = Fraction(29, 300)
K400 = Ks[400]
m_cap = K400 * 60 * L
pdf1 = [Fraction(comb(L, i)) * p_diff ** i * (1 - p_diff) ** (L - i)
        for i in range(L + 1)]
pdf2 = [Fraction(comb(L, i)) * p_same ** i * (1 - p_same) ** (L - i)
        for i in range(L + 1)]
c1 = Fraction(0)
c2 = sum(pdf2)
weak_overlap = []
budget_overlap = []
strong_a_max = None
for k in range(L + 1):
    c1 += pdf1[k]
    if k > 0:
        c2 -= pdf2[k]
    a_weak = K400 * c1 <= Fraction(1, 24000)      # h q1 <= 1/(2j), j <= 30L
    b_weak = m_cap * c2 <= 1                       # m q2 << 1
    b_budget = m_cap * c2 <= Fraction(1, 48)       # m q2 <= 2^-t/6, t=3
    if a_weak and b_weak:
        weak_overlap.append(k)
    if a_weak and b_budget:
        budget_overlap.append(k)
    # strong displayed form h q1 <= e^{-0.17L}; bracket e in [27/10, 28/10]
    if K400 * c1 <= Fraction(10, 28) ** 68:
        strong_a_max = k
check(weak_overlap and min(weak_overlap) <= 92 <= max(weak_overlap),
      "some threshold satisfies both displayed audited inequalities")
check(89 in budget_overlap and 94 in budget_overlap,
      "some threshold also satisfies m q2 <= 2^-t/6")
check(strong_a_max is not None and strong_a_max <= 45,
      "with the displayed h q1 <= e^{-0.17L} condition only k<=45 work")
# exact two-sided bracket: e in [27/10,28/10]
c44 = sum(pdf1[:45])
c46 = sum(pdf1[:47])
check(K400 * c44 <= Fraction(10, 28) ** 68,
      "k=44 satisfies h q1 <= e^{-0.17L} (since e <= 28/10)")
check(K400 * c46 > Fraction(10, 27) ** 68,
      "k=46 fails h q1 <= e^{-0.17L} (since e >= 27/10), hence so does every k>=46")
# the four displayed grid points, with the table's boolean pattern
for tau, a_expected, b_expected in ((Fraction(3, 20), True, False),
                                   (Fraction(1, 5), True, False),
                                   (Fraction(1, 4), False, True),
                                   (Fraction(3, 10), False, True)):
    k = int(tau * L)
    hq1 = K400 * sum(pdf1[:k + 1])
    mq2 = m_cap * sum(pdf2[k + 1:])
    print(f"  Clust tau={float(tau)}: h*q1={float(hq1):.3e} m*q2={float(mq2):.3e}")
    check((hq1 <= Fraction(1, 24000)) == a_expected, f"(a) at tau={float(tau)}")
    check((mq2 <= 1) == b_expected, f"(b) at tau={float(tau)}")


# ---------------------------------------------------------- G: P1 bracket
U5 = Fraction(59, 3136)
V5 = Fraction(3307, 3136)
cB = Fraction(1, 52500)
best = bestL = None
for Lb in range(2, 400):
    hm = ceil(Fraction(6 * Lb, 5))
    br = Fraction(4 ** Lb * Lb, 3 * hm ** 4) + Lb * U5 * V5 ** (Lb - 1) + V5 ** Lb
    if best is None or br > best:
        best, bestL = br, Lb
check(bestL == 399, f"P1 bracket max at L=399 (got {bestL})")
check(best.numerator.bit_length() == 5435 and best.denominator.bit_length() == 4665,
      "P1 bracket bit lengths 5435/4665")
for Lb in (2, 9, 100, 399):
    hm = ceil(Fraction(6 * Lb, 5))
    bracket = (Fraction(4 ** Lb * Lb, 3 * hm ** 4)
               + Lb * U5 * V5 ** (Lb - 1) + V5 ** Lb)
    for B in (hm, hm + 7, 2 * hm):
        for u in (3, 4, 10):
            actual = (Fraction(4 ** Lb)
                      + u * (B ** 4 * U5 * V5 ** (Lb - 1) + B ** 3 * V5 ** Lb))
            actual *= Fraction(Lb, B ** 4 * u)
            check(actual <= bracket, f"P1 bracket dominates at L={Lb},B={B},u={u}")

print(f"r2-residual-audit checks passed ({CHECKS} checks)")
