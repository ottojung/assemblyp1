#!/usr/bin/env python3
"""Finite verifier for docs/research/r2-residual-band-506.md (#506, session 49).

Standard library only. Exact integer/Fraction arithmetic except where a block
is explicitly labelled as finite evidence. Checks:
  V1 K(L) boundaries and R2 emptiness for L=2..400 (exact integers);
  V2 the explicit TT' residual family F_L (distinctness, partner distance 2,
     no distance-1 pair at L=400 by neighbour generation, delta-sum 1);
  V3 exact nearest-distance gap at L=6,8 for the F_L pair (Fraction sums over
     all 4^L reads by 2-bit encoding);
  V4 gamma=7/20, theta=11/100 gap-lemma constants at L=400 (exact);
  V5 finite gamma-feasibility grid for the mgf gap route (exact comparisons);
  V6 Clust Lemma 3.4 tails at gamma=0.35, L=400, thresholds 3/20..3/10 (exact
     binomial tails; failure of the audited sufficient conditions);
  V7 bounded-L dense-split (P1) ratio bracket max over L=2..399 (exact);
  V8 audit-repair constants reused from the B* audit Sec. 6 (exact).
Finite checks are evidence for the stated finite instances only.
"""
from fractions import Fraction
from math import ceil, comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- V1: K(L)
def compute_K_all(nmax):
    p3136 = [1] * (nmax + 1)
    p3307 = [1] * (nmax + 1)
    for i in range(1, nmax + 1):
        p3136[i] = p3136[i - 1] * 3136
        p3307[i] = p3307[i - 1] * 3307
    Ks = {}
    for L in range(2, nmax + 1):
        target = L * L * p3307[L]
        lo, hi = L, 2 * L
        while hi * hi * p3136[L] < target:
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if mid * mid * p3136[L] >= target:
                hi = mid
            else:
                lo = mid + 1
        Ks[L] = lo
    return Ks


Ks = compute_K_all(400)
for L in range(2, 400):
    nonempty = Ks[L] > ceil(Fraction(6 * L, 5))
    check(nonempty == (L >= 9), f"R2 emptiness characterization fails at L={L}")
for L in range(2, 401):
    check((2 * L < Ks[L]) == (L >= 27), f"2L<K characterization fails at L={L}")
check(Ks[27] == 56 and Ks[30] == 67 and Ks[400] == 16356417, "K spot values")
check(all(Ks[L] >= ceil(Fraction(6 * L, 5)) for L in range(2, 401)), "K>=6L/5")

# ---------------------------------------------------------------- V2: F_L
# X = A^{L-1}C, X' = G T A^{L-3} C over {A=0,C=1,G=2,T=3}; S = X X' (length 2L).
def family(L):
    X = bytes([0] * (L - 1) + [1])
    Xp = bytes([2, 3] + [0] * (L - 3) + [1])
    return X + Xp, X


def cyclic_windows(S, wlen):
    h = len(S)
    SS = S + S
    return [SS[x:x + wlen] for x in range(h)]


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def neighbors1(w):
    # all strings at Hamming distance exactly 1 from w (bytes)
    out = []
    bw = bytearray(w)
    for i in range(len(w)):
        old = bw[i]
        for a in range(4):
            if a != old:
                bw[i] = a
                out.append(bytes(bw))
        bw[i] = old
    return out


for L in (9, 27, 30, 50):
    S, X = family(L)
    W = cyclic_windows(S, L)
    M = cyclic_windows(S, L - 1)
    check(len(set(W)) == 2 * L, f"F_{L} windows distinct")
    check(len(set(M)) == 2 * L, f"F_{L} (L-1)mers distinct")
    check(all(ham(W[x], W[(x + L) % (2 * L)]) == 2 for x in range(2 * L)),
          f"F_{L} partner distance 2")
    minpair = min(ham(W[x], W[y]) for x in range(2 * L) for y in range(x + 1, 2 * L))
    check(minpair == 2, f"F_{L} min window distance = 2 (got {minpair})")
    # primitive: no nontrivial rotation fixes S
    check(all(S[x:] + S[:x] != S for x in range(1, 2 * L)), f"F_{L} primitive")
    # singleton fibre via distinct (L-1)mers is proved in the note text;
    # here: spectrum graph in/out-degree one is the distinctness above.
    WT = cyclic_windows(X, L)
    deltas = [min(ham(w, v) for v in W) for w in WT]
    check(sum(deltas) == 1 and deltas[1] == 1 and all(
        d == 0 for i, d in enumerate(deltas) if i != 1),
        f"F_{L} delta-sum 1 with unique nonzero at z=1 (got {deltas})")
    check((2 * L < Ks[L]) == (L >= 27), f"F_{L} in R2 iff L>=27")

# L=400: distinctness + partner distance + no distance-1 pair + delta pattern,
# all by hashing / neighbour generation (exact, no O(h^2 L) scan).
L = 400
S, X = family(L)
W = cyclic_windows(S, L)
M = cyclic_windows(S, L - 1)
Wset = set(W)
check(len(Wset) == 2 * L, "F_400 windows distinct")
check(len(set(M)) == 2 * L, "F_400 (L-1)mers distinct")
check(all(ham(W[x], W[(x + L) % (2 * L)]) == 2 for x in range(2 * L)),
      "F_400 partner distance 2 (hence dmin<=2; WinSep fails)")
check(all(nb not in Wset for w in W for nb in neighbors1(w)),
      "F_400 no distance-1 window pair (hence dmin=2 exactly)")
WT = cyclic_windows(X, L)
for z, w in enumerate(WT):
    if z == 1:
        check(w not in Wset and any(nb in Wset for nb in neighbors1(w)),
              "F_400 delta_1 = 1 (missing window, distance-1 neighbour present)")
    else:
        check(w in Wset, f"F_400 delta_{z} = 0 (window occurs in g)")

# ---------------------------------------------------------------- V3: exact gap
def exact_gap(L):
    Xl = [0] * (L - 1) + [1]
    Xp = [2, 3] + [0] * (L - 3) + [1]
    S = Xl + Xp
    T = Xl

    def wins(Wd):
        h = len(Wd)
        out = []
        for x in range(h):
            enc = 0
            for i in range(L):
                enc |= Wd[(x + i) % h] << (2 * i)
            out.append(enc)
        return out

    Wg, WT = wins(S), wins(T)
    mask = sum(1 << (2 * i) for i in range(L))

    def dist(a, b):
        x = a ^ b
        x = (x | (x >> 1)) & mask
        return x.bit_count()

    EG = Fraction(0)
    ET = Fraction(0)
    denom_g = 60 ** L * (2 * L)
    denom_t = 60 ** L * L
    for code in range(4 ** L):
        dg = min(dist(code, w) for w in Wg)
        wg = sum(57 ** (L - dist(code, w)) for w in Wg)
        wt = sum(57 ** (L - dist(code, w)) for w in WT)
        EG += Fraction(wg, denom_g) * dg
        ET += Fraction(wt, denom_t) * dg
    return ET - EG


for L in (6, 8):
    gap = exact_gap(L)
    check(gap > 0, f"L={L} exact gap positive")
    check(gap < Fraction(1, 4), f"L={L} exact gap {float(gap):.4f} < L/(4h)=1/4 "
                                "(WinSep-free bound false)")
    print(f"  exact gap L={L}: {float(gap):.6f}")

# ---------------------------------------------------------------- V4: gamma gap constants
gamma = Fraction(7, 20)
theta = Fraction(11, 100)
L0 = 400
check(gamma - 2 * theta == Fraction(13, 100), "gamma-2theta")
check(L0 * (gamma - 2 * theta) > 2, "increment condition at L=400")
check(theta * theta * L0 + theta >= 2, "P(P+1)/2>=L condition at L=400")
cbad = 1 - Fraction(1, 1) / (10 * theta)
check(cbad == Fraction(1, 11), "bad coefficient 1/11")
Mcoef = Fraction(6, 5) * gamma - Fraction(53, 20) * theta - Fraction(1, 25)
check(Mcoef == Fraction(177, 2000), "mgf margin after J factor: 177/2000")
# eps_L(400) <= 4L^2 2^{-(177/2000)L+11/5} <= 1/50 ; exponent at 400 is -166/5
check(-Mcoef * 400 + Fraction(11, 5) == Fraction(-166, 5), "eps exponent at 400")
check((4 * 400 * 400 * 50) ** 5 <= 2 ** 166, "eps_L(400) <= 1/50 (integer form)")
# monotone ratio ((L+1)/L)^2 2^{-177/2000} <= 1 for L>=400 (max at L=400)
check(401 ** 4000 <= 400 ** 4000 * 2 ** 177, "eps monotone ratio")
# Lemma 5.2(a)-gamma range: 4L^2 2^{-(19/50)L+11/5} <= 1/100 at 400; exponent -749/5
check(-Fraction(19, 50) * 400 + Fraction(11, 5) == Fraction(-749, 5), "range exponent")
check((4 * 400 * 400 * 100) ** 5 <= 2 ** 749, "range(400) <= 1/100 (integer form)")
check(((401) ** 100 <= (400) ** 100 * 2 ** 38), "range monotone ratio (2^-19/50)")
# TV coefficient <= 1/1000 at 400: (16 L^2/theta) 2^{-(17/50)L+16/5}; exponent -664/5
check(-Fraction(17, 50) * 400 + Fraction(16, 5) == Fraction(-664, 5), "TV exponent")
check((16 * 400 * 400 * 100 * 1000) ** 5 <= 11 ** 5 * 2 ** 664,
      "TV coefficient(400) <= 1/1000 (integer form)")
check(Fraction(1, 11) - Fraction(1, 1000) >= Fraction(1, 12), "gap constant >= 1/12")
# J <= Kguard implies J <= 4L 2^{L/25+1}: integer grid form 2^{ceil(L/25)}+1 <= 2^{L/25+3}
# checked as: 2^{ceil(L/25)} <= 2 * 2^{floor?} -- use exact: ceil(L/25) <= L/25+1  (Fraction)
check(all(Fraction(ceil(Fraction(L, 25))) <= Fraction(L, 25) + 1
          for L in range(400, 500)), "ceil(L/25) <= L/25+1 grid")

# conversion of the 1/12 gap with the stronger m' guard 1000*Bcap^3/L:
# Hoeffding exponent m'/(288|S|^2) >= 1000/288 >= 10/3, and e^{10/3} >= 22.
check(Fraction(1000, 288) >= Fraction(10, 3), "Hoeffding exponent >= 10/3")
check(Fraction(27, 10) ** 10 >= 22 ** 3, "e^{10/3} >= 22 via e>=27/10")
check(400 * 400 >= 72 * 72, "tau condition |S|>=400 (72^2 <= 400|S|)")

# ---------------------------------------------------------------- V5: gamma grid (finite)
def eps_le(L, g, th, rhs):
    """Exact check 4L^2 * 2^{-(M)L+11/5} <= rhs, M=(6/5)g-(53/20)th-1/25."""
    M = Fraction(6, 5) * g - Fraction(53, 20) * th - Fraction(1, 25)
    e = -M * L + Fraction(11, 5)  # Fraction exponent, denominator q>0
    q = e.denominator
    p = e.numerator  # 2^{p/q}
    base = 4 * L * L
    # base * 2^{p/q} <= rhs  <=>  base^q * 2^p <= rhs^q (move 2^p across)
    lhs = Fraction(base) ** q
    if p >= 0:
        lhs *= 2 ** p
        return lhs <= rhs ** q
    return lhs <= (rhs ** q) * (2 ** (-p))


def gamma_feasible(g, th):
    if not (Fraction(1, 10) < th < g / 2):
        return False
    cb = 1 - Fraction(1, 1) / (10 * th)
    if cb <= 0:
        return False
    return eps_le(400, g, th, min(Fraction(1, 50), cb / 2))


check(gamma_feasible(Fraction(7, 20), Fraction(11, 100)), "gamma=0.35 th=0.11 feasible")
check(gamma_feasible(Fraction(2, 5), Fraction(7, 50)), "gamma=0.40 th=0.14 feasible (B* case)")
grid_g = [Fraction(26, 100), Fraction(28, 100), Fraction(30, 100), Fraction(32, 100)]
grid_th = [Fraction(k, 200) for k in range(21, 32)]  # 0.105 .. 0.155 step .005
for g in grid_g:
    feas = [th for th in grid_th if gamma_feasible(g, th)]
    print(f"  gamma grid {float(g)}: feasible theta count {len(feas)}")
    if g <= Fraction(3, 10):
        check(len(feas) == 0, f"no feasible theta in grid for gamma={float(g)}")

# ---------------------------------------------------------------- V6: Clust tails
L = 400
d = L * Fraction(7, 20)
p_diff = Fraction((L - int(d)) * 29, 300 * L) + Fraction(int(d) * 871, 900 * L)
p_same = Fraction(29, 300)


def binom_tail_le(p, k):
    return sum(Fraction(comb(L, i)) * p ** i * (1 - p) ** (L - i) for i in range(k + 1))


def binom_tail_gt(p, k):
    return sum(Fraction(comb(L, i)) * p ** i * (1 - p) ** (L - i) for i in range(k + 1, L + 1))


K400 = Ks[400]
m_cap = K400 * 60 * L  # B* cap K*ceil(60L), t0=3
for tau in (Fraction(3, 20), Fraction(1, 5), Fraction(1, 4), Fraction(3, 10)):
    k = int(tau * L)
    q1 = binom_tail_le(p_diff, k)
    q2 = binom_tail_gt(p_same, k)
    cond_a = K400 * q1 <= Fraction(1, 24000)   # audited Lemma 3.4(a) need (<=1/(2j), j<=10Lt)
    cond_b = m_cap * q2 <= 1                    # audited Lemma 3.4(b) needs m*q2 << 1
    print(f"  Clust tau={float(tau)}: h*q1={float(K400*q1):.3e} (a:{cond_a}) "
          f"m*q2={float(m_cap*q2):.3e} (b:{cond_b})")
    check(not (cond_a and cond_b),
          f"Clust audited sufficient conditions both hold at tau={float(tau)} (unexpected)")

# ---------------------------------------------------------------- V7: bounded-L P1 bracket
U5 = Fraction(59, 3136)
V5 = Fraction(3307, 3136)
best = None
bestL = None
for Lb in range(2, 400):
    hmin = ceil(Fraction(6 * Lb, 5))
    bracket = (Fraction(4 ** Lb * Lb, 3 * hmin ** 4)
               + Lb * U5 * V5 ** (Lb - 1) + V5 ** Lb)
    if best is None or bracket > best:
        best, bestL = bracket, Lb
check(bestL == 399, f"P1 bracket max at L=399 (got {bestL})")
print(f"  P1 bracket max at L=399; numerator bits={best.numerator.bit_length()}, "
      f"denominator bits={best.denominator.bit_length()}")

# ---------------------------------------------------------------- V8: audit constants
cB = Fraction(1, 52500)
check(10 ** 8 * cB / 1000 == Fraction(40, 21) and Fraction(40, 21) >= 1,
      "C0*c_B/1000 = 40/21 (audit Sec.6.1 repair)")
check(Fraction(1027, 1000) ** 2 >= Fraction(3307, 3136), "sqrt(V) <= 1027/1000")
check(1027 ** 25 <= 2 * 1000 ** 25, "(1027/1000)^25 <= 2")
check(all((5 * dd >= 2 * Lb - 5) == (Fraction(dd) >= Fraction(2 * Lb, 5) - 1)
          for Lb in range(400, 410) for dd in range(0, Lb + 1)),
      "WinSep integer form 5d>=2L-5")
check(3307 ** 27 > 4 * 3136 ** 27, "V^27 > 4 (hence K>2L for all L>=27)")
check(25 * 3307 ** 9 > 36 * 3136 ** 9, "V^9 > (6/5)^2 (hence K>6L/5 for all L>=9)")

print(f"r2-residual checks passed ({CHECKS} checks)")
