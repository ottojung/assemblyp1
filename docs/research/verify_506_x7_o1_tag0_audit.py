#!/usr/bin/env python3
"""Independent audit verifier for x7-o1-tag0-506.md (#506, milestone 2, O1).

Own code: standard library only, exact integers and Fractions, no floating
point in any decision.  It shares no function with the author's verifier
verify_506_x7_o1_tag0.py and does not import it.

What is checked (each item is an exact finite computation or an exact
rational identity; no analytical proof is checked):

  [A] constants of the triple arm: alpha^6, V3max, the annihilating
      endpoint 560 V3max <= 400 C', the L = 400 threshold < 1, the guard
      algebra 560 -> 60 -> 1/15, the majority binomial tail for
      g = 7..200, the search-ratio endpoint, and the full-window generic
      guard failure used in Sec. 6;
  [B] the p = 401 words: primitivity, W not a rotation of C, distinct
      C-windows at length 400, the (0,1,3)/CCC pattern has e = 0,
      d^(m) = 1 and numerator 401 for m = 1..6, and the pattern
      insertion step;
  [C] the insertion identity for every triple pattern at p = 7..12 for
      m = 1 -> 2 and 2 -> 3 (the finite mechanism check of Lemma 5.1);
  [D] pair balance M_t(CW) = 2 M_t(C) and its m-extension, hence every
      degree-<=2 numerator zero at m = 1; gcd = 401;
  [E] the window multiset identity mult(C^{m+1}W) = mult(C^m W) +
      mult(C) for m = 1..4, i.e. mult(C^m W) = m 1_C + 1_Y;
  [F] the bouquet structure of C W: 802 distinct windows, in = out,
      one vertex of degree two, X and Y simple cycles meeting only there;
  [G] the audit instance: h, gcd, K, K4, R3, (D), N_7 >= 4D and the
      N_7 <= c_eff N* algebra;
  [I] the eligibility box at H = h - kp, k = 0,1,2, for every z on E and
      the whole support: rounding equals c - k on C windows and c
      elsewhere, z_min in range, total H, c_H balanced;
  [K] the triple-arm guard and per-group algebra on the audit instance;
  [L] m = 1 is not in PB1 (no heavy window; h < K).
"""

from collections import Counter
from fractions import Fraction
from math import gcd

L = 400
P = 401
CP = 1252698796
ALPHA = Fraction(59, 56)
V_NUM, V_DEN = 3307, 3136

C = 'A' * (P - 4) + 'C' + 'A' + 'C' + 'C'
W = 'A' * (P - 4) + 'C' + 'C' + 'A' + 'C'
OFFS = (0, 1, 3)
LETT = 'CCC'

CHECKS = 0
FAILS = []


def check(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        print('FAIL:', name)


def rotations(s):
    return {s[i:] + s[:i] for i in range(len(s))}


def cyc_windows(X, ell):
    h = len(X)
    ext = X * (ell // h + 2)
    return [ext[i:i + ell] for i in range(h)]


def count_occ(S, offs, lett):
    h = len(S)
    return sum(1 for x in range(h)
               if all(S[(x + o) % h] == lett[i] for i, o in enumerate(offs)))


def e_residues(Cw, offs, lett):
    """Residues x mod p of C^infty whose pattern letters match (no
    distinctness assumption); this is the e_P of the insertion lemma."""
    p = len(Cw)
    return sum(1 for x in range(p)
               if all(Cw[(x + o) % p] == lett[i] for i, o in enumerate(offs)))


def pair_counts(X, t):
    h = len(X)
    c = Counter()
    for x in range(h):
        c[(X[x], X[(x + t) % h])] += 1
    return c


def all_triple_counts(S, maxs):
    h = len(S)
    cnt = Counter()
    for x in range(h):
        for s in range(1, maxs + 1):
            for t in range(s + 1, maxs + 1):
                cnt[(s, t, S[x], S[(x + s) % h], S[(x + t) % h])] += 1
    return cnt


def e_triple_counts(Cw, tmax):
    p = len(Cw)
    cnt = Counter()
    for x in range(p):
        for s in range(1, tmax + 1):
            for t in range(s + 1, tmax + 1):
                cnt[(s, t, Cw[x], Cw[(x + s) % p], Cw[(x + t) % p])] += 1
    return cnt


def floor_half(x):
    """floor(x + 1/2) for a Fraction x."""
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def half_in_open(a, b):
    """Is there an odd integer in the open interval (2a, 2b)?"""
    lo2, hi2 = 2 * a, 2 * b
    # smallest odd integer > lo2
    if lo2.denominator == 1 and lo2.numerator % 2 == 1:
        cand = lo2 + 2
    else:
        cand = lo2.numerator // lo2.denominator + 1
        if cand % 2 == 0:
            cand += 1
        cand = Fraction(cand)
    return cand < hi2


def ceil_div(a, b):
    return -((-a) // b)


def iroot4(n):
    # exact integer fourth root by bisection
    lo, hi = 0, 1
    while hi ** 4 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 4 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def ceil_iroot4(n):
    r = iroot4(n)
    return r if r ** 4 == n else r + 1


# ---------------------------------------------------------------- [A]
alpha6 = ALPHA ** 6
v3max = 9 * alpha6 + Fraction(1, 4)
check('A1 alpha^6', alpha6 == Fraction(59 ** 6, 56 ** 6))
check('A2 V3max exact fraction', v3max == Fraction(387335047633, 30840979456))
check('A3 annihilating endpoint 560*V3max <= 400*C\'',
      560 * v3max <= 400 * CP)
check('A4 at L=400 every triple threshold < 1: 560*V3max*400 < C\'',
      560 * v3max * 400 < CP)
check('A5 guard algebra (3/28)*560 = 60', Fraction(3, 28) * 560 == 60)
check('A6 per-group 4/60 = 1/15', Fraction(4, 60) == Fraction(1, 15))
check('A7 majority 4*(1/15)*(14/15) = 56/225 < 1/4',
      4 * Fraction(1, 15) * Fraction(14, 15) == Fraction(56, 225)
      < Fraction(1, 4))
# exact binomial majority tail at q = 1/15, g = 7..200
from math import comb
maj_ok = True
for g in range(7, 201):
    q = Fraction(1, 15)
    tail = sum(comb(g, i) * q ** i * (1 - q) ** (g - i)
               for i in range(0, g + 1) if i >= Fraction(g, 2))
    if not tail <= Fraction(1, 2 ** g):
        maj_ok = False
check('A8 majority binomial tail <= 2^-g for g = 7..200', maj_ok)
check('A9 search ratio endpoint 400^2 <= 2^29*400^3',
      400 ** 2 <= 2 ** 29 * 400 ** 3)
var_p401 = 9 * alpha6 / (L - OFFS[-1]) + Fraction(1, 4)
check('A10 (0,1,3) threshold at L=400: 401^2 >= 560*Var_P*400/C\'',
      401 ** 2 >= 560 * var_p401 * L / CP)
var_full = L * L * ALPHA ** (2 * L) + Fraction(1, 4)
check('A11 full-window generic guard fails on the audit family',
      560 * var_full * L / CP > (P * P) ** 2)
check('A12 completeness per-group 112/(3*560) = 1/15',
      Fraction(112, 3 * 560) == Fraction(1, 15))
check('A13 at C_eff = C\': 4/(60*(C_eff/C\')) = 1/15',
      Fraction(4, 60) == Fraction(1, 15))

# ---------------------------------------------------------------- [B]
check('B1 |C| = |W| = 401', len(C) == 401 and len(W) == 401)
check('B2 C primitive', len(rotations(C)) == 401)
check('B3 W primitive', len(rotations(W)) == 401)
check('B4 W not a rotation of C', W not in rotations(C))
check('B5 C-windows at length 400 distinct',
      len(set(cyc_windows(C, L))) == P)
e401 = e_residues(C, OFFS, LETT)
check('B7 e_P = 0 for (0,1,3)/CCC on C^infty', e401 == 0)
ds = []
for m in range(1, 7):
    Sm = C * m + W
    d = count_occ(Sm, OFFS, LETT)
    ds.append(d)
    check('B8 d^(%d) = 1' % m, d == 1)
    check('B9 numerator at m=%d is 401' % m,
          abs(P * d - e401 * (m + 1) * P) == 401)
check('B10 pattern insertion d^(m+1)-d^(m) = e_P, m=1..5',
      all(ds[i + 1] - ds[i] == e401 for i in range(5)))

# ---------------------------------------------------------------- [C]
ins_ok = True
for p in range(7, 13):
    cp = 'A' * (p - 4) + 'C' + 'A' + 'C' + 'C'
    wp = 'A' * (p - 4) + 'C' + 'C' + 'A' + 'C'
    counts = {}
    for m in (1, 2, 3):
        counts[m] = all_triple_counts(cp * m + wp, p - 2)
    ce = e_triple_counts(cp, p - 2)
    for m in (1, 2):
        for key in set(counts[m]) | set(counts[m + 1]) | set(ce):
            if counts[m + 1].get(key, 0) - counts[m].get(key, 0) != ce.get(key, 0):
                ins_ok = False
check('C1 all-pattern insertion d^(m+1)-d^(m) = e_P, p=7..12, m=1,2',
      ins_ok)

# ---------------------------------------------------------------- [D]
bal_ok = True
for t in range(L):
    mc = pair_counts(C, t)
    for m, X in ((1, C + W), (2, C * 2 + W), (3, C * 3 + W)):
        ms = pair_counts(X, t)
        if any(ms.get(k, 0) != (m + 1) * mc.get(k, 0)
               for k in set(mc) | set(ms)):
            bal_ok = False
check('D1 M_t(C^m W) = (m+1) M_t(C) for m=1,2,3 and all t < 400', bal_ok)
check('D2 gcd(401, 401) = 401', gcd(P, P) == 401)

# ---------------------------------------------------------------- [E]
mult_ok = True
CW = C + W
cwin = Counter(cyc_windows(C, L))
Y = [w for w in cyc_windows(CW, L) if cwin[w] == 0]
ywin = Counter(Y)
for m in range(1, 5):
    Sm = C * m + W
    expected = Counter({k: m * v for k, v in cwin.items()}) + ywin
    if Counter(cyc_windows(Sm, L)) != expected:
        mult_ok = False
check('E1 mult(C^m W) = m 1_C + 1_Y for m=1..4', mult_ok)

# ---------------------------------------------------------------- [F]
wins = cyc_windows(CW, L)
check('F1 802 windows of C W distinct',
      len(wins) == 2 * P and len(set(wins)) == 2 * P)
out = Counter()
inc = Counter()
for w in wins:
    out[w[:-1]] += 1
    inc[w[1:]] += 1
verts = set(w[:-1] for w in wins) | set(w[1:] for w in wins)
check('F2 in-degree = out-degree at every vertex',
      all(out[v] == inc[v] for v in verts))
deg2 = [v for v in verts if out[v] == inc[v] == 2]
check('F3 exactly one vertex of degree two',
      len(deg2) == 1 and all(out[v] == inc[v] == 1
                            for v in verts if v != deg2[0]))
vstar = deg2[0] if deg2 else None
Xw = [w for w in wins if cwin[w] > 0]
Yw = [w for w in wins if cwin[w] == 0]
check('F4 X and Y are p-cycles sharing exactly v*',
      len(Xw) == P and len(Yw) == P
      and len(set(w[:-1] for w in Xw)) == P
      and len(set(w[:-1] for w in Yw)) == P
      and set(w[:-1] for w in Xw) & set(w[:-1] for w in Yw) == {vstar})

# ---------------------------------------------------------------- [G]
M_AUD = 17921310237374902377966781967607865937338905871278056212439
H_AUD = 7186445405187335853564679569010754240872901254382500541188440
D = 4 ** L
check('G1 h = (m+1)*401', H_AUD == (M_AUD + 1) * P)
check('G2 gcd(401, h-m*401) = 401', gcd(P, H_AUD - M_AUD * P) == 401)
K = ceil_div(400 * V_NUM ** 200, V_DEN ** 200)
check('G3 K(400) = 16356417', K == 16356417)
check('G4 h >= K', H_AUD >= K)
K4 = max(64 * K, ceil_iroot4(D * K * L))
check('G5 h < K4', H_AUD < K4)
check('G6 h^4 >= 400*4^400', H_AUD ** 4 >= L * D)
check('G7 h^2 >= 400^2*V^400',
      H_AUD ** 2 * V_DEN ** 400 >= L ** 2 * V_NUM ** 400)
N7 = ceil_div(CP * H_AUD ** 4 * 3, L)
check('G8 N_7 >= 4D', N7 >= 4 * D)
check('G9 N_7 <= 2*C\'*h^4*3/L',
      Fraction(N7) <= Fraction(2 * CP * H_AUD ** 4 * 3, L))

# ---------------------------------------------------------------- [I]
# The window multiset of S_aud is M_AUD 1_C + 1_Y (audited insertion lemma);
# materializing C^M_AUD is impossible and unnecessary for the box.
h = (M_AUD + 1) * P
support = Counter({k: M_AUD * v for k, v in cwin.items()}) + ywin
cset = set(cwin)
box_ok = True
balH_ok = True
tot_ok = True
zmin_ok = True
for k in (0, 1, 2):
    H = h - k * P
    if H < L:
        box_ok = False
    U = h
    eps = Fraction(1, 64 * U)
    cH = Counter()
    for w, c in support.items():
        a = H * (Fraction(c, h) - eps)
        b = H * (Fraction(c, h) + eps)
        if half_in_open(a, b):
            box_ok = False
        got = floor_half(a)
        want = c - k if w in cset else c
        if got != want:
            box_ok = False
        cH[w] = want
    if sum(cH.values()) != H:
        tot_ok = False
    # z_min range over the whole event E at U = h
    if not (Fraction(7, 8) <= H * (Fraction(1, h) - eps)
            and H * (Fraction(1, h) + eps) <= Fraction(9, 8)):
        zmin_ok = False
    # balance of c_H: prefix/suffix counts of (L-1)-mers agree
    pre, suf = Counter(), Counter()
    for w, c in cH.items():
        pre[w[:-1]] += c
        suf[w[1:]] += c
    if any(pre[v] != suf[v] for v in set(pre) | set(suf)):
        balH_ok = False
check('I1 rounding box: floor(H z + 1/2) = c-k on C, c elsewhere', box_ok)
check('I2 H = h-kp >= L for k = 0,1,2', min(h - 2 * P, h - P, h) >= L)
check('I3 z_min box 7/8 <= H z_min <= 9/8 on E', zmin_ok)
check('I4 sum c_H = H for k = 0,1,2', tot_ok)
check('I5 c_H balanced for k = 0,1,2', balH_ok)

# ---------------------------------------------------------------- [K]
N = P * 1
check('K1 N_P = 401', N == 401)
check('K2 pure threshold passes: N^2 >= 560*Var_P*400/C\'',
      N ** 2 >= 560 * var_p401 * L / CP)
check('K3 (T3) from absorption at U = h: (3C\'/28)N^2 >= 60 Var_P',
      Fraction(3 * CP, 28) * N ** 2 >= 60 * var_p401)
check('K4 per-group bound Var_P*112 L/(3 C\' N^2) <= 1/15',
      var_p401 * 112 * L / (3 * CP * N ** 2) <= Fraction(1, 15))

# ---------------------------------------------------------------- [L]
check('L1 m=1: all 802 windows multiplicity one, so no heavy cycle',
      all(v == 1 for v in Counter(wins).values()))
check('L2 m=1: h = 802 < K, so not in R3', 2 * P < K)

# ---------------------------------------------------------------- summary
print()
if FAILS:
    print('FAILED', len(FAILS), 'of', CHECKS, 'checks')
    raise SystemExit(1)
print('OK', CHECKS, 'checks passed')
print('pattern (0,1,3)/CCC: e_P =', e401, ' d^(m) m=1..6 =', ds)
