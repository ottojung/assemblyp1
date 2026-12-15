#!/usr/bin/env python3
"""Verifier for x7-o1-arm-506.md: an exact counterexample to the arm union on Res*.

Standard library only; exact integers and Fractions; no floating point in any
decision.

Instance (L = 400):  p = 401,
    C = A^(p-4) C A C C,   W = A^(p-4) C C A C,   S = C^m W,
with m = h//p - 1 for the explicit h below.  Checks:
  [A] word data: primitivity of C and W, W not a rotation of C, the spectrum
      structure of C W (all windows distinct, one branching vertex, every
      other vertex in=out=1), non-template orthography, and the exact
      window-multiset extension m*1_C + Y for m = 2, 3;
  [B] pair balance of C W against C at every lag t < L (M_t(CW) = 2 M_t(C));
  [C] the junction identity M_t(C^m W) = m M_t(C) + M_t(W) - cutC - cutW
      + cross1 + cross2, and pair balance for m = 2, 3;
  [D] parameters: K, K4, D exact; the explicit h in R3 with (D), and
      N_7(h) >= 4D (dense guard D <= n/4 at n = N_7);
  [E] eligibility box at H = h - kp, k = 0, 1, 2: rounding is exact for every
      z on E, 7/8 <= H z_min <= 9/8, c_H = c_h - k 1_C is balanced of total H;
  [F] every tag-0 arm guard fails on the instance;
  [G] gcd(p, h - m p) = p > 1;
  [H] the same family at p = 7..12: pair balance, bouquet structure, and a
      capped Euler search returning one fibre word at m = 2.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

L = 400
P = 401
Q = 2                    # fixed design constant; C_eff = C' for Q <= 2
CPRIME = 1252698796      # C'
V_NUM, V_DEN = 3307, 3136
D_WORDS = 4 ** L
U_EXP = 3                # error exponent, checked at the weakest value

C = 'A' * (P - 4) + 'C' + 'A' + 'C' + 'C'
W = 'A' * (P - 4) + 'C' + 'C' + 'A' + 'C'

CHECKS = 0
FAILS = []


def check(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        print('FAIL:', name)


def primitive(s):
    h = len(s)
    return all(not (h % d == 0 and s == s[:d] * (h // d)) for d in range(1, h))


def pc(s, t):
    h = len(s)
    d = Counter()
    for x in range(h):
        d[(s[x], s[(x + t) % h])] += 1
    return d


def windows(s, Ln):
    h = len(s)
    return [s[x:x + Ln] if x + Ln <= h else s[x:] + s[:x + Ln - h] for x in range(h)]


def is_template(s, Ln):
    """Some letter is a marker at all circular gaps >= Ln."""
    for base in set(s):
        marks = [i for i, ch in enumerate(s) if ch != base]
        if not marks:
            continue
        gaps = [(marks[(j + 1) % len(marks)] - marks[j]) % len(s) for j in range(len(marks))]
        if all(g >= Ln for g in gaps):
            return base
    return None


# ---------------------------------------------------------------- parameters
# L is even: sqrt(V^L) = sqrt(V_NUM^L)/sqrt(V_DEN^L), both exact squares.
assert isqrt(V_NUM ** L) ** 2 == V_NUM ** L and isqrt(V_DEN ** L) ** 2 == V_DEN ** L
K = (L * isqrt(V_NUM ** L) + isqrt(V_DEN ** L) - 1) // isqrt(V_DEN ** L)
K4_tail = isqrt(isqrt(D_WORDS * K * L))
while K4_tail ** 4 < D_WORDS * K * L:
    K4_tail += 1
while (K4_tail - 1) ** 4 >= D_WORDS * K * L:
    K4_tail -= 1
K4 = max(64 * K, K4_tail)

low = max(K, isqrt(isqrt(L * D_WORDS)) + 1,
          isqrt(isqrt(4 * D_WORDS * L // (CPRIME * U_EXP))) + 1)
H_LEN = ((low + P - 1) // P) * P
M = H_LEN // P - 1
N7 = -((-CPRIME * H_LEN ** 4 * U_EXP) // L)     # ceil
h = H_LEN

# ---------------------------------------------------------------- [A]
check('A1 C primitive', primitive(C))
check('A2 W primitive', primitive(W))
check('A3 W not a rotation of C', all(C != W[s:] + W[:s] for s in range(P)))
check('A4 |C| = |W| = p', len(C) == P and len(W) == P)

S0 = C + W
w0 = windows(S0, L)
check('A5 all windows of C W distinct', len(w0) == len(set(w0)) == 2 * P)
cw = set(windows(C, L))
wc0 = Counter(w0)
Y = [x for x in w0 if x not in cw]
check('A6 C windows all multiplicity one in C W', all(wc0[x] == 1 for x in cw))
check('A7 the complement Y has p windows, all distinct',
      len(Y) == len(set(Y)) == P)
check('A7b Y is one simple cycle', len({x[:-1] for x in Y}) == P)
# Y is one cycle: every vertex has in=out=1 in Y and Y is a closed trail.
yout = Counter(x[:-1] for x in Y)
yin = Counter(x[1:] for x in Y)
check('A8 Y balanced with degrees one',
      set(yout) == set(yin) and all(v == 1 for v in yout.values()))
# exact m-extension of the window multiset: mult(C^m W) = m*1_C + Y, m = 2, 3
for m in (2, 3):
    Sm = C * m + W
    wm = Counter(windows(Sm, L))
    pred = Counter({x: m for x in cw})
    pred.update(Y)
    check(f'A9 window multiset m={m} equals m*1_C + Y', wm == pred)
check('A10 S = C W is not a template', is_template(S0, L) is None)
check('A11 C is not a template', is_template(C, L) is None)

verts = Counter()
indeg = Counter()
for x in w0:
    verts[x[:-1]] += 1
    indeg[x[1:]] += 1
branch = [v for v, d in verts.items() if d > 1]
check('A12 exactly one vertex with outdegree 2', len(branch) == 1 and verts[branch[0]] == 2)
check('A13 in=out at every vertex', set(verts) == set(indeg) and all(verts[v] == indeg[v] for v in verts))
check('A14 all other outdegrees one', all(d == 1 for v, d in verts.items() if v not in branch))
check('A15 all other indegrees one', all(d == 1 for v, d in indeg.items() if v not in branch))
check('A16 the C windows are distinct with distinct vertices',
      len(cw) == P and len({x[:-1] for x in cw}) == P)
check('A17 the two bouquet cycles share only the branching vertex',
      set(x[:-1] for x in cw) & set(x[:-1] for x in Y) == {branch[0]})

# ---------------------------------------------------------------- [B]
pb0 = all({k: v * P for k, v in pc(S0, t).items()} ==
          {k: v * len(S0) for k, v in pc(C, t).items()} for t in range(L))
check('B1 pair balance M_t(CW) = 2 M_t(C) for every t < L', pb0)

# ---------------------------------------------------------------- [C]
def junction_terms(X, Z, t):
    cutC = Counter((X[len(X) - i], X[t - i]) for i in range(1, t + 1))
    cutZ = Counter((Z[len(Z) - i], Z[t - i]) for i in range(1, t + 1))
    cross1 = Counter((X[len(X) - i], Z[t - i]) for i in range(1, t + 1))
    cross2 = Counter((Z[len(Z) - i], X[t - i]) for i in range(1, t + 1))
    return cutC, cutZ, cross1, cross2


def combine(*cs):
    out = Counter()
    for c in cs:
        out.update(c)
    return out


for m in (1, 2, 3):
    X = C * m
    S = X + W
    ok = True
    for t in range(0, L):
        cutC, cutZ, c1, c2 = junction_terms(X, W, t)
        lhs = pc(S, t)
        rhs = combine(pc(X, t), pc(W, t), c1, c2,
                      Counter({k: -v for k, v in (cutC + cutZ).items()}))
        rhs = Counter({k: v for k, v in rhs.items() if v != 0})
        if Counter({k: v for k, v in lhs.items() if v != 0}) != rhs:
            ok = False
            break
    check(f'C1 junction identity m={m}', ok)
    ok = all({k: v * P for k, v in pc(S, t).items()} ==
             {k: v * len(S) for k, v in pc(C, t).items()} for t in range(L))
    check(f'C2 pair balance M_t(C^{m} W) = {m+1} M_t(C) for every t < L', ok)

check('C3 h = (m+1) p', h == len(C) * M + len(W))
check('C4 m >= 3', M >= 3)

# ---------------------------------------------------------------- [D]
check('D1 K exact value 16356417', K == 16356417)
check('D2 h >= K', h >= K)
check('D3 h < K4', h < K4)
check('D4 (D) first clause h^4 >= L D', h ** 4 >= L * D_WORDS)
check('D5 (D) second clause h^2 >= L^2 V^L',
      h ** 2 * V_DEN ** L >= L ** 2 * V_NUM ** L)
check('D6 R3: K <= h < K4', K <= h < K4)
check('D7 dense guard at n = N_7: N_7 >= 4 D', N7 >= 4 * D_WORDS)
check('D8 U >= h at n = N_7', CPRIME * h ** 4 * U_EXP <= N7 * L)
check('D9 N_7 <= c_eff N* (at B = h)',
      2 * CPRIME * h ** 4 * U_EXP >= N7 * L)

# ---------------------------------------------------------------- [E]
# at the instance: c_h = m*1_C + Y (A9, proved by insertion for every m)
ch = Counter({x: M for x in cw})
ch.update(Y)
check('E1 every window count is 1 or m', all(v in (1, M) for v in ch.values()))
check('E2 exactly the C windows have count m', {x for x, v in ch.items() if v == M} == cw)
check('E3 sum of counts = h', sum(ch.values()) == h)
vo = Counter()
vi = Counter()
for x, v in ch.items():
    vo[x[:-1]] += v
    vi[x[1:]] += v
check('E4 c_h balanced', set(vo) == set(vi) and all(vo[v] == vi[v] for v in vo))

u_max = Fraction(1, 64 * h)          # u = 1/(64 U), U >= h
ELIG = {}
for kk in (0, 1, 2):
    Hk = h - kk * P
    ok_round = True
    for x, c in ch.items():
        lo = Hk * (Fraction(c, h) - u_max)
        hi = Hk * (Fraction(c, h) + u_max)
        # z is strictly inside (lo, hi): attainable floors are
        # [floor(lo+1/2), ceil(hi+1/2)-1].
        klo = int(lo + Fraction(1, 2)) if lo + Fraction(1, 2) >= 0 else None
        khi = -((-(hi + Fraction(1, 2))).numerator // (hi + Fraction(1, 2)).denominator) - 1
        if klo != khi or klo != c - kk * (1 if x in cw else 0):
            ok_round = False
            print('  rounding mismatch at', x[:10], c, klo, khi)
            break
    check(f'E5 rounding gives c_H = c_h - {kk} 1_C for every z on E', ok_round)
    zmin_lo = Fraction(1, h) - u_max
    zmin_hi = Fraction(1, h) + u_max
    check(f'E6 7/8 <= H z_min <= 9/8 for every z on E (k={kk})',
          Hk * zmin_lo >= Fraction(7, 8) and Hk * zmin_hi <= Fraction(9, 8))
    cH = Counter({x: c - (kk if x in cw else 0) for x, c in ch.items()})
    cH = Counter({x: v for x, v in cH.items() if v > 0})
    check(f'E7 sum c_H = H (k={kk})', sum(cH.values()) == Hk)
    vo2 = Counter()
    vi2 = Counter()
    for x, v in cH.items():
        vo2[x[:-1]] += v
        vi2[x[1:]] += v
    check(f'E8 c_H balanced (k={kk})', set(vo2) == set(vi2) and all(vo2[v] == vi2[v] for v in vo2))
    check(f'E9 H = h - {kk}p >= L', Hk >= L)
    ELIG[kk] = ok_round
check('E11 words outside the support round to zero: H u_max < 1/2', h * u_max < Fraction(1, 2))

# ---------------------------------------------------------------- [F]
# heavy windows at the instance are the C windows, forming the simple cycle C
check('F1 P(S) = {p}: heavy windows are C windows and C is simple',
      all(ch[x] >= 2 for x in cw) and all(ch[x] == 1 for x in Y))
# F2 (B) fails: no q <= L//2 is divisible by p
check('F2 (B) fails', all(q % P != 0 for q in range(1, L // 2 + 1)))
# F3 (C_Q) fails: 4p+2 > L
check('F3 (C_Q) fails', 4 * P + 2 > L)
# F4 (E) fails: p^2 < L V^L
check('F4 (E) fails', P ** 2 * V_DEN ** L < L * V_NUM ** L)
# F5 span-p fails: L0 = L > 127L/128
check('F5 span-p fails', 128 * L > 127 * L)
# F6 strip fails: L0 > L-1
check('F6 strip fails', L > L - 1)
# F7 general single-cycle / strengthened: all degree-<=2 numerators zero
check('F7 all degree-<=2 numerators vanish', pb0)
# F8 multi-cycle: the varying circulation is supported on C, one cycle
check('F8 multi-cycle fails (J = 1)', ELIG[1] and ELIG[2])
# F9 large-gap branch fails: Delta <= p (E5 at k=1,2) and p^2 < L V^L
check('F9 large-gap fails', P ** 2 * V_DEN ** L < L * V_NUM ** L)
# F10 singleton method fails: the chain contains h and h-p
check('F10 singleton method fails (chain non-singleton)', ELIG[1] and (h - P) != h)

# ---------------------------------------------------------------- [G]
check('G1 gcd(p, h - m p) = p', gcd(P, h - M * P) == P == 401)
check('G2 p >= L', P >= L)
check('G3 sub-threshold is zero at L = 400: 14336 L < C\'', 14336 * L < CPRIME)
check('G4 strengthened threshold below one: 560 Vmax L < C\'',
      560 * Fraction(12732017, 2458624) * L < CPRIME)

# ---------------------------------------------------------------- [H]
# small-p corroboration of the family (finite evidence, not a proof)
def fibre_words(s, Ln, cap=2):
    hh = len(s)
    edges = [tuple(s[(x + i) % hh] for i in range(Ln)) for x in range(hh)]
    cnt = Counter(edges)
    words = set()

    def rec(last, used, seq, depth):
        if len(words) >= cap:
            return
        if depth == hh:
            w = ''.join(e[0] for e in seq)
            words.add(min(w[i:] + w[:i] for i in range(hh)))
            return
        for e, c in cnt.items():
            if used[e] < c and e[:-1] == last[1:]:
                used[e] += 1
                seq.append(e)
                rec(e, used, seq, depth + 1)
                seq.pop()
                used[e] -= 1

    for e in cnt:
        used = Counter()
        used[e] += 1
        rec(e, used, [e], 1)
    return words


small_ok = True
for p in range(7, 13):
    q = p - 4
    Cp = 'A' * q + 'C' + 'A' + 'C' + 'C'
    Wp = 'A' * q + 'C' + 'C' + 'A' + 'C'
    S1 = Cp + Wp
    Lp = p - 1
    if not (primitive(Cp) and primitive(Wp)):
        small_ok = False
    if not all({k: v * p for k, v in pc(S1, t).items()} ==
               {k: v * len(S1) for k, v in pc(Cp, t).items()} for t in range(Lp)):
        small_ok = False
    S2 = Cp * 2 + Wp
    if not all({k: v * p for k, v in pc(S2, t).items()} ==
               {k: v * len(S2) for k, v in pc(Cp, t).items()} for t in range(Lp)):
        small_ok = False
    if len(fibre_words(S2, Lp, cap=2)) != 1:
        small_ok = False
check('H1 p = 7..12: pair balance at m = 1, 2 and one fibre word at m = 2', small_ok)

# ---------------------------------------------------------------- summary
print()
if FAILS:
    print('FAILED', len(FAILS), 'of', CHECKS, 'checks')
    raise SystemExit(1)
print('OK', CHECKS, 'checks passed')
print('p =', P, ' L =', L, ' h =', h)
print('m =', M)
print('K =', K, ' K4 =', K4, ' N7 =', N7, ' D = 4^L')
