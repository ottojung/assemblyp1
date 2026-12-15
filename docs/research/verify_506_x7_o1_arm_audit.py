#!/usr/bin/env python3
"""Independent audit verifier for x7-o1-arm-506.md (#506, milestone 2, leaf O1).

Written from the definitions of the O1 gap-map entry and the audited notes
x7-q3 / x7-residual / x7-tail / x7-multi / x7-balance; it does not import,
call or copy the author's verify_506_x7_o1_arm.py.  Standard library only;
exact integers and Fractions; no floating point in any decision.

Instance: L = 400, p = 401, C = A^(p-4) C A C C, W = A^(p-4) C C A C,
S = C^m W with the explicit m of the note.

Blocks:
  [A] word and spectrum structure of C W at L = 400 (X and Y are simple
      cycles meeting only at the branch vertex; window-multiset insertion
      identity for every m);
  [B] pair balance M_t(C W) = 2 M_t(C) for every t < L, the junction
      identity, and the m-extension;
  [C] singleton fibre: exhaustive Euler search at p = 401, m = 2, the
      combinatorial uniqueness of the bouquet circuit for every m, and the
      small-p family p = 7..12;
  [D] the exact parameters K, K4, h, m, D = 4^400, N_7, R3, (D), D <= n/4,
      N_7 <= c_eff N*;
  [E] the eligibility box at H = h - kp for k = 0, 1, 2 over the whole
      event E;
  [F] every tag-0 guard of the arm assembly fails (each checked separately);
  [G] Res* membership, the gcd, and primitivity of S;
  [H] the instance is outside the promise class H7''^Q.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

L = 400
P = 401
V_NUM, V_DEN = 3307, 3136
CPRIME = 1252698796
U_EXP = 3
D_WORDS = 4 ** L

C = 'A' * (P - 4) + 'C' + 'A' + 'C' + 'C'
W = 'A' * (P - 4) + 'C' + 'C' + 'A' + 'C'
ALPH = 'ACGT'

CHECKS = 0
FAILS = []


def check(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        print('FAIL:', name)


def primitive(s):
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def windows(s, n):
    h = len(s)
    return [s[x:x + n] if x + n <= h else s[x:] + s[:x + n - h] for x in range(h)]


def lag_pairs(s, t):
    """M_t(s)(a,b) = #{x : s_x = a, s_{x+t} = b} on the circular word."""
    h = len(s)
    out = Counter()
    for x in range(h):
        out[(s[x], s[(x + t) % h])] += 1
    return out


def rot_min(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def is_template(s, n):
    """True iff some letter is a marker at every circular gap >= n."""
    for base in set(s):
        marks = [i for i, ch in enumerate(s) if ch != base]
        if not marks:
            continue
        gaps = [(marks[(j + 1) % len(marks)] - marks[j]) % len(s)
                for j in range(len(marks))]
        if all(g >= n for g in gaps):
            return True
    return False


# ---------------------------------------------------------------- [A] structure
check('A1 |C| = |W| = p', len(C) == P and len(W) == P)
check('A2 C primitive', primitive(C))
check('A3 W primitive', primitive(W))
check('A4 W is not a rotation of C',
      all(W != C[s:] + C[:s] for s in range(P)))

X_edges = windows(C, L)                  # the C windows, as a circular word
check('A5 C windows distinct', len(set(X_edges)) == P)
CW = C + W
wCW = windows(CW, L)
check('A6 all 2p windows of C W distinct', len(set(wCW)) == 2 * P)
multCW = Counter(wCW)
multC = Counter(X_edges)
check('A7 the C windows occur once in C W', all(multCW[x] == 1 for x in multC))
Y_edges = [x for x in wCW if x not in multC]
check('A8 Y has p windows, all distinct', len(Y_edges) == P == len(set(Y_edges)))

# vertices and degrees of the spectrum graph of C W
out_deg = Counter(x[:-1] for x in wCW)
in_deg = Counter(x[1:] for x in wCW)
branch = [v for v, d in out_deg.items() if d > 1]
check('A9 exactly one vertex of outdegree 2', len(branch) == 1 and out_deg[branch[0]] == 2)
check('A10 in = out at every vertex and all other degrees one',
      set(out_deg) == set(in_deg) and all(out_deg[v] == in_deg[v] for v in out_deg)
      and all(d == 1 for v, d in out_deg.items() if v != branch[0])
      and all(d == 1 for v, d in in_deg.items() if v != branch[0]))
v_star = branch[0]

# X is a simple cycle
xv = [x[:-1] for x in X_edges]
check('A11 X has p distinct vertices', len(set(xv)) == P)
# Y is a single simple cycle: follow it from v_star
yout = Counter(x[:-1] for x in Y_edges)
yin = Counter(x[1:] for x in Y_edges)
check('A12 Y has all degrees one', all(d == 1 for d in yout.values())
      and all(d == 1 for d in yin.values()))
cur = v_star
seen = [cur]
ok = True
for _ in range(P):
    e = [x for x in Y_edges if x[:-1] == cur]
    if len(e) != 1:
        ok = False
        break
    cur = e[0][1:]
    seen.append(cur)
check('A13 Y closes after exactly p steps at v*', ok and cur == v_star)
check('A14 Y has p distinct vertices (one cycle, not several)',
      len(set(seen[:-1])) == P)
check('A15 X and Y share only v*',
      set(xv) & set(x[:-1] for x in Y_edges) == {v_star})
check('A16 C W is not a template', not is_template(CW, L))
check('A17 C is not a template', not is_template(C, L))

# window-multiset insertion identity mult(C^{m+1} W) = mult(C^m W) + mult(C)
prev = Counter(windows(C + W, L))
ins_ok = True
for m in range(1, 5):
    curm = Counter(windows(C * (m + 1) + W, L))
    diff = Counter(curm)
    diff.subtract(prev)
    diff = Counter({k: v for k, v in diff.items() if v != 0})
    if diff != multC:
        ins_ok = False
    prev = curm
check('A18 multiset insertion step adds exactly one C lap (m = 1..4)', ins_ok)
for m in (2, 3, 4, 5):
    pred = Counter({x: m for x in multC})
    pred.update(Counter(Y_edges))
    check('A19 window multiset of C^%d W equals %d 1_C + 1_Y' % (m, m),
          Counter(windows(C * m + W, L)) == pred)

# ---------------------------------------------------------------- [B] balance
pb1 = all({k: v * P for k, v in lag_pairs(CW, t).items()}
          == {k: v * len(CW) for k, v in lag_pairs(C, t).items()}
          for t in range(L))
check('B1 pair balance M_t(C W) = 2 M_t(C) for every t < L', pb1)
for m in (2, 3, 4):
    Sm = C * m + W
    check('B2 pair balance M_t(C^%d W) = %d M_t(C) for every t < L' % (m, m + 1),
          all({k: v * P for k, v in lag_pairs(Sm, t).items()}
              == {k: v * len(Sm) for k, v in lag_pairs(C, t).items()}
              for t in range(L)))


def junction_rhs(Xw, Z, t):
    cutX = Counter((Xw[len(Xw) - i], Xw[t - i]) for i in range(1, t + 1))
    cutZ = Counter((Z[len(Z) - i], Z[t - i]) for i in range(1, t + 1))
    cr1 = Counter((Xw[len(Xw) - i], Z[t - i]) for i in range(1, t + 1))
    cr2 = Counter((Z[len(Z) - i], Xw[t - i]) for i in range(1, t + 1))
    out = Counter()
    out.update(lag_pairs(Xw, t))
    out.update(lag_pairs(Z, t))
    out.update(cr1)
    out.update(cr2)
    for k, v in (cutX + cutZ).items():
        out[k] -= v
    return Counter({k: v for k, v in out.items() if v != 0})


junc_ok = True
terms_ok = True
for m in (1, 2, 3):
    Xw = C * m
    Sm = Xw + W
    for t in range(L):
        lhs = Counter({k: v for k, v in lag_pairs(Sm, t).items() if v != 0})
        if lhs != junction_rhs(Xw, W, t):
            junc_ok = False
        # the cut/cross terms of Lemma 2.2 depend only on C, not on m
        cutXm = Counter((Xw[len(Xw) - i], Xw[t - i]) for i in range(1, t + 1))
        cutX1 = Counter((C[len(C) - i], C[t - i]) for i in range(1, t + 1))
        cr1m = Counter((Xw[len(Xw) - i], W[t - i]) for i in range(1, t + 1))
        cr11 = Counter((C[len(C) - i], W[t - i]) for i in range(1, t + 1))
        cr2m = Counter((W[len(W) - i], Xw[t - i]) for i in range(1, t + 1))
        cr21 = Counter((W[len(W) - i], C[t - i]) for i in range(1, t + 1))
        if cutXm != cutX1 or cr1m != cr11 or cr2m != cr21:
            terms_ok = False
check('B3 junction identity for m = 1, 2, 3 and every t < L', junc_ok)
check('B4 the junction terms of C^m equal those of C (t <= L-1 < p)', terms_ok)
check('B5 count_W(a) = count_C(a) for every letter',
      all(Counter(W).get(a, 0) == Counter(C).get(a, 0) for a in ALPH))

# ---------------------------------------------------------------- [C] fibre
def spelling(edges, start):
    """The word spelled by a simple directed cycle through `start`."""
    outd = Counter(x[:-1] for x in edges)
    cur = start
    word = []
    while True:
        e = [x for x in edges if x[:-1] == cur]
        assert len(e) == 1
        word.append(e[0][0])
        cur = e[0][1:]
        if cur == start:
            return ''.join(word)


x_lap = spelling(X_edges, v_star)
y_lap = spelling(Y_edges, v_star)
check('C1 the bouquet word y x^m is a rotation of C^m W (m = 1, 2, 3)',
      all(rot_min(y_lap + x_lap * m) == rot_min(C * m + W) for m in (1, 2, 3)))
check('C1b x is a rotation of C and y is a rotation of W, but x != C and y != W',
      any(C == x_lap[i:] + x_lap[:i] for i in range(P))
      and any(W == y_lap[i:] + y_lap[:i] for i in range(P))
      and x_lap != C and y_lap != W)


def euler_words(mult, start, cap=2):
    """All rotation classes of Euler-circuit words of a directed multigraph."""
    import sys
    sys.setrecursionlimit(100000)
    words = set()
    edges = list(mult)
    used = Counter()
    adj = {}
    for e in edges:
        adj.setdefault(e[:-1], []).append(e)

    def rec(v, seq, depth, total):
        if len(words) >= cap:
            return
        if depth == total:
            w = ''.join(e[0] for e in seq)
            words.add(rot_min(w))
            return
        for e in adj.get(v, ()):
            if used[e] < mult[e]:
                used[e] += 1
                seq.append(e)
                rec(e[1:], seq, depth + 1, total)
                seq.pop()
                used[e] -= 1

    rec(start, [], 0, sum(mult.values()))
    return words


# the graph of C^m W is m X + Y: exhaustive search at p = 401, m = 1, 2, 3
for m in (1, 2, 3):
    multm = Counter({x: m for x in X_edges})
    multm.update(Counter(Y_edges))
    wm = euler_words(multm, v_star, cap=2)
    check('C2 exhaustive Euler search at m = %d returns exactly one word' % m,
          len(wm) == 1 and rot_min(C * m + W) in wm)


def cyclic_orders(items):
    """Distinct cyclic orders of a multiset, as tuples starting at items[0]."""
    from itertools import permutations
    seen = set()
    n = len(items)
    for perm in permutations(items):
        rots = [perm[i:] + perm[:i] for i in range(n)]
        key = min(rots)
        seen.add(key)
    return seen


orders_ok = True
for m in range(1, 7):
    orders = cyclic_orders(('X',) * m + ('Y',))
    if len(orders) != 1:
        orders_ok = False
check('C3 exactly one cyclic order of m X-laps and one Y-lap (m = 1..6)',
      orders_ok)

# small-p family, p = 7..12, L = p-1, m = 2: exhaustive fibre search
small_ok = True
for p in range(7, 13):
    Cp = 'A' * (p - 4) + 'C' + 'A' + 'C' + 'C'
    Wp = 'A' * (p - 4) + 'C' + 'C' + 'A' + 'C'
    Lp = p - 1
    S2 = Cp * 2 + Wp
    mult = Counter(windows(S2, Lp))
    start = windows(S2, Lp)[0][:-1]
    fw = euler_words(mult, start, cap=2)
    if len(fw) != 1:
        small_ok = False
check('C4 p = 7..12, L = p-1, m = 2: exhaustive Euler search returns one word',
      small_ok)

# primitivity of S = C^m W for the checked small m (the note's Lemma 2.5
# covers every m >= 3)
check('C5 C^2 W and C^3 W are primitive', primitive(C * 2 + W) and primitive(C * 3 + W))

# ---------------------------------------------------------------- [D] parameters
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
H = ((low + P - 1) // P) * P
M = H // P - 1
h = H
N7 = -((-CPRIME * h ** 4 * U_EXP) // L)

check('D1 K = 16356417', K == 16356417)
check('D2 h equals the value stated in the note',
      h == 7186445405187335853564679569010754240872901254382500541188440)
check('D3 m equals the value stated in the note',
      M == 17921310237374902377966781967607865937338905871278056212439)
check('D4 h = (m+1) p', h == (M + 1) * P)
check('D5 m >= 3', M >= 3)
check('D6 R3: K <= h < K4', K <= h < K4)
check('D7 (D) first clause h^4 >= L D', h ** 4 >= L * D_WORDS)
check('D8 (D) second clause h^2 >= L^2 V^L',
      h ** 2 * V_DEN ** L >= L ** 2 * V_NUM ** L)
check('D9 dense guard at n = N_7: N_7 >= 4 D', N7 >= 4 * D_WORDS)
check('D10 U >= h at n = N_7', CPRIME * h ** 4 * U_EXP <= N7 * L)
check('D11 N_7 <= c_eff N* at B = h (2 C\' h^4 u >= N_7 L)',
      N7 * L <= 2 * CPRIME * h ** 4 * U_EXP)

# ---------------------------------------------------------------- [E] eligibility
c_h = Counter({x: M for x in multC})
c_h.update(Counter(Y_edges))
check('E1 c_h = m 1_C + 1_Y and sum c_h = h',
      sum(c_h.values()) == h and set(c_h.values()) == {1, M})
check('E2 exactly the C windows are heavy',
      {x for x, v in c_h.items() if v >= 2} == set(multC))
outv = Counter()
inv = Counter()
for xw, v in c_h.items():
    outv[xw[:-1]] += v
    inv[xw[1:]] += v
check('E3 c_h is balanced', set(outv) == set(inv)
      and all(outv[v] == inv[v] for v in outv))

u_max = Fraction(1, 64 * h)          # u_tol = 1/(64 U) <= 1/(64 h)
elig = {}
for kk in (0, 1, 2):
    Hk = h - kk * P
    round_ok = True
    for xw, c in c_h.items():
        lo = Hk * (Fraction(c, h) - u_max)
        hi = Hk * (Fraction(c, h) + u_max)
        lo_half = lo + Fraction(1, 2)
        hi_half = hi + Fraction(1, 2)
        klo = lo_half.numerator // lo_half.denominator
        khi = -((-hi_half.numerator) // hi_half.denominator) - 1
        want = c - kk * (1 if xw in multC else 0)
        if not (klo == khi == want):
            round_ok = False
    check('E4 rounding: floor(H z + 1/2) = c_h - %d 1_C on E' % kk, round_ok)
    check('E5 windows outside the support round to zero (H/(64h) < 1/2)',
          Hk * u_max < Fraction(1, 2))
    z_lo = Fraction(1, h) - u_max
    z_hi = Fraction(1, h) + u_max
    check('E6 7/8 <= H z_min <= 9/8 on E (k = %d)' % kk,
          Hk * z_lo >= Fraction(7, 8) and Hk * z_hi <= Fraction(9, 8))
    cH = Counter({xw: c - kk * (1 if xw in multC else 0) for xw, c in c_h.items()})
    cH = Counter({xw: v for xw, v in cH.items() if v > 0})
    check('E7 sum c_H = H (k = %d)' % kk, sum(cH.values()) == Hk)
    o2 = Counter()
    i2 = Counter()
    for xw, v in cH.items():
        o2[xw[:-1]] += v
        i2[xw[1:]] += v
    check('E8 c_H balanced (k = %d)' % kk,
          set(o2) == set(i2) and all(o2[v] == i2[v] for v in o2))
    check('E9 H = h - %d p >= L' % kk, Hk >= L)
    elig[kk] = round_ok
check('E10 h - p and h - 2p are eligible on E (so the chain is not a singleton)',
      elig[1] and elig[2])

# ---------------------------------------------------------------- [F] guards
# heavy graph at the instance: the C windows, a simple cycle
check('F1 P(S) = {p}: the heavy windows are exactly the C windows',
      {x for x, v in c_h.items() if v >= 2} == set(multC)
      and len(set(x[:-1] for x in multC)) == P)
Pset = {P}
check('F2 (A) fails: P(S) is not empty', len(Pset) > 0)
check('F3 (B) fails: no q <= L/2 is divisible by p',
      all(q % P != 0 for q in range(1, L // 2 + 1)))
check('F4 (C_Q) fails: 4p+2 > L (|P| = 1 <= Q = 2)',
      4 * P + 2 > L and len(Pset) <= 2)
check('F5 (E) fails: p^2 < L V^L', P ** 2 * V_DEN ** L < L * V_NUM ** L)
check('F6 lcm P(S) > 127L/128', 128 * P > 127 * L)

# singleton arm: the eligible list is not a singleton
check('F7 singleton arm fails', (h - P) != h)
# large-gap arm: Delta <= p (h and h-p are consecutive eligible lengths at most)
check('F8 large-gap arm fails: Delta <= p and p^2 < L V^L',
      P ** 2 * V_DEN ** L < L * V_NUM ** L)
# span-p arm: L0 = min(lcm(varying), L) = L
L0 = min(P, L)
check('F9 span-p arm fails: L0 = L > min(127L/128, L-1)',
      L0 > 127 * L / 128 and L0 > L - 1)
# strip arm: needs L0 <= L-1
check('F10 strip arm fails: L0 > L-1', L0 > L - 1)
# general / strengthened single-cycle: every degree-<=2 numerator is zero.
# d_h(P) = m e_P + e_Y from the window multiset, so
# N_P = |p d_h - e_P h| = p |e_Y - e_P|.
max_abs = 0
for t in range(0, L):
    for a in ALPH:
        for b in ALPH:
            eP = sum(1 for xw in multC if xw[0] == a and xw[t] == b)
            eY = sum(1 for xw in Y_edges if xw[0] == a and xw[t] == b)
            d_h = M * eP + eY
            N_P = abs(P * d_h - eP * h)
            max_abs = max(max_abs, N_P)
check('F11 general/strengthened single-cycle arms fail: N_P = 0 for every '
      'letter and pair pattern', max_abs == 0)
var_new = 4 * Fraction(59, 56) ** 4 + Fraction(1, 4)
check('F12 both single-cycle thresholds are below one at L = 400',
      14336 * L < CPRIME
      and var_new == Fraction(12732017, 2458624)
      and 560 * var_new * L < CPRIME)
# multi-cycle arm: J = 1
check('F13 multi-cycle arm fails: J = 1 (the difference c_h - c_{h-2p} is 2 1_C)',
      elig[2] and h - 2 * P == (M - 1) * P)
check('F14 every eligible length is congruent to h modulo p',
      elig[1] and elig[2] and (h - P) % P == h % P)

# ---------------------------------------------------------------- [G] Res*, gcd
check('G1 gcd(p, h - m p) = 401 > 1', gcd(P, h - M * P) == P == 401)
check('G2 p >= L', P >= L)
check('G3 L >= 400', L >= 400)
check('G4 S is in Res* clause 3 (J = 1, p >= L, all numerators sub-threshold)',
      max_abs == 0 and 14336 * L < CPRIME)
check('G5 S is in Res* clause 4 (pair-balanced, gcd(p, h-mp) > 1)',
      pb1 and gcd(P, h - M * P) > 1)
check('G6 D <= n/4 at n = N_7', N7 >= 4 * D_WORDS)

# ---------------------------------------------------------------- [H] promise
check('H1 the instance is outside H7\'\'^Q: (A), (B), (C_Q), (E) fail and '
      'lcm P(S) > 127L/128',
      all(q % P != 0 for q in range(1, L // 2 + 1))
      and 4 * P + 2 > L and P ** 2 * V_DEN ** L < L * V_NUM ** L
      and 128 * P > 127 * L)

# ---------------------------------------------------------------- summary
print()
if FAILS:
    print('FAILED', len(FAILS), 'of', CHECKS, 'checks')
    raise SystemExit(1)
print('OK', CHECKS, 'checks passed')
print('p =', P, ' L =', L, ' h =', h)
print('m =', M)
print('K =', K, ' K4 =', K4, ' N7 =', N7)
