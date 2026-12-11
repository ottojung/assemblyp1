#!/usr/bin/env python3
"""Finite verifier for docs/research/regime-r1-cover-506.md.

Standard library only. Exact integer/Fraction arithmetic except where a
block is explicitly labelled as using the rigorous ln2 bracket below.
This is finite evidence for the listed instances; the universal
statements are proved in the note.
"""

from collections import Counter
from fractions import Fraction as F
import math

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)
    print("ok", CHECKS, label)


def ceil_log2(n):
    b = 0
    while (1 << b) < n:
        b += 1
    return b


def ceil_sqrt(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def windows(w, L):
    h = len(w)
    return [tuple(w[(x + i) % h] for i in range(L)) for x in range(h)]


def is_prim(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and all(w[i] == w[i % p] for i in range(h)):
            return False
    return True


def rotations_ham(w):
    h = len(w)
    return [sum(1 for i in range(h) if w[i] != w[(i + s) % h]) for s in range(h)]


def K_of(L):
    # K = min{k>=L : k^2 * 3136^L >= L^2 * 3307^L}
    lo, hi = L, L + 1
    rhs = L * L * (3307 ** L)
    while hi * hi * (3136 ** L) < rhs:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * (3136 ** L) >= rhs:
            hi = mid
        else:
            lo = mid + 1
    return lo


def iroot4(n):
    if n < 0:
        return 0
    lo, hi = 0, 1
    while hi ** 4 <= n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 4 <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


# ---- rigorous elementary brackets -------------------------------------
# e > sum_{k=0}^{7} 1/k! = 13700/5040 = 685/252 > 2.718 (partial sums increase to e)
E_LO = sum(F(1, math.factorial(k)) for k in range(8))
# ln 2 < 7/10  iff  2^10 < e^7  (checked with E_LO)
# ln 400 < 6   iff  400 < e^6,  ln 400 < 10 iff 400 < e^10

# ---- Block A: band arithmetic -----------------------------------------
for L in range(2, 201):
    K = K_of(L)
    assert 5 * K >= 6 * L and K > L, L
ok(True, "A: K>=6L/5>K>L for L=2..200 (integer K)")
for L in range(400, 421):
    # (6L/5)^2 <= L^2 V^L  iff  36/25 <= (3307/3136)^L (holds with margin here)
    assert F(3307, 3136) ** L >= F(36, 25), L
ok(True, "A: (3307/3136)^L>=36/25 for L=400..420")
for L, want in ((30, 5), (100, 19)):
    cnt = sum(1 for h in range(L + 1, 10 * L) if 5 * h < 6 * L)
    ok(cnt == want, f"A: |R1| at L={L} is {want}")

# ---- Block B: Clust adaptation grid ------------------------------------
# G=64, C=192. n = ceil(192 B^4 t/L); U = floor((nL/(64t))^{1/4}).
# Check U>=B and floor(n/U) >= 20 L t B (expected per-start count at h=B).
for L in (400, 401, 1000, 2000):
    for B in (L + 1, (6 * L + 4) // 5, 2 * L):
        for t in (3, 4, 10, 100):
            n = -((-192 * B ** 4 * t) // L)  # ceil
            U = iroot4((n * L) // (64 * t))
            assert U >= B, (L, B, t, U)
            assert n // U >= 20 * L * t * B, (L, B, t)
            g = (t + 2) // 3  # ceil(t/3)
            assert g <= t and F(n, g) >= F(64 * B ** 4 * 3, L), (L, B, t)
ok(True, "B: U>=B, n/U>=20LtB, amplification blocks valid on grid")
# base-confidence range: 3 <= 0.02*400/ln2  iff  8 >= 3 ln2  iff  e^8 >= 8
ok(E_LO ** 8 >= 8 and F(2, 100) * 400 >= 3 * F(7, 10),
   "B: ln2<7/10 (via e^7>2^10 checked in block C) gives t-range at L=400")

# ---- Block C: elementary exponential/log brackets ----------------------
ok(E_LO == F(685, 252), "C: e lower bracket 685/252")
ok(E_LO ** 7 > 1024, "C: e^7 > 2^10, so ln2 < 7/10")
ok(E_LO ** 6 > 400, "C: e^6 > 400, so ln400 < 6")
ok(E_LO ** 10 > 400, "C: e^10 > 400, so ln400 < 10")

# ---- Block D: Azuma existence arithmetic -------------------------------
# Need pairs*e^{-49L/960} < 1 with pairs <= L^2: suffices 2 ln L < 49L/960.
# ln L <= L/40 for L>=400: endpoint ln400<10<=400/40 and (1/40-1/L)>0.
ok(F(1, 40) - F(1, 400) > 0 and F(2, 40) < F(49, 960),
   "D: 2*(L/40) < 49L/960 and slope positive at L=400")
for L in (400, 1000, 10000, 100000):
    assert F(1, 40) - F(1, L) > 0
ok(True, "D: lnL<=L/40 chain (endpoint in block C, derivative in text)")

# ---- Block E: m-sequence h=127 witness ---------------------------------
def mseq127():
    s = [1] + [0] * 6
    seq = list(s)
    while len(seq) < 127:
        n = len(seq) - 7
        seq.append(seq[n + 1] ^ seq[n])
    return seq[:127]


ms = mseq127()
ok(len(ms) == 127 and sum(ms) == 64, "E: m-seq length/weight")
wm = ['C' if b else 'A' for b in ms]
D127 = rotations_ham(wm)
ok(set(D127[1:]) <= {63, 64}, "E: m-seq D_s in {63,64} for s!=0")
ok(is_prim(wm), "E: m-seq primitive")
AQ = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
for L in (106, 110, 120, 126):
    h = 127
    assert L < h and 5 * h < 6 * L
    W = windows(wm, L)
    mwh = min(ham(W[x], W[y]) for x in range(h) for y in range(x + 1, h))
    ok(F(mwh) >= F(2 * L, 5) - 1, f"E: L={L} WinSep min={mwh}")
    bh = ceil_log2(h)
    ah_sep = ceil_sqrt(16 * h * bh)
    ok(min(D127[1:]) < 2 * (h - L) + 5 * ah_sep, f"E: L={L} SEP fails")
    # BA6: 127 prime, only order-1 subgroup with Q<=6
    ah1 = ceil_sqrt(AQ[1] * h * bh)
    ok(min(D127[1:]) < 2 * (h - L) + 24 * ah1, f"E: L={L} BA6 fails")
    # MARKext failure: no tuple value of count 1 for any offset set degree<=3
    smax = (19 * L) // 20
    offs = [(0,)] + [(0, d) for d in range(1, smax + 1)] + \
           [(0, d, e) for d in range(1, smax + 1) for e in range(d + 1, smax + 1)]
    mark = False
    for offsets in offs:
        c = Counter(tuple(wm[(x + o) % h] for o in offsets) for x in range(h))
        if 1 in c.values():
            mark = True
            break
    ok(not mark, f"E: L={L} MARKext fails (span<={smax})")
    aC = ceil_sqrt(38 * L * ceil_log2(L))
    close = max(sum(1 for s in range(h) if ham(W[a0], W[s]) < 12 * 7 * aC)
                for a0 in range(h))
    ok(close > 6, f"E: L={L} (C) fails, maxclose={close}")
    ok(min(sum(1 for c in wm if c != lt) for lt in "ACGT") > 6,
       f"E: L={L} BD6 fails")
    ok(all(D127[p] > 6 for p in range(1, L)), f"E: L={L} SPARSE6 fails")

# ---- Block F: defect word L=40,h=43 ------------------------------------
w40 = ['A'] * 43
for p in range(0, 43, 7):
    w40[p] = 'C'
ok(is_prim(w40), "F: defect word primitive")
W40 = [tuple(w40[(x + i) % 43] for i in range(40)) for x in range(43)]
ok(min(ham(W40[x], W40[y]) for x in range(43) for y in range(x + 1, 43)) < F(80, 5) - 1,
   "F: defect word not WinSep (min=1 at (0,7))")
ok(ham(W40[0], W40[7]) == 1, "F: Hamming(W0,W7)=1")
D40 = rotations_ham(w40)
ok(D40[7] == 2, "F: D_7=2")
# simple spectrum => singleton fibre: all windows distinct, all (L-1)-mers distinct
ok(len(set(W40)) == 43 and len(set(w[:39] for w in W40)) == 43,
   "F: simple spectrum (singleton fibre, Lemma 1.4 argument)")
# MARK (span<=9L/10=36 and extended span<=38) holds via pair (C,C) at offset 1 cyclically
cyc_pairs = Counter((w40[x], w40[(x + 1) % 43]) for x in range(43))
ok(cyc_pairs[('C', 'C')] == 1, "F: adjacent pair (C,C) count one (start 42)")

# ---- Block G: score blindness exact pair (0011, 01), L=2 ----------------
g2 = [0, 0, 1, 1]
s2 = [0, 1]


def read_law(w):
    h = len(w)
    out = {}
    for y0 in range(4):
        for y1 in range(4):
            tot = F(0)
            for x in range(h):
                m = (y0 == w[x]) + (y1 == w[(x + 1) % h])
                tot += F(57) ** m
            out[(y0, y1)] = tot / (h * 60 ** 2)
    return out


def fibre_singleton(w, L):
    # exhaustive over ABCD words of same length: spectrum determines rotation class
    from itertools import product as iprod

    def spec(u):
        hh = len(u)
        return Counter(tuple(u[(x + i) % hh] for i in range(L)) for x in range(hh))

    base = spec(w)
    h = len(w)
    for u in iprod(range(4), repeat=h):
        if spec(list(u)) == base:
            if all(list(u) != w[s:] + w[:s] for s in range(h)):
                return False
    return True


qg = read_law(g2)
qs = read_law(s2)
ok(sum(qg.values()) == 1 and sum(qs.values()) == 1, "G: read laws normalise")


def Tval(y, w):
    h = len(w)
    return sum(57 ** ((y[0] == w[x]) + (y[1] == w[(x + 1) % h])) for x in range(h))


dist_g = Counter()
dist_s = Counter()
for y, p in qg.items():
    dist_g[Tval(y, g2)] += p
for y, p in qs.items():
    dist_s[Tval(y, g2)] += p
ok(dist_g == dist_s, "G: T_g laws identical under q_g and q_S")
ok(dist_g == {4: F(1, 900), 116: F(29, 450), 3364: F(841, 900)},
   "G: grouped law {4:1/900, 116:29/450, 3364:841/900}")
ok(fibre_singleton(g2, 2) and fibre_singleton(s2, 2), "G: both in C_506(2)")

# ---- Block H: exact-window count bound ----------------------------------
for L in list(range(400, 2001, 100)) + [400]:
    assert F(L + 1, L) ** 4 * F(19, 20) < F(24, 25), L
ok(True, "H: ((L+1)/L)^4 (19/20) < 24/25 on grid L=400..2000")
ok(F(18432) * 1000 ** 4 * F(19, 20) ** 1000 < F(1, 32), "H: b_1000 < 1/32")
ok(F(25, 24) ** 100 > 32, "H: (25/24)^100 > 32")

# ---- Block I: length-cap arithmetic -------------------------------------
# need 576 L^3 >= 90000 L (3+lnL) i.e. (576/90000)L^2 >= 3+lnL at L=400 (ln400<6)
ok(F(576, 90000) * 400 ** 2 > 9, "I: endpoint 1024 > 9")
ok(F(2 * 576, 90000) * 400 > F(1, 400), "I: derivative positive at endpoint")
for L in (400, 401, 1000, 10000):
    assert F(2 * 576, 90000) * L > F(1, L)
ok(True, "I: derivative positive on grid (increasing thereafter in text)")

# ---- Block J: MARKext constants -----------------------------------------
ok(9 * 64 * 20 + 200 == 11720, "J: V' = 180*64+200 = 11720")
ok(F(256 * 11720, 2 ** 14 * 11720) == F(1, 64), "J: Chebyshev 1/64 identity")
for L in range(2, 2001):
    s = (19 * L) // 20
    KK = 4 + 16 * s + 32 * s * (s - 1)
    assert KK <= 41 * L * L, (L, KK)
    b = ceil_log2(L)
    assert b * b <= 4 * L, (L, b)
ok(True, "J: K<=41L^2 and b^2<=4L (b=ceil log2 L) for L=2..2000")

# ---- Block K: scale constants -------------------------------------------
ok(192 * 52500 == 10080000, "K: c_q = 192/c_B with c_B=1/52500")
for u in range(3, 1001):
    assert 3 * (u - 2) >= u and u - 2 >= F(u, 3) or (u - 2) * 3 >= u
    assert 192 * (u + 1) <= 256 * u
    assert (u + 1) * 3 <= 4 * u
ok(True, "K: 3(u-2)>=u, 192(u+1)<=256u, u+1<=4u/3 for u=3..1000")
for u in range(3, 200):
    assert 1 - (1 - F(2, 2 ** u)) ** 2 == F(2, 2 ** (u - 1)) * (1 - F(1, 2 ** u))
ok(True, "K: dyadic identity 1-(1-2^{1-u})^2 = 2^{2-u}(1-2^-u)")

# ---- Block L: m-seq q=9 cap instance ------------------------------------
def mseq(q):
    # primitive poly x^9+x^4+1: recurrence s[n+9]=s[n+4]^s[n]; period 511 checked below
    seq = [1] + [0] * (q - 1)
    full = list(seq)
    while len(full) < 2 ** q - 1:
        n = len(full) - q
        full.append(full[n + 4] ^ full[n])
    return full[: 2 ** q - 1]


ms9 = mseq(9)
w9 = ['C' if b else 'A' for b in ms9]
h9, L9 = len(w9), 427
ok(h9 == 511 and 5 * h9 < 6 * L9, "L: h=511, L=427 in R1")
D9 = rotations_ham(w9)
ok(set(D9[1:]) <= {255, 256}, "L: D_s in {255,256} for s!=0")
ok(min(D9[1:]) - (h9 - L9) >= 171 and F(171) > F(2 * L9, 5) - 1,
   "L: window sandwich gives WinSep at (511,427)")
# n_q >= 6 * 15000 * L * (3+lnL), ln427 <= ln512 = 9 ln2 < 6.3
ok(F(192 * 511 ** 4 * 3, 427) >= 90000 * 427 * F(93, 10),
   "L: n_q >= 90000 L (3+lnL) at q=9 (ln427<6.3 via ln2<7/10)")

print(f"OK: regime-r1-cover checks passed ({CHECKS} blocks)")
