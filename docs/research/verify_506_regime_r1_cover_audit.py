#!/usr/bin/env python3
"""Independent finite verifier for docs/research/regime-r1-cover-audit-506.md.

Standard library only. Exact integer/Fraction arithmetic throughout, except
where a block is explicitly labelled as an arithmetic consequence of a
rigorous bracket. This is an independent re-implementation: it does not
import the audited verifier verify_506_regime_r1_cover.py.

It checks the corrected statements of the audit, not the audited forms:
  * the h=127 m-sequence witness has D_s = 64 exactly (the audited note
    states the weaker {63,64}), and it is a nonempty-remainder witness at
    L=106..126, which contradicts the audited note's "Rem_R1 nonemptiness
    OPEN" as stated;
  * the q=9 m-sequence instance and the length-only-cap arithmetic;
  * the Azuma existence arithmetic of Lemma 7.1;
  * the WinSep/Clust adaptation constants, including the amplification
    repair g=t (the audited note uses g=ceil(t/3), which fails);
  * the MARKext constants V'=11720 and the C1 accounting;
  * the pairwise Bhattacharyya constants;
  * the exact L=2 score-blindness pair;
  * the exact-window-count TV arithmetic (the promise scale is NOT checked
    because it is exactly what the audit finds missing).
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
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


def rot_hamming(w):
    h = len(w)
    return [sum(1 for i in range(h) if w[i] != w[(i + s) % h]) for s in range(h)]


def mseq(q, taps):
    """m-sequence from s[n+q] = xor of s[n+j] for j in taps, period 2^q-1."""
    seq = [1] + [0] * (q - 1)
    while len(seq) < 2 ** q - 1:
        n = len(seq) - q
        bit = 0
        for j in taps:
            bit ^= seq[n + j]
        seq.append(bit)
    return seq[: 2 ** q - 1]


# ---- rigorous elementary bracket: e > sum_{k=0}^{7} 1/k! = 685/252 ------
E_LO = sum(F(1, math.factorial(k)) for k in range(8))

# =======================================================================
# Block A: regime arithmetic
# =======================================================================
ok(E_LO == F(685, 252), "A: e lower bracket 685/252")
ok(E_LO ** 10 > 400, "A: e^10 > 400 (so ln 400 < 10)")
ok(E_LO ** 6 > 400, "A: e^6 > 400 (so ln 400 < 6)")
ok(E_LO ** 7 > 1024, "A: e^7 > 2^10 (so ln 2 < 7/10)")

for L in range(400, 421):
    # K = ceil(L sqrt(V^L)) >= 6L/5 iff (3307/3136)^L >= 36/25
    assert F(3307, 3136) ** L >= F(36, 25), L
ok(True, "A: (3307/3136)^L >= 36/25 for L=400..420; ratio >1, so K>=6L/5 for L>=400")
for L in (30, 100):
    cnt = sum(1 for h in range(L + 1, 10 * L) if 5 * h < 6 * L)
    assert cnt == (5 if L == 30 else 19), (L, cnt)
ok(True, "A: |R1| = 5, 19 at L = 30, 100")
for L in range(2, 301):
    for h in range(L + 1, (6 * L + 4) // 5):
        if 5 * h < 6 * L:
            assert 3 * h < 4 * L, (L, h)
ok(True, "A: R1 implies 3h<4L for L=2..300")
for L in range(400, 401):
    h = L + 1
    assert L < h and 5 * h < 6 * L, (L, h)
ok(True, "A: h=L+1 is in R1 for L>=400 (L>5)")

# =======================================================================
# Block B: h=127 m-sequence witness (sharpened D_s = 64)
# =======================================================================
ms = mseq(7, (1, 0))            # s[n+7] = s[n+1] ^ s[n]
ok(len(ms) == 127 and sum(ms) == 64, "B: m-seq q=7 length 127, weight 64")
wm = ['C' if b else 'A' for b in ms]
D127 = rot_hamming(wm)
ok(set(D127[1:]) == {64}, "B: D_s = 64 exactly for all s != 0 (audited note: {63,64})")
ok(is_prim(wm), "B: m-seq primitive")

AQ = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
expected_min = {106: 50, 110: 52, 120: 57, 126: 63}
for L in (106, 110, 120, 126):
    h = 127
    assert L < h and 5 * h < 6 * L
    W = windows(wm, L)
    mwh = min(ham(W[x], W[y]) for x in range(h) for y in range(x + 1, h))
    assert mwh == expected_min[L], (L, mwh)
    ok(mwh >= 2 * L / 5 - 1, f"B: L={L} WinSep min window Hamming {mwh}")
    bh = ceil_log2(h)
    ah = ceil_sqrt(16 * h * bh)
    assert min(D127[1:]) < 2 * (h - L) + 5 * ah
    ba6 = False
    for Q, A in AQ.items():
        ahQ = ceil_sqrt(A * h * bh)
        # 127 is prime: the only subgroup of order <= 6 is trivial
        if min(D127[1:]) >= 2 * (h - L) + 12 * (Q + 1) * ahQ:
            ba6 = True
    assert not ba6
    ok(True, f"B: L={L} SEP and BA6 (Q=1..6) fail")
    smax = (19 * L) // 20
    offs = ([(0,)] + [(0, d) for d in range(1, smax + 1)]
            + [(0, d, e) for d in range(1, smax + 1) for e in range(d + 1, smax + 1)])
    mark = False
    for off in offs:
        c = Counter(tuple(wm[(x + o) % h] for o in off) for x in range(h))
        if 1 in c.values():
            mark = True
            break
    assert not mark
    ok(True, f"B: L={L} MARKext (span<={smax}) fails, hence MARK9")
    b = ceil_log2(L)
    aC = ceil_sqrt(38 * L * b)
    close = max(sum(1 for s in range(h) if ham(W[0], W[s]) < 12 * 7 * aC)
                for a0 in (0,))
    assert close > 6
    ok(True, f"B: L={L} (C) at Q=6 fails")
    assert min(sum(1 for c in wm if c != lt) for lt in "ACGT") > 6
    assert all(D127[p] > 6 for p in range(1, L))
    ok(True, f"B: L={L} BD6 and SPARSE6 fail")

# structural class check at L=110: distinct windows, distinct (L-1)-mers,
# one directed cycle (the WinSep -> C_506 implication is proved in context)
L0 = 110
W0 = windows(wm, L0)
ok(len(set(W0)) == 127 and len(set(w[: L0 - 1] for w in W0)) == 127,
   "B: L=110 distinct windows and (L-1)-mers (WinSep => C_506 in context)")
# remainder witness: L=110 < 400, so it is not in WIN_R1; it fails SEP, BA6,
# MARKext (checked above), hence it is in Rem_R1 as defined.
ok(L0 < 400, "B: h=127, L=110 is a nonempty-Rem_R1 witness (L<400); contradicts 'OPEN' as stated")

# =======================================================================
# Block C: q=9 m-sequence, h=511, L=427 (length-cap instance)
# =======================================================================
ms9 = mseq(9, (4, 0))           # s[n+9] = s[n+4] ^ s[n]
ok(len(ms9) == 511 and sum(ms9) == 256, "C: m-seq q=9 length 511, weight 256")
w9 = ['C' if b else 'A' for b in ms9]
h9, L9 = 511, 427
ok(5 * h9 < 6 * L9, "C: h=511, L=427 in R1")
D9 = rot_hamming(w9)
ok(set(D9[1:]) == {256}, "C: D_s = 256 exactly for s != 0")
ok(is_prim(w9), "C: q=9 m-seq primitive")
ok(min(D9[1:]) - (h9 - L9) >= 171 and F(171) > F(2 * L9, 5) - 1,
   "C: window sandwich gives WinSep at (511,427)")
ok(F(192 * 511 ** 4 * 3, 427) >= 90000 * 427 * F(93, 10),
   "C: n_9 >= 90000*427*(93/10) > 6*15000*427*(3+ln427) (ln427<9.3)")
# the note's window-count instance uses L=floor(5h/6)+1 = 426, not 427
Lq9 = (5 * h9) // 6 + 1
ok(Lq9 == 426 and 5 * h9 < 6 * Lq9, "C: L=floor(5h/6)+1=426 (audited note says L>=427): off by one")
Wq9 = windows(w9, Lq9)
ok(min(ham(Wq9[x], Wq9[y]) for x in range(h9) for y in range(x + 1, h9))
   > 2 * Lq9 / 5 - 1, "C: L=426 is WinSep by the sandwich")

# =======================================================================
# Block D: Azuma existence arithmetic (Lemma 7.1)
# =======================================================================
# ln L <= L/40 for L>=400: endpoint ln400<10=400/40 (Block A), derivative
# 1/40-1/L>0 for L>40.
for L in (400, 401, 1000, 10 ** 6):
    assert F(1, 40) - F(1, L) > 0
ok(True, "D: lnL <= L/40 for L>=400 (endpoint e^10>400, positive derivative)")
ok(F(2, 40) < F(49, 960), "D: 2lnL <= L/20 = 48L/960 < 49L/960")
for L in (400, 401, 1000, 10 ** 6):
    h = L + 1
    # exponent 49L^2/(800h) versus 49L/960; equivalent to 960L>800h
    assert F(49 * L * L, 800 * h) > F(49 * L, 960)
ok(True, "D: Azuma exponent 49L^2/(800h) > 49L/960 since h<6L/5")

# =======================================================================
# Block E: WIN_R1 / Clust adaptation constants
# =======================================================================
ok(192 * 52500 == 10080000, "E: c_q = 192/c_B at c_B=1/52500")
# amplification: p=1/48 per base-confidence copy; g=t copies
p = F(1, 48)
ok(4 * p <= F(1, 4) and (2 * math.sqrt(p)) <= F(1, 2),
   "E: (2 sqrt(1/48))^t <= 2^-t (the audited g=ceil(t/3) gives only 2^{-0.597t})")
ok(2 ** 34 * p ** 17 > F(1, 2) ** 100,
   "E: g=ceil(t/3) at t=100 fails: 2^34 (1/48)^17 = 2^{-60.95} > 2^{-100}")
# n/g at g=t: n=192B^4t/L gives n/g = 192B^4/L = 64*3*B^4/L
ok(F(192) >= 64 * 3, "E: with g=t, n/g >= 64*t0*B^4/L at t0=3")
# ceiling: 64 B^4 t <= nL at n=192B^4t/L
ok(64 <= 192, "E: ceiling U>=B from 64 B^4 t <= nL")
# per-start count: Gt(h/L)^2 >= 20 + 1/(Lth), Gt>=192, h>L
ok(F(192) > 20 + F(1, 400 * 3 * 401), "E: Gt(h/L)^2 >= 20 + 1/(Lth)")
# base confidence: 3 ln2 <= 0.02*400 = 8
ok(3 * F(7, 10) <= 8, "E: t0=3 <= 0.02L/ln2 at L=400 (ln2<7/10)")
# K >= 6L/5 > h in R1
ok(F(3307, 3136) ** 400 >= F(36, 25), "E: K>=6L/5>h in R1 at L>=400")

# =========================================================================
# Block F: MARKext constants
# =========================================================================
ok(9 * 64 * 20 + 200 == 11720, "F: V' = 9R^2*20+200 = 11720")
ok(F(256 * 11720, 2 ** 14 * 11720) == F(1, 64), "F: Chebyshev 256/2^14 = 1/64")
for L in range(2, 2001):
    s = (19 * L) // 20
    KK = 4 + 16 * s + 32 * s * (s - 1)
    assert KK <= 41 * L * L, (L, KK)
    b = ceil_log2(L)
    assert b * b <= 4 * L, (L, b)
    assert F(1, ((L + 19) // 20) ** 2) <= F(200, L), L
ok(True, "F: K<=41L^2, b^2<=4L, 1/q^2<=200/L (q>=L/20) for L=2..2000")
for L in range(2, 2001):
    b = ceil_log2(L)
    J = 6 + 2 * b
    for t in (3, 4, 10, 100):
        assert J * (t + J + 8) <= 63 * L * t, (L, t)
ok(True, "F: J(t+J+8) <= 63Lt on the grid L=2..2000, t=3,4,10,100")
# certification block
Vp = 11720
m = 2 ** 14 * Vp              # coefficient of L^3
for t in (3, 4, 10, 100):
    g = t + 4
    assert (t + 4) * m <= 10 ** 9 * t
    assert 2 ** g * F(1, 64) ** (g // 2) <= F(1, 2 ** (t + 4))
ok(True, "F: (t+4)2^14 V' <= 1e9 t and majority 2^{-2g} <= 2^{-t-4}")
ok(65536 * 41 * 8 <= 22 * 10 ** 6,
   "F: selection work <= 2.2e7 L^4 t (65536*41*8 = 2.1495808e7)")
ok(F(512 * 16 * 16) * 400 * 400 * (3 + 3 + 2 * 20 + 8) <= 4 * 10 ** 5 * 400 ** 3 * 3,
   "F: recovery m_rec <= 4e5 L^3 t at L=400,t=3")
ok(10 ** 9 <= 10 ** 10, "F: C1=1e10 absorbs total sample/work 1e9")

# =========================================================================
# Block G: pairwise Bhattacharyya constants
# =========================================================================
for u in range(3, 1001):
    assert 3 * (u - 2) >= u
    assert 192 * (u + 1) <= 256 * u
ok(True, "G: 3(u-2)>=u and 192(u+1)<=256u for u=3..1000")
for u in range(3, 200):
    assert 1 - (1 - F(2, 2 ** u)) ** 2 == F(2, 2 ** (u - 1)) * (1 - F(1, 2 ** u))
ok(True, "G: 1-(1-2^{1-u})^2 = 2^{2-u}(1-2^-u)")

# =========================================================================
# Block H: exact L=2 score-blindness pair (0011, 01)
# =========================================================================
g2, s2 = [0, 0, 1, 1], [0, 1]


def read_law(w):
    h, L = len(w), 2
    out = {}
    for y in product(range(4), repeat=L):
        tot = F(0)
        for x in range(h):
            m = (y[0] == w[x]) + (y[1] == w[(x + 1) % h])
            tot += F(57) ** m
        out[y] = tot / (h * 60 ** 2)
    return out


def Tval(y, w):
    h = len(w)
    return sum(57 ** ((y[0] == w[x % h]) + (y[1] == w[(x + 1) % h])) for x in range(h))


qg, qs = read_law(g2), read_law(s2)
ok(sum(qg.values()) == 1 and sum(qs.values()) == 1, "H: read laws normalise")
lg, ls = Counter(), Counter()
for y, pr in qg.items():
    lg[Tval(y, g2)] += pr
for y, pr in qs.items():
    ls[Tval(y, g2)] += pr
ok(lg == ls, "H: T_g laws identical under q_g and q_S")
ok(lg == {4: F(1, 900), 116: F(29, 450), 3364: F(841, 900)},
   "H: grouped law {4:1/900, 116:29/450, 3364:841/900}")


def fibre_singleton(w, L):
    def spec(u):
        hh = len(u)
        return Counter(tuple(u[(x + i) % hh] for i in range(L)) for x in range(hh))
    base, h = spec(w), len(w)
    for u in product(range(4), repeat=h):
        if spec(list(u)) == base and not any(list(u) == w[s:] + w[:s] for s in range(h)):
            return False
    return True


ok(fibre_singleton(g2, 2) and fibre_singleton(s2, 2), "H: both words in C_506(2)")

# =========================================================================
# Block I: exact-window-count TV arithmetic (promise scale NOT checked)
# =========================================================================
def bcoef(L):
    return F(18432) * L ** 4 * F(19, 20) ** L


ok(bcoef(1000) < F(1, 32), "I: b_1000 < 1/32")
for L in (400, 401, 1000, 2000, 10 ** 5, 10 ** 6):
    assert F(L + 1, L) ** 4 * F(19, 20) < F(24, 25), L
ok(True, "I: b_{L+1}/b_L < 24/25 for L>=400, so b_L < 1/32 for L>=1000")
# At the stated n the TV bound is <1/16 and a 7/8-complete count test has
# acceptance >= 13/16 under the rival. The audited note calls this "not
# (P-sound)"; the missing step is n >= C0 N*, which needs an upper bound on
# N* (X5(5), OPEN). This script cannot check an unproved promise scale.
ok(F(7, 8) - F(1, 16) == F(13, 16) and F(13, 16) > F(1, 8),
   "I: at the stated n, 7/8-complete count test accepts rival with >=13/16")
print("note: n >= C0 N* at this (B,L,u) is NOT established; X5(5) is OPEN.")

# =========================================================================
# Block J: MARKext span correction arithmetic
# =========================================================================
for L in (2, 40, 100, 400, 1000):
    assert (19 * L) // 20 >= (9 * L) // 10
ok(True, "J: span 19L/20 contains 9L/10 (the audited source cap is 9L/10, not 19L/10)")

print(f"OK: regime-r1-cover audit checks passed ({CHECKS} checks)")
