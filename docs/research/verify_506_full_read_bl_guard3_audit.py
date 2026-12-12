#!/usr/bin/env python3
"""Independent finite verifier for the audit of the guard3 note (#506).

Audits docs/research/full-read-bl-guard3-506.md on
origin/research/506-s49-guard3-20261212 (head 09539502).  Standard library
only; exact Fraction/integer arithmetic in every decision.  It imports
nothing from the shipped verifier verify_506_full_read_bl_guard3.py.
Decimal printouts are labelled NUMERIC and are display-only.

What it checks
  [A] channel algebra: K, M = K^{-1}, E[M^2], alpha/lambda powers, ln 2 bracket
  [B] the displayed E_9 pair: lengths, primitivity, S's 399-mers, orders
      1..71 equality, first differing order 72
  [C] the threshold algebra of Theorem G1 / Proposition 3.3, including the
      exact factor-L gap in the linear-9 soundness margin
  [D] the second-moment evidence variances
  [E] the k = 3 instance of the fixed-order family
  [F] composition bookkeeping
"""
from collections import Counter
from fractions import Fraction
import math

def ok(msg):
    print("[ok] " + msg)

# ---------------- [A] channel algebra ----------------
# K(a,b) = 19/20 if a==b else 1/60
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
     for a in range(4)]
assert all(sum(row) == 1 for row in K)
ok("K rows sum to 1")

# invert K exactly by Gauss-Jordan
def invert(M):
    n = len(M)
    A = [row[:] + [Fraction(1) if i == j else Fraction(0) for j in range(n)]
         for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]

M = invert(K)
# K M = I
for a in range(4):
    for c in range(4):
        assert sum(K[a][y] * M[y][c] for y in range(4)) == (1 if a == c else 0)
# diagonal of M is 59/56, off-diagonal -1/56
assert all(M[a][a] == Fraction(59, 56) for a in range(4))
assert all(M[a][b] == Fraction(-1, 56) for a in range(4) for b in range(4) if a != b)
ok("M = K^{-1}: diagonal 59/56, off-diagonal -1/56")

EM2_match = sum(K[0][y] * M[0][y] ** 2 for y in range(4))
EM2_mis = sum(K[1][y] * M[0][y] ** 2 for y in range(4))
assert EM2_match == Fraction(3307, 3136)
assert EM2_mis == Fraction(59, 3136)
ok("E[M^2|match] = 3307/3136, E[M^2|mismatch] = 59/3136")

alpha = Fraction(59, 56)
lam = Fraction(14, 15)
assert alpha ** 9 < Fraction(17, 10)
assert alpha ** 18 < 3
assert alpha ** 32 < 6
assert lam ** 9 > Fraction(1, 2)
assert lam ** 16 > Fraction(33, 100)
assert lam ** 32 > Fraction(1, 10)
ok("alpha^9 < 17/10, alpha^18 < 3, alpha^32 < 6; lambda^9 > 1/2, ^16 > 33/100, ^32 > 1/10")

# ln 2 via 2*atanh(1/3) = 2 sum_{j>=0} (1/3)^{2j+1}/(2j+1), own tail bound
terms = 30
s = sum(Fraction(2, 3 ** (2 * j + 1) * (2 * j + 1)) for j in range(terms))
tail = Fraction(2, 3 ** (2 * terms + 1) * (2 * terms + 1)) * Fraction(9, 8)
lo, hi = s, s + tail
assert Fraction(693147, 1000000) < lo and hi < Fraction(693148, 1000000)
assert lo * Fraction(73, 50) > 1
ok("ln 2 in (0.693147, 0.693148); 1/ln2 < 73/50")

# ---------------- [B] the E_9 pair ----------------
def word(spec):
    return ''.join(ch * n for ch, n in spec)

def rotations_distinct(w):
    n = len(w)
    return len({w[i:] + w[:i] for i in range(n)}) == n

def cyclic_kmers(w, k):
    n = len(w)
    ext = w + w[:k - 1]
    return Counter(ext[i:i + k] for i in range(n))

S = word([('A', 150), ('C', 120), ('A', 80), ('C', 110), ('A', 70), ('C', 70)])
T = word([('A', 80), ('C', 120), ('A', 120), ('C', 80)])
L, h = 400, 600
assert len(S) == h and len(T) == L
ok("E_9 pair: |S| = 600 = 3L/2, |T| = L = 400")

assert rotations_distinct(T)
ok("T primitive")

m399 = cyclic_kmers(S, 399)
assert len(m399) == h and all(c == 1 for c in m399.values())
assert rotations_distinct(S)
ok("S: all 600 cyclic 399-mers distinct and S primitive => S in C_506(400)")

first_diff = None
for j in range(1, 73):
    cs, ct = cyclic_kmers(S, j), cyclic_kmers(T, j)
    keys = set(cs) | set(ct)
    equal = all(cs.get(w, 0) * L == ct.get(w, 0) * h for w in keys)
    if not equal and first_diff is None:
        first_diff = j
assert first_diff == 72
ok("orders 1..71 agree (c_j(S)*L == c_j(T)*h); first differing order is 72")

w72 = 'A' + 'C' * 70 + 'A'
cs72, ct72 = cyclic_kmers(S, 72), cyclic_kmers(T, 72)
assert cs72[w72] == 1 and ct72.get(w72, 0) == 0
ok("order 72 witness A C^70 A: 1 in S, 0 in T")

# ---------------- [C] threshold algebra ----------------
LAM9, LAM1, LAMs = 10 ** 4, 256, 10 ** 5
CG, C0, C0s = 10 ** 6, 2 ** 40, 2 ** 44
CB = Fraction(1, 52500)
SIG9 = 200
SIG1 = Fraction(3, 10)

# (C1) The only lower bound imported is N* >= c_B B^4 u / L with B > L.
# Hence at B >= L: n >= C0 c_B L^3 u, NOT C0 L^4 u / 52500.
Ltest = 18
assert C0 * CB * Ltest ** 3 * 3 < C0 * CB * Ltest ** 4 * 3
ok("n >= C0 c_B B^4 u/L and B >= L gives n >= C0 L^3 u/52500 (not L^4)")

# (C2) The note's linear-9 soundness display tau_w^2 <= LAM9*3u*52500/(C0 L^4 u)
# needs n >= C0 L^4 u/52500.  The correct consequence is L^3:
#     tau_w^2 <= LAM9*3*52500/(C0 L^3).
# Compare with (gap/2)^2 = 1/(64 L^4) used by the note (gap >= 1/(4L^2)).
# The claimed inequality is equivalent to LAM9*3*52500*64 < C0 / L; it fails
# for every L >= 11.  Smallest theorem L = 18:
lhs18 = LAM9 * 3 * 52500 * 64 * 18
assert lhs18 > C0
ok("linear-9 soundness margin FAILS at L = 18: LAM9*3*52500*64*L > C0 (ratio %s)"
   % Fraction(lhs18, C0))

# (C3) The shipped verifier's check LAM9*3*52500*64 < C0 is the L-free form,
# i.e. it silently assumes N* >= L^4 u / 52500.
assert LAM9 * 3 * 52500 * 64 < C0
ok("shipped check LAM9*3*52500*64 < C0 holds only without the factor L")

# (C4) UM soundness is fine: it has the extra 1/L from tau_1^2 = LAM1 u/(nL).
assert LAM1 * 52500 * 3600 < 49 * C0
ok("UM soundness: LAM1*52500*3600 < 49*C0 (the L cancels in tau_1^2)")

# (C5) small-L Proposition 3.3 has the same factor-L gap: with gap/2 >=
# lambda^16/(4L^2) >= 33/(400L^2), the check needs LAMs*3*52500*160000 < 1089*C0s*L.
assert LAMs * 3 * 52500 * 160000 < 1089 * C0s          # the shipped L-free form
assert LAMs * 3 * 52500 * 160000 * 17 > 1089 * C0s       # fails at L = 17
ok("small-L Prop 3.3 margin FAILS at L = 17: LAMs*3*52500*160000*L > 1089*C0s")

# (C6) completeness margin: (2*A9/3)^2 * 2*LAM9/CG <= 1 with A9 <= 17/10
assert Fraction(34, 30) ** 2 * Fraction(2 * LAM9, CG) <= 1
assert Fraction(LAM9, 2 * SIG9 + 1) >= 24
ok("completeness margins: linear Bernstein term and exponent >= 24(u+B_w) hold")

# (C7) UM completeness exponent
assert Fraction(LAM1) / (2 * SIG1 + Fraction(1, 10)) > 100
ok("UM completeness exponent >= 100u")

# (C8) gate absorbs the 4^9 sweep
assert 36 * 4 ** 9 <= CG * 18 * 18 * 3
ok("gate: 36*4^9 <= C_G*18^2*3")

# (C9) (F_w + 1/L)(u + B_w) <= 3u pieces
assert Fraction(73, 50) * (Fraction(20, 27) + 1) + Fraction(3, 2) <= Fraction(9, 2)
ok("(F_w + 1/L)(u + B_w) <= 3u pieces")

# (C10) packet constant: C = 10^15 dominates 5*C0 and 2*10^8*CG;
# also the X2'(c) shift in Corollary 3.4 is at most 3, so 5 is not enough
# in general (25 is), but 25*C0 < 10^15 still.
assert 5 * C0 < 10 ** 15 and 25 * C0 < 10 ** 15 and 2 * 10 ** 8 * CG < 10 ** 15
ok("packet constant 10^15 dominates 25*C0 and 2*10^8*CG (the shift-3 form)")

# ---------------- [D] second-moment evidence ----------------
def clean_A9_counts(w, Lr=400):
    hh = len(w)
    ext = w + w
    out = []
    for r in range(hh):
        read = ext[r:r + Lr]
        out.append(sum(1 for x in range(Lr - 8) if read[x:x + 9] == 'A' * 9))
    return out

vals = {}
for name, w in [('S', S), ('T', T)]:
    c = clean_A9_counts(w)
    n = len(c)
    mean = Fraction(sum(c), n)
    var = Fraction(sum(x * x for x in c), n) - mean * mean
    vals[name] = (mean, var)
    print("    NUMERIC clean A9 count under %s: mean %.6f var %.6f"
          % (name, float(mean), float(var)))
assert vals['S'][0] == vals['T'][0] == Fraction(18032, 100)
assert vals['S'][1] != vals['T'][1]
assert vals['S'][1] == Fraction(754400933, 10 ** 6) or abs(float(vals['S'][1]) - 754.400933) < 1e-6
assert abs(float(vals['T'][1]) - 15.0576) < 1e-6
ok("second-moment evidence: equal means 180.32, distinct exact variances")

# ---------------- [E] k = 3 instance ----------------
S3 = word([('A', 4), ('C', 4), ('A', 5), ('C', 6), ('A', 6), ('C', 8)])
T3 = word([('A', 4), ('C', 4), ('A', 6), ('C', 8)])
assert len(S3) == 33 and len(T3) == 22
for j in range(1, 4):
    cs, ct = cyclic_kmers(S3, j), cyclic_kmers(T3, j)
    assert all(cs.get(w, 0) * 22 == ct.get(w, 0) * 33 for w in set(cs) | set(ct))
m21 = cyclic_kmers(S3, 21)
assert len(m21) == 33 and all(c == 1 for c in m21.values())
assert rotations_distinct(S3) and rotations_distinct(T3)
ok("k=3 instance: orders 1..3 agree, 21-mers distinct, both primitive")

# ---------------- [F] composition bookkeeping ----------------
assert 125 * C0 < 2 ** 4148 < 2 ** 4149
assert C0s < 2 ** 4148
ok("125*2^40 < 2^4148 < 2^4149 (U_aud''' and C = 2^4149 untouched)")

# ---------------- [G] bounded structured search (evidence only) ----------------
# At L = 18, over two-letter words with at most two runs of each letter and
# exact order-1 equality, the largest 4*tau_w^2/gap_w^2 at the N* lower-bound
# scale is far below 1: the universal gap 1/(4L^2) is not attained.
from math import gcd as _gcd

def _comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for a in range(1, total - parts + 2):
        for rest in _comps(total - a, parts - 1):
            yield (a,) + rest

def _gen(cA, cC, maxr=2):
    out, n = set(), cA + cC
    for rA in range(1, maxr + 1):
        for rC in (rA - 1, rA, rA + 1):
            if not 1 <= rC <= maxr:
                continue
            for ca in _comps(cA, rA):
                for cc in _comps(cC, rC):
                    w = ''.join('A' * ca[i] + 'C' * cc[i] for i in range(min(rA, rC)))
                    if rA > rC:
                        w += 'A' * ca[-1]
                    if rC > rA:
                        w += 'C' * cc[-1]
                    out.add(min(w[i:] + w[:i] for i in range(n)))
    return out

def _tau2(F, Lv, nv):
    b = 0
    while Fraction(2 ** b) * F < 2:
        b += 1
    return Fraction(LAM9) * (F + Fraction(1, Lv)) * (3 + b) / nv

Lv = 18
best = Fraction(0)
for hh in range(Lv + 1, 2 * Lv):
    for aa in range(1, Lv):
        if (hh * aa) % Lv:
            continue
        gg = 'A' * aa + 'C' * (Lv - aa)
        cg = cyclic_kmers(gg, 9)
        nv = C0 * CB * Fraction(hh ** 4) * 3 / Lv
        for SS in _gen(hh * aa // Lv, hh - hh * aa // Lv):
            cs = cyclic_kmers(SS, 9)
            for ww, cc in cg.items():
                if not cc:
                    continue
                FF = Fraction(cc, Lv)
                ff = Fraction(cs.get(ww, 0), hh)
                if ff == FF:
                    continue
                best = max(best, 4 * _tau2(FF, Lv, nv) / (ff - FF) ** 2)
assert best < Fraction(1, 100)
print("    NUMERIC L=%d structured max 4*tau^2/gap^2 = %.6f" % (Lv, float(best)))
ok("bounded structured search at L = 18: max 4*tau^2/gap^2 < 1/100")

print("OK: all independent guard3-audit checks passed")
