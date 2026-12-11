#!/usr/bin/env python3
"""Independent finite verifier for the audit of full-read-nstar-sharp-506.md.

Standard library only.  Exact Fraction/integer arithmetic except where a
line is explicitly labelled numeric (float).

This script was written from scratch by the auditor; it does not import
the audited verifier.  It checks the finite claims of
docs/research/full-read-nstar-sharp-audit-506.md:

  * the 5% channel algebra and the exact constants K1, K2;
  * the one-defect and two-defect chi-square identities by exhaustive
    enumeration of short reads;
  * the lower-bound constant case analysis;
  * the upper-bound Bernstein constant and query-count chain;
  * the moment statistic mean/variance bound on a small exact case;
  * the reversal behaviour of scalar moments (the Fourier-product data is
    orientation sensitive: D_rev(S)(t) = D_S(-t));
  * no collision of the order-<=9 one-hot signature on bounded ranges;
  * the unit-sum lemma on a bounded range;
  * singleton own-length fibre at h = L, and primitivity of the hard
    families used by the lower bound.
"""
from fractions import Fraction
from itertools import product, combinations
import hashlib
import math

SIGMA = (0, 1, 2, 3)  # A, C, G, T
KA = (Fraction(19, 20), Fraction(1, 60), Fraction(1, 60), Fraction(1, 60))
KC = (Fraction(1, 60), Fraction(19, 20), Fraction(1, 60), Fraction(1, 60))
KG = (Fraction(1, 60), Fraction(1, 60), Fraction(19, 20), Fraction(1, 60))


def ok(msg):
    print(f"[ok] {msg}")


# ---------------------------------------------------------------- channel
ZC = tuple(KC[y] / KA[y] - 1 for y in SIGMA)
ZG = tuple(KG[y] / KA[y] - 1 for y in SIGMA)
assert all(sum(KA[y] * Z[y] for y in SIGMA) == 0 for Z in (ZC, ZG))
v = sum(KA[y] * ZC[y] ** 2 for y in SIGMA)
w = sum(KA[y] * (ZC[y] - ZG[y]) ** 2 for y in SIGMA)
assert v == Fraction(45472, 855), v
assert w == Fraction(1568, 15), w
K1 = 57 * w
K2 = 57 ** 2 * 2 * v ** 2
assert K1 == Fraction(29792, 5), K1
assert K2 == Fraction(4135405568, 225), K2
ok(f"channel: v={v}, w={w}, K1={K1}, K2={K2} (exact)")


# ------------------------------------------------- chi-square identities
def dens_one(y, Z):
    return 1 + sum(Z[a] for a in y) / len(y)


def dens_two(y, d):
    L = len(y)
    return sum((1 + ZC[y[i]]) * (1 + ZC[y[(i + d) % L]]) for i in range(L)) / L


for L in range(2, 6):
    tot = Fraction(0)
    for y in product(SIGMA, repeat=L):
        p0 = Fraction(1)
        for a in y:
            p0 *= KA[a]
        diff = dens_one(y, ZC) - dens_one(y, ZG)
        tot += p0 * diff * diff
    assert tot == w / L, (L, tot)
ok("one-defect chi-square identity E[(q_C-q_G)^2]=w/L, L=2..5 (exact)")

for L in (5, 6):
    M = (L - 1) // 2
    for d in range(1, M + 1):
        for e in range(d + 1, M + 1):
            tot = Fraction(0)
            for y in product(SIGMA, repeat=L):
                p0 = Fraction(1)
                for a in y:
                    p0 *= KA[a]
                diff = dens_two(y, d) - dens_two(y, e)
                tot += p0 * diff * diff
            assert tot == 2 * v * v / L, (L, d, e, tot)
ok("two-defect chi-square identity E[(q_d-q_e)^2]=2v^2/L, L=5,6 (exact)")


# ------------------------------------------------ lower-bound constants
a = math.log(2) / (3 * float(K1))
b = 7 / (8 * float(K2))
e = ((7 / 8) * math.log(4) + (-Fraction(1, 8) * math.log(Fraction(1, 8))
     - Fraction(7, 8) * math.log(Fraction(7, 8)))) / float(K2)
assert 0.69 / (3 * float(K1)) > 3.8e-5
assert b / 4 > 1e-8
assert a / 2.4 > 1e-8
assert a / 2 > 1e-8
# h(1/8) <= 7 ln4/16  <=>  8^8 <= 14^7
assert 8 ** 8 < 14 ** 7
# 2e/b <= 3 ln 4 for the L>64, t<ln L case
assert 2 * e / b <= 3 * math.log(4), (2 * e / b, 3 * math.log(4))
ok(f"lower constants: a={a:.3e}, b={b:.3e}, b/4={b/4:.3e}; "
   f"h(1/8)<=7ln4/16; 2e/b={2*e/b:.4f}<=3ln4={3*math.log(4):.4f}")

# the three cases are exhaustive: L<=64, or L>64 and t>=lnL, or L>64 and t<lnL
for L in (2, 3, 4, 5, 63, 64, 65, 100, 10 ** 6):
    for t in (3.0, 3.5, math.log(max(L, 2)), 50.0):
        cases = (L <= 64,
                 L > 64 and t >= math.log(L),
                 L > 64 and t < math.log(L))
        assert sum(cases) >= 1
# L<=64: lnL <= 6 ln2 < 4.2 <= 1.4 t for t>=3
for L in range(2, 65):
    assert math.log(L) <= 1.4 * 3 + 1e-12
ok("case split L<=64 / (L>64, t>=lnL) / (L>64, t<lnL) covers L>=2, t>=3")


# ------------------------------------------------ upper-bound constants
alpha = Fraction(59, 56)
CB = 8 * 81 * alpha ** 18 + Fraction(8, 3) * alpha ** 9
eightCB = 8 * CB
assert eightCB <= 14000, float(eightCB)
# query count chain: ln(2Q) + t ln2 <= 8(t+lnL)
ln18_9ln4 = math.log(18) + 9 * math.log(4)
assert ln18_9ln4 < 15.4, ln18_9ln4
for t in (3.0, 3.5, 4.0, 10.0):
    for lnL in (math.log(2), 1.0, 5.0, 50.0):
        assert ln18_9ln4 + 8 * lnL + t * math.log(2) <= 8 * (t + lnL) + 1e-12
# the note's own stated bounds only give < 15.5, which still suffices at t>=3:
# 0.7 t + 15.5 <= 8 t  for t >= 3
assert 0.7 * 3 + 15.5 <= 8 * 3
ok(f"upper constants: 8*C_B={float(eightCB):.2f} <= 14000 (exact); "
   f"ln18+9ln4={ln18_9ln4:.4f} < 15.4; final 8(t+lnL) chain holds")

# rounding: 14000 X + 1 <= 15000 X for X >= 6
for X in (Fraction(6), Fraction(7), Fraction(1000)):
    assert 14000 * X + 1 <= 15000 * X
assert 2 * (3 + math.log(2)) >= 6
ok("rounding: 14000X+1 <= 15000X for X>=6 and X=L(t+lnL)>=6")


# --------------------------------------- moment statistic mean/variance
L = 3
Mtab = {(c, y): (alpha if c == y else -Fraction(1, 56))
        for c in SIGMA for y in SIGMA}
queries = []
for r in (1, 2):
    offs_list = [(0,)] if r == 1 else [(0, 1), (0, 2)]
    for offs in offs_list:
        for pat in product(SIGMA, repeat=r):
            queries.append((offs, pat))
for word in product((0, 1, 2), repeat=L):
    rots = [word[r:] + word[:r] for r in range(L)]
    for offs, pat in queries:
        r = len(offs)
        D = sum(1 for x in range(L)
                if all(word[(x + o) % L] == pat[i] for i, o in enumerate(offs)))
        vals = []
        for clean in rots:
            for y in product(SIGMA, repeat=L):
                prob = Fraction(1, L)
                for i in range(L):
                    prob *= (Fraction(19, 20) if clean[i] == y[i]
                             else Fraction(1, 60))
                stat = sum(math.prod(Mtab[(pat[i], y[(x + offs[i]) % L])]
                                     for i in range(r))
                           for x in range(L)) / L
                vals.append((prob, stat))
        mu = sum(p * s for p, s in vals)
        assert mu == Fraction(D, L)
        var = sum(p * (s - mu) ** 2 for p, s in vals)
        assert var <= r * r * alpha ** (2 * r) / L
ok("moment statistic: E[T]=D/L and Var<=r^2 alpha^(2r)/L, DNA L=3, r<=2 (exact)")


# ------------------------------------------------------ reversal behaviour
def fcode(word):
    return tuple((1, 2, 3, 4)[x] for x in word)


def scalar_moments(word, maxr):
    L = len(word)
    f = fcode(word)
    out = {}
    for r in range(1, maxr + 1):
        for t in product(range(L), repeat=r):
            out[(r, t)] = sum(math.prod(f[(x + o) % L] for o in t)
                             for x in range(L))
    return out


def rots(word):
    return [word[r:] + word[:r] for r in range(len(word))]


S = (0, 0, 1, 2)  # A A C G
R = tuple(reversed(S))  # G C A A
assert R not in rots(S)
mS = scalar_moments(S, len(S))
mR = scalar_moments(R, len(R))
for (r, t) in mS:
    assert mR[(r, t)] == mS[(r, tuple((-o) % len(S) for o in t))]
assert any(mR[k] != mS[k] for k in mS)
ok("reversal: D_rev(S)(t)=D_S(-t) and is not pointwise equal for S=AACG (so the "
   "uniqueness hypothesis is orientation sensitive)")


# ---------------------------- order-<=9 one-hot signature collision search
def subsets(L, K):
    others = list(range(1, L))
    out = []
    for size in range(0, min(K, L) + 1):
        for comb in combinations(others, size):
            out.append((0,) + comb)
    return out


def sig_hash(word, subs, q):
    h = hashlib.blake2b(digest_size=16)
    L = len(word)
    for U in subs:
        counts = [0] * (q ** len(U))
        for x in range(L):
            code = 0
            for u in U:
                code = code * q + word[(x + u) % L]
            counts[code] += 1
        h.update(bytes(U))
        h.update(str(counts).encode())
    return h.digest()


def search_collisions(q, L, K=9):
    subs = subsets(L, K)
    seen = {}
    for word in product(range(q), repeat=L):
        if min(rots(word)) != word:
            continue
        hh = sig_hash(word, subs, q)
        assert hh not in seen, (q, L, seen.get(hh), word)
        seen[hh] = word
    return len(seen)


counts = []
for q, maxL in ((2, 12), (3, 8), (4, 7)):
    for L in range(2, maxL + 1):
        counts.append(search_collisions(q, L))
ok(f"no order<=9 one-hot signature collision on q-ary lengths: binary<=12, "
   f"ternary<=8, DNA<=7 ({len(counts)} cases, keyed by the actual (U,pattern) data)")


# ------------------------------------------------------- unit-sum lemma
for d in range(2, 61):
    units = {u for u in range(d) if math.gcd(u, d) == 1}
    reach = set(units)
    for _ in range(2):
        reach |= {(x + u) % d for x in reach for u in units}
    assert reach == set(range(d)), d
ok("unit-sum lemma: every residue mod d is a sum of <=3 units, d<=60 (exhaustive)")


# ----------------------------- singleton fibre at h=L, hard families
for L in range(2, 5):
    groups = {}
    for word in product(SIGMA, repeat=L):
        key = tuple(sorted(rots(word)))
        groups.setdefault(key, set()).add(min(rots(word)))
    assert all(len(s) == 1 for s in groups.values())
ok("singleton own-length fibre at h=L for all DNA words L<=4 (exhaustive)")

for L in range(2, 81):
    # one-defect pair: one C, so a repetition factor would divide 1
    for word in ((0,) * (L - 1) + (1,), (0,) * (L - 1) + (2,)):
        assert len(set(rots(word))) == L, ("primitive", L)
    # two-defect family: two C's, factor 2 is excluded by d != L/2
    for d in range(1, (L - 1) // 2 + 1):
        word = tuple(1 if i in (0, d) else 0 for i in range(L))
        assert len(set(rots(word))) == L, ("primitive", L, d)
ok("hard families are primitive (L rotations distinct) for L<=80")

# ------------------------------------- orientation scope (double strand)
# If a read may come from either strand, the one-read law is
# qbar_S = (q_S + q_revcomp(S))/2, hence qbar_S = qbar_revcomp(S) exactly.
COMP = {0: 3, 1: 2, 2: 1, 3: 0}  # A<->T, C<->G


def revcomp(word):
    return tuple(COMP[x] for x in reversed(word))


def noisy_read_law(word):
    """Exact single-strand read law at 5% substitution, L = len(word)."""
    L = len(word)
    law = {}
    for y in product(SIGMA, repeat=L):
        p = Fraction(0)
        for r in range(L):
            pr = Fraction(1, L)
            for i in range(L):
                pr *= KA[y[i]] if word[(i + r) % L] == y[i] else Fraction(1, 60)
            p += pr
        law[y] = p
    return law


for L in (3, 4):
    for S in product(SIGMA, repeat=L):
        if min(rots(S)) != S:
            continue
        qS = noisy_read_law(S)
        qR = noisy_read_law(revcomp(S))
        mixS = {y: (qS[y] + qR[y]) / 2 for y in qS}
        mixR = {y: (qR[y] + qS[y]) / 2 for y in qR}
        assert mixS == mixR
    # explicit non-palindromic example: AAAC vs its reverse complement GTTT
    S = (0, 0, 0, 1)
    assert revcomp(S) not in rots(S)
    assert noisy_read_law(S) != noisy_read_law(revcomp(S))
ok("orientation scope: for S=AAAC, revcomp(S)=GTTT is not a rotation and the "
   "single-strand laws differ, while the double-strand laws (q_S+q_revcomp(S))/2 "
   "coincide exactly (L=3,4 exhaustive)")


print("OK: all blaudit checks passed")
