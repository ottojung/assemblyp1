#!/usr/bin/env python3
"""Exact finite verifier for the independent audit of x10-cand3-r1-506.md.

Written independently of verify_506_x10_cand3_r1.py. Standard library
and fractions.Fraction only. Exact integer/Fraction arithmetic; no
floating point in any decision; no randomness (every search below is
exhaustive over a stated finite set or a deterministic boundary check,
labelled finite evidence for the listed instances only).

Blocks:
[A2] channel constants recomputed from eps = 1/20 (y0 = eps/3,
     x0 = 1 - eps), the exact-lag and block signal intervals, the
     E|C_r| identity, and the directed-pair totals (exhaustive over
     all 3-subsets for L <= 12, evidence for the counting identity);
[B2] certified e/ln2 brackets with rational tails;
[V2] voting/block/SS-FFT threshold inequalities in polynomial form;
[H2] hypercontractivity: discriminant, single-variable polynomial
     identity on an integer grid, standardized Bernoulli moments
     recomputed from p, and the Berry-Esseen sample threshold;
[S2] final error/success fractions and the repaired Skellam bound;
[T2] exact counterexample to TV(P x Q, Q x P) = TV(P, Q) used in the
     repair of Lemma 6.4 of the audited note (9/20 -> 2/5);
[C2] finite instances: R1/R0 mirror pairs (peak sets, C-set periods),
     block-partition separation, the SS-FFT top-down block choice at
     one analogous finite L, and a brute-force mean-formula check at
     one L = 5 instance (evidence for that instance only).
"""
from fractions import Fraction
from itertools import combinations, product
from math import factorial

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


B0 = 2000

# ---------------------------------------------------------------- [A2]
eps = Fraction(1, 20)
y0 = eps / 3
x0 = 1 - eps
d0 = x0 - y0
ok(y0 == Fraction(1, 60) and x0 == Fraction(19, 20) and d0 == Fraction(14, 15),
   "[A2] eps=1/20 gives y0=1/60, x0=19/20, d0=14/15")
ok(d0 ** 3 == Fraction(2744, 3375)
   and 6 * y0 * d0 ** 2 == Fraction(98, 1125)
   and 15 * y0 * d0 ** 2 == Fraction(49, 225),
   "[A2] d0^3=2744/3375, 6y0d0^2=98/1125, 15y0d0^2=49/225")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135)
   and d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
   "[A2] exact-lag signal interval [98/135, 3038/3375]")
ok(d0 ** 3 - 15 * y0 * d0 ** 2 == Fraction(2009, 3375)
   and d0 ** 3 + 15 * y0 * d0 ** 2 == Fraction(3479, 3375)
   and Fraction(3479, 3375) <= 2,
   "[A2] block signal forms 2009/3375 and 3479/3375 <= 2")
ok(Fraction(4, 5) - 2 * Fraction(49, 225) == Fraction(82, 225)
   and Fraction(82, 225) >= Fraction(1, 4),
   "[A2] normalized block mean coefficient 82/225 >= 1/4")
ok(Fraction(3038, 3375) + Fraction(3, 10) == Fraction(8101, 6750)
   and Fraction(8101, 6750) <= Fraction(5, 4)
   and Fraction(98, 135) - Fraction(3, 10) == Fraction(23, 54),
   "[A2] G1 endpoints: upper 8101/6750 <= 5/4, lower 23/54")
# E|C_r| at h = L: exactly 3 clean-C positions (prob x0) and L-3
# clean-non-C positions (prob y0 = eps/3 each).
for L in (2, 3, 100, 10000, 10 ** 8):
    lhs = 3 * x0 + (L - 3) * y0
    ok(lhs == L * y0 + 3 * d0 and lhs >= Fraction(L, 60),
       "[A2] E|C_r| = L/60 + 3d0 >= L/60 at L=%d (non-C rate eps/3=1/60)" % L)
ok(y0 ** 2 == Fraction(1, 3600) and 3600 ** 2 == 12960000,
   "[A2] y0^2 = 1/3600 and 3600^2 = 12960000 (SPARSE-EXACT constants)")
# Directed pair totals: for every 3-subset of Z_L (L <= 12),
# sum_d N_pair(d) = 9 and sum_{d != 0} N_pair(d) = 6 (finite evidence
# for the counting identity proved in the text).
pair_ok = True
for L in range(3, 13):
    for cs in combinations(range(L), 3):
        tot = 0
        tot_nz = 0
        for i in cs:
            for j in cs:
                tot += 1
                if (j - i) % L != 0:
                    tot_nz += 1
        if not (tot == 9 and tot_nz == 6):
            pair_ok = False
ok(pair_ok,
   "[A2] pair totals 9 and 6 for all 3-subsets, L=3..12 (finite evidence)")

# ---------------------------------------------------------------- [B2]
part4 = sum(Fraction(1, factorial(k)) for k in range(4))
ok(part4 == Fraction(8, 3) and Fraction(8, 3) > Fraction(12, 5),
   "[B2] e > 8/3 > 12/5 (four series terms, all positive)")
ok(Fraction(12, 5) ** 3 > 2 and Fraction(12, 5) ** 4 > 32,
   "[B2] (12/5)^3 > 2 and (12/5)^4 > 32")
part9 = sum(Fraction(1, factorial(k)) for k in range(10))
tail9 = Fraction(1, factorial(10)) * Fraction(11, 10)
ok(part9 + tail9 < 3, "[B2] e < 3 (partial sum to k=9 plus geometric tail)")
ok(Fraction(1769472000, 44500) > 4 and Fraction(200000, 44500) > 4,
   "[B2] 1769472000/44500 > 4 and 200000/44500 > 4")
lo2 = 2 * sum(Fraction(1, 3 ** j) / j for j in (1, 3, 5))
hi2 = lo2 + 2 * Fraction(1, 7) * Fraction(1, 3 ** 7) / Fraction(8, 9)
ok(lo2 > Fraction(69, 100) and hi2 < Fraction(7, 10),
   "[B2] 69/100 < ln 2 < 7/10 (atanh(1/3) series, three terms plus tail)")

# ---------------------------------------------------------------- [V2]
ok(658 ** 2 >= 432000 and Fraction(5, 4) * 658 <= 823,
   "[V2] sqrt(432000) <= 658 and (5/4)*658 <= 823")
ok(13168 == 8 * 823 * 2 and 13168 ** 2 == 173396224
   and 13168 ** 4 <= 4 * 10 ** 16,
   "[V2] SVOTE threshold: 13168^4 <= 4*10^16")
ok(8192 == 4 * 2048 and 65536 ** 4 == 2 ** 64 and 2 ** 64 <= 10 ** 20,
   "[V2] BLOCK_M threshold: 65536^4 = 2^64 <= 10^20")
ok(1646 <= 10 ** 18 and Fraction(1646, 10 ** 18) <= Fraction(1, 8)
   and 13168 ** 4 <= 10 ** 72,
   "[V2] A0 threshold: 1646/10^18 <= 1/8 and 13168^4 <= 10^72")
ok(3 * (2 * 10 ** 8) ** 2 >= 16 * 8000 * 108000 ** 2,
   "[V2] Chebyshev (F+F') threshold at L >= 2*10^8")
ok(432000 * 4096 == 1769472000
   and 64 * 337500 * 1769472000 <= (2 * 10 ** 8) ** 2,
   "[V2] A0 sigma threshold 1769472000 and delta^2/Lambda <= 1/64 form")
# Repaired Poisson-coupling bound of audit repair R-A2: with the
# correct deterministic bound Lambda <= 2*theta one gets
# TV <= 8*theta/L^2, still <= 1/20 at theta < 1769472000, L >= 2*10^8.
ok(8 * 1769472000 * 20 <= (2 * 10 ** 8) ** 2,
   "[V2] repaired Poisson bound 8*theta/L^2 <= 1/20 (160*1769472000 <= (2*10^8)^2)")
ok(1775 ** 2 >= 3145728 and 2 * 1775 == 3550
   and 28400 ** 2 <= 10 ** 10 and (28400 ** 2) ** 2 <= 10 ** 20,
   "[V2] SS-FFT thresholds: 2*sqrt(3145728) <= 3550, 28400^2 <= 10^10")
ok(Fraction(16, 3) <= 6 and Fraction(3, 1) + Fraction(7, 10) <= 4,
   "[V2] SS-FFT time-cap arithmetic: (4/3)*4 <= 6")

# ---------------------------------------------------------------- [H2]
ok(31 ** 2 <= 4 * 12 * 22,
   "[H2] hypercontractive discriminant: 31^2 = 961 <= 1056 = 4*12*22")
# Single-variable identity on an integer grid (exact): for integers
# a, b, (a^2+9b^2)^2 - (a^4 + 6a^2b^2 + 31|a||b|^3 + 59b^4)
# equals b^2(12a^2 - 31|a||b| + 22b^2), and the bracket is >= 0
# because its discriminant is <= 0 ([H2] first check) and 12 > 0.
ident_ok = True
for a in range(-4, 5):
    for b in range(-4, 5):
        lhs = (a * a + 9 * b * b) ** 2 - (a ** 4 + 6 * a * a * b * b
                                         + 31 * abs(a) * abs(b) ** 3
                                         + 59 * b ** 4)
        rhs = b * b * (12 * a * a - 31 * abs(a) * abs(b) + 22 * b * b)
        if lhs != rhs or lhs < 0:
            ident_ok = False
ok(ident_ok,
   "[H2] single-variable identity and PSD bracket on integer grid -4..4")
# Standardized Bernoulli moments recomputed from p: with q = 1-p,
# m3 = (1-2p)/sqrt(pq) (checked squared) and m4 = (1-3pq)/(pq).
for p, m3sq, m4 in ((Fraction(1, 60), Fraction(3364, 59), Fraction(3423, 59)),
                    (Fraction(19, 20), Fraction(324, 19), Fraction(343, 19))):
    q = 1 - p
    ok((1 - 2 * p) ** 2 / (p * q) == m3sq and m3sq <= Fraction(31, 4) ** 2
       and (1 - 3 * p * q) / (p * q) == m4 and m4 <= 59,
       "[H2] standardized moments at p=%s: m3^2=%s <= (31/4)^2, m4=%s <= 59"
       % (p, m3sq, m4))
ok(Fraction(59, 3600) >= Fraction(1, 64) and 64 ** 3 == 262144,
   "[H2] min p(1-p) = 59/3600 >= 1/64")
ok(9 ** 6 == 531441 and 27 ** 4 == 531441 and 27 ** 3 == 19683
   and 19683 <= 20000,
   "[H2] 9^6 = 27^4 = 531441 and third-moment constant 27^3 <= 20000")
ok(Fraction(20000, 640000) == Fraction(1, 32) and 640000 ** 2 == 409600000000,
   "[H2] Berry-Esseen threshold: 20000/sqrt(n) <= 1/32 iff n >= 640000^2")

# ---------------------------------------------------------------- [S2]
ok(Fraction(7, 8) * Fraction(13, 32) == Fraction(91, 256)
   and Fraction(91, 256) > Fraction(1, 8)
   and Fraction(165, 256) < Fraction(7, 8),
   "[S2] SVOTE error 91/256 > 1/8, success 165/256 < 7/8")
ok(Fraction(19, 32) < Fraction(7, 8),
   "[S2] BLOCK_M / SS-FFT success 19/32 < 7/8")
ok(Fraction(7, 8) * Fraction(17, 60) == Fraction(119, 480)
   and Fraction(119, 480) > Fraction(1, 8)
   and Fraction(361, 480) < Fraction(7, 8),
   "[S2] A0 error 119/480 > 1/8, success 361/480 < 7/8")
ok(Fraction(1, 112) <= Fraction(1, 100)
   and Fraction(1, 2) * (1 - Fraction(1, 5)) == Fraction(2, 5)
   and Fraction(2, 5) - Fraction(1, 20) == Fraction(7, 20)
   and Fraction(7, 20) >= Fraction(17, 60)
   and Fraction(1, 3) - Fraction(1, 20) == Fraction(17, 60),
   "[S2] repaired Skellam bound 2/5 still gives 7/20 >= 17/60")
ok(Fraction(13, 32) == Fraction(7, 16) - Fraction(1, 32),
   "[S2] Phi(-1/8) - 1/32 >= 13/32 from Phi(-1/8) >= 7/16")

# ---------------------------------------------------------------- [T2]
# Exact counterexample to TV(P x Q, Q x P) = TV(P, Q) (used in audit
# repair R-A1): P = (1,5,5)/11, Q = (5,1,5)/11 on three points.
P = [Fraction(1, 11), Fraction(5, 11), Fraction(5, 11)]
Q = [Fraction(5, 11), Fraction(1, 11), Fraction(5, 11)]


def tv(p, q):
    return sum(abs(a - b) for a, b in zip(p, q)) / 2


def prod(p, q):
    return [a * b for a in p for b in q]


ok(tv(P, Q) == Fraction(4, 11) and tv(prod(P, Q), prod(Q, P)) == Fraction(64, 121),
   "[T2] TV(P,Q)=4/11 but TV(PxQ,QxP)=64/121 > 4/11 (equality claim false)")
ok(tv(prod(P, Q), prod(Q, P)) <= 2 * tv(P, Q),
   "[T2] repaired bound TV(PxQ,QxP) <= 2 TV(P,Q) holds on the instance")

# ---------------------------------------------------------------- [C2]
def cset_of(gaps):
    out, pos = [], 0
    for g in gaps:
        out.append(pos)
        pos += g
    return out


def pk_of(gaps, L):
    vals = set()
    for g in gaps:
        for v in (g, L - g):
            if 1 <= v <= B0:
                vals.add(v)
    return frozenset(vals)


def shift_invariant(cset, L):
    s = set(cset)
    return any({(c + r) % L for c in cset} == s for r in range(1, L))


L = 10000
for gaps in ((9, 3000, 6991), (9, 6991, 3000)):
    ok(sum(gaps) == L and pk_of(gaps, L) == frozenset({9}),
       "[C2] R1 instance %s: sums to L, Pk={9}" % (gaps,))
    ok(not shift_invariant(cset_of(gaps), L),
       "[C2] R1 instance %s: no nonzero C-set period" % (gaps,))
L = 20000
for gaps in ((3000, 4000, 13000), (4000, 3000, 13000)):
    ok(sum(gaps) == L and pk_of(gaps, L) == frozenset(),
       "[C2] R0 instance %s: sums to L, Pk empty" % (gaps,))
    ok(not shift_invariant(cset_of(gaps), L),
       "[C2] R0 instance %s: no nonzero C-set period" % (gaps,))


def group_index(lag, L, M):
    # index of lag in the equal-as-possible contiguous partition of
    # {1..L-1} \ {L-9}, computed arithmetically (no list build).
    n = L - 2
    pos = lag - 1 - (1 if lag > L - 9 else 0)
    base, rem = divmod(n, M)
    start = 0
    for j in range(M):
        sz = base + (1 if j < rem else 0)
        if start <= pos < start + sz:
            return j
        start += sz
    raise AssertionError("lag not found")


ok(group_index(3000, 100000, 2) != group_index(100000 - 3009, 100000, 2)
   and group_index(3000, 100000, 3) != group_index(100000 - 3009, 100000, 3),
   "[C2] partition instance L=100000, M=2,3: spike/mirror separated")


# SS-FFT top-down block choice at one analogous finite L (evidence
# for the indexing pattern only): L=5000000, b=ceil(sqrt(L)) > 2000,
# lags A9 from the top in groups of b; check the second-from-bottom
# full group J, its smallest lag a*, and c* = L-9-a* in a distinct
# full group, with a*, c* in the R1 middle range for this instance.
def ss_instance(L):
    import math as _m
    b = _m.isqrt(L)
    if b * b < L:
        b += 1
    lags = [a for a in range(1, L) if a != L - 9]
    groups = []
    top = len(lags)
    while top - b >= 0:
        groups.append(lags[top - b:top])
        top -= b
    groups.reverse()  # bottom full group first
    J = groups[1]
    a_star = J[0]
    c_star = L - 9 - a_star
    Jp = None
    for g in groups:
        if c_star in g:
            Jp = g
            break
    return b, J, Jp, a_star, c_star


b, J, Jp, a_star, c_star = ss_instance(5000000)
ok(len(J) == b and Jp is not None and len(Jp) == b and Jp is not J
   and b <= a_star < 3 * b and 9 + a_star + c_star == 5000000
   and a_star > B0 and c_star > B0 and a_star < 5000000 - B0
   and c_star < 5000000 - B0,
   "[C2] SS-FFT block-choice instance L=5000000: a* in [b,3b), distinct full groups")


# Brute-force mean formula at one L=5 instance (evidence only):
# S has C-set {0,1,3}; candidate offsets {0,2,3}. Direct enumeration
# over all reads y in {A,C,G,T}^5 and all rotations, exact probs.
def brute_mean():
    L = 5
    S = ["C", "C", "A", "C", "A"]
    offs = [0, 2, 3]
    total = Fraction(0)
    for y in product("ACGT", repeat=L):
        py = Fraction(0)
        for r in range(L):
            prob = Fraction(1, L)
            for j in range(L):
                clean = S[(r + j) % L]
                prob *= Fraction(19, 20) if y[j] == clean else Fraction(1, 60)
            py += prob
        f = sum(1 for t in range(L)
                if all(y[(t + o) % L] == "C" for o in offs))
        total += py * f
    return total


def formula_mean():
    L = 5
    S_c = {0, 1, 3}
    offs = [0, 2, 3]
    pairs = [(offs[1] - offs[0]) % L, (offs[2] - offs[1]) % L,
             (offs[0] - offs[2]) % L]
    pg = sum(sum(1 for c in S_c if (c + d) % L in S_c) for d in pairs)
    n3 = sum(1 for t in range(L)
             if {(t + o) % L for o in offs} == S_c)
    return L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d0 ** 2 * pg + d0 ** 3 * n3


ok(brute_mean() == formula_mean(),
   "[C2] brute-force mean formula agrees at the L=5 instance (offsets 0,2,3)")

print("OK: all x10-cand3-r1-audit checks passed (%d checks)" % CHECKS)
