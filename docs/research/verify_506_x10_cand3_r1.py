#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3-r1-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision; no randomness (every
search below is exhaustive or a deterministic boundary sweep, labelled
finite evidence for the listed instances only).

Blocks:
[A] channel/sign constants: d0^3, pair-sum bounds, the exact-lag and
    block signal intervals, the hypercontractivity moment bounds for
    standardized Bernoulli variables;
[B] certified e/ln2 brackets (series bounds with rational tails) and
    the exponent inequalities used in the good-event bounds;
[V] voting threshold inequalities for SVOTE and for the anchor-free
    sampled-triple class (polynomial forms valid for all large L,
    with the stated thresholds);
[H] hypercontractivity constants: the single-variable quadratic-form
    discriminant, 9^6 = 27^4, and the Berry-Esseen sample threshold;
[S] the Skellam/Pinsker arithmetic of the anchor-free gap case and
    the final error fractions against 1/8 and 7/8;
[C] finite instances: the R1 mirror pair and the R0 pair (peak sets,
    C-set non-invariance hence primitivity for A-else words), a
    block-partition instance, and a brute-force mean-formula check
    at L = 5 (evidence for that instance only).
"""
from fractions import Fraction
from itertools import product

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def require(cond, msg):
    CHECKS_INC = 1
    if not cond:
        raise AssertionError(msg)


B0 = 2000

# ---------------------------------------------------------------- [A]
y0 = Fraction(1, 60)
x0 = Fraction(19, 20)
d0 = x0 - y0
ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(6 * y0 * d0 ** 2 == Fraction(98, 1125), "[A] 6 y0 d0^2 = 98/1125")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135),
   "[A] exact-lag signal lower bound d0^3 - 6y0d0^2 = 98/135")
ok(d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
   "[A] exact-lag signal upper bound d0^3 + 6y0d0^2 = 3038/3375")
ok(Fraction(3038, 3375) + Fraction(3, 10) == Fraction(8101, 6750)
   and Fraction(8101, 6750) <= Fraction(5, 4),
   "[A] Fbar-difference bound 8101/6750 <= 5/4")
ok(15 * y0 * d0 ** 2 == Fraction(49, 225), "[A] 15 y0 d0^2 = 49/225")
ok(d0 ** 3 - 15 * y0 * d0 ** 2 == Fraction(2009, 3375),
   "[A] block signal lower form d0^3 - 15y0d0^2 = 2009/3375")
ok(d0 ** 3 + 15 * y0 * d0 ** 2 == Fraction(3479, 3375),
   "[A] block signal upper form d0^3 + 15y0d0^2 = 3479/3375")
ok(Fraction(3479, 3375) <= 2 and Fraction(2009, 3375) >= Fraction(1, 2),
   "[A] block signal constants inside [1/2, 2]")
# normalized-block mean lower bound 82/225 >= 1/4 (Section 4 of the note)
ok(d0 ** 3 >= Fraction(4, 5), "[A] d0^3 >= 4/5")
ok(Fraction(4, 5) - Fraction(98, 225) == Fraction(82, 225)
   and Fraction(82, 225) >= Fraction(1, 4),
   "[A] normalized block mean >= 1/(4 b_max): 82/225 >= 1/4")
# pair-sum total over all lags is 6 + 9 = 15 (counting check, Section 4)
ok(3 * 2 == 6 and 6 + 3 == 9 and 6 + 9 == 15,
   "[A] directed pair totals 6 and 6+3=9, block pair-sum bound 15")
# E[F_g] upper envelope used in the anchor-free case split:
# L y0^3 + 9 y0^2 d0 + 6 y0 d0^2 + d0^3 <= L/216000 + 2
ok(y0 ** 3 == Fraction(1, 216000), "[A] y0^3 = 1/216000")
ok(Fraction(7, 3000) + Fraction(98, 1125) + Fraction(2744, 3375) <= 2,
   "[A] constant part of E[F_g] <= 2")
# standardized Bernoulli moments: eta = xi/sqrt(v), v = p(1-p)
# p = 1/60: m3^2 = (29/30)^2/(59/3600) = 3364/59; m4 = 3423/59
# p = 19/20: m3^2 = (9/10)^2/(19/400) = 324/19;  m4 = 343/19
ok(Fraction(3364, 59) <= Fraction(31, 4) ** 2,
   "[A] |m3| <= 31/4 at p=1/60 (3364/59 <= (31/4)^2)")
ok(Fraction(324, 19) <= Fraction(31, 4) ** 2,
   "[A] |m3| <= 31/4 at p=19/20 (324/19 <= (31/4)^2)")
ok(Fraction(3423, 59) <= 59 and Fraction(343, 19) <= 59,
   "[A] m4 <= 59 at both p values")
ok(Fraction(59, 3600) >= Fraction(1, 64),
   "[A] min p(1-p) = 59/3600 >= 1/64")
ok(64 ** 3 == 262144, "[A] (1/64)^3 = 1/262144")

# ---------------------------------------------------------------- [B]
# e > 65/24 (first five series terms, all terms positive) > 12/5;
# e < 3: partial sum to k=10 plus geometric tail bound.
from math import factorial

part5 = sum(Fraction(1, factorial(k)) for k in range(5))
ok(part5 == Fraction(65, 24) and Fraction(65, 24) > Fraction(12, 5),
   "[B] e > 65/24 > 12/5 (series lower bound)")
ok(Fraction(12, 5) ** 4 > 32, "[B] (12/5)^4 > 32, hence e^4 > 32")
part10 = sum(Fraction(1, factorial(k)) for k in range(11))
tail = Fraction(1, factorial(11)) * Fraction(12, 11)
ok(part10 + tail < 3, "[B] e < 3 (partial sum + geometric tail)")
ok(Fraction(1769472000, 44500) > 4,
   "[B] 1769472000/44500 > 4 > ln 32 (since e^4 > 32)")
# ln 2 via atanh(1/3): ln 2 = 2 * sum_{j odd} (1/3)^j / j
lo = 2 * sum(Fraction(1, 3 ** j) / j for j in (1, 3, 5, 7))
# tail j>=9: 2 * sum (1/3)^j/j <= 2*(1/9)*(1/3)^9/(1-1/9)
hi = lo + 2 * Fraction(1, 9) * Fraction(1, 3 ** 9) / Fraction(8, 9)
ok(lo > Fraction(69, 100) and hi < Fraction(7, 10),
   "[B] 69/100 < ln 2 < 7/10 (atanh(1/3) series with tail bound)")

# ---------------------------------------------------------------- [V]
ok(658 ** 2 >= 432000, "[V] sqrt(432000) <= 658")
ok(Fraction(5, 4) * 658 == Fraction(1645, 2) and Fraction(1645, 2) <= 823,
   "[V] (5/4)*658 <= 823")
ok(13168 ** 2 == 173396224, "[V] 13168^2 = 173396224")
ok(13168 ** 4 <= 4 * 10 ** 16,
   "[V] SVOTE ratio threshold: 13168^4 <= 4*10^16")
ok((6584 ** 2 * 4) ** 2 <= (2 * 10 ** 8) ** 2,
   "[V] ceiling-factor form (6584^2*4)^2 <= (2*10^8)^2")
ok(3 * (2 * 10 ** 8) ** 2 >= 16 * 8000 * 108000 ** 2,
   "[V] Chebyshev (F+F') threshold at L >= 2*10^8")
ok(Fraction(8, 3000) <= Fraction(1, 16), "[V] 8/3000 <= 1/16")
# BLOCK_M ratio threshold: L^(1/4) >= 65536 sqrt(C_s M) suffices
ok(65536 ** 4 == 2 ** 64 and 2 ** 64 <= 10 ** 20,
   "[V] 65536^4 = 2^64 <= 10^20 (BLOCK_M L0 term)")
# anchor-free ratio threshold: 1646 <= 10^18 (crude L0 = 10^24 (c1 C_s)^2)
ok(1646 <= 10 ** 18 and Fraction(1646, 10 ** 18) <= Fraction(1, 8),
   "[V] anchor-free ratio bound 1646/10^18 <= 1/8")
ok(10 ** 24 >= 432000, "[V] anchor-free L0 dominates 432000 elementary term")
ok(Fraction(200000, 44500) > 4 and Fraction(12, 5) ** 3 > 2,
   "[V] exact-profile union exponent: 200000/44500 > 4 and (12/5)^3 > 2")
ok(1775 ** 2 >= 3145728 and 28400 ** 2 <= 2 ** 30 and 2 ** 60 <= 10 ** 20,
   "[V] SS-FFT thresholds: 1775^2 >= 3145728, 28400^2 <= 2^30, 2^60 <= 10^20")
ok(432000 * 4096 == 1769472000,
   "[V] anchor-free sigma threshold: 432000*4096 = 1769472000")
ok(64 * 337500 * 1769472000 <= (2 * 10 ** 8) ** 2,
   "[V] anchor-free Skellam delta^2/Lambda <= 1/64 at L >= 2*10^8")
ok(Fraction(98, 135) - Fraction(3, 10) == Fraction(23, 54),
   "[V] anchor-free G1 lower endpoint 98/135 - 3/10 = 23/54")

# ---------------------------------------------------------------- [H]
ok(31 ** 2 <= 4 * 12 * 22,
   "[H] hypercontractive discriminant: 31^2 <= 4*12*22 (beta=9)")
ok(9 ** 6 == 531441 and 27 ** 4 == 531441,
   "[H] 9^6 = 27^4 = 531441")
ok(27 ** 3 == 19683 and 19683 <= 20000,
   "[H] third-moment constant 27^3 = 19683 <= 20000")
ok(640000 ** 2 == 409600000000,
   "[H] Berry-Esseen threshold: n >= 640000^2 gives 20000/sqrt(n) <= 1/32")

# ---------------------------------------------------------------- [S]
ok(Fraction(7, 8) * Fraction(13, 32) == Fraction(91, 256),
   "[S] (7/8)(13/32) = 91/256")
ok(Fraction(91, 256) > Fraction(1, 8) and Fraction(165, 256) < Fraction(7, 8),
   "[S] SVOTE error 91/256 > 1/8, success 165/256 < 7/8")
ok(Fraction(7, 8) * Fraction(17, 60) == Fraction(119, 480),
   "[S] (7/8)(17/60) = 119/480")
ok(Fraction(119, 480) > Fraction(1, 8) and Fraction(361, 480) < Fraction(7, 8),
   "[S] anchor-free gap error 119/480 > 1/8, success 361/480 < 7/8")
ok(Fraction(1, 3) - Fraction(1, 20) == Fraction(17, 60),
   "[S] Skellam small-Lambda case: 1/3 - 1/20 = 17/60")
ok(Fraction(9, 20) - Fraction(1, 20) == Fraction(2, 5),
   "[S] Skellam large-Lambda case: 9/20 - 1/20 = 2/5")
ok(Fraction(1, 112) <= Fraction(1, 100),
   "[S] KL <= 1/56 gives TV^2 <= KL/2 <= 1/112 <= 1/100, TV <= 1/10")
ok(Fraction(1, 2) * (1 - Fraction(1, 10)) == Fraction(9, 20),
   "[S] (1-TV)/2 >= 9/20 at TV <= 1/10")
ok(Fraction(13, 32) == Fraction(7, 16) - Fraction(1, 32),
   "[S] Phi(-1/8) - 1/32 >= 13/32 from Phi(-1/8) >= 7/16")
ok(Fraction(19, 32) < Fraction(7, 8),
   "[S] BLOCK_M success <= 19/32 < 7/8")

# ---------------------------------------------------------------- [C]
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


# R1 mirror pair at L = 10000: gaps (9,3000,6991) and mirror (9,6991,3000)
L = 10000
for gaps in ((9, 3000, 6991), (9, 6991, 3000)):
    ok(sum(gaps) == L and pk_of(gaps, L) == frozenset({9}),
       "[C] R1 instance gaps %s sum to L with Pk={9}" % (gaps,))
    ok(not shift_invariant(cset_of(gaps), L),
       "[C] R1 instance gaps %s: C-set has no nonzero period" % (gaps,))
# R0 pair at L = 20000: gaps (3000,4000,13000) and mirror (4000,3000,13000)
L = 20000
for gaps in ((3000, 4000, 13000), (4000, 3000, 13000)):
    ok(sum(gaps) == L and pk_of(gaps, L) == frozenset(),
       "[C] R0 instance gaps %s sum to L with Pk empty" % (gaps,))
    ok(not shift_invariant(cset_of(gaps), L),
       "[C] R0 instance gaps %s: C-set has no nonzero period" % (gaps,))


# Block partition instance: L=100000, M=3, lags {1..L-1}\{L-9} split
# into 3 contiguous groups as equal as possible; 3000 and L-3009 are
# in different groups.
def block_index(lag, L, M):
    lags = [a for a in range(1, L) if a != L - 9]
    n = len(lags)
    sizes = [n // M + (1 if j < n % M else 0) for j in range(M)]
    start = 0
    pos = lags.index(lag)
    for j, sz in enumerate(sizes):
        if start <= pos < start + sz:
            return j
        start += sz
    raise AssertionError("lag not found")


ok(block_index(3000, 100000, 3) != block_index(100000 - 3009, 100000, 3),
   "[C] partition instance L=100000,M=3: lags 3000 and L-3009 separated")
ok(block_index(3000, 100000, 2) != block_index(100000 - 3009, 100000, 2),
   "[C] partition instance L=100000,M=2: lags 3000 and L-3009 separated")


# Brute-force mean formula at L=5 (evidence for this instance only):
# S has C-set {0,1,3}; g has offsets {0,1,2}.  Direct enumeration over
# all reads y in {A,C,G,T}^5 and all rotations with exact probabilities.
def brute_mean():
    L = 5
    S = ["C", "C", "A", "C", "A"]
    offs = [0, 1, 2]
    total = Fraction(0)
    letters = "ACGT"
    for y in product(letters, repeat=L):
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
    offs = [0, 1, 2]
    # P(g): sum over the three pairs of offsets of N_pair(difference)
    pairs = [(offs[1] - offs[0]) % L, (offs[2] - offs[1]) % L,
             (offs[0] - offs[2]) % L]
    pg = sum(sum(1 for c in S_c if (c + d) % L in S_c) for d in pairs)
    n3 = sum(1 for t in range(L)
             if {(t + o) % L for o in offs} == S_c)
    return L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d0 ** 2 * pg + d0 ** 3 * n3


require(brute_mean() == formula_mean(),
        "[C] brute-force mean formula at L=5-instance")
ok(True, "[C] brute-force mean formula agrees at the L=5 instance")

print("OK: all x10-cand3-r1 checks passed (%d checks)" % CHECKS)
