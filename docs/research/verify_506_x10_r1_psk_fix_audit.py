#!/usr/bin/env python3
"""Independent exact verifier for the re-audit of Theorem PSK* (#506,
milestone 2, exactly eps = 1/20).

Companion to docs/research/x10-r1-psk-fix-audit-506.md.  Standard
library only; integers and fractions.Fraction only; no floats in any
decision; no randomness.  This verifier reuses no code from
verify_506_x10_r1_psk_fix.py; it recomputes every constant used in
docs/research/x10-r1-pass-506.md section 4.3 (Theorem PSK*) from the
channel primitives, checks the repaired consequence inequality, and
runs finite exhaustive checks (listed instances only) for the token
definition, the pair-sum bound, and the balanced partition.

Checks:
 [A] channel constants, the E X_J upper bound including the anchor
     terms in `common`, and the upper-gap numerator;
 [B] Phi(-1/2) >= 2957/9600 via the Taylor integral bound;
 [C] pair failure probability 2603227/12000000 > 1/8;
 [D] good-reads events (gap event and the two scale events);
 [E] variance comparability ratio at L = 10^8;
 [F] Theta <= 1/2 at K = 13 and sigma_+^2 <= 6084/(25 b^2);
 [G] work algebra derived from the primitives (52565760,
     11354204160000, K0);
 [H] threshold arithmetic at the repaired constants (2^64 excludes,
     2^58 at Q = 1 does not);
 [I] the audit counterexample Bin(1,1/100) at 5 sigma, and its
     exclusion from the PSK* sub-range (mu = 1/100 << 10^4,
     standardized threshold 5 > 1/2, Berry-Esseen error above 1);
 [J] balanced partition properties (finite exhaustive grid);
 [K] Q_r token definition with y_{q-x} (finite exhaustive words);
 [L] N_pair sums over nonzero lags and pairsum_J <= 12 (finite
     exhaustive three-C sets);
 [M] centred-Bernoulli third moments and the Berry-Esseen
     third-moment ratio bound on a finite grid (squared form);
 [R] repaired consequence: the (H-N) bound b/C <= (625/926) S, the
     K1 constant, 2^64 > (539/5) K1, and the coefficient instance
     b = 10, C = C_W = 1 showing the earlier factoring of the
     216000 term required b <= C;
 [N] finite exact mean/gap instances: E X_J bounds (including the
     +1 upper bound), gap_J >= (3/5)/b_max and gap_J <= 2/b_max, for
     all R1-shaped three-C truths (small gap strictly below the
     other two gaps) at L <= 9 under balanced partitions;
 [O] finite exact Tbar lower-bound instances at L <= 7 (the sum
     L(L-2) y0^3 + 2L y0^2 is the all-A reference value and a lower
     bound on a truth, not an identity there).
"""

from fractions import Fraction
from itertools import combinations

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAILED: {label}")


def ceil_div(a, b):
    return -(-a // b)


# [A] Channel constants: y0 = 1/60, d0 = 14/15, x0 = 19/20.
y0 = Fraction(1, 60)
d0 = Fraction(14, 15)
check(Fraction(19, 20) - y0 == d0, "[A] d0 = x0 - y0 = 14/15")
check(60 ** 3 == 216000, "[A] 60^3 = 216000")
y0d02 = y0 * d0 * d0
d03 = d0 ** 3
check(y0d02 == Fraction(49, 3375), "[A] y0 d0^2 = 49/3375")
check(d03 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
# Anchor terms in common: 9 y0^2 d0 + y0 d0^2 * N_pair(x), N_pair(x) <= 3.
anchor_extra = 9 * y0 * y0 * d0 + 3 * y0d02
check(anchor_extra == Fraction(413, 9000), "[A] anchor extra = 413/9000")
pair_term = 6 * y0d02
check(pair_term + d03 == Fraction(3038, 3375), "[A] 6 y0 d0^2 + d0^3 = 3038/3375")
total_extra = anchor_extra + pair_term + d03
check(total_extra == Fraction(25543, 27000), "[A] total extra = 25543/27000")
check(total_extra < 1, "[A] E X_J <= L/216000 + 1")
# Upper gap: pairsum_J* <= 12 gives numerator 12*49 + 2744 = 3332 < 3375.
check(12 * 49 + 2744 == 3332 < 3375, "[A] upper-gap numerator 3332 < 3375")

# [B] Phi(-1/2) >= 2957/9600.  sqrt(2 pi) >= 5/2 iff pi >= 25/8 (bracket
# in the source note section 1); the integral bound uses
# e^{-t} <= 1 - t + t^2/2 for t >= 0 at t = x^2/2.
check(Fraction(5, 2) ** 2 == 2 * Fraction(25, 8), "[B] (5/2)^2 = 2*(25/8)")
a = Fraction(1, 2)
integ = 2 * (a - a ** 3 / 6 + a ** 5 / 40)
check(integ == Fraction(1843, 1920), "[B] Taylor integral at a = 1/2")
check(integ * Fraction(2, 5) == Fraction(1843, 4800), "[B] scaled integral")
phi_low = (1 - Fraction(1843, 4800)) / 2
check(phi_low == Fraction(2957, 9600), "[B] Phi(-1/2) >= 2957/9600")

# [C] Pair tail and pair failure probability.
check(100 ** 2 == 10 ** 4, "[C] sqrt(10^4) = 100")
be_err = Fraction(3, 5) * Fraction(3, 100)
check(be_err == Fraction(9, 500), "[C] Berry-Esseen error <= 9/500")
tail = phi_low - be_err
check(tail == Fraction(13921, 48000), "[C] pair tail >= 13921/48000")
p_good = Fraction(3, 4) - Fraction(2, 1000)
check(p_good == Fraction(187, 250), "[C] P(good) >= 187/250")
p_fail = p_good * tail
check(p_fail == Fraction(2603227, 12000000), "[C] P(fail) >= 2603227/12000000")
check(p_fail * 8 > 1, "[C] P(fail) > 1/8")

# [D] Good-reads events.
check(200000 <= 9 * 22224, "[D] gap event: 50000/(9*22224) <= 1/4")
check(4 * 500 * 216000 ** 2 == 93312000000000, "[D] scale numerator")
check(93312000000000 * 1000 <= 22224 * 10 ** 16, "[D] scale event <= 1/1000")

# [E] Comparability at L = 10^8.
ratio2 = 2 * (1 + Fraction(216000, 10 ** 8))
check(ratio2 <= Fraction(9, 4), "[E] sigma_+^2/sigma_-^2 <= 9/4 at L >= 10^8")

# [F] K = 13 threshold and sigma_+^2 bound.
check(Fraction(13, 3) * Fraction(3, 2) == 13 * Fraction(1, 2), "[F] Theta <= 1/2 at K=13")
check(169 * 36 == 6084, "[F] 169*36 = 6084")
check(Fraction(9, 25) * 4 == Fraction(36, 25), "[F] g^2 <= 36/(25 b^2) via b_max > b/2")

# [G] Work algebra, derived rather than transcribed.
rate = Fraction(6084, 25) * 216000
check(rate.denominator == 1 and rate == 52565760, "[G] (1-p)/p coefficient 52565760")
denom = 52565760 * 216000
check(denom == 11354204160000, "[G] denominator 11354204160000")
K0 = denom * 15000
check(K0 == 170313062400000000, "[G] K0 = 170313062400000000")
check(216000 * 2 == 432000, "[G] p <= 1/2 iff L >= 432000 C_W")

# [H] Threshold arithmetic at Q = 1 for the 2^58 insufficiency, and the
# original 2^64 margin (superseded by the stronger check in [R]).
check(3 + Fraction(58 * 7, 10) == Fraction(218, 5), "[H] 3 + 58 ln2 bound = 218/5")
check(Fraction(2 ** 58) <= K0 * Fraction(218, 5) + 216000, "[H] 2^58 insufficient at Q=1")
check(3 + Fraction(448, 10) + 60 == Fraction(539, 5), "[H] S bound at 2^64 = 539/5")
check(Fraction(2 ** 64) > K0 * Fraction(539, 5) + 216000, "[H] original 2^64 margin")

# [I] Audit counterexample and its exclusion from PSK*.
p = Fraction(1, 100)
check(25 * p * (1 - p) < (1 - p) ** 2, "[I] 5-sigma threshold inside support for Bin(1,1/100)")
check(p == Fraction(1, 100), "[I] exact tail Pr[Z >= 1] = 1/100")
check(Fraction(25, 68) ** 12 / 10 < Fraction(1, 100), "[I] Phi(-5) < 1/100")
mu_cex = p * 1
check(mu_cex * 100 == 1 and mu_cex < 10 ** 4, "[I] counterexample mu = 1/100 < 10^4 (H-MU excludes)")
check(5 > Fraction(1, 2), "[I] counterexample threshold 5 > 1/2 (Theta range excludes)")

# [J] Balanced partition, finite exhaustive grid: N = L-2 items,
# b < N (the section 4.3 range), M = ceil(N/b), sizes floor/ceil(N/M).
for n_items in range(2, 201):
    for b in range(1, n_items):
        m = ceil_div(n_items, b)
        bmin = n_items // m
        bmax = ceil_div(n_items, m)
        check(bmin >= 1, "[J] b_min >= 1")
        check(bmax - bmin <= 1, "[J] sizes differ by at most one")
        check(bmax <= b, "[J] b_max <= b")
        check(2 * bmin >= bmax, "[J] b_max/b_min <= 2")
        check(2 * bmax > b, "[J] b_max > b/2 when b < L-2")

# [K] Token definition: Q with y_{q-x} reproduces the anchored triple
# for every word over {A,C} at L <= 7; the y_{q+x} version does not.
def anchored_count(y, x, a):
    L = len(y)
    return sum(
        1 for t in range(L)
        if y[t] == 1 and y[(t + x) % L] == 1 and y[(t + x + a) % L] == 1
    )


def token_count(y, x, a, sign):
    L = len(y)
    qs = [q for q in range(L) if y[q] == 1 and y[(q + sign * x) % L] == 1]
    cs = [c for c in range(L) if y[c] == 1]
    return sum(1 for q in qs for c in cs if (c - q) % L == a % L)


plus_mismatch = 0
for L in range(2, 8):
    for x in range(1, L):
        for a in range(1, L):
            for mask in range(2 ** L):
                y = [(mask >> i) & 1 for i in range(L)]
                want = anchored_count(y, x, a)
                check(token_count(y, x, a, -1) == want, "[K] y_{q-x} token count")
                if token_count(y, x, a, 1) != want:
                    plus_mismatch += 1
check(plus_mismatch > 0, "[K] y_{q+x} version disagrees somewhere")

# [L] N_pair sums over nonzero lags and pairsum_J <= 12, exhaustive
# three-C sets at L <= 9.
def n_pair(cset, d, L):
    return sum(1 for c in cset if (c + d) % L in cset)


for L in range(4, 10):
    for cset in combinations(range(L), 3):
        cset = set(cset)
        check(sum(n_pair(cset, d, L) for d in range(1, L)) == 6,
              "[L] sum over nonzero d of N_pair(d) = 6")
        check(sum(n_pair(cset, d, L) for d in range(L)) == 9,
              "[L] sum over all d including 0 is 9 (0 excluded in pairsum)")
        for x in range(1, L):
            ax = [a for a in range(L) if a != 0 and a != (-x) % L]
            for sub in range(2 ** len(ax)):
                tot = 0
                for i, a in enumerate(ax):
                    if (sub >> i) & 1:
                        tot += n_pair(cset, a % L, L) + n_pair(cset, (x + a) % L, L)
                check(tot <= 12, "[L] pairsum_J <= 12")

# [M] Centred Bernoulli third moment and the Berry-Esseen ratio bound,
# squared form, on a finite grid of section 4.3 parameters.
def ratio2_grid(p, s1, a1, s2, a2):
    q = (1 - p) ** 2 + p ** 2
    third = p * (1 - p) * q * (s1 * a1 ** 3 + s2 * a2 ** 3)
    tau2 = p * (1 - p) * (s1 * a1 ** 2 + s2 * a2 ** 2)
    return third * third / (tau2 ** 3)


for p in [Fraction(1, 100), Fraction(1, 10), Fraction(1, 3), Fraction(1, 2)]:
    e3 = p * (1 - p) ** 3 + (1 - p) * p ** 3
    check(e3 == p * (1 - p) * ((1 - p) ** 2 + p ** 2), "[M] E|B-p|^3 formula")
    check((1 - p) ** 2 + p ** 2 <= 1, "[M] (1-p)^2 + p^2 <= 1")
    check(4 <= 9 * (1 - p), "[M] 2/sqrt(1-p) <= 3 squared, at p <= 1/2 grid")

for p, n, j1sz, jssz, s1, ss in [
    (Fraction(1, 10), 1000, 2, 3, 200000, 300000),
    (Fraction(1, 2), 1000, 1, 2, 50000, 90000),
    (Fraction(1, 3), 500, 5, 10, 120000, 200000),
    (Fraction(1, 100), 10000, 1, 1, 2000000, 2000000),
]:
    a1 = Fraction(1, 1) / (p * n * j1sz)
    a2 = Fraction(1, 1) / (p * n * jssz)
    amax = max(a1, a2)
    amin = min(a1, a2)
    check(amax <= 2 * amin, "[M] a_max/a_min = b_max/b_min <= 2 on grid")
    mu = p * (s1 + ss)
    check(mu >= 10 ** 4, "[M] mu_tot >= 10^4 on grid")
    check(ratio2_grid(p, s1, a1, ss, a2) <= Fraction(9, 1) / mu,
          "[M] third-moment ratio squared <= 9/mu_tot on grid")

# Counterexample third-moment ratio: Berry-Esseen error bound exceeds 1.
r2_cex = ratio2_grid(Fraction(1, 100), 1, Fraction(1), 0, Fraction(1))
check(Fraction(9, 25) * r2_cex > 1, "[M] Bin(1,1/100): (3/5)^2 * ratio^2 > 1")

# [R] Repaired consequence.
check(Fraction(15000, 22224) == Fraction(625, 926), "[R] HN coefficient 625/926")
check(216000 * Fraction(625, 926) == Fraction(67500000, 463), "[R] K1 increment")
K1 = K0 + Fraction(67500000, 463)
check(Fraction(2 ** 64) > Fraction(539, 5) * K1, "[R] 2^64 > (539/5) K1")
check(10 ** 8 < 2 ** 64, "[R] 10^8 < 2^64")
check(3 + Fraction(448, 10) == Fraction(239, 5), "[R] S(10^8) bound 239/5")
check(Fraction(239, 5) <= Fraction(539, 5), "[R] 239/5 <= 539/5")
# Coefficient instance for the earlier algebraic slip: b = 10, C = C_W = 1.
c_ex, cw_ex, b_ex = Fraction(1), Fraction(1), Fraction(10)
q_ex = c_ex * cw_ex / b_ex
check(q_ex == Fraction(1, 10), "[R] Q = 1/10 at the instance")
check(216000 * cw_ex - 216000 * q_ex == 194400, "[R] correct term exceeds factored term by 194400")
check(216000 * cw_ex > 216000 * q_ex, "[R] factoring 216000 into Q is invalid when b > C")
check(b_ex > c_ex, "[R] instance has b > C")

# [N] Finite exact mean and gap instances.  Truths are A-else words
# with exactly three C's; K(C,C) = 19/20, K(A,C) = 1/60.  E F_a is
# computed by summing over the uniform rotation and the three read
# positions.  Listed instances only (L <= 9).
def prob_all_c(s_is_c, positions, L):
    total = Fraction(0)
    for r in range(L):
        prod = Fraction(1)
        for pos in positions:
            prod *= Fraction(19, 20) if s_is_c[(r + pos) % L] else Fraction(1, 60)
        total += prod
    return total / L


for L in range(4, 10):
    for cset_tuple in combinations(range(L), 3):
        s_is_c = [i in cset_tuple for i in range(L)]
        cyc = sorted(cset_tuple)
        for start in range(3):
            c0 = cyc[start]
            c1 = cyc[(start + 1) % 3]
            c2 = cyc[(start + 2) % 3]
            x = (c1 - c0) % L
            a0 = (c2 - c1) % L
            # Restrict to the R1-like range used in section 4.1/4.3 of
            # the source note: the small gap x is strictly below the
            # other two gaps (there x <= 2000 < a0, c0).  Without it
            # the mirror lag gives gap_J = 0 (finite instance
            # L = 4, C-set {0,1,2}, x = a0 = 1), so Lemma GAP needs it.
            if not (x < a0 and x < L - x - a0):
                continue
            lags = [a for a in range(1, L) if a != (L - x) % L]
            ef = {}
            for a in lags:
                tot = Fraction(0)
                for t in range(L):
                    tot += prob_all_c(s_is_c, [t, t + x, t + x + a], L)
                ef[a] = tot
            for b in range(1, L - 1):
                n_items = L - 2
                m = ceil_div(n_items, b)
                # Balanced consecutive classes: sizes are floor or ceil.
                sizes = []
                remaining = n_items
                idx = 0
                base = n_items // m
                rem = n_items - base * m
                for j in range(m):
                    sizes.append(base + 1 if j < rem else base)
                bmax = max(sizes)
                classes = []
                pos = 0
                for sz in sizes:
                    classes.append(lags[pos:pos + sz])
                    pos += sz
                ex = {}
                for cls in classes:
                    ex[tuple(cls)] = sum(ef[a] for a in cls) / len(cls)
                    check(Fraction(L, 216000) <= ex[tuple(cls)] <= Fraction(L, 216000) + 1,
                          "[N] L/216000 <= E X_J <= L/216000 + 1")
                spike_cls = [cls for cls in classes if a0 in cls][0]
                for cls in classes:
                    if cls is spike_cls:
                        continue
                    gap = ex[tuple(spike_cls)] - ex[tuple(cls)]
                    check(gap >= Fraction(3, 5) / bmax, "[N] gap_J >= (3/5)/b_max")
                    check(gap <= Fraction(2, 1) / bmax, "[N] gap_J <= 2/b_max = (10/3) g")

# [O] Finite exact Tbar lower bound: E|Q||C| summed over all (q,c)
# pairs, for all three-C truths at L <= 7 and every anchor x.  The
# formula is an equality only for the all-A reference word; on a
# truth each pair term is at least the all-A term since every
# K(letter, C) >= y0.
for L in range(4, 8):
    formula = Fraction(L * (L - 2), 216000) + Fraction(2 * L, 3600)
    check(formula >= Fraction(L * L, 216000), "[O] formula >= L^2/216000")
    all_a = [False] * L
    for x in range(1, L):
        tot_a = Fraction(0)
        for q in range(L):
            for c in range(L):
                positions = sorted({(q - x) % L, q % L, c % L})
                tot_a += prob_all_c(all_a, positions, L)
        check(tot_a == formula, "[O] all-A reference gives the formula")
    for cset_tuple in combinations(range(L), 3):
        s_is_c = [i in cset_tuple for i in range(L)]
        for x in range(1, L):
            tot = Fraction(0)
            for q in range(L):
                for c in range(L):
                    positions = sorted({(q - x) % L, q % L, c % L})
                    tot += prob_all_c(s_is_c, positions, L)
            check(tot >= formula, "[O] Tbar >= formula on a truth")
            check(tot >= Fraction(L * L, 216000), "[O] Tbar >= L^2/216000")

print(f"OK: all x10-r1-psk-fix-audit checks passed ({CHECKS} checks)")
print(f"derived: tail={tail}, P(fail)>={p_fail}, denom={denom}, K0={K0}, K1={K1}")
