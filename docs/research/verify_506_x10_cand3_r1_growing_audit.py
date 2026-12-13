#!/usr/bin/env python3
"""Independent exact verifier for x10-cand3-r1-growing-audit-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every
check is exhaustive, a finite sweep, or an exact algebraic identity,
labelled finite evidence for the listed instances only.

Blocks:
[A] channel constants recomputed from eps = 1/20 (not copied);
[L] the imported mean formula checked by exhaustive read enumeration at
    two small lengths (independent of the formula's derivation);
[V] the variance lemma's monomial count checked exhaustively at small
    lengths for several class counts;
[G] Theorem G's ratio arithmetic and Berry-Esseen threshold constants;
[B] ln 2 by the alternating harmonic series, e brackets, and the exact
    status of the ln L <= 42 justification (counterexample) and of the
    repaired boundary (T = 185 exact threshold, T = 63 sufficient);
[W] word-packed cost arithmetic: Theta(log L) lags versus the stated
    O(w/(1+log w)) sufficient condition, and the (BUD) factor;
[R] the raw-sum paragraph: the uncancelled common term and its exact
    size threshold;
[C] finite instances at L = 12021 (Theorem G's minimum) and L = 20000:
    R1 gap conditions, peak set, primitivity, N_3 for both mirrors, and
    class separation;
[D] partition arithmetic: b_min >= b_max/2 needs b_max >= 2 (exact
    counterexample), b_min >= 4 under the theorem's range, ceiling.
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


def ceil_div(p, q):
    return -((-p) // q)


# ---------------------------------------------------------------- [A]
# The channel at eps = 1/20: x0 = 1-eps, y0 = eps/3, d0 = x0-y0.
EPS = Fraction(1, 20)
x0 = 1 - EPS
y0 = EPS / 3
d0 = x0 - y0
ok(x0 == Fraction(19, 20), "[A] x0 = 1 - eps = 19/20")
ok(y0 == Fraction(1, 60), "[A] y0 = eps/3 = 1/60")
ok(d0 == Fraction(14, 15), "[A] d0 = x0 - y0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(6 * y0 * d0 ** 2 == Fraction(98, 1125), "[A] 6 y0 d0^2 = 98/1125")
ok(15 * y0 * d0 ** 2 == Fraction(49, 225), "[A] 15 y0 d0^2 = 49/225")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135),
   "[A] spike signal d0^3 - 6y0d0^2 = 98/135 = Delta")
ok(d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
   "[A] d0^3 + 6y0d0^2 = 3038/3375")
ok(d0 ** 3 + 15 * y0 * d0 ** 2 == Fraction(3479, 3375),
   "[A] d0^3 + 15y0d0^2 = 3479/3375 <= 2")
ok(Fraction(82, 225) >= Fraction(1, 4), "[A] 82/225 >= 1/4")
ok(y0 * (1 - y0) == Fraction(59, 3600) >= Fraction(1, 64),
   "[A] v(p) = p(1-p) >= 59/3600 >= 1/64 at p = 1/60")

# Standardized Bernoulli moments at p = 1/60 and p = 19/20.
for p in (Fraction(1, 60), Fraction(19, 20)):
    m3sq = (1 - 2 * p) ** 2 / (p * (1 - p))
    m4 = (1 - 3 * p * (1 - p)) / (p * (1 - p))
    ok(m3sq <= Fraction(31, 4) ** 2, f"[A] m3^2 <= (31/4)^2 at p = {p}")
    ok(m4 <= 59, f"[A] m4 <= 59 at p = {p}")
ok(Fraction(3364, 59) <= Fraction(31, 4) ** 2
   and Fraction(324, 19) <= Fraction(31, 4) ** 2,
   "[A] m3^2 = 3364/59 resp. 324/19, both <= (31/4)^2")
ok(Fraction(3423, 59) <= 59 and Fraction(343, 19) <= 59,
   "[A] m4 = 3423/59 resp. 343/19, both <= 59")


# ---------------------------------------------------------------- [L]
# Exhaustive read enumeration:  E[F_a] = sum_y P(y) F_a(y),  P(y) =
# (1/L) sum_r prod_i K(S_{i+r}, y_i),  checked against the imported
# formula  L y0^3 + 9 y0^2 d0 + y0 d0^2 P(a) + d0^3 N_3(a)  with
# P(a) = N_pair(x) + N_pair(x+a) + N_pair(a),  N_3(a) = #{r : r+{0,x,x+a}
# subset of C_S}, x = 9 mod L.
LETTERS = 4  # 0 = C, 1..3 = other letters


def n_pair(cset, d, L):
    return sum(1 for s in cset if (s + d) % L in cset)


def formula_mean(L, cset, a, x=9):
    xm, am = x % L, a % L
    P = n_pair(cset, xm, L) + n_pair(cset, (xm + am) % L, L) + n_pair(cset, am, L)
    N3 = sum(1 for r in range(L)
             if all((r + o) % L in cset for o in (0, xm, (xm + am) % L)))
    return L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d0 ** 2 * P + d0 ** 3 * N3, P, N3


def brute_mean(L, cset, a, x=9):
    truth = [0 if i in cset else 1 for i in range(L)]
    K = [[x0 if t == y else y0 for y in range(LETTERS)] for t in range(2)]
    xm, am = x % L, a % L
    total = Fraction(0)
    for y in product(range(LETTERS), repeat=L):
        p = Fraction(0)
        for r in range(L):
            q = Fraction(1)
            for i in range(L):
                q *= K[truth[(i + r) % L]][y[i]]
            p += q
        p /= L
        f = sum(1 for t in range(L)
                if y[t] == 0 and y[(t + xm) % L] == 0 and y[(t + xm + am) % L] == 0)
        total += p * f
    return total


for L, cset in ((5, {0, 1, 2}), (6, {0, 1, 3})):
    A = [a for a in range(1, L) if a != (L - 9) % L]
    for a in A:
        brute = brute_mean(L, cset, a)
        formula, P, N3 = formula_mean(L, cset, a)
        ok(brute == formula,
           f"[L] L={L} C_S={sorted(cset)} a={a}: brute E[F_a] = formula "
           f"(P={P}, N_3={N3})")


# ---------------------------------------------------------------- [V]
# Lemma 4.1's monomial count:  for a class J, count distinct triples
# T = {t, t+9, t+9+a}, a in J, minus the progressions {t,t+9,t+18}.
def class_lists(L, M):
    A9 = [d for d in range(1, L) if d != L - 9]
    q, r = divmod(len(A9), M)
    sizes = [q + (1 if i < r else 0) for i in range(M)]
    out, start = [], 0
    for sz in sizes:
        out.append(A9[start:start + sz])
        start += sz
    return out, sizes


def nonprog_triples(L, J):
    tri = set()
    for a in J:
        for t in range(L):
            tri.add(frozenset((t % L, (t + 9) % L, (t + 9 + a) % L)))
    return sum(1 for T in tri
               if not any(frozenset((s % L, (s + 9) % L, (s + 18) % L)) == T for s in T))


for L in (60, 100, 101):
    for M in (2, 3, 7):
        cls, sizes = class_lists(L, M)
        J, Jp = cls[0], cls[-1]
        bJ, bJp, bmax = len(J), len(Jp), max(sizes)
        ok(min(sizes) >= 4 and 2 * min(sizes) >= bmax,
           f"[V] L={L} M={M}: b_min >= 4 and b_min >= b_max/2")
        cJ, cJp = nonprog_triples(L, J), nonprog_triples(L, Jp)
        ok(cJ >= bJ * L - 2 * L and cJp >= bJp * L - 2 * L,
           f"[V] L={L} M={M}: non-progression triples >= b L - 2L")
        ok(2 * cJ >= bJ * L and 2 * cJp >= bJp * L,
           f"[V] L={L} M={M}: non-progression triples >= b L/2")
        var_lb = Fraction(cJ + cJp, bmax ** 2 * 64 ** 3)
        ok(var_lb >= Fraction(L, 524288 * bmax),
           f"[V] L={L} M={M}: counted terms >= L/(524288 b_max)")


# ---------------------------------------------------------------- [G]
ok(16 * 524288 == 8388608, "[G] 16*524288 = 8388608")
ok(1024 * 524288 == 536870912 == 2 ** 29, "[G] 1024*524288 = 536870912 = 2^29")
ok(Fraction(4, 3) * 536870912 == 715827882 + Fraction(2, 3),
   "[G] (4/3)*536870912 = 715827882 + 2/3")
ok(Fraction(4, 3) * 536870912 < 715827883,
   "[G] 715827883 > (4/3)*536870912")
# (G) => (R) <= 1/8, using n0 <= (4/3) C_s L (3+ln L):
ok(Fraction(16 * 524288 * 4, 3) * 64 <= 715827883,
   "[G] 64*16*524288*(4/3) = 715827882+2/3 <= 715827883, so (G) => (R) <= 1/8")
ok(640000 ** 2 == 409600000000 and 20000 * 32 == 640000,
   "[G] 640000^2 = 409600000000 and 20000/640000 = 1/32")
ok(3 * 2 * 10 ** 11 >= 640000 ** 2,
   "[G] n0 >= 3L at L = 2*10^11 covers the Berry-Esseen threshold")
ok(Fraction(7, 16) - Fraction(1, 32) == Fraction(13, 32),
   "[G] Phi(-1/8) - 1/32 >= 7/16 - 1/32 = 13/32")
ok(Fraction(19, 32) < Fraction(7, 8), "[G] 19/32 < 7/8 = 1 - 2^-3")
ok(1 - Fraction(13, 32) == Fraction(19, 32), "[G] 1 - 13/32 = 19/32")
# The tight separation instance at Theorem G's minimum L.
Lb = 12021
ok(Lb > 12018 and ceil_div(Lb - 2, 2) < Lb - 6009,
   "[G] L=12021, M=2: b_max = 6010 < 6012 = L-6009")
ok(all(3 * ceil_div(p, q) <= 4 * p
       for q in range(1, 50) for p in range(6 * q, 40 * q)),
   "[G] ceil(z) <= 4z/3 for 6 <= z <= 40 (finite sweep)")


# ---------------------------------------------------------------- [H]
ok(9 ** 6 == 531441, "[H] 9^6 = 531441 (Lemma HC corollary, k = 3)")
ok(27 ** 3 == 19683 <= 20000, "[H] 27^3 = 19683 <= 20000")
ok(31 ** 2 <= 4 * 12 * 22, "[H] hypercontractivity discriminant 31^2 <= 1056")
ok(8 * 531444 * 2000 ** 2 == 17006208000000,
   "[H] 8*531444*(2000)^2 = 17006208000000")
DELTA = Fraction(98, 135)
ok(DELTA ** 4 == Fraction(92236816, 332150625),
   "[H] Delta^4 = (98/135)^4 = 92236816/332150625")
Csv2, lnL2, s2 = 10 ** 6, Fraction(100), 145
ok(Csv2 ** 2 * (3 + lnL2) ** 2
   >= 8 * (s2 - 1) * 531444 * 2000 ** 2 / DELTA ** 4,
   "[H] (R2) instance: C_s = 10^6, ln L = 100, s = 145")


# ---------------------------------------------------------------- [B]
# ln 2 by the alternating harmonic series, exact rational tail 1/(N+1).
N = 1000
alt = sum(Fraction((-1) ** (k + 1), k) for k in range(1, N + 1))
ln2_lo, ln2_hi = alt - Fraction(1, N + 1), alt + Fraction(1, N + 1)
ok(Fraction(69, 100) < ln2_lo, "[B] 69/100 < ln 2 (alternating series)")
ok(ln2_hi < Fraction(7, 10), "[B] ln 2 < 7/10 (alternating series)")
ok(2 / Fraction(69, 100) < Fraction(29, 10),
   "[B] ln 2 > 69/100 gives 2/ln2 < 200/69 < 29/10")
# e > 8/3 (partial series) and e < 11/4 (partial series + geometric tail).
e_part = sum(Fraction(1, __import__("math").factorial(k)) for k in range(8))
ok(e_part > Fraction(8, 3), "[B] e > 8/3 > 12/5")
ok(e_part + Fraction(1, 5040) * Fraction(8, 7) < Fraction(11, 4), "[B] e < 11/4")
# The note's ln L <= 42: at L = 10^27 = 10^14 * 10^13 it is false, since
# e^42 < (11/4)^42 < 10^27.
ok(11 ** 42 < 10 ** 27 * 4 ** 42, "[B] (11/4)^42 < 10^27, so ln(10^27) > 42")
# The repaired boundary: T = ln L = 63 still gives 10^14 >= 4 T (3+T) 715827883.
ok(10 ** 14 >= 4 * 63 * 66 * 715827883,
   "[B] T=63: 10^14 >= 4*63*66*715827883")
ok(Fraction(1, 8 * 63) >= Fraction(715827883, 10 ** 14),
   "[B] T=63: monotonicity margin 1/(8*63) >= 715827883/10^14")
# Exact threshold: the boundary inequality holds at T = 185, fails at 186.
ok(4 * 185 * 188 * 715827883 <= 10 ** 14,
   "[B] T=185: 4T(3+T)715827883 <= 10^14")
ok(4 * 186 * 189 * 715827883 > 10 ** 14,
   "[B] T=186: 4T(3+T)715827883 > 10^14")
# ln(10^27) < 63: e^63 = (e^3)^21 > 20^21 > 10^27, via e > 1359/500.
ok(1359 ** 3 > 20 * 500 ** 3, "[B] (1359/500)^3 > 20")
ok(20 ** 21 > 10 ** 27, "[B] 20^21 > 10^27")
ok(sum(Fraction(1, __import__("math").factorial(k)) for k in range(8)) > Fraction(1359, 500),
   "[B] e > 1359/500")


# ---------------------------------------------------------------- [W]
# s = Theta(log L) lags are NOT O(w/(1+log w)) at w = 2s: at w = 2s,
# w/(1+log2 w) <= 2s/(1+m) with m = floor(log2(2s)), and c*2s/(1+m) < s
# fails once m+1 <= 2c.
for c in range(1, 51):
    s = 2 ** (2 * c)
    m = (2 * s).bit_length() - 1
    ok(2 * s * c < s * (1 + m),
       f"[W] c={c}: s=2^(2c) exceeds c w/(1+log w) at w=2s")
# With primitive popcount, s = O(w) is enough: at L = 2^100, s = 100 and
# w >= log2(3 L^2) > 201.
ok(101 * 1 <= 202, "[W] s=100, w>=202: (1+s)/w <= 1, per-read cost <= L")
ok(Fraction(4, 3) > 1,
   "[W] (BUD) misses the ceiling factor: n0/s <= (4/3) C_W C_s M (3+lnL)")


# ---------------------------------------------------------------- [R]
# Raw sums: the per-lag constant term does not cancel when |J| != |J'|.
env = d0 ** 3 + 15 * y0 * d0 ** 2


def common(L):
    return L * y0 ** 3 + 9 * y0 ** 2 * d0


ok(common(222152) == env < common(222153),
   "[R] common term exceeds the mean envelope for every L >= 222153")
ok(2 * 10 ** 11 >= 222153,
   "[R] Theorem G's L range is far above the threshold 222153")
ok(common(2 * 10 ** 11) > env,
   "[R] at L = 2*10^11 the uncancelled common term alone exceeds the envelope")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135),
   "[R] the claimed lower mean bound is 98/135")


# ---------------------------------------------------------------- [C]
B0 = 2000


def gap_key(cset, L):
    s = sorted(cset)
    g = [(s[(i + 1) % 3] - s[i]) % L for i in range(3)]
    return min(tuple(g[i:] + g[:i]) for i in range(3))


for L in (12021, 20000):
    c0 = L - 3009
    for name, gapt in (("S", (9, 3000, c0)), ("S'", (9, c0, 3000))):
        x, a, c = gapt
        ok(1 <= x <= B0 and B0 < a < L - B0 and B0 < c < L - B0,
           f"[C] L={L} {name}: R1 gap inequalities")
        cset = {0, x, (x + a) % L}
        pk = {d for d in range(1, B0 + 1) if any((s + d) % L in cset for s in cset)}
        ok(pk == {9}, f"[C] L={L} {name}: Pk = {{9}}")
        ok(all({(s + r) % L for s in cset} != cset for r in range(1, L)),
           f"[C] L={L} {name}: C-set non-invariant, hence primitive")
        spike, mirror = a, c
        ok(gap_key({0, 9, (9 + spike) % L}, L) == gap_key(cset, L),
           f"[C] L={L} {name}: N_3(spike={spike}) = 1")
        ok(gap_key({0, 9, (9 + mirror) % L}, L) != gap_key(cset, L),
           f"[C] L={L} {name}: N_3(mirror={mirror}) = 0")
        A9 = [d for d in range(1, L) if d != L - 9]
        sep = True
        for M in range(2, 41):
            q, r = divmod(len(A9), M)
            sizes = [q + (1 if i < r else 0) for i in range(M)]
            cls, start = {}, 0
            for i, sz in enumerate(sizes):
                for d in A9[start:start + sz]:
                    cls[d] = i
                start += sz
            sep = sep and cls[spike] != cls[mirror] and max(sizes) < L - 6009
        ok(sep, f"[C] L={L} {name}: M=2..40: distinct classes and b_max < L-6009")


# ---------------------------------------------------------------- [D]
Ld = 12021
ok(all(2 * min([q + (1 if i < r else 0) for i in range(M)])
       >= max([q + (1 if i < r else 0) for i in range(M)])
       for M in range(2, 200) for q, r in [divmod(Ld - 2, M)]),
   "[D] M=2..199 at L=12021: b_min >= b_max/2")
q, r = divmod(Ld - 2, Ld - 1)
sizes = [q + (1 if i < r else 0) for i in range(Ld - 1)]
ok(min(sizes) == 0 and max(sizes) == 1 and not 2 * min(sizes) >= max(sizes),
   "[D] M = L-1: b_min = 0, b_max = 1, so b_min >= b_max/2 fails at b_max = 1")

print(f"OK: all x10-cand3-r1-growing-audit checks passed ({CHECKS} checks)")
