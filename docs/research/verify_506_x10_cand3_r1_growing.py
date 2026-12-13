#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3-r1-growing-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision; no randomness (every
check is exhaustive or a deterministic sweep, labelled finite evidence
for the listed instances only).

Blocks:
[A] channel constants: d0, d0^3, pair-sum bounds, the exact-lag signal
    interval and the block mean envelopes;
[B] certified rational ln 2 bracket (atanh series with rational tail)
    and the ln inequalities used in the vacuity arithmetic;
[V] the ratio arithmetic of Theorem G (536870912, 715827883, the
    boundary instance L = 10^14, C_s = 1, M = ceil(log2 L));
[H] hypercontractivity constants and the Proposition R arithmetic;
[C] finite instances at L = 10000: both R1 mirrors (gap inequalities,
    peak set, C-set non-invariance hence primitivity for A-else words,
    N_3 by exhaustive rotation comparison) and the class separation.
"""
from fractions import Fraction

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


B0 = 2000

# ---------------------------------------------------------------- [A]
y0 = Fraction(1, 60)
x0 = Fraction(19, 20)
d0 = x0 - y0
ok(d0 == Fraction(14, 15), "[A] d0 = x0 - y0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(6 * y0 * d0 ** 2 == Fraction(98, 1125), "[A] 6 y0 d0^2 = 98/1125")
ok(15 * y0 * d0 ** 2 == Fraction(49, 225), "[A] 15 y0 d0^2 = 49/225")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135),
   "[A] spike-vs-lag signal lower bound d0^3 - 6y0d0^2 = 98/135")
DELTA_MAX = d0 ** 3 + 6 * y0 * d0 ** 2
ok(DELTA_MAX == Fraction(3038, 3375),
   "[A] spike-vs-lag mean upper bound d0^3 + 6y0d0^2 = 3038/3375")
ok(Fraction(82, 225) >= Fraction(1, 4), "[A] 82/225 >= 1/4")
ok(d0 ** 3 + 15 * y0 * d0 ** 2 <= 2,
   "[A] block mean envelope d0^3 + 15y0d0^2 = 3479/3375 <= 2")

# ---------------------------------------------------------------- [B]
def atanh_bounds(z, terms):
    """Rational lo <= atanh(z) <= hi (z = Fraction, 0 < z < 1)."""
    z = Fraction(z)
    lo = Fraction(0)
    for k in range(terms):
        lo += z ** (2 * k + 1) / (2 * k + 1)
    # tail: sum_{k>=terms} z^(2k+1)/(2k+1) <= z^(2 terms+1)/((2 terms+1)(1-z^2))
    hi = lo + z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


lo, hi = atanh_bounds(Fraction(1, 3), 30)
LN2_LO = 2 * lo
LN2_HI = 2 * hi
ok(Fraction(69, 100) < LN2_LO, "[B] 69/100 < ln 2 (lower bracket)")
ok(LN2_HI < Fraction(7, 10), "[B] ln 2 < 7/10 (upper bracket)")
ok(2 / LN2_LO < Fraction(29, 10), "[B] 2/ln2 < 29/10")
ok(Fraction(29, 10) < 715827883, "[B] 29/10 < 715827883")
# ln 10 < 3: e > 12/5 by the partial series 1+1+1/2+1/6 = 8/3 > 12/5, and
# (12/5)^3 = 1728/125 > 10.
ok(Fraction(8, 3) > Fraction(12, 5) and Fraction(12, 5) ** 3 > 10
   and Fraction(8, 3) ** 3 > (Fraction(12, 5)) ** 3,
   "[B] e > 12/5 and (12/5)^3 > 10 hence ln 10 < 3")

# ---------------------------------------------------------------- [V]
ok(16 * 524288 == 8388608, "[V] 16*524288 = 8388608")
ok(1024 * 524288 == 536870912, "[V] 1024*524288 = 536870912")
ok(Fraction(4, 3) * 536870912 == 715827882 + Fraction(2, 3),
   "[V] (4/3)*536870912 = 715827882 + 2/3")
ok(Fraction(715827883) > Fraction(4, 3) * 536870912,
   "[V] 715827883 > (4/3)*536870912")
ok(640000 ** 2 == 409600000000, "[V] 640000^2 = 409600000000")
q_raw = Fraction(64 * 524288 * 4, 3) * Fraction(3479, 3375) ** 2
ok(q_raw > 47537714,
   "[V] raw-sum threshold coefficient 64*524288*(3479/3375)^2*(4/3) > 47537714")
ok(Fraction(3479, 3375) ** 2 * 524288 * Fraction(4, 3) <= 862 ** 2,
   "[V] (3479/3375)^2*524288*(4/3) <= 862^2")
ok(3 * 2 * 10 ** 11 >= 640000 ** 2,
   "[V] n0 >= 3L at L = 2*10^11 covers the Berry-Esseen threshold")
# Boundary instance of (G''): L = 10^14, C_s = 1, ln L <= 42.
Lv, Csv, lnLv = 10 ** 14, Fraction(1), Fraction(42)
ok(lnLv == 14 * 3 and Fraction(1728, 125) > 10,
   "[B] ln(10^14) = 14 ln 10 < 42")
ok(Lv / (4 * lnLv) >= 715827883 * Csv * (3 + lnLv),
   "[V] 10^14/(4*42) >= 715827883*(3+42): (G'') at the boundary")
ok(Fraction(1, 8 * 42) >= Fraction(715827883, 10 ** 14),
   "[V] monotonicity: 1/(8 lnL) - 715827883 C_s/L > 0 at L = 10^14")
ok(10 ** 14 - 2 >= 10 ** 14 // 2, "[V] L = 10^14 >= 4 for (L-2) >= L/2")
ok(Fraction(10 ** 14 - 2) / Fraction(1) / 2 >= Fraction(10 ** 14) / 4,
   "[V] (L-2)/2 >= L/4 at L = 10^14")

# ---------------------------------------------------------------- [H]
ok(9 ** 6 == 531441, "[H] 9^6 = 531441")
ok(27 ** 3 == 19683 <= 20000, "[H] 27^3 = 19683 <= 20000")
ok(31 ** 2 <= 4 * 12 * 22, "[H] hypercontractivity discriminant 31^2 <= 1056")
# Lemma R (word-packed refinement): 8*531444*(2000)^2 and Delta^4.
ok(8 * 531444 * 2000 ** 2 == 17006208000000,
   "[H] 8*531444*(2000)^2 = 17006208000000")
DELTA = Fraction(98, 135)
ok(DELTA ** 4 == Fraction(92236816, 332150625),
   "[H] Delta^4 = (98/135)^4 = 92236816/332150625")
# Instance of (R2): C_s = 10^6, ln L = 100, s = 145 = ceil(log2 L) there.
Csv2, lnL2, s2 = 10 ** 6, Fraction(100), 145
ok(Csv2 ** 2 * (3 + lnL2) ** 2 >= 8 * (s2 - 1) * 531444 * 2000 ** 2 / DELTA ** 4,
   "[H] (R2) instance: C_s = 10^6, ln L = 100, s = 145")

# ---------------------------------------------------------------- [C]
L = 10000


def cyclic_set(word):
    return set(word)


def peak_set(cset):
    return {d for d in range(1, B0 + 1) if any((s + d) % L in cset for s in cset)}


def rotation_of(target, source):
    """Is target a rotation of source (as cyclic 3-sets)?"""
    t = sorted(target)
    src = sorted(source)
    for r in range(L):
        if sorted((s + r) % L for s in src) == t:
            return True
    return False


def n3(cset, a):
    """N_3(a): 1 iff {0,9,9+a} is a rotation of cset."""
    return 1 if rotation_of({0, 9, (9 + a) % L}, cset) else 0


for gaps, name in (((9, 3000, L - 3009), "S"), ((9, L - 3009, 3000), "S'")):
    x, a, c = gaps
    ok(1 <= x <= B0 and B0 < a < L - B0 and B0 < c < L - B0,
       f"[C] {name}: R1 gap inequalities (x={x}, a={a}, c={c})")
    ok(len({x, a, c}) == 3, f"[C] {name}: pairwise distinct gaps")
    cset = {0, x, (x + a) % L}
    ok(peak_set(cset) == {9}, f"[C] {name}: Pk = {{9}}")
    invariant = [r for r in range(1, L) if {(s + r) % L for s in cset} == cset]
    ok(invariant == [], f"[C] {name}: C-set non-invariant (A-else period argument)")
    spike = 3000 if name == "S" else L - 3009
    mirror = L - 3009 if name == "S" else 3000
    ok(n3(cset, spike) == 1, f"[C] {name}: N_3({spike}) = 1")
    ok(n3(cset, mirror) == 0, f"[C] {name}: N_3({mirror}) = 0 (mirror is a different oriented truth)")
    # class separation in the partition of A_9 into M consecutive classes
    A9 = [d for d in range(1, L) if d != L - 9]
    for M in (2, 3, 4):
        sizes = [len(A9) // M + (1 if i < len(A9) % M else 0) for i in range(M)]
        cls = {}
        start = 0
        for i, sz in enumerate(sizes):
            for d in A9[start:start + sz]:
                cls[d] = i
            start += sz
        ok(cls[spike] != cls[mirror],
           f"[C] {name}: M={M}: spike and mirror in distinct classes")
        if M >= 3:
            ok(max(sizes) < L - 6009,
               f"[C] {name}: M={M}: b_max < L-6009")

# At the theorem's minimum L = 12021 even M = 2 satisfies b_max < L-6009.
ok(-(-(12021 - 2) // 2) < 12021 - 6009, "[C] L=12021, M=2: b_max < L-6009")

print(f"OK: all x10-cand3-r1-growing checks passed ({CHECKS} checks)")
