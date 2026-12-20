#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o2-win-506.md.

Written for the audit from the definitions; it shares no code with the
audited verifier verify_506_x10_o2_win.py.  Standard library only: exact
integers and Fractions, every logarithm a rigorous rational bracket (range
reduction to [1, 2) and the atanh series with an explicit geometric tail),
every square root an integer square root at a fixed scale, no floating
point in any decision, no randomness.

What it checks (all finite and exact; it checks no analytical proof):

  * the A-family is exactly S = A^(hS-1)C, T = A^(hT-1)C with hS = hT + d;
    its L-window multisets, the {0,1,2} distance profile, the one-window
    spectral difference at d = 1, the R2 membership inequality and
    primitivity (C_506 membership is imported from r2-open Theorem 2.2);
  * the one-read law of the exact-window kind is the multinomial with ONE
    coordinate per DISTINCT window (r2-full Definition 4.1); the audited
    verifier instead gives the repeated A^L window hT-L coordinates, and
    this script recomputes both models and shows that the note's displayed
    A-family numbers are the second (positional) model, not the kind;
  * exact KL and Hellinger brackets, no-refutation ratios and refutation
    thresholds for a grid of (hT, d), including the extremal pair;
  * the v-pair of r2-mass Theorem 4.2: spectra, the six differing windows,
    the exact signed matrix R and TV = 49/22500, the six-window H^2 lower
    bound and its no-refutation ratio (data quoted from the audited note);
  * the small instance L = 6 of r2-full Block C by exhaustive enumeration;
  * the 345-read arithmetic: Lambda_3, Lambda_3/345, TV^2/2, the affinity
    bound A^345 > 1/4 (correct route and a counterexample showing that the
    note's TV^2/2 route does not imply it), and the exact-window exclusion;
  * the Hellinger lower bound: constant 4 holds termwise, constant 2 fails
    on an explicit two-point counterexample;
  * the repaired headline numbers occur verbatim in the note.

--slow widens the (hT, d) grid; the default run takes a few minutes.
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path

CHECKS = 0


def need(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit("FAIL: " + message)


HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o2-win-506.md"

SLOW = "--slow" in sys.argv[1:]


# --------------------------------------------------------------------------
# Exact logarithm and square-root brackets (own implementation).
# --------------------------------------------------------------------------
def _atanh_bracket(z: Fraction, terms: int):
    """(lo, hi) with lo <= atanh(z) <= hi for 0 <= z <= 1/3."""
    assert 0 <= z < 1
    total = Fraction(0)
    power = z
    for j in range(terms):
        total += power / (2 * j + 1)
        power *= z * z
    tail = power / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


_TERMS = 30
_A2_LO, _A2_HI = _atanh_bracket(Fraction(1, 3), _TERMS)
_LN2_LO, _LN2_HI = 2 * _A2_LO, 2 * _A2_HI


def ln_bracket(x: Fraction, terms: int = _TERMS):
    """Rigorous (lo, hi) with lo <= ln x <= hi for every rational x > 0."""
    need(x > 0, "ln of a positive rational")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / Fraction(2) ** k
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    a, b = _atanh_bracket((m - 1) / (m + 1), terms)
    a, b = 2 * a, 2 * b  # ln m = 2 atanh((m-1)/(m+1))
    if k >= 0:
        return k * _LN2_LO + a, k * _LN2_HI + b
    return k * _LN2_HI + a, k * _LN2_LO + b


_SCALE = 10 ** 60


def sqrt_bracket(x: Fraction):
    """Rigorous (lo, hi) with lo <= sqrt(x) <= hi."""
    assert x >= 0
    root = isqrt(x.numerator * _SCALE * _SCALE // x.denominator)
    return Fraction(root, _SCALE), Fraction(root + 1, _SCALE)


def kl_bracket(pairs):
    """Rigorous bracket of sum p ln(p/q) over (p, q) law pairs, q > 0."""
    lo = Fraction(0)
    hi = Fraction(0)
    for p, q in pairs:
        if p == 0:
            continue
        need(q > 0, "KL term with q = 0")
        a, b = ln_bracket(p / q)
        lo += p * a
        hi += p * b
    return lo, hi


def h2_bracket(pairs):
    """Rigorous bracket of sum (sqrt p - sqrt q)^2 over (p, q) pairs."""
    lo = Fraction(0)
    hi = Fraction(0)
    for p, q in pairs:
        s_lo, s_hi = sqrt_bracket(p * q)
        lo += p + q - 2 * s_hi
        hi += p + q - 2 * s_lo
    return lo, hi


def sig(x: Fraction, digits: int = 6) -> str:
    """Truncated decimal with `digits` significant digits (e.g. 8.13374e-13)."""
    sign = "-" if x < 0 else ""
    x = abs(Fraction(x))
    if x == 0:
        return "0"
    exponent = 0
    while x >= 10:
        x /= 10
        exponent += 1
    while x < 1:
        x *= 10
        exponent -= 1
    scaled = x * 10 ** (digits - 1)
    mantissa = str(scaled.numerator // scaled.denominator).zfill(digits)
    if exponent == 0:
        return f"{sign}{mantissa[0]}.{mantissa[1:]}"
    return f"{sign}{mantissa[0]}.{mantissa[1:]}e{exponent}"


# --------------------------------------------------------------------------
# The benchmark constants and the two interface laws.
# --------------------------------------------------------------------------
L = 400
KERNEL = Fraction(19, 20)      # correct letter
SUB = Fraction(1, 60)          # substituted letter
GEOM = SUB / KERNEL           # 1/57


def windows(word: str, length: int):
    doubled = word + word
    return [doubled[i:i + length] for i in range(len(word))]


def a_windows(length: int):
    return ["A" * (length - 1 - j) + "C" + "A" * j for j in range(length)]


def hamming(x: str, y: str) -> int:
    return sum(a != b for a, b in zip(x, y))


def law_terms(h_t: int, d: int, positional_mult: bool):
    """One-read law terms (p under S, q under T) of the A-family.

    The exact-window kind has one coordinate per distinct window.  With
    positional_mult the repeated A^L window is weighted hT-L times, which
    is the audited verifier's model (and is not a statistic of the reads).
    """
    h_s = h_t + d
    kernel_l = KERNEL ** L
    f_t_al = Fraction(h_t - L) + L * GEOM
    f_s_al = Fraction(h_s - L) + L * GEOM
    f_t_w = 1 + Fraction(h_t - L) * GEOM + (L - 1) * GEOM * GEOM
    f_s_w = 1 + Fraction(h_s - L) * GEOM + (L - 1) * GEOM * GEOM
    p_al, q_al = kernel_l * f_s_al / h_s, kernel_l * f_t_al / h_t
    p_w, q_w = kernel_l * f_s_w / h_s, kernel_l * f_t_w / h_t
    terms = [(p_al, q_al, h_t - L if positional_mult else 1)]
    terms += [(p_w, q_w, 1)] * L
    p_sum = p_al * terms[0][2] + L * p_w
    q_sum = q_al * terms[0][2] + L * q_w
    terms.append((1 - p_sum, 1 - q_sum, 1))
    return terms


def weighted_kl(terms):
    lo = Fraction(0)
    hi = Fraction(0)
    for p, q, mult in terms:
        if p == 0:
            continue
        a, b = ln_bracket(p / q)
        lo += mult * p * a
        hi += mult * p * b
    return lo, hi


def weighted_h2(terms):
    lo = Fraction(0)
    hi = Fraction(0)
    for p, q, mult in terms:
        s_lo, s_hi = sqrt_bracket(p * q)
        lo += mult * (p + q - 2 * s_hi)
        hi += mult * (p + q - 2 * s_lo)
    return lo, hi


def naive_h2(terms):
    """The elementary lower bound sum (p-q)^2/(4 max(p,q)) (constant 4)."""
    return sum(mult * (p - q) ** 2 / (4 * max(p, q)) for p, q, mult in terms)


LAMBDA3_LO, LAMBDA3_HI = (v / 2 for v in ln_bracket(Fraction(16, 7)))


def threshold(h: int, u: int = 3):
    """Bracket of 2 Lambda_u / N_ub(h, u); refutation needs KL below it."""
    ub = 4 * h ** 4 * (h + u)
    return 2 * LAMBDA3_LO / ub, 2 * LAMBDA3_HI / ub


def ratio_bracket(h2_lo, h2_hi, h, u=3):
    """Bracket of n_K / N_ub, n_K = 2 u ln 2 / H^2 (no-refutation if <= 1)."""
    ub = 4 * h ** 4 * (h + u)
    return 2 * u * _LN2_LO / h2_hi / ub, 2 * u * _LN2_HI / h2_lo / ub


print("[1] the A-family: definition, distance profile, membership")
A_L = "A" * L
WINDOWS = a_windows(L)
need(len(set(WINDOWS)) == L, "the L windows W_j are distinct")
need(hamming(A_L, A_L) == 0, "d(A^L, A^L) = 0")
for j, w in enumerate(WINDOWS):
    need(hamming(A_L, w) == 1, f"d(A^L, W_{j}) = 1")
    need(hamming(w, w) == 0, f"d(W_{j}, W_{j}) = 0")
# the W_i, W_j distance: C positions differ (2); the shortcut is validated
# against the letter-by-letter distance on a deterministic sample.
short = 0
for i in range(L):
    for j in range(i + 1, L):
        pos_i = {L - 1 - i}
        pos_j = {L - 1 - j}
        short += len(pos_i ^ pos_j)
        if (i * 397 + j) % 97 == 0:
            need(hamming(WINDOWS[i], WINDOWS[j]) == 2, f"W_{i} vs W_{j} brute")
need(short == 2 * (L * (L - 1) // 2), "d(W_i, W_j) = 2 for every i != j")
# small-L cross-check of the structural f formulas against brute force
for small_l in (5, 8):
    for h_t in (small_l + 2, small_l + 4):
        for d in (0, 1, 2):
            h_s = h_t + d
            s_word = "A" * (h_s - 1) + "C"
            t_word = "A" * (h_t - 1) + "C"
            spec_t = Counter(windows(t_word, small_l))
            spec_s = Counter(windows(s_word, small_l))
            need(spec_t["A" * small_l] == h_t - small_l, "small A^L count T")
            need(spec_s["A" * small_l] == h_s - small_l, "small A^L count S")
            for w in set(spec_t) | set(spec_s):
                brute_s = sum(GEOM ** hamming(x, w) for x in windows(s_word, small_l))
                brute_t = sum(GEOM ** hamming(x, w) for x in windows(t_word, small_l))
                if w == "A" * small_l:
                    formula_s = Fraction(h_s - small_l) + small_l * GEOM
                    formula_t = Fraction(h_t - small_l) + small_l * GEOM
                else:
                    j = small_l - 1 - w.index("C")
                    formula_s = (1 + Fraction(h_s - small_l) * GEOM
                                 + (small_l - 1) * GEOM * GEOM)
                    formula_t = (1 + Fraction(h_t - small_l) * GEOM
                                 + (small_l - 1) * GEOM * GEOM)
                    need(w == "A" * (small_l - 1 - j) + "C" + "A" * j,
                         "small window is W_j")
                need(brute_s == formula_s, f"f formula S at L={small_l},h={h_t},d={d}")
                need(brute_t == formula_t, f"f formula T at L={small_l},h={h_t},d={d}")
# full-size spectra of the family
T480 = "A" * 479 + "C"
S481 = "A" * 480 + "C"
spec_t = Counter(windows(T480, L))
spec_s = Counter(windows(S481, L))
need(spec_t[A_L] == 480 - L and spec_s[A_L] == 481 - L, "A^L multiplicities")
need(all(spec_t[w] == 1 and spec_s[w] == 1 for w in WINDOWS), "W_j once each")
need(spec_s - spec_t == Counter({A_L: 1}), "d = 1: one extra A^L under S")
need(not (spec_t - spec_s), "d = 1: no window lost under S")
# R2 membership: 6L/5 <= h and h^2 3136^L < L^2 3307^L (r2-mass 4.2(4))
for h in (480, 481):
    need(6 * L // 5 <= h, "h >= 6L/5")
    need(h * h * 3136 ** L < L * L * 3307 ** L, f"h = {h} in R2")
# primitivity of the family words
for word in (T480, S481):
    periodic = any(word == (word[:k] * (len(word) // k))
                   for k in range(1, len(word)) if len(word) % k == 0)
    need(not periodic, "the family words are primitive")
# C_506 membership: imported (r2-open Theorem 2.2), not checkable here.
print("    family, profile, spectra, R2 and primitivity exact; C_506 imported")

print("[2] the exact-window law: set model against the audited positional model")
terms_set = law_terms(480, 1, positional_mult=False)
terms_pos = law_terms(480, 1, positional_mult=True)
need(sum(p for p, q, m in terms_set) == 1, "set-model law P normalized")
need(sum(q for p, q, m in terms_set) == 1, "set-model law Q normalized")
need(terms_set[0][2] == 1 and terms_pos[0][2] == 480 - L, "coordinate counts")
kl_set_lo, kl_set_hi = weighted_kl(terms_set)
h2_set_lo, h2_set_hi = weighted_h2(terms_set)
kl_pos_lo, kl_pos_hi = weighted_kl(terms_pos)
h2_pos_lo, h2_pos_hi = weighted_h2(terms_pos)
print(f"    set model  : KL in [{sig(kl_set_lo)}, {sig(kl_set_hi)}]"
      f"  H2 in [{sig(h2_set_lo)}, {sig(h2_set_hi)}]")
print(f"    positional : KL in [{sig(kl_pos_lo)}, {sig(kl_pos_hi)}]"
      f"  H2 in [{sig(h2_pos_lo)}, {sig(h2_pos_hi)}]")
need(sig(kl_pos_lo) == "8.13374e-13", "the note's KL is the positional model")
need(sig(naive_h2(terms_pos)) == "4.04208e-13",
     "the note's H2 is the positional model's naive bound")
need(kl_set_hi < kl_pos_lo / 10, "the set model KL is far below the positional one")
need(h2_set_hi < h2_pos_lo / 10, "the set model H2 is far below the positional one")

print("[3] thresholds and ratios on a grid")
GRID = [(480, 1), (500, 1), (600, 1), (1200, 1), (480, 2)]
if SLOW:
    GRID += [(481, 1), (520, 1), (800, 1), (1000, 1), (500, 2), (600, 2), (1200, 2)]
rows = []
for h_t, d in GRID:
    terms = law_terms(h_t, d, positional_mult=False)
    kl_lo, kl_hi = weighted_kl(terms)
    h2_lo, h2_hi = weighted_h2(terms)
    h = h_t + d
    thr_lo, thr_hi = threshold(h)
    rat_lo, rat_hi = ratio_bracket(h2_lo, h2_hi, h)
    need(kl_lo > thr_hi, f"({h_t},{d}) is not refuted (KL above threshold)")
    rows.append((h_t, d, kl_lo, h2_lo, rat_lo, rat_hi))
    print(f"    hT={h_t} d={d}: KL>={sig(kl_lo)} thr<={sig(thr_hi)}"
          f" H2>={sig(h2_lo)} nK/Nub in [{sig(rat_lo)}, {sig(rat_hi)}]")
for a, b in zip(rows, rows[1:]):
    if a[1] == b[1] == 1:
        need(b[2] < a[2], "KL decreases with h at d = 1")
by_h = {}
for h_t, d, kl_lo, h2_lo, rat_lo, rat_hi in rows:
    by_h.setdefault(h_t, {})[d] = kl_lo
for h_t, vals in by_h.items():
    if 1 in vals and 2 in vals:
        need(vals[2] > vals[1], f"KL increases with d at h = {h_t}")
need(rows[0][4] > 1, "at (480,1) the no-refutation certificate FAILS")
need(rows[4][5] < 1, "at (480,2) the no-refutation certificate holds")
need(all(r[4] > 1 for r in rows if r[1] == 1),
     "no d = 1 grid point certifies no-refutation")

print("[4] the v-pair of r2-mass Theorem 4.2")
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
H = 3 * L
S_PAIR = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
T_PAIR = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
need(len(V_BLOCK) == L - 2, "v is an (L-2)-mer")
need(len(S_PAIR) == H and len(T_PAIR) == H, "h = 3L")
spec_s = Counter(windows(S_PAIR, L))
spec_t = Counter(windows(T_PAIR, L))
need(all(m == 1 for m in spec_s.values()) and all(m == 1 for m in spec_t.values()),
     "all pair windows distinct")
pos = spec_s - spec_t
neg = spec_t - spec_s
need(len(pos) == 3 and len(neg) == 3, "six differing windows")
need(sum((spec_s & spec_t).values()) == H - 3, "the spectra agree on h - 3 windows")
need(all(w[1:-1] == V_BLOCK for w in list(pos) + list(neg)),
     "each differing window is (letter) v (letter)")
# the exact signed matrix R and TV = ||R||_1 / (2h)
R = [[Fraction(0)] * 4 for _ in range(4)]
ORDER = "ACGT"
for w, eps in [(w, 1) for w in pos] + [(w, -1) for w in neg]:
    for i, a in enumerate(ORDER):
        for j, b in enumerate(ORDER):
            ka = KERNEL if w[0] == a else SUB
            kb = KERNEL if w[-1] == b else SUB
            R[i][j] += eps * ka * kb
R_ONE = sum(abs(R[i][j]) for i in range(4) for j in range(4))
TV_PAIR = R_ONE / (2 * H)
need(TV_PAIR == Fraction(49, 22500), "TV = 49/22500 exactly")
need(R_ONE == Fraction(392, 75), "||R||_1 = 392/75")


def f_exact(word, w):
    return sum(GEOM ** hamming(x, w) for x in windows(word, L))


six = []
for w in list(pos) + list(neg):
    p = KERNEL ** L * f_exact(S_PAIR, w) / H
    q = KERNEL ** L * f_exact(T_PAIR, w) / H
    six.append((p, q))
h2_pair_lo, h2_pair_hi = h2_bracket(six)
rat_pair_lo, rat_pair_hi = ratio_bracket(h2_pair_lo, h2_pair_hi, H)
need(rat_pair_hi < 1, "the v-pair certifies no-refutation")
need(h2_pair_lo > 0, "positive six-window H2 lower bound")
need(h2_pair_lo <= Fraction(731, 10 ** 14), "H2 <= imported KL upper bracket")
print(f"    TV = 49/22500; six-window H2 >= {sig(h2_pair_lo)};"
      f" nK/Nub <= {sig(rat_pair_hi)}")

print("[5] the small instance L = 6 (r2-full Block C), exhaustive")
LS = 6
VS = "AGTC"
SS = VS + "AC" + VS + "GT" + VS + "CA"
TT = VS + "GT" + VS + "AC" + VS + "CA"
LETTERS = "ACGT"


def read_law(word):
    h = len(word)
    law = {}
    for i in range(h):
        window = (word + word)[i:i + LS]
        for a in LETTERS:
            for b in LETTERS:
                for c in LETTERS:
                    for e in LETTERS:
                        for g in LETTERS:
                            for k in LETTERS:
                                y = a + b + c + e + g + k
                                prob = Fraction(1)
                                for x, z in zip(window, y):
                                    prob *= KERNEL if x == z else SUB
                                law[y] = law.get(y, Fraction(0)) + prob / h
    return law


q_s = read_law(SS)
q_t = read_law(TT)
need(len(q_s) == 4 ** LS, "every read has positive mass")
need(sum(q_s.values()) == 1 and sum(q_t.values()) == 1, "read laws normalized")
tv_small = sum(abs(q_s[y] - q_t[y]) for y in q_s) / 2
need(tv_small == Fraction(98, 675), "small TV = 98/675")
win_t = set(windows(TT, LS))
p_small = {w: q_s[w] for w in win_t}
p_small_o = 1 - sum(p_small.values())
q_small = {w: q_t[w] for w in win_t}
q_small_o = 1 - sum(q_small.values())
stat_kl_lo, stat_kl_hi = kl_bracket(
    [(p_small[w], q_small[w]) for w in win_t] + [(p_small_o, q_small_o)])
read_kl_lo, read_kl_hi = kl_bracket([(q_s[y], q_t[y]) for y in q_s])
need(stat_kl_hi <= read_kl_lo, "data processing: statistic KL <= read KL")
need(stat_kl_lo > 0, "the statistic is not blind at the small instance")
stat_h2_lo, stat_h2_hi = h2_bracket(
    [(p_small[w], q_small[w]) for w in win_t] + [(p_small_o, q_small_o)])
read_h2_lo, read_h2_hi = h2_bracket([(q_s[y], q_t[y]) for y in q_s])
need(stat_h2_hi <= read_h2_lo, "data processing: statistic H2 <= read H2")

print("[6] the 345-read arithmetic")
need(sig(LAMBDA3_LO) == "4.13339e-1", "Lambda_3 display")
NEED_LO = LAMBDA3_LO / 345
NEED_HI = LAMBDA3_HI / 345
need(sig(NEED_LO) == "1.19808e-3", "Lambda_3/345 display")
TV2 = TV_PAIR * TV_PAIR / 2
need(sig(TV2) == "2.37135e-6", "TV^2/2 display")
# the correct affinity route: A >= 1 - TV = e^{-U}, and 345 U < ln 4.
U_LO, U_HI = ln_bracket(Fraction(22500, 22451))
need(345 * U_HI < ln_bracket(Fraction(4))[0], "345 U < ln 4")
need(4 * 22451 ** 345 > 22500 ** 345, "(1-TV)^345 > 1/4 exactly")
# the note's route does not imply it: a pair with n TV^2/2 < ln 4 but
# A^n <= 1/4 (p = point mass, q = (19839/20000, 161/20000)).
need(345 * Fraction(161, 20000) ** 2 / 2 < Fraction(4, 3), "counterexample TV^2 route")
need(Fraction(4, 3) < ln_bracket(Fraction(4))[0], "4/3 < ln 4")
need(4 * 19839 ** 345 <= 20000 ** 345, "counterexample A^345 <= 1/4")
# the exact-window kind is excluded at 345 reads by D_B <= KL/2:
KL_PAIR_HI = Fraction(731, 10 ** 14)
need(345 * KL_PAIR_HI / 2 < LAMBDA3_LO, "345 reads exclude the exact-window kind")
NEEDED_LO = 2 * LAMBDA3_LO / KL_PAIR_HI
need(Fraction(113, 100) * 10 ** 11 <= NEEDED_LO < Fraction(114, 100) * 10 ** 11,
     "the kind needs about 1.13 x 10^11 reads")
print(f"    Lambda_3/345 >= {sig(NEED_LO)}; kind needs >= {sig(NEEDED_LO)} reads")

print("[7] the Hellinger lower bound: constant 4 holds, constant 2 fails")
p = [Fraction(1, 2), Fraction(1, 2)]
q = [Fraction(1, 4), Fraction(3, 4)]
h2_lo, h2_hi = h2_bracket(list(zip(p, q)))
sum2 = sum((a - b) ** 2 / (2 * max(a, b)) for a, b in zip(p, q))
sum4 = sum((a - b) ** 2 / (4 * max(a, b)) for a, b in zip(p, q))
need(sum2 > h2_hi, "constant 2 fails on p=(1/2,1/2), q=(1/4,3/4)")
need(sum4 <= h2_lo, "constant 4 holds on the same example")
kl2, _ = kl_bracket(list(zip(p, q)))
need(sum2 <= kl2, "KL >= sum (p-q)^2/(2 max) on the example")
# termwise constant 4 over a deterministic grid of rational laws
grid = [Fraction(k, 12) for k in range(1, 12)]
term = 0
for a in grid:
    for b in grid:
        rest_a, rest_b = 1 - a, 1 - b
        for x, y in ((a, b), (rest_a, rest_b)):
            if x == 0 and y == 0:
                continue
            s_lo, _ = sqrt_bracket(x * y)
            need((x - y) ** 2 <= 4 * max(x, y) * (x + y - 2 * s_lo),
                 "termwise constant 4")
            term += 1
need(term > 100, "the termwise grid is nonempty")

print("[8] the note displays the repaired numbers")
text = " ".join(NOTE.read_text(encoding="utf-8").split()) if NOTE.is_file() else ""
for fragment in [
    sig(kl_set_lo), sig(h2_set_lo), sig(rows[0][4]),
    sig(NEED_LO), sig(LAMBDA3_LO),
]:
    need(fragment in text, f"the note displays {fragment}")
need("8.13374e-13" not in text, "the note no longer carries the positional KL")
need(sig(naive_h2([(p, q, 1) for p, q in six])) == "1.43000e-12",
     "the note's v-pair H2 is the constant-4 lower bound")

print(f"OK: {CHECKS} exact checks passed")
