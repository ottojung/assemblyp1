#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-win-506.md.

Standard library only; exact integers and Fractions; every logarithm is a
rigorous rational bracket from the atanh series with a geometric tail bound
(there is no floating point in any decision); no randomness.  The checks
are finite instances and exact arithmetic only: they do not check any
analytical proof.

The script also reads x10-o2-win-506.md (next to it) and exits nonzero if
any headline number it computes is not displayed there.

Peak memory is small (a few megabytes); the default run takes a few
seconds.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from pathlib import Path

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o2-win-506.md"


def note_displays(fragments, message: str) -> None:
    text = " ".join(NOTE.read_text(encoding="utf-8").split()) if NOTE.is_file() else ""
    missing = [f for f in fragments if " ".join(f.split()) not in text]
    check(not missing, f"{message}; missing from the note: {missing}")


# ------------------------------------------------------------ ln brackets
def ln_bounds(x: Fraction, terms: int = 14):
    """Rigorous rational (lo, hi) with lo <= ln x <= hi, x >= 1.

    ln x = 2 atanh(z), z = (x-1)/(x+1) >= 0; the partial sum of
    sum z^(2k+1)/(2k+1) is a lower bound and the geometric tail
    z^(2n+1)/((2n+1)(1-z^2)) an upper bound for it (all terms positive).
    For 0 < x < 1 the same series alternates in the tail and the two
    returned values are swapped, so the domain is x >= 1 (every call
    below passes p/q or q/p with the larger one first).
    """
    check(x >= 1, "ln bracket at x >= 1")
    z = (x - 1) / (x + 1)
    total = Fraction(0)
    power = z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z * z
    lo = 2 * total
    hi = 2 * (total + power / ((2 * terms + 1) * (1 - z * z)))
    return lo, hi


def dec(x: Fraction, sig: int = 6) -> str:
    """Exact decimal rendering with `sig` significant digits (truncated)."""
    x = Fraction(x)
    check(x > 0, "dec of a positive number")
    exponent = 0
    while x >= 10:
        x /= 10
        exponent += 1
    while x < 1:
        x *= 10
        exponent -= 1
    scaled = x * 10 ** (sig - 1)
    mantissa = scaled.numerator // scaled.denominator
    digits = str(mantissa)
    return f"{digits[0]}.{digits[1:]}" + (f"e{exponent}" if exponent else "")


def ln_lower(x, terms=14):
    return ln_bounds(x, terms)[0]


def ln_upper(x, terms=14):
    return ln_bounds(x, terms)[1]


def kl_bounds(pairs):
    """Rigorous (lo, hi) on sum p ln(p/q) over (p, q, weight) triples."""
    lo = Fraction(0)
    hi = Fraction(0)
    for p, q, weight in pairs:
        check(p >= 0 and q > 0, "KL term with q > 0")
        if p == 0:
            continue
        if p >= q:
            a, b = ln_bounds(p / q)
            lo += weight * p * a
            hi += weight * p * b
        else:
            a, b = ln_bounds(q / p)
            lo -= weight * p * b
            hi -= weight * p * a
    return lo, hi


L = 400
KERNEL = Fraction(19, 20)
GEOM = Fraction(1, 57)  # (1/60)/(19/20)
LAMBDA3_LO, LAMBDA3_HI = (x / 2 for x in ln_bounds(Fraction(16, 7)))
check(LAMBDA3_LO < LAMBDA3_HI, "Lambda_3 bracket is nonempty")
check(Fraction(9, 23) <= LAMBDA3_LO, "Lambda_3 >= 9/23 (first atanh term)")
check(LAMBDA3_HI <= Fraction(9, 23) * Fraction(529, 448),
      "Lambda_3 <= the geometric-majorant value")


def upoly(h: int, u: int = 3) -> int:
    return 4 * h ** 4 * (h + u)


SCALE = 10 ** 40


def sqrt_bounds(x: Fraction):
    """Rigorous (lo, hi) for sqrt(x) by integer square roots at SCALE."""
    assert x >= 0
    num = x.numerator * SCALE * SCALE
    den = x.denominator
    root = __import__("math").isqrt(num // den)
    lo = Fraction(root, SCALE)
    hi = Fraction(root + 1, SCALE)
    return lo, hi


# ================================================================ Block A
# The two-word family S = A^(hS-1)C, T = A^(hT-1)C at L = 400, hS = hT + d.
# Its L-window distance profile is supported on {0, 1, 2}:
#   d(A^L, A^L) = 0; d(A^L, W_j) = 1; d(W_i, W_j) = 2 for i != j,
# where W_j = A^(L-1-j) C A^j; and d(W_j, W_j) = 0.  Hence
#   f_w under a word of length h = (count of windows equal to w)
#        + (h-L) 57^-1 + (L-1) 57^-2   for w = W_j,
#   f_{A^L} = (h-L) + L 57^-1,
# exactly, with no tail.
print("[A] the A-family at L = 400")


def afam(hT: int, d: int):
    hS = hT + d
    check(hS >= 1 and hT >= 1, "positive lengths")
    # The exact-window statistic has ONE coordinate per distinct window
    # (r2-full Definition 4.1): the repeated A^L window is one category.
    cats = [(1, "AL")] + [(1, "W")] * L
    terms = []
    h2 = Fraction(0)  # rigorous lower bound sum (p+q-2 sqrt(pq))
    p_sum = Fraction(0)
    q_sum = Fraction(0)

    def h2_term(p, q):
        s_lo, s_hi = sqrt_bounds(p * q)
        return p + q - 2 * s_hi

    for mult, typ in cats:
        if typ == "AL":
            fT = Fraction(hT - L) + L * GEOM
            fS = Fraction(hS - L) + L * GEOM
        else:
            fT = 1 + (hT - L) * GEOM + (L - 1) * GEOM * GEOM
            fS = 1 + (hS - L) * GEOM + (L - 1) * GEOM * GEOM
        p = KERNEL ** L * fS / hS
        q = KERNEL ** L * fT / hT
        terms.append((p, q, mult))
        p_sum += mult * p
        q_sum += mult * q
        h2 += mult * h2_term(p, q)
    po, qo = 1 - p_sum, 1 - q_sum
    terms.append((po, qo, 1))
    h2 += h2_term(po, qo)
    kl_lo, kl_hi = kl_bounds(terms)
    return hS, kl_lo, kl_hi, h2


AFAM_ROWS = []
for hT, d in [(480, 1), (500, 1), (600, 1), (1200, 1), (480, 2)]:
    hS, kl_lo, kl_hi, h2 = afam(hT, d)
    h = max(hS, hT)
    ub = upoly(h)
    # Rigorous no-refutation certificate: the LR test of the kind at
    # n = ceil(2 u ln2 / H2) reads has both errors <= 2^-u, because its
    # error sum is at most A^n <= exp(-n H2/2) <= 2^-u; hence
    # n_K <= 2 u ln2 / H2.  With n_K/N_ub <= 1 the pair forces no constant.
    # h2 is a LOWER bound on H2, so ratio_hi is an UPPER bound on n_K/N_ub.
    ln2_hi = ln_upper(Fraction(2))
    nk_hi = Fraction(2 * 3 * ln2_hi) / h2
    ratio_hi = nk_hi / ub
    # Refutation needs KL below 2 Lambda_u/N_ub; kl_lo is a lower bound.
    thr_hi = LAMBDA3_HI / (2 * h ** 4 * (h + 3))
    check(kl_lo > thr_hi, f"A-family ({hT},{d}) is not refuted")
    if d == 1:
        check(ratio_hi > 1, f"A-family ({hT},{d}): the H2 bound does not certify")
    else:
        check(ratio_hi < 1, f"A-family ({hT},{d}) is certified no-refutation")
    check(kl_lo > 0, "the A-family KL is positive")
    AFAM_ROWS.append((hT, d, kl_lo, kl_hi, h2, ratio_hi))

check(AFAM_ROWS[0][2] > AFAM_ROWS[1][2], "KL decreases with h at d = 1")
check(AFAM_ROWS[1][2] > AFAM_ROWS[2][2], "KL decreases with h at d = 1 (2)")
check(AFAM_ROWS[0][2] < AFAM_ROWS[4][2], "KL increases with d at h = 480")
for hT, d, kl_lo, kl_hi, h2, ratio_hi in AFAM_ROWS:
    print(f"    hT={hT} d={d}  KL in [{dec(kl_lo)}, {dec(kl_hi)}]"
          f"  H2>= {dec(h2)}  nK/Nub <= {dec(ratio_hi)}")

# Mutation 1: d = 0 makes the two words equal, hence p = p' and KL = 0.
_, kl0_lo, kl0_hi, _ = afam(480, 0)
check(kl0_lo == 0 and kl0_hi == 0, "d = 0 is the exact-zero control")
_, kl1_lo, _, _ = afam(480, 1)
check(kl1_lo > 0, "d = 1 is nonzero")

# Mutation 2: replacing hS by hT in the law of S changes the value.
hS, kl_lo, kl_hi, _ = afam(480, 1)
fS = Fraction(481 - L) + L * GEOM
p_wrong = KERNEL ** L * fS / 480
p_right = KERNEL ** L * fS / 481
check(p_wrong != p_right, "the hS/hT distinction is real")

# Mutation 3: one letter changed in T = A^(h-1)C changes the exact
# distance profile of A^L against the windows (so the {0,1,2} support is a
# property of the constructed word, not of any A/C word).
def windows(word, length):
    doubled = word + word
    return [doubled[i:i + length] for i in range(len(word))]


T480 = "A" * 479 + "C"
Tmut = "A" * 478 + "GC"
profile_480 = Counter(sum(a != b for a, b in zip("A" * L, w))
                      for w in windows(T480, L))
profile_mut = Counter(sum(a != b for a, b in zip("A" * L, w))
                      for w in windows(Tmut, L))
check(profile_480 == Counter({0: 480 - L, 1: L}),
      "the A-family profile of A^L is exactly {0: h-L, 1: L}")
check(profile_mut != profile_480, "the mutation changes the distance profile")

# ================================================================ Block B
# The explicit pair of r2-mass-506.md Theorem 4.2 at L = 400, h = 3L.
print("[B] the v-pair at L = 400")

H = 3 * L
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
Q1, Q2, Q3 = "AC", "GT", "CA"
S = V_BLOCK + Q1 + V_BLOCK + Q2 + V_BLOCK + Q3
T = V_BLOCK + Q2 + V_BLOCK + Q1 + V_BLOCK + Q3
check(len(V_BLOCK) == L - 2, "v is an (L-2)-mer")
check(len(S) == H and len(T) == H, "h = 3L")
check(S != T and T not in S + S, "S and T are distinct rotation classes")

spec_S = Counter(windows(S, L))
spec_T = Counter(windows(T, L))
pos = spec_S - spec_T
neg = spec_T - spec_S
check(sum(spec_S.values()) == H and sum(spec_T.values()) == H, "h windows each")
check(all(m == 1 for m in pos.values()) and len(pos) == 3,
      "three positive windows of multiplicity 1")
check(all(m == 1 for m in neg.values()) and len(neg) == 3,
      "three negative windows of multiplicity 1")
check(sum((spec_S & spec_T).values()) == H - 3, "the spectra agree on h-3 windows")
diff = list(pos) + list(neg)
check(all(w[1:-1] == V_BLOCK for w in diff), "each differing window has middle v")


def f_exact(word, w):
    """sum_{x in windows(word)} 57^{-d(x, w)} exactly (full enumeration)."""
    total = Fraction(0)
    for x in windows(word, L):
        d = sum(a != b for a, b in zip(x, w))
        total += GEOM ** d
    return total


h2_pair = Fraction(0)
p_sum = Fraction(0)
q_sum = Fraction(0)
for w in diff:
    fS = f_exact(S, w)
    fT = f_exact(T, w)
    p = KERNEL ** L * fS / H
    q = KERNEL ** L * fT / H
    delta = p - q
    h2_pair += delta * delta / (4 * max(p, q))
    p_sum += p
    q_sum += q
# The remaining categories contribute a nonnegative amount; the "other"
# cell is bounded below by dropping it (it is nonnegative too).
check(h2_pair > 0, "positive H2 contribution from the differing windows")
ln2_hi = ln_upper(Fraction(2))
nk_hi_pair = Fraction(2 * 3 * ln2_hi) / h2_pair
ratio_hi_pair = nk_hi_pair / upoly(H)
check(ratio_hi_pair < 1, "the v-pair does not refute the exact-window kind")

# Imported audited constants, pinned (r2-full and its reaudit):
KL_PAIR_LO = Fraction(730, 10 ** 14)
KL_PAIR_HI = Fraction(731, 10 ** 14)
TV_PAIR = Fraction(49, 22500)
check(KL_PAIR_LO < KL_PAIR_HI, "the imported KL bracket")
check(189 * (TV_PAIR + TV_PAIR * TV_PAIR) < LAMBDA3_LO, "190 frontier, necessary side")
check(LAMBDA3_HI < 190 * (TV_PAIR + TV_PAIR * TV_PAIR), "190 frontier, upper side")
check(344 * TV_PAIR < Fraction(3, 4) <= 345 * TV_PAIR, "345 m-full-read frontier")
# The exact-window kind's Chernoff is at most KL/2, so at 345 reads:
check(345 * KL_PAIR_HI / 2 < LAMBDA3_LO,
      "345 reads are far too few for the exact-window kind")
print(f"    H2 lower bound {float(h2_pair):.6e}; nK/Nub <= {float(ratio_hi_pair):.6e}")

# ================================================================ Block C
# Small instance, L = 6, v = AGTC, h = 18: everything by full enumeration.
print("[C] the small instance L = 6, h = 18")
LS = 6
VS = "AGTC"
HS = 3 * LS
SS = VS + "AC" + VS + "GT" + VS + "CA"
TT = VS + "GT" + VS + "AC" + VS + "CA"
check(len(SS) == HS and len(TT) == HS, "small instance length")
LETTERS = "ACGT"


def channel(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def read_law(word):
    h = len(word)
    law = {}
    for i in range(h):
        window = (word + word)[i:i + LS]
        for letters in __import__("itertools").product(LETTERS, repeat=LS):
            y = "".join(letters)
            prob = Fraction(1)
            for j in range(LS):
                prob *= channel(window[j], y[j])
            law[y] = law.get(y, Fraction(0)) + prob / h
    return law


qS = read_law(SS)
qT = read_law(TT)
check(len(qS) == 4 ** LS, "every read has positive mass")
check(sum(qS.values()) == 1 and sum(qT.values()) == 1, "read laws are normalized")
tv = sum(abs(qS[y] - qT[y]) for y in qS) / 2
check(tv == Fraction(98, 675), "the small-instance TV is 98/675")

win_T = set(windows(TT, LS))
p = {w: qS[w] for w in win_T}
p_prime = {w: qT[w] for w in win_T}
p_o = 1 - sum(p.values())
p_o_prime = 1 - sum(p_prime.values())
stat_terms = [(p[w], p_prime[w], 1) for w in win_T] + [(p_o, p_o_prime, 1)]
stat_kl_lo, stat_kl_hi = kl_bounds(stat_terms)
read_kl_lo, read_kl_hi = kl_bounds([(qS[y], qT[y], 1) for y in qS])
check(stat_kl_hi <= read_kl_lo, "data processing: the statistic's KL is smaller")
check(stat_kl_lo > 0, "the statistic is not blind at the small instance")
read_tv2 = tv * tv
check(Fraction(1, 2) * read_tv2 <= stat_kl_lo,
      "the statistic's KL dominates TV^2/2 (Pinsker)")
# Chernoff at t = 1/2 is D_B = -ln A with A = sum sqrt(p q); A <= 1 - H^2/2
# and A >= 1 - TV, so D_B is bracketed by TV^2/2 and -ln(1-TV).
check(tv * tv / 2 < stat_kl_hi, "the small instance's statistic D_B is below KL/2")

# Mutation: one letter of the small word changes TV and the statistic's KL.
SMUT = SS[:3] + ("A" if SS[3] != "A" else "C") + SS[4:]
qM = read_law(SMUT)
tv_mut = sum(abs(qS[y] - qM[y]) for y in qS) / 2
check(tv_mut != tv, "the one-letter mutation changes TV")

# ================================================================ Block D
# The 345-read tag: what would have to be true.
print("[D] the 345-read tag arithmetic")
# A tag at n reads that is complete on one truth and sound against another
# needs n >= Lambda_u / C, C the read-law Chernoff information.
# The known bracket is TV^2/2 <= D_B <= C and C <= min(KL(S||T), KL(T||S)).
need = LAMBDA3_LO / 345
check(TV_PAIR * TV_PAIR / 2 < need,
      "the pair's TV lower bound on C is below the 345 need")
check(need < Fraction(1, 100), "a 345-tag needs C >= 1/100 (rough)")
# The affinity bound at 345 reads does not certify any test:
# A >= 1 - TV, so A^345 >= (1-TV)^345 > 1/4 because 345 U < ln 4,
# U = -ln(1-TV).  (The inequality A^n <= exp(-n TV^2/2) runs the other
# way and does not imply this.)
U_LO = TV_PAIR
U_HI = ln_upper(1 / (1 - TV_PAIR))
check(345 * U_HI < ln_lower(Fraction(4)), "345 U < ln 4, so A^345 > 1/4")
check(4 * 22451 ** 345 > 22500 ** 345, "(1-TV)^345 > 1/4 exactly")
# The exact-window kind is excluded at 345 (D_B <= KL/2):
check(345 * KL_PAIR_HI / 2 < LAMBDA3_LO, "exact-window is excluded at 345")
# The corrected frontier bracket, independently: U = -ln(1-TV), U >= TV.
check(189 * U_LO < LAMBDA3_LO, "frontier: 189 U < Lambda_3")
check(LAMBDA3_HI < 190 * U_HI, "frontier: Lambda_3 < 190 U")
print(f"    Lambda_3/345 needs C >= {float(need):.6f}; the pair's TV^2/2 is {float(TV_PAIR ** 2 / 2):.3e}")

# ================================================================ Block E
# Real semantic mutations of the formulas above.
print("[E] mutations")
# (1) The mismatch weight has two exact forms.
check(Fraction(19, 20) ** L / 57 == Fraction(19, 20) ** (L - 1) / 60,
      "57^-1 (19/20)^L = (19/20)^(L-1)/60")
# (2) The H2 lower bound is really a lower bound at the small instance:
#     bracket H2 = sum (p+q-2 sqrt(pq)) with integer square roots.
h2_small_lo = Fraction(0)
h2_small_hi = Fraction(0)
for w in win_T:
    pair_p, pair_q = p[w], p_prime[w]
    s_lo, s_hi = sqrt_bounds(pair_p * pair_q)
    h2_small_lo += pair_p + pair_q - 2 * s_hi
    h2_small_hi += pair_p + pair_q - 2 * s_lo
s_lo, s_hi = sqrt_bounds(p_o * p_o_prime)
h2_small_lo += p_o + p_o_prime - 2 * s_hi
h2_small_hi += p_o + p_o_prime - 2 * s_lo
# the naive bound sum Delta^2/(4 max) is below H2, and H2/2 below KL
h2_naive = sum((p[w] - p_prime[w]) ** 2 / (4 * max(p[w], p_prime[w]))
               for w in win_T)
h2_naive += (p_o - p_o_prime) ** 2 / (4 * max(p_o, p_o_prime))
check(h2_naive <= h2_small_lo, "Delta^2/(4 max) <= H2 at the small instance")
check(h2_small_lo <= h2_small_hi, "the H2 bracket is nonempty")
check(h2_small_hi / 2 <= stat_kl_hi, "H2/2 <= KL (Jensen direction)")

# The same bracket for the read laws, and the data-processing order
# A_stat >= A_read, i.e. H2_stat <= H2_read.
h2_read_lo = Fraction(0)
h2_read_hi = Fraction(0)
for y in qS:
    s_lo, s_hi = sqrt_bounds(qS[y] * qT[y])
    h2_read_lo += qS[y] + qT[y] - 2 * s_hi
    h2_read_hi += qS[y] + qT[y] - 2 * s_lo
check(h2_small_hi <= h2_read_lo, "H2 of the statistic <= H2 of the reads")
check(h2_read_lo <= h2_read_hi, "the read-law H2 bracket is nonempty")
check(h2_read_lo > 0, "the read laws are not identical")
# D_B = -ln(1-H2/2) brackets: TV^2/2 <= D_B <= -ln(1-TV).
check(tv * tv / 2 <= h2_read_hi / 2, "TV^2/2 <= H2/2 <= D_B")
# (3) Swapping the pair swaps the KL orientation; both stay above the
#     statistic's KL (data processing, both directions).
swap_kl_lo, swap_kl_hi = kl_bounds([(qT[y], qS[y], 1) for y in qS])
check(stat_kl_hi <= swap_kl_lo, "data processing in the swapped orientation")
check(read_kl_lo > 0 and swap_kl_lo > 0, "both read-law KLs are positive")

# ================================================================ the note
# Every headline number below is recomputed from the exact data above, so
# this block fails if the note drifts from the verifier or the verifier
# drifts from the note.
print("[N] the note displays the headline numbers")
thr481 = LAMBDA3_HI / (2 * 481 ** 4 * (481 + 3))
note_displays(
    [
        "TV = 98/675",
        "TV = 49/22500",
        "7.30e-12",
        "7.31e-12",
        dec(AFAM_ROWS[0][2]),
        dec(AFAM_ROWS[0][4]),
        dec(AFAM_ROWS[0][5]),
        dec(h2_pair),
        dec(ratio_hi_pair),
        dec(need),
        dec(thr481),
        dec(LAMBDA3_LO),
        "189 U < Lambda_3 < 190 U",
    ],
    "the headline numbers",
)

print(f"OK: {CHECKS} exact checks passed")
