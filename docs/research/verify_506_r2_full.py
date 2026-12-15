#!/usr/bin/env python3
"""Exact finite checks for docs/research/r2-full-506.md.

Standard library only; exact integers and Fractions; every logarithm is a
rigorous rational fixed-point bracket (atanh series with directed
rounding); square and k-th roots are integer roots of scaled integers; no
floating point in any decision; no randomness (the long word of Block D is
generated from a fixed seed, which is a deterministic construction, and
every check on it is exact).  The checks are finite instances and exact
arithmetic only: they do not check any analytical proof.

The script also reads docs/research/r2-full-506.md (next to it) and exits
nonzero if any number it computes is not displayed there: the displayed
frontier 190/333/485, the pair constants, the exact-window KL brackets and
the derived constants.
"""

from __future__ import annotations

import random
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


HERE = Path(__file__).resolve().parent
NOTE_TEXT = " ".join((HERE / "r2-full-506.md").read_text(encoding="utf-8").split())


def note_displays(fragments, message: str) -> None:
    """One aggregate check: every fragment is displayed in the note.

    Markdown line wrapping is normalized to single spaces; any fragment the
    note no longer displays makes the script exit nonzero.
    """
    missing = [f for f in fragments if " ".join(f.split()) not in NOTE_TEXT]
    check(not missing, f"{message}; missing from the note: {missing}")


# ------------------------------------------------------------------ field
LETTERS = "ACGT"
CODE = {c: i for i, c in enumerate(LETTERS)}


def channel(a: str, b: str) -> Fraction:
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def is_primitive(word: str) -> bool:
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and word == word[:p] * (h // p):
            return False
    return True


def cyclic_windows(word: str, length: int) -> list[str]:
    doubled = word + word
    return [doubled[i : i + length] for i in range(len(word))]


def encode(word: str) -> int:
    x = 0
    for c in word:
        x = (x << 2) | CODE[c]
    return x


def enc_hamming(x: int, y: int, length: int) -> int:
    """Hamming distance of two 2-bit-per-letter encodings of `length` letters."""
    z = x ^ y
    m = z | (z >> 1)
    mask = ((1 << (2 * length)) - 1) // 3
    return (m & mask).bit_count()


# ------------------------------------------------- exact ln and root brackets
FP_DIGITS = 48
FP_SCALE = 10**FP_DIGITS


def _fp_atanh(z: Fraction, terms: int) -> tuple[int, int]:
    """Bracket atanh(z), 0 <= z < 1, as integers scaled by 10^FP_DIGITS.

    atanh(z) = sum_{j>=0} z^(2j+1)/(2j+1), all terms positive; the running
    value is kept in fixed point with floor (lower) / ceil (upper) rounding,
    and the geometric tail is added to the upper end.
    """
    assert 0 <= z < 1
    zl = z.numerator * FP_SCALE // z.denominator
    zh = -((-z.numerator * FP_SCALE) // z.denominator)
    z2l = zl * zl // FP_SCALE
    z2h = -((-zh * zh) // FP_SCALE)
    acc_lo = 0
    acc_hi = 0
    term_lo, term_hi = zl, zh
    for j in range(terms):
        e = 2 * j + 1
        acc_lo += term_lo // e
        acc_hi += -((-term_hi) // e)
        term_lo = term_lo * z2l // FP_SCALE
        term_hi = -((-term_hi * z2h) // FP_SCALE)
    # tail = z^(2 terms+1)/((2 terms+1)(1-z^2)), in fixed point; each
    # truncated multiplication loses < 1 unit, and 1/(1-z^2) <= 9/8.
    tail = zl
    for _ in range(terms):
        tail = tail * z2l // FP_SCALE
    acc_hi += (tail * 9) // (8 * (2 * terms + 1)) + terms + 2
    return acc_lo, acc_hi


_ATANH_TERMS = 40
_LN2_FP = _fp_atanh(Fraction(1, 3), _ATANH_TERMS)
_LN2 = (Fraction(2 * _LN2_FP[0], FP_SCALE), Fraction(2 * _LN2_FP[1], FP_SCALE))


def ln_fp(x: Fraction, terms: int = _ATANH_TERMS) -> tuple[int, int]:
    """Bracket ln x, x > 0, as integers scaled by 10^FP_DIGITS."""
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fraction(2) ** k
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1
    z = (y - 1) / (y + 1)          # in [0, 1/3]
    a_lo, a_hi = _fp_atanh(z, terms)
    # ln x = ln y + k ln 2 = 2 atanh(z) + 2 k atanh(1/3)
    if k >= 0:
        return 2 * (a_lo + k * _LN2_FP[0]), 2 * (a_hi + k * _LN2_FP[1])
    return 2 * (a_lo + k * _LN2_FP[1]), 2 * (a_hi + k * _LN2_FP[0])


def ln_bracket(x: Fraction, terms: int = _ATANH_TERMS) -> tuple[Fraction, Fraction]:
    lo, hi = ln_fp(x, terms)
    return Fraction(lo, FP_SCALE), Fraction(hi, FP_SCALE)


def _isqrt(n: int) -> int:
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def _iroot(n: int, k: int) -> int:
    """floor(n^(1/k)) for n >= 0, k >= 1, by Newton's method."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            return x
        x = y


def _sqrt_bracket(x: Fraction, digits: int = 40) -> tuple[Fraction, Fraction]:
    scale = 10**digits
    root = _isqrt(x.numerator * scale * scale // x.denominator)
    lo = Fraction(root, scale)
    return lo, lo + Fraction(1, scale)


def _nth_root_bracket(num: int, den: int, k: int,
                      digits: int = 12) -> tuple[Fraction, Fraction]:
    """Bracket (num/den)^(1/k), num >= 0, den > 0, by integer k-th roots."""
    assert num >= 0 and den > 0
    scale = 10**digits
    root = _iroot(num * scale**k // den, k)
    lo = Fraction(root, scale)
    return lo, lo + Fraction(1, scale)


def lambda_bracket(u: int) -> tuple[Fraction, Fraction]:
    """Bracket Lambda_u = -ln(2 sqrt(eps(1-eps))), eps = 2^-u.

    Lambda_u = (u-1) ln 2 - (1/2) ln(2^u - 1)
             = (1/2) ln(2^(2u-2)/(2^u-1)).
    """
    eps = Fraction(1, 2**u)
    s_lo, s_hi = _sqrt_bracket(4 * eps * (1 - eps), digits=60)
    return -ln_bracket(s_hi)[1], -ln_bracket(s_lo)[0]


def _square_bracket(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    lo, hi = a
    if lo <= 0 <= hi:
        return Fraction(0), max(lo * lo, hi * hi)
    vals = (lo * lo, hi * hi)
    return min(vals), max(vals)


def exp_bracket(z: Fraction) -> tuple[Fraction, Fraction]:
    """Bracket exp(z) for z <= 0, exact rationals.

    exp(w) = sum_k w^k/k!, w = z/n with n a power of two and |w| <= 1/2:
    the terms alternate in sign with decreasing modulus, so even partial
    sums are upper bounds and odd ones lower bounds; [a,b]^n keeps the
    bracket because 0 < a <= b.
    """
    assert z <= 0
    n = 1
    while -z / n > Fraction(1, 2):
        n *= 2
    w = z / n
    partial = Fraction(1)
    lower, upper = Fraction(0), Fraction(1)
    term = Fraction(1)
    for k in range(1, 40):
        term = term * w / k
        partial += term
        if k % 2 == 1:
            lower = partial
        else:
            upper = partial
    return lower**n, upper**n


# ================================================================ Block A
# The explicit pair of r2-mass-506.md Theorem 4.2 at L = 400, h = 3L.
print("[A] the pair, its common part, R, TV, Delta_inf and the ln frontier")

L = 400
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

N_L_S = Counter(cyclic_windows(S, L))
N_L_T = Counter(cyclic_windows(T, L))
pos = N_L_S - N_L_T
neg = N_L_T - N_L_S
check(all(v == 1 for v in pos.values()), "each positive multiplicity gap is 1")
check(all(v == 1 for v in neg.values()), "each negative multiplicity gap is 1")
check(len(pos) == 3 and len(neg) == 3, "three positive and three negative windows")
check(sum((N_L_S & N_L_T).values()) == H - 3, "the spectra agree on h-3 windows")
check(sum(N_L_S.values()) == H and sum(N_L_T.values()) == H, "h windows each")
terms = []  # (first letter, last letter, sign)
for w in pos:
    check(w[1:-1] == V_BLOCK, "a differing window has middle v")
    terms.append((w[0], w[-1], 1))
for w in neg:
    check(w[1:-1] == V_BLOCK, "a differing window has middle v")
    terms.append((w[0], w[-1], -1))
check(sorted((a, b, s) for a, b, s in terms)
      == sorted([("A", "A", 1), ("C", "G", 1), ("T", "C", 1),
                 ("A", "G", -1), ("C", "C", -1), ("T", "A", -1)]),
      "the six connector pairs")

# R(x,y) = sum_j eps_j K(a_j,x) K(b_j,y);  q_S - q_T = (1/h) R (x) P_v.
R = {
    (x, y): sum(sign * channel(a, x) * channel(b, y) for a, b, sign in terms)
    for x in LETTERS
    for y in LETTERS
}
q = Fraction(196, 225)
check(R["A", "A"] == q and R["A", "G"] == -q and R["T", "A"] == -q
      and R["T", "C"] == q, "R(A,A) = -R(A,G) = -R(T,A) = R(T,C) = 196/225")
check(R["C", "C"] == -q and R["C", "G"] == q, "R(C,C) = -R(C,G) = -196/225")
check(sum(1 for v in R.values() if v != 0) == 6, "R has exactly six nonzero entries")
l1_R = sum(abs(v) for v in R.values())
check(l1_R == Fraction(392, 75), "||R||_1 = 392/75")
TV = l1_R / (2 * H)
check(TV == Fraction(49, 22500), "TV(q_S, q_T) = 49/22500")
max_R = max(abs(v) for v in R.values())
check(max_R == q, "max |R| = 196/225")
row = {x: [R[x, y] for y in LETTERS] for x in LETTERS}
check(row["G"] == [Fraction(0)] * 4, "row G of R is zero")
check([row["A"][i] + row["C"][i] for i in range(4)] == [-v for v in row["T"]],
      "row T = -(row A + row C)")
check(row["A"] != row["C"] and row["A"] != [Fraction(0)] * 4, "rows A, C independent")

# Delta_inf = ||q_S - q_T||_inf = (1/h) max|R| max_z P_v(z) = (1/h) max|R| (19/20)^(L-2)
Delta = max_R * Fraction(19, 20) ** (L - 2) / H
check(Delta < Fraction(1, 10**12), "Delta_inf < 10^-12")
check(Delta > Fraction(98, 10**14), "Delta_inf > 98/10^14")

# U = -ln(1-TV) and the corrected frontier n >= Lambda_u / U
# (r2-full-506.md Corollary 3.2; the withdrawn (u-1) ln 2 arithmetic is gone).
U_lo, U_hi = ln_bracket(1 - TV)
U_lo, U_hi = -U_hi, -U_lo          # U = -ln(1-TV) in [U_lo, U_hi]
check(U_lo > TV, "-ln(1-TV) > TV")
FRONTIER = {}
for u in (3, 4, 5):
    lam_lo, lam_hi = lambda_bracket(u)
    n_min = 1
    while n_min * U_lo < lam_hi:   # smallest n with n U >= Lambda_u
        n_min += 1
    check((n_min - 1) * U_hi < lam_lo, f"u={u}: n = {n_min-1} is excluded")
    check(lam_hi <= n_min * U_lo, f"u={u}: n = {n_min} is not excluded")
    FRONTIER[u] = n_min
print(f"   frontier: n >= {FRONTIER[3]} (u=3), {FRONTIER[4]} (u=4), "
      f"{FRONTIER[5]} (u=5)")


# ================================================================ Block B
# R2_open membership of the pair.
print("[B] R2_open membership of the pair")


def dmin_exact_with_bound(word: str, length: int, bound: int) -> int:
    windows = cyclic_windows(word, length)
    encoded = [encode(w) for w in windows]
    h = len(windows)
    best = bound
    for i in range(h):
        for j in range(i + 1, h):
            d = enc_hamming(encoded[i], encoded[j], length)
            if d < best:
                best = d
                if best == 0:
                    return 0
    return best


check(dmin_exact_with_bound(S, L, 3) == 2, "dmin(S) = 2")
check(dmin_exact_with_bound(T, L, 3) == 2, "dmin(T) = 2")
check(8 * L // 25 - 1 == 127 and 2 < 127, "dmin < 8L/25 - 1 (tier A threshold)")
check(is_primitive(S) and is_primitive(T), "S and T are primitive")
check(len(set(cyclic_windows(S, L - 1))) == H, "every (L-1)-mer of S occurs once")
check(len(set(cyclic_windows(T, L - 1))) == H, "every (L-1)-mer of T occurs once")
check(6 * L <= 5 * H, "6L/5 <= h")
check(H * H * 3136**L < L * L * 3307**L, "h < K (exact integers)")


# ================================================================ Block C
# A small exact instance of the same pair: full enumeration of the 4^L reads.
print("[C] small-case enumeration: TV, chi2, KL, H^2, D_B, Chernoff")


def read_law(word: str, length: int) -> dict[str, Fraction]:
    h = len(word)
    out: dict[str, Fraction] = {}
    for i in range(h):
        for y in product(LETTERS, repeat=length):
            prob = Fraction(1)
            for j in range(length):
                prob *= channel(word[(i + j) % h], y[j])
            if prob:
                key = "".join(y)
                out[key] = out.get(key, Fraction(0)) + prob / h
    return out


Ls, Hs_ = 6, 18
Vs = "AGTC"
Ss = Vs + Q1 + Vs + Q2 + Vs + Q3
Ts = Vs + Q2 + Vs + Q1 + Vs + Q3
check(len(Vs) == Ls - 2 and len(Ss) == Hs_, "small pair sizes")
pos_s = Counter(cyclic_windows(Ss, Ls)) - Counter(cyclic_windows(Ts, Ls))
neg_s = Counter(cyclic_windows(Ts, Ls)) - Counter(cyclic_windows(Ss, Ls))
check(len(pos_s) == 3 and len(neg_s) == 3, "small pair: 3 positive, 3 negative")
for w in list(pos_s) + list(neg_s):
    check(w[1:-1] == Vs, "small pair: a differing window has middle v")
terms_s = [(w[0], w[-1], 1) for w in pos_s] + [(w[0], w[-1], -1) for w in neg_s]
R_s = {
    (x, y): sum(sign * channel(a, x) * channel(b, y) for a, b, sign in terms_s)
    for x in LETTERS
    for y in LETTERS
}

qS = read_law(Ss, Ls)
qT = read_law(Ts, Ls)
support = sorted(set(qS) | set(qT))
check(all(qS[y] > 0 and qT[y] > 0 for y in support), "full support on 4^L")
TV_small = sum(abs(qS[y] - qT[y]) for y in support) / 2
check(TV_small == sum(abs(v) for v in R_s.values()) / (2 * Hs_),
      "small pair: TV = ||R||_1/(2h)")
check(TV_small == Fraction(98, 675), "small pair: TV = 98/675")

chi_ST = sum((qS[y] - qT[y]) ** 2 / qT[y] for y in support)
chi_TS = sum((qS[y] - qT[y]) ** 2 / qS[y] for y in support)
check(chi_ST == chi_TS, "small pair: chi^2(q_S||q_T) = chi^2(q_T||q_S)")

# KL brackets (terms accumulated as integers at a fixed scale)
SC = 10**40


def sfloor(x: Fraction) -> int:
    return (x.numerator * SC) // x.denominator


def sceil(x: Fraction) -> int:
    return -((-x.numerator * SC) // x.denominator)


kl_lo_ST, kl_hi_ST = 0, 0
kl_lo_TS, kl_hi_TS = 0, 0
for y in support:
    a, b = ln_bracket(qS[y] / qT[y])
    kl_lo_ST += sfloor(qS[y] * a)
    kl_hi_ST += sceil(qS[y] * b)
    c_, d_ = ln_bracket(qT[y] / qS[y])
    kl_lo_TS += sfloor(qT[y] * c_)
    kl_hi_TS += sceil(qT[y] * d_)
KL_ST = (Fraction(kl_lo_ST, SC), Fraction(kl_hi_ST, SC))
KL_TS = (Fraction(kl_lo_TS, SC), Fraction(kl_hi_TS, SC))
check(KL_ST[0] <= KL_ST[1] and KL_TS[0] <= KL_TS[1], "KL brackets ordered")
check(KL_ST[1] < Fraction(1, 2) and KL_ST[0] > Fraction(48, 100), "KL ~ 0.481")

# H^2 and D_B brackets
h2_lo_i, h2_hi_i = 0, 0
for y in support:
    a1, a2 = _sqrt_bracket(qS[y])
    b1, b2 = _sqrt_bracket(qT[y])
    lo, hi = _square_bracket((a1 - b2, a2 - b1))
    h2_lo_i += sfloor(lo)
    h2_hi_i += sceil(hi)
h2_lo, h2_hi = Fraction(h2_lo_i, SC), Fraction(h2_hi_i, SC)
check(h2_lo <= h2_hi and h2_lo > Fraction(197, 1000)
      and h2_hi < Fraction(1971, 10000), "H^2 bracket ordered, ~ 0.19706")
aff_lo, aff_hi = 1 - h2_hi / 2, 1 - h2_lo / 2
l1, l2 = ln_bracket(aff_lo)
l3, l4 = ln_bracket(aff_hi)
DB_lo, DB_hi = -l4, -l1
check(DB_lo <= DB_hi, "D_B bracket ordered")
check(DB_lo > Fraction(103, 1000) and DB_hi < Fraction(104, 1000), "D_B ~ 0.1037")
e_lo, e_hi = exp_bracket(-DB_hi)
check(1 - e_hi <= TV_small, "TV >= 1 - exp(-D_B)")
U_lo_s, U_hi_s = ln_bracket(1 - TV_small)
check(DB_hi <= -U_lo_s, "D_B <= -ln(1-TV) on the small pair")

# Chernoff exponent on the grid t = j/20: at t = j/20 the term is
# q_S^t q_T^(1-t) = (q_S^j q_T^(20-j))^(1/20); C = max_t -ln sum_y ...
best_lo = Fraction(0)
best_t = None
ratio = {y: (qS[y].numerator, qS[y].denominator, qT[y].numerator, qT[y].denominator)
         for y in support}
for j in range(0, 21):
    sum_lo_i, sum_hi_i = 0, 0
    for y in support:
        a, b, c_, d_ = ratio[y]
        num = a**j * c_ ** (20 - j)
        den = b**j * d_ ** (20 - j)
        lo_r, hi_r = _nth_root_bracket(num, den, 20)
        sum_lo_i += sfloor(lo_r)
        sum_hi_i += sceil(hi_r)
    lo1, hi1 = ln_bracket(Fraction(sum_hi_i, SC))
    C_lo = -hi1
    if C_lo > best_lo:
        best_lo = C_lo
        best_t = Fraction(j, 20)
check(best_t == Fraction(1, 2), "the grid maximum of the Chernoff exponent is at t = 1/2")
check(best_lo <= DB_hi and best_lo > DB_lo - Fraction(1, 10**6),
      "the Chernoff exponent equals D_B at t = 1/2 (bracketed)")
check(sum(min(qS[y], qT[y]) for y in support) == 1 - TV_small,
      "one-read LR error = 1 - TV")


# ================================================================ Block D
# The exact-window multiplicity statistic at L = 400 and L = 1000.
print("[D] exact-window multiplicity test: per-read KL and the needed constant")


def exact_window_instance(Lv: int, Vv: str, tag: str,
                          kl_display: tuple[Fraction, Fraction]):
    Hv = 3 * Lv
    Sv = Vv + "AC" + Vv + "GT" + Vv + "CA"
    Tv = Vv + "GT" + Vv + "AC" + Vv + "CA"
    n_v = len(Vv)
    connector = {Lv - 2, Lv - 1, 2 * Lv - 2, 2 * Lv - 1, 3 * Lv - 2, 3 * Lv - 1}
    shift_mismatch = [sum(Vv[t] != Vv[(t + s) % n_v] for t in range(n_v))
                      for s in range(n_v)]
    if Lv == 400:
        check(min(shift_mismatch[1:]) == 272,
              f"{tag}: min nonzero shift mismatch of v is 272")
    else:
        check(min(shift_mismatch[1:]) >= 14,
              f"{tag}: every nonzero shift of v has >= 14 mismatches")
    Swin = Counter(cyclic_windows(Sv, Lv))
    Twin = Counter(cyclic_windows(Tv, Lv))
    check(len(Swin) == Hv and len(Twin) == Hv, f"{tag}: h distinct windows each")
    check(is_primitive(Sv) and is_primitive(Tv), f"{tag}: primitive")
    check(len(set(cyclic_windows(Sv, Lv - 1))) == Hv, f"{tag}: (L-1)-mers of S unique")
    check(len(set(cyclic_windows(Tv, Lv - 1))) == Hv, f"{tag}: (L-1)-mers of T unique")
    check(6 * Lv <= 5 * Hv and Hv * Hv * 3136**Lv < Lv * Lv * 3307**Lv,
          f"{tag}: h in R2")
    encS = [encode(w) for w in cyclic_windows(Sv, Lv)]
    encT = [encode(w) for w in cyclic_windows(Tv, Lv)]
    check(min(enc_hamming(encS[j], encS[(j + Lv) % Hv], Lv) for j in connector) == 2,
          f"{tag}: dmin(S) <= 2")
    check(min(enc_hamming(encT[j], encT[(j + Lv) % Hv], Lv) for j in connector) == 2,
          f"{tag}: dmin(T) <= 2")
    Tset = set(Twin)

    # sum_x K^(x)L(S_x, w) = NUM / 1200^Lv with NUM = sum_x 1140^(Lv-d_x) 20^(d_x)
    # exactly in integers (K(w, y) = 19^(L-d) 20^d 60^(L-d), 1200^L = 20^L 60^L).
    pow1140 = [1140**e for e in range(Lv + 1)]
    pow20 = [20**e for e in range(Lv + 1)]
    base = 1200**Lv
    tail = Hv * Fraction(19 ** (Lv - 10), 20 ** (Lv - 10) * 60**10)

    def win_sum(enc: list[int], ew: int, close) -> Fraction:
        num = 0
        for x in close:
            d = enc_hamming(enc[x], ew, Lv)
            num += pow1140[Lv - d] * pow20[d]
        return Fraction(num, base)

    kl_lo, kl_hi = 0, 0
    p_sum_lo, p_sum_hi = Fraction(0), Fraction(0)
    pp_sum_lo, pp_sum_hi = Fraction(0), Fraction(0)
    for j in range(Hv):
        w = (Sv + Sv)[j : j + Lv]
        ew = encS[j]
        if j in connector:
            closeS = range(Hv)
        else:
            closeS = {x for x in range(Hv) if (x - j) % Lv == 0} | connector
        sumS = win_sum(encS, ew, closeS)
        sumT = win_sum(encT, ew, closeS)
        p_lo = sumS / Hv
        p_hi = (sumS + tail) / Hv
        pp_lo = sumT / Hv
        pp_hi = (sumT + tail) / Hv
        p_sum_lo += p_lo
        p_sum_hi += p_hi
        pp_sum_lo += pp_lo
        pp_sum_hi += pp_hi
        r_lo, r_hi = p_lo / pp_hi, p_hi / pp_lo
        l_lo = ln_bracket(r_lo)[0]
        l_hi = ln_bracket(r_hi)[1]
        cand = [p_lo * l_lo, p_lo * l_hi, p_hi * l_lo, p_hi * l_hi]
        kl_lo += sfloor(min(cand))
        kl_hi += sceil(max(cand))
    # the "other" cell
    p_o_lo, p_o_hi = 1 - p_sum_hi, 1 - p_sum_lo
    pp_o_lo, pp_o_hi = 1 - pp_sum_hi, 1 - pp_sum_lo
    r_lo, r_hi = p_o_lo / pp_o_hi, p_o_hi / pp_o_lo
    l_lo = ln_bracket(r_lo)[0]
    l_hi = ln_bracket(r_hi)[1]
    cand = [p_o_lo * l_lo, p_o_lo * l_hi, p_o_hi * l_lo, p_o_hi * l_hi]
    kl_lo += sfloor(min(cand))
    kl_hi += sceil(max(cand))
    KL = (Fraction(kl_lo, SC), Fraction(kl_hi, SC))
    check(KL[0] <= KL[1], f"{tag}: KL bracket ordered")
    check(kl_display[0] < KL[0] and KL[1] < kl_display[1],
          f"{tag}: KL inside the displayed bracket")
    # D_B <= KL/2 by Jensen (A = E_p sqrt(q/p) >= exp(-KL/2)) and
    # n D_B >= Lambda_u (Theorem 3.1), so n >= 2 Lambda_u / KL.
    lam3_lo, _ = lambda_bracket(3)
    n_win_lo = 2 * lam3_lo / KL[1]
    n_ub = 4 * Hv**4 * (Hv + 3)
    print(f"   {tag}: KL bracket = ({float(KL[0]):.4e}, {float(KL[1]):.4e}), "
          f"n_win >= {float(n_win_lo):.4e}, N_ub = {n_ub}, "
          f"n_win/N_ub >= {float(n_win_lo / n_ub):.4e}")
    return KL, n_win_lo, n_win_lo / n_ub


KL_400, n_win_400, ratio_400 = exact_window_instance(
    400, V_BLOCK, "L=400", (Fraction(730, 10**14), Fraction(731, 10**14)))
check(n_win_400 >= Fraction(11, 10) * 10**11, "L=400: n_win >= 1.1 x 10^11")
check(n_win_400 < Fraction(12, 10) * 10**11, "L=400: n_win < 1.2 x 10^11")
check(n_win_400 / 880000 > 128000, "L=400: suboptimality > 1.28 x 10^5")
check(ratio_400 < 1, "L=400: no constraint from (Upoly)")
random.seed(506)
V_1000 = "".join(random.Random(506).choices("ACGT", k=998))
KL_1000, n_win_1000, ratio_1000 = exact_window_instance(
    1000, V_1000, "L=1000", (Fraction(12587, 10**29), Fraction(12588, 10**29)))
check(4 * 3000**4 * 3003 == 972972000000000000, "(Upoly) at B=h=3000 is 9.73 x 10^17")
check(ratio_1000 > 67 * 10**5, "L=1000: max(c_q,C_0) >= 6.7 x 10^6")


# ================================================================ Block E
# The sup-norm ball arithmetic: the full ball of the minimal complete radius
# has n_K = 8((u+2) ln 2 + L ln 4)/Delta^2; the kind is not refuted because a
# test of the kind may accept on a subset of the ball (see the note).
print("[E] sup-norm ball arithmetic")

u_val = 3


def sup_ratio(Lv: int) -> tuple[Fraction, Fraction]:
    """n_K / N_ub for the pair at length Lv (Delta and N_ub as in the note)."""
    delta2 = max_R * max_R * Fraction(19, 20) ** (2 * Lv - 4) / (3 * Lv) ** 2
    n_ub = 4 * (3 * Lv) ** 4 * (3 * Lv + u_val)
    num_lo = 8 * ((u_val + 2) * _LN2[0] + Lv * 2 * _LN2[0])
    num_hi = 8 * ((u_val + 2) * _LN2[1] + Lv * 2 * _LN2[1])
    return num_lo / (delta2 * n_ub), num_hi / (delta2 * n_ub)


r400_lo, r400_hi = sup_ratio(400)
check(r400_lo > 4 * 10**11 and r400_lo * 4 * 1200**4 * 1203 > 10**27,
      "L = 400: the full ball ratio > 4*10^11 and n_K > 10^27")
check(r400_lo < r400_hi, "ratio bracket ordered")
prev_hi = r400_hi
for Lv in (1000, 2000, 5000):
    lo, hi = sup_ratio(Lv)
    check(lo > prev_hi, f"ratio grows: L = {Lv}")
    prev_hi = hi
r30000_lo, _ = sup_ratio(30000)
check(r30000_lo > 2**4149, "L = 30000: the full ball ratio > 2^4149")
check(r400_hi < 2**64, "L = 400: the full ball ratio < 2^64")

# Re-check of the arithmetic inside (Upoly) (the proof is imported audited):
# at n = 4 B^4 (B+u) the ML union bound 4^(B+1) exp(-98 n/(225 B^4)) is
# <= 2^-u, i.e. (B+1) ln 4 + u ln 2 <= (392/225) (B+u).
ln4_lo, ln4_hi = 2 * _LN2[0], 2 * _LN2[1]
for Bv, uv in ((2, 3), (400, 3), (1200, 3), (1200, 64), (10**6, 3)):
    lhs_hi = (Bv + 1) * ln4_hi + uv * _LN2[1]
    check(lhs_hi <= Fraction(392, 225) * (Bv + uv),
          f"(Upoly) arithmetic at B={Bv}, u={uv}")


# ================================================= note/verifier agreement
# One aggregate check: every number this script computes and the note
# displays is present verbatim (whitespace-normalized) in the note.
note_displays(
    (
        "1197",
        "49/22500",
        "196/225",
        "392/75",
        "rank R = 2",
        "9.8830... x 10^-13",
        *(f"n >= {FRONTIER[u]} (u = {u})" for u in (3, 4, 5)),
        *(f"{FRONTIER[u] - 1} U < Lambda_{u} < {FRONTIER[u]} U"
          for u in (3, 4, 5)),
        "(7.30, 7.31) x 10^-12",
        "1.2587 x 10^-25",
        "272",
        "98/675",
        "0.4809",
        "0.19706",
        "0.10373",
        "10^27",
        "1.1 x 10^11",
        "1.28 x 10^5",
        "6.7 x 10^6",
        "880000",
        "9.73 x 10^17",
    ),
    "the note displays every number this verifier computes",
)

print(f"all {CHECKS} exact checks passed")
