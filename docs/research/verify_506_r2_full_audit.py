#!/usr/bin/env python3
"""Independent exact checker for the audit of [r2-full-506.md](r2-full-506.md).

Written from the definitions for this audit; it does not import or reuse
``verify_506_r2_full.py``.  Standard library only; exact integers and
``Fraction``s; every logarithm below is a rigorous scaled-integer bracket
(``ln_interval_scaled``); no floating point and no randomness in any
decision (the L=1000 word is the fixed-seed deterministic word of the
note under audit).  Run:  python3 docs/research/verify_506_r2_full_audit.py
"""

from fractions import Fraction
import random

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")
    print(f"ok {CHECKS:3d}: {msg}")


# ----------------------------------------------------------------------
# Rigorous scaled-integer ln brackets.
# _atanh2_interval(zn, zd, SC) returns ints lo, hi with
#   lo <= SC * 2*atanh(zn/zd) <= hi      (0 <= zn/zd <= 1/3).
# The series 2*sum_k z^(2k+1)/(2k+1) has positive terms; the scaled
# powers are tracked as integer intervals (floor/ceil at each multiply
# by z^2), terms are floored/ceiled when added, and the tail is bounded
# geometrically once the scaled power drops to <= 4.
# ----------------------------------------------------------------------
def _ceil_div(a, b):
    return -((-a) // b)


def _atanh2_interval(zn, zd, SC):
    if zn == 0:
        return 0, 0
    zn2, zd2 = zn * zn, zd * zd
    t_lo = (SC * zn) // zd
    t_hi = _ceil_div(SC * zn, zd)
    s_lo = s_hi = 0
    for k in range(500):
        odd = 2 * k + 1
        if t_hi <= 4:
            # tail <= sum_m 2*t_k_true/(2m+1) * z^(2(m-k)) bounded by the
            # geometric series with ratio z^2 and smallest denominator odd.
            s_hi += _ceil_div(2 * t_hi * zd2, odd * (zd2 - zn2))
            break
        s_lo += (2 * t_lo) // odd
        s_hi += _ceil_div(2 * t_hi, odd)
        t_lo = (t_lo * zn2) // zd2
        t_hi = _ceil_div(t_hi * zn2, zd2)
    else:  # pragma: no cover
        raise AssertionError("atanh series did not converge")
    return s_lo, s_hi


_LN2_CACHE = {}


def ln_interval_scaled(num, den, SC):
    """lo <= SC*ln(num/den) <= hi for positive integers num, den."""
    if num == den:
        return 0, 0
    if SC not in _LN2_CACHE:
        _LN2_CACHE[SC] = _atanh2_interval(1, 3, SC)  # ln 2 = 2 atanh(1/3)
    l2lo, l2hi = _LN2_CACHE[SC]

    def cmp_pow(e):
        # sign of (num/den - 2^e)
        if e >= 0:
            lhs, rhs = num, den << e
        else:
            lhs, rhs = num << (-e), den
        return (lhs > rhs) - (lhs < rhs)

    e = num.bit_length() - den.bit_length()
    while cmp_pow(e) < 0:
        e -= 1
    while cmp_pow(e + 1) >= 0:
        e += 1
    # mantissa m = (num/den)/2^e in [1, 2);  ln m = 2 atanh((m-1)/(m+1))
    if e >= 0:
        m_num, m_den = num, den << e
    else:
        m_num, m_den = num << (-e), den
    lo_m, hi_m = _atanh2_interval(m_num - m_den, m_num + m_den, SC)
    if e >= 0:
        return lo_m + e * l2lo, hi_m + e * l2hi
    return lo_m + e * l2hi, hi_m + e * l2lo


def ln_bracket(x, SC=10**30):
    """Fraction bracket (lo, hi) with lo <= ln(x) <= hi, x a Fraction > 0."""
    lo, hi = ln_interval_scaled(x.numerator, x.denominator, SC)
    return Fraction(lo, SC), Fraction(hi, SC)


def floor_frac(x):
    return x.numerator // x.denominator


def ceil_frac(x):
    return _ceil_div(x.numerator, x.denominator)


# ln 2 sanity: the bracket computed from the series lies inside the
# classical decimal window and is very narrow.
_ln2lo, _ln2hi = ln_bracket(Fraction(2), SC=10**40)
check(Fraction(6931471805, 10**10) < _ln2lo and _ln2hi < Fraction(6931471806, 10**10),
      "ln2 bracket inside (0.6931471805, 0.6931471806)")
check(_ln2hi - _ln2lo < Fraction(1, 10**30), "ln2 bracket width < 1e-30")


def windows_of(W, k):
    h = len(W)
    WW = W + W
    return [WW[i:i + k] for i in range(h)]


# ----------------------------------------------------------------------
# Block A: the pair at L=400 (structure, R, TV, Delta_inf, frontier).
# ----------------------------------------------------------------------
print("[A] pair structure, R, TV, Delta_inf and the corrected frontier")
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
def K(letter, obs):
    return Fraction(19, 20) if letter == obs else Fraction(1, 60)


check(len(V_BLOCK) == L - 2, "v is an (L-2)-mer")
S = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
T = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
check(len(S) == H and len(T) == H, "h = 3L = 1200")

from collections import Counter

NS = Counter(windows_of(S, L))
NT = Counter(windows_of(T, L))
pos, neg = NS - NT, NT - NS
check(len(NS) == H and len(NT) == H, "h distinct L-windows each")
check(sum((NS & NT).values()) == H - 3, "spectra agree on 1197 windows")
terms = []
for w in pos:
    check(w[1:-1] == V_BLOCK, "positive differing window has middle v")
    terms.append((w[0], w[-1], 1))
for w in neg:
    check(w[1:-1] == V_BLOCK, "negative differing window has middle v")
    terms.append((w[0], w[-1], -1))
check(sorted(terms) == sorted([("A", "A", 1), ("C", "G", 1), ("T", "C", 1),
                                ("A", "G", -1), ("C", "C", -1), ("T", "A", -1)]),
      "six connector pairs (letter,letter,sign)")
check(all(v == 1 for v in pos.values()) and all(v == 1 for v in neg.values()),
      "each gap has multiplicity one")

LETTERS = "ACGT"
R = {(x, y): sum(sign * K(a, x) * K(b, y) for a, b, sign in terms)
     for x in LETTERS for y in LETTERS}
q196 = Fraction(196, 225)
expected_R = {("A", "A"): q196, ("A", "G"): -q196, ("T", "A"): -q196,
              ("T", "C"): q196, ("C", "C"): -q196, ("C", "G"): q196}
check(all(R[k] == expected_R.get(k, 0) for k in R), "R entries exactly as claimed")
check(sum(1 for v in R.values() if v != 0) == 6, "R has exactly six nonzero entries")
check(sum(abs(v) for v in R.values()) == Fraction(392, 75), "||R||_1 = 392/75")
check(max(abs(v) for v in R.values()) == q196, "max |R| = 196/225")


def row(x):
    return [R[(x, y)] for y in LETTERS]


check(row("G") == [0, 0, 0, 0], "row_G(R) = 0")
check(row("T") == [-(a + b) for a, b in zip(row("A"), row("C"))],
      "row_T = -(row_A + row_C)")
det2 = row("A")[0] * row("C")[1] - row("A")[1] * row("C")[0]  # cols A,C
check(det2 == -q196 * q196, "rows A,C independent (2x2 minor = -(196/225)^2)")
check(Fraction(392, 75) / (2 * H) == Fraction(49, 22500), "TV = ||R||_1/(2h) = 49/22500")
TV = Fraction(49, 22500)
delta_inf = q196 * Fraction(19, 20) ** (L - 2) / H
check(Fraction(98829, 10**17) < delta_inf < Fraction(98831, 10**17),
      "Delta_inf in (9.8829, 9.8831)e-13")
check(delta_inf < Fraction(1, 10**12), "Delta_inf < 1e-12")

# The old numeric brackets are arithmetically correct; the error in the
# note under audit is the (false) inequality they were fed into (Block E).
U_lo, U_hi = ln_bracket(Fraction(22500, 22451))  # U = -ln(1-TV)
check(U_lo > TV, "U = -ln(1-TV) > TV")
ln2_lo, ln2_hi = ln_bracket(Fraction(2))
check(635 * U_hi < 2 * ln2_lo and 2 * ln2_hi < 636 * U_lo,
      "old bracket arithmetic: 635U < 2 ln2 < 636U (true, but misapplied)")

# Corrected necessary condition (audit note Sec. 2): with
# eps = 2^-u, n*D_B >= Lambda_u := -ln(2*sqrt(eps*(1-eps)))
#        = (1/2) ln(2^(2u-2)/(2^u-1)).
# Since D_B <= U, n >= Lambda_u/U; exhibit the integer ceilings.
frontier = {}
for u, want in ((3, 190), (4, 333), (5, 485)):
    lam_lo, lam_hi = ln_bracket(Fraction(2 ** (2 * u - 2), 2 ** u - 1))
    lam_lo, lam_hi = lam_lo / 2, lam_hi / 2
    check((want - 1) * U_hi < lam_lo, f"u={u}: ({want}-1)U < Lambda_u")
    check(lam_hi < want * U_lo, f"u={u}: Lambda_u < {want}U")
    frontier[u] = (lam_lo, lam_hi)
    print(f"   u={u}: Lambda_u/U in ({want-1}, {want}), so n >= {want}")

# ----------------------------------------------------------------------
# Block B: R2_open membership facts actually used (dmin <= 2 suffices).
# ----------------------------------------------------------------------
print("[B] membership: primitive, (L-1)-mers unique, h in R2, dmin <= 2")


def is_primitive(W):
    h = len(W)
    return all(W != W[i:] + W[:i] for i in range(1, h))


def hamming_str(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


for name, W in (("S", S), ("T", T)):
    check(is_primitive(W), f"{name} primitive")
    check(len(set(windows_of(W, L - 1))) == H, f"{name}: (L-1)-mers occur once")
    check(len(set(windows_of(W, L))) == H, f"{name}: L-windows distinct")
check(6 * L <= 5 * H, "h >= 6L/5")
check(H * H * 3136**L < L * L * 3307**L, "h < K (exact integer form)")
w0 = windows_of(S, L)[0]
wL = windows_of(S, L)[L]
check(hamming_str(w0, wL) == 2, "S: windows at distance 2 (dmin <= 2 < 127)")
w0T = windows_of(T, L)[0]
wLT = windows_of(T, L)[L]
check(hamming_str(w0T, wLT) == 2, "T: windows at distance 2 (dmin <= 2 < 127)")
check(S not in (T + T)[:2 * H - 1], "S is not a rotation of T")

# ----------------------------------------------------------------------
# Blocks C/D: exact-window per-read KL by close-pair enumeration.
#
# For each S-window w_j, f_j = sum_x 57^{-d(S_x,w_j)} and the T-analogue
# f'_j satisfy p_j = (19/20)^L f_j / h (and likewise p'_j).  Pairs with
# d <= 24 are enumerated exactly: with 25 segments partitioning the read,
# d <= 24 forces a mismatch-free segment (pigeonhole), so candidates are
# gathered by shared (segment index, segment string).  The omitted tail
# contributes < 1 per pair in units scaled by 57^24, hence
# f_j in [F_j, F_j+h]/57^24 with F_j the enumerated integer sum.
# Hamming distances use 2-bit encodings and bit_count (exact).
# ----------------------------------------------------------------------
print("[C] exact-window KL at L=400 and L=1000 (close-pair enumeration)")
CODE = {'A': 0, 'C': 1, 'G': 2, 'T': 3}
DCUT = 24
SC = 10**40


def encode(w):
    v = 0
    for ch in w:
        v = (v << 2) | CODE[ch]
    return v


def hamming_enc(a, b, mask):
    x = a ^ b
    x |= x >> 1
    return (x & mask).bit_count()


check(hamming_enc(encode("ACGTAC"), encode("ACGAAC"), (4**6 - 1) // 3) == 1,
      "encoding Hamming sanity")


def segment_bounds(Lv, nseg):
    bounds = []
    base, rem = divmod(Lv, nseg)
    start = 0
    for i in range(nseg):
        size = base + (1 if i < rem else 0)
        bounds.append((start, start + size))
        start += size
    return bounds


def F_sums(Awin, Bwin, Lv):
    h = len(Awin)
    bounds = segment_bounds(Lv, DCUT + 1)
    index = {}
    for idx, w in enumerate(Bwin):
        for si, (a, b) in enumerate(bounds):
            index.setdefault((si, w[a:b]), []).append(idx)
    mask = (4**Lv - 1) // 3
    encB = [encode(w) for w in Bwin]
    p57 = [57 ** (DCUT - d) for d in range(DCUT + 1)]
    out = []
    for w in Awin:
        cand = set()
        for si, (a, b) in enumerate(bounds):
            lst = index.get((si, w[a:b]))
            if lst:
                cand.update(lst)
        ea = encode(w)
        total = 0
        for idx in cand:
            d = hamming_enc(ea, encB[idx], mask)
            if d <= DCUT:
                total += p57[d]
        out.append(total)
    return out


def kl_bracket(Sw, Tw, Lv):
    h = len(Sw)
    Swin = windows_of(Sw, Lv)
    F = F_sums(Swin, Swin, Lv)
    Fp = F_sums(Swin, windows_of(Tw, Lv), Lv)
    check(all(x >= 57**DCUT for x in F), "each self sum includes the d=0 term")
    check(all(x > 0 for x in Fp), "each cross sum is positive")
    kappa = Fraction(19, 20) ** Lv / (h * 57**DCUT)
    klo_i = khi_i = 0
    for j in range(h):
        flo, fhi = F[j], F[j] + h
        glo, ghi = Fp[j], Fp[j] + h
        a_lo, _ = ln_interval_scaled(flo, ghi, SC)
        _, b_hi = ln_interval_scaled(fhi, glo, SC)
        plo, phi = kappa * flo, kappa * fhi
        cands = [plo * a_lo, plo * b_hi, phi * a_lo, phi * b_hi]
        klo_i += floor_frac(min(cands))
        khi_i += ceil_frac(max(cands))
    # "other" cell: p_o = 1 - sum_j p_j, similarly p'_o.
    po_lo = 1 - kappa * (sum(F) + h * h)
    po_hi = 1 - kappa * sum(F)
    ppo_lo = 1 - kappa * (sum(Fp) + h * h)
    ppo_hi = 1 - kappa * sum(Fp)
    check(po_lo > 0 and ppo_lo > 0, "other-cell probabilities positive")
    r1 = po_lo / ppo_hi
    r2 = po_hi / ppo_lo
    a_lo, _ = ln_interval_scaled(r1.numerator, r1.denominator, SC)
    _, b_hi = ln_interval_scaled(r2.numerator, r2.denominator, SC)
    cands = [po_lo * a_lo, po_lo * b_hi, po_hi * a_lo, po_hi * b_hi]
    klo_i += floor_frac(min(cands))
    khi_i += ceil_frac(max(cands))
    return Fraction(klo_i, SC), Fraction(khi_i, SC)


lam3_lo, lam3_hi = frontier[3]
# sufficient reads for the optimal unrestricted test at u=3 (audit note
# Sec. 2): each error <= A^n = e^{-n D_B}, D_B > TV^2/2, so
# n = 880000 works provided 880000 * TV^2/2 >= 3 ln 2.
check(Fraction(880000) * TV * TV / 2 > 3 * ln2_hi,
      "880000 reads suffice (sufficient bound) for the optimal test at u=3")

kl400_lo, kl400_hi = kl_bracket(S, T, 400)
check(Fraction(730, 10**14) < kl400_lo and kl400_hi < Fraction(731, 10**14),
      "L=400 KL in (7.30, 7.31)e-12")
nwin400_lo = 2 * lam3_lo / kl400_hi
check(Fraction(11 * 10**10) < nwin400_lo < Fraction(12 * 10**10),
      "L=400: corrected n_win lower bound in (1.1, 1.2)e11")
nub400 = 4 * H**4 * (H + 3)
check(Fraction(1, 10**5) < nwin400_lo / nub400 < Fraction(2, 10**5),
      "L=400: n_win/N_ub in (1e-5, 2e-5) (no constraint)")
check(nwin400_lo / 880000 > 128000,
      "L=400: exact-window kind >128000x the sufficient optimal bound")

V1000 = "".join(random.Random(506).choices("ACGT", k=998))
S1000 = V1000 + "AC" + V1000 + "GT" + V1000 + "CA"
T1000 = V1000 + "GT" + V1000 + "AC" + V1000 + "CA"
L1000, H1000 = 1000, 3000
check(len(V1000) == 998 and len(S1000) == H1000, "L=1000 instance shapes")
check(is_primitive(S1000) and is_primitive(T1000), "L=1000 pair primitive")
check(len(set(windows_of(S1000, L1000 - 1))) == H1000, "L=1000: S (L-1)-mers unique")
check(len(set(windows_of(T1000, L1000 - 1))) == H1000, "L=1000: T (L-1)-mers unique")
check(6 * L1000 <= 5 * H1000 and H1000 * H1000 * 3136**L1000 < L1000 * L1000 * 3307**L1000,
      "L=1000: h in R2 (exact integer form)")
kl1000_lo, kl1000_hi = kl_bracket(S1000, T1000, L1000)
check(Fraction(12587, 10**29) < kl1000_lo and kl1000_hi < Fraction(12588, 10**29),
      "L=1000 KL in (1.2587, 1.2588)e-25 (rounds to 1.2587e-25)")
nub1000 = 4 * H1000**4 * (H1000 + 3)
ratio1000_lo = (2 * lam3_lo / kl1000_hi) / nub1000
check(ratio1000_lo > 6_000_000, "L=1000: corrected max(c_q,C_0) lower bound > 6e6")

# ----------------------------------------------------------------------
# Block E: the false step, its counterexample, and the m-full-read
# frontier arithmetic (consistency with the r2open re-audit).
# ----------------------------------------------------------------------
print("[E] false-step counterexample and 345-frontier arithmetic")
# p=(1/2,1/2), q=(1,0): TV=1/2, A^2=1/2.  TV <= 1-A would need
# A <= 1/2, i.e. A^2 <= 1/4; but A^2=1/2 > 1/4.  Hence TV > 1-A.
check(Fraction(1, 2) > Fraction(1, 4), "counterexample: A^2=1/2 > (1-TV)^2=1/4, so TV > 1-A")
# Binary-event affinity cap at eps=1/8: (2 sqrt(eps(1-eps)))^2 = 7/16,
# and Lambda_3 = (1/2) ln(16/7) (checked in Block A via ln brackets).
check(4 * Fraction(1, 8) * Fraction(7, 8) == Fraction(7, 16),
      "binary affinity cap squared at u=3 is 7/16")
# m-full-read frontier (r2-open Proposition 4.2): m*TV < 1-2^(1-u)
# obstructs; exact sides at the claimed thresholds.
check(344 * TV < Fraction(3, 4) <= 345 * TV, "u=3: 344TV < 3/4 <= 345TV")
check(401 * TV < Fraction(7, 8) <= 402 * TV, "u=4: 401TV < 7/8 <= 402TV")
check(430 * TV < Fraction(15, 16) <= 431 * TV, "u=5: 430TV < 15/16 <= 431TV")

# ----------------------------------------------------------------------
# Block F: repaired texts are in place (status honesty).
# ----------------------------------------------------------------------
print("[F] repaired texts")
note = open("docs/research/r2-full-506.md", encoding="utf-8").read()
check("636" not in note, "r2-full note: the 636 frontier claim is removed")
check("n >= 190" in note, "r2-full note: corrected frontier 190 present")
gap = open("docs/research/m2-gap-map-506.md", encoding="utf-8").read()
o2 = gap.split("### O2.")[1].split("### O3.")[0]
check("636" not in o2 and "190" in o2, "gap-map O2 entry carries the corrected frontier")

print(f"all {CHECKS} exact checks passed")
