#!/usr/bin/env python3
"""Exact checks for docs/research/r2-full-reaudit-506.md (#506 milestone 2, O2).

This is an independent re-audit checker: it re-derives every finite claim from
the definitions in this file, using only the standard library, exact integers
and Fractions, and rigorous rational ln brackets.  It does not import or call
the author's verifier (verify_506_r2_full.py) or the audit's verifier
(verify_506_r2_full_audit.py); the words used below are reconstructed from the
definitions of the pair and of the read channel.

Checked here:
  [A] the pair S, T at L=400: window spectra, the six differing windows, the
      matrix R, tv = 49/22500, rank R = 2, max |q_S - q_T|, and the window
      identity q_S - q_T = (1/h) R (x) P_v at sampled reads y;
  [B] the corrected necessary-condition frontier: Lambda_u / U brackets
      189U < Lambda_3 < 190U, 332U < Lambda_4 < 333U, 484U < Lambda_5 < 485U
      (U = -ln(1-tv)); the old (withdrawn) brackets 635U < 2 ln 2 < 636U etc.;
      the exact Bernoulli pair showing Lambda_u < (u-1) ln 2; and the exact
      counterexample to tv <= 1-A;
  [C] the exact-window per-read KL at L=400 and L=1000 by close-pair
      enumeration with an exact tail interval, and the derived constants
      n_win >= 1.1e11, suboptimality > 1.28e5, max(c_q,C_0) >= 6.7e6 at L=1000;
  [D] repair completeness: the withdrawn numbers and the withdrawn form do
      not occur as live claims in the note, the audit or the gap map, and the
      comparison with the m-full-read frontier is stated with its class.
"""

from __future__ import annotations

import random
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


# ================================================================ ln brackets
# Fixed-point interval arithmetic with directed rounding.  ln x for x > 0:
# write x = 2^k y with y in [1, 2), z = (y-1)/(y+1) in [0, 1/3],
# ln x = 2 atanh(z) + k ln 2, and atanh(z) = sum_j z^(2j+1)/(2j+1).

FP_DIGITS = 60
FP = 10**FP_DIGITS


def _atanh_bracket(z: Fraction, terms: int = 48) -> tuple[int, int]:
    """Bracket atanh(z) (0 <= z < 1) by scaled integers, directed rounding."""
    assert 0 <= z < 1
    zl = z.numerator * FP // z.denominator
    zh = -((-z.numerator * FP) // z.denominator)
    z2l = zl * zl // FP
    z2h = -((-zh * zh) // FP)
    lo = 0
    hi = 0
    tl, th = zl, zh
    for j in range(terms):
        e = 2 * j + 1
        lo += tl // e
        hi += -((-th) // e)
        tl = tl * z2l // FP
        th = -((-th * z2h) // FP)
    # tail: sum_{j>=terms} z^(2j+1)/(2j+1)
    #     <= z^(2 terms+1) / ((2 terms+1) (1-z^2)), bounded exactly.
    tail = (Fraction(th, FP) / ((2 * terms + 1) * (1 - Fraction(z2h, FP))))
    hi += -((-tail.numerator * FP) // tail.denominator)  # ceil
    return lo, hi


_LN2_FP = _atanh_bracket(Fraction(1, 3))
_LN2 = (Fraction(2 * _LN2_FP[0], FP), Fraction(2 * _LN2_FP[1], FP))


def ln_bracket(x: Fraction, terms: int = 48) -> tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] containing ln x, x > 0."""
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fraction(2) ** k
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1
    z = (y - 1) / (y + 1)
    alo, ahi = _atanh_bracket(z, terms)
    if k >= 0:
        lo = 2 * (alo + k * _LN2_FP[0])
        hi = 2 * (ahi + k * _LN2_FP[1])
    else:
        lo = 2 * (alo + k * _LN2_FP[1])
        hi = 2 * (ahi + k * _LN2_FP[0])
    return Fraction(lo, FP), Fraction(hi, FP)


# ================================================================ word tools
LETTERS = "ACGT"
CODE = {c: i for i, c in enumerate(LETTERS)}


def encode(word: str) -> int:
    x = 0
    for c in word:
        x = (x << 2) | CODE[c]
    return x


def enc_hamming(x: int, y: int, length: int) -> int:
    """Exact Hamming distance of two 2-bit encodings of `length` letters."""
    z = x ^ y
    m = z | (z >> 1)
    mask = ((1 << (2 * length)) - 1) // 3
    return (m & mask).bit_count()


def cyclic_windows(word: str, length: int) -> list[str]:
    doubled = word + word
    return [doubled[i:i + length] for i in range(len(word))]


def is_primitive(word: str) -> bool:
    h = len(word)
    return all(not (h % p == 0 and word == word[:p] * (h // p))
               for p in range(1, h))


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and a in b + b


def channel(a: str, b: str) -> Fraction:
    return Fraction(19, 20) if a == b else Fraction(1, 60)


# ================================================================ Block A
# [A] the pair at L = 400 from the definitions.
print("[A] the pair at L=400: spectra, R, tv, rank, sup norm, window identity")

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
check(len(S) == H and len(T) == H, "h = 3L = 1200")
check(is_primitive(S) and is_primitive(T), "S and T are primitive")

NS = Counter(cyclic_windows(S, L))
NT = Counter(cyclic_windows(T, L))
check(len(NS) == H and len(NT) == H, "the h windows of each truth are distinct")
pos = NS - NT
neg = NT - NS
check(len(pos) == 3 and len(neg) == 3, "three S-only and three T-only windows")
check(all(v == 1 for v in list(pos.values()) + list(neg.values())),
      "every multiplicity gap is one")
check(sum((NS & NT).values()) == H - 3, "the spectra agree on 1197 windows")
terms = []  # (first letter, last letter, sign +1 for S, -1 for T)
for w in pos:
    check(w[1:-1] == V_BLOCK, "an S-only window is (letter) v (letter)")
    terms.append((w[0], w[-1], 1))
for w in neg:
    check(w[1:-1] == V_BLOCK, "a T-only window is (letter) v (letter)")
    terms.append((w[0], w[-1], -1))
check(sorted(terms) == sorted([("A", "A", 1), ("C", "G", 1), ("T", "C", 1),
                              ("A", "G", -1), ("C", "C", -1), ("T", "A", -1)]),
      "the six connector pairs (a, b, sign)")

R = {(x, y): sum(sign * channel(a, x) * channel(b, y) for a, b, sign in terms)
     for x in LETTERS for y in LETTERS}
q = Fraction(196, 225)
check(R["A", "A"] == q and R["A", "G"] == -q and R["T", "A"] == -q
      and R["T", "C"] == q, "R(A,A) = -R(A,G) = -R(T,A) = R(T,C) = 196/225")
check(R["C", "C"] == -q and R["C", "G"] == q, "R(C,C) = -R(C,G) = -196/225")
check(sum(1 for v in R.values() if v != 0) == 6, "R has exactly six nonzero entries")
l1 = sum(abs(v) for v in R.values())
check(l1 == Fraction(392, 75), "||R||_1 = 392/75")
TV = l1 / (2 * H)
check(TV == Fraction(49, 22500), "tv = ||R||_1/(2h) = 49/22500")
check(max(abs(v) for v in R.values()) == q, "max |R| = 196/225")
rows = {x: [R[x, y] for y in LETTERS] for x in LETTERS}
check(rows["G"] == [Fraction(0)] * 4, "row G of R is zero")
check([rows["A"][i] + rows["C"][i] for i in range(4)] == [-v for v in rows["T"]],
      "row T = -(row A + row C)")
check(rows["A"] != rows["C"] and rows["A"] != [Fraction(0)] * 4,
      "rows A and C are independent (rank R = 2)")

# sup norm: max_y |q_S - q_T| = (1/h) max|R| (19/20)^(L-2)
delta = q * Fraction(19, 20) ** (L - 2) / H
check(delta < Fraction(98831, 10**17) and delta > Fraction(98829, 10**17),
      "max_y |q_S-q_T| in (9.8829, 9.8831) x 10^-13")
check(Fraction(988295, 10**18) <= delta < Fraction(988305, 10**18),
      "the value rounds to 9.8830 x 10^-13")

# the exact window identity at sampled reads: for y of length L,
#   sum_x 57^(L-d(S_x,y)) - sum_x 57^(L-d(T_x,y))
#     = sum_j sign_j 57^(L - (d(v,y_mid) + [a_j!=y_1] + [b_j!=y_L])).
encS = [encode(w) for w in cyclic_windows(S, L)]
encT = [encode(w) for w in cyclic_windows(T, L)]
encV = encode(V_BLOCK)
rng = random.Random(506)
samples = [V_BLOCK + Q1, V_BLOCK + Q2, V_BLOCK + Q3]
samples += ["".join(rng.choices(LETTERS, k=L)) for _ in range(6)]
for y in samples:
    ey = encode(y)
    left = (sum(57 ** (L - enc_hamming(e, ey, L)) for e in encS)
            - sum(57 ** (L - enc_hamming(e, ey, L)) for e in encT))
    dmid = enc_hamming(encV, encode(y[1:-1]), L - 2)
    right = 0
    for a, b, sign in terms:
        d = dmid + (a != y[0]) + (b != y[-1])
        right += sign * 57 ** (L - d)
    check(left == right, "q_S - q_T = (1/h) R (x) P_v at a sampled read y")


# ================================================================ Block B
# [B] the corrected necessary condition and the frontier.
print("[B] Lambda_u, the corrected frontier 190/333/485, and counterexamples")

U_lo, U_hi = ln_bracket(1 - TV)
U_lo, U_hi = -U_hi, -U_lo                       # U = -ln(1-tv) in [U_lo, U_hi]
check(U_lo > TV, "-ln(1-tv) > tv")
check(U_hi < TV / (1 - TV), "-ln(1-tv) < tv/(1-tv)")

LAM = {}
for u in (3, 4, 5):
    base_lo, base_hi = ln_bracket(Fraction(2 ** u - 1))
    # Lambda_u = -ln(2 sqrt(eps(1-eps))) = (u-1) ln 2 - (1/2) ln(2^u - 1)
    LAM[u] = ((u - 1) * _LN2[0] - base_hi / 2,
              (u - 1) * _LN2[1] - base_lo / 2)

for u, n_min in ((3, 190), (4, 333), (5, 485)):
    lam_lo, lam_hi = LAM[u]
    check((n_min - 1) * U_hi < lam_lo, f"u={u}: n = {n_min - 1} is excluded")
    check(n_min * U_lo > lam_hi,
          f"u={u}: n = {n_min} satisfies the bound and is the frontier")

# the withdrawn form's bracket arithmetic (correct on its own terms, but the
# inequality it was fed into is false): 635U < 2 ln 2 < 636U etc.
for u, old in ((3, 636), (4, 954), (5, 1272)):
    check((old - 1) * U_hi < (u - 1) * _LN2[0],
          f"u={u}: the old arithmetic {old - 1}U < (u-1)ln2 holds")
    check(old * U_lo > (u - 1) * _LN2[1],
          f"u={u}: the old arithmetic (u-1)ln2 < {old}U holds")

# exact Bernoulli pair P=(1-eps,eps), Q=(eps,1-eps): the identity test has
# both errors exactly eps, and A(P,Q)^2 = 4 eps (1-eps) exactly, so
# D_B = Lambda_u; and Lambda_u < (u-1) ln 2 because 4eps(1-eps) > 4eps^2.
for u in (3, 4, 5):
    eps = Fraction(1, 2 ** u)
    A2 = 4 * eps * (1 - eps)                    # = (sqrt(P1 Q1)+sqrt(P2 Q2))^2
    check(A2 > (2 * eps) ** 2, f"u={u}: A > 2^(1-u) = 2 eps")
    check(1 - 2 * eps == abs((1 - eps) - eps), f"u={u}: tv(P,Q) = 1-2eps")
    check(LAM[u][1] < (u - 1) * _LN2[0],
          f"u={u}: Lambda_u < (u-1) ln 2 (the withdrawn form is false)")

# exact counterexample to tv <= 1-A: p = (1/2,1/2), q = (1,0)
A_sq = Fraction(1, 2) * 1 + Fraction(1, 2) * 0   # A(p,q)^2 = 1/2
tv_small = Fraction(1, 2)
check((1 - tv_small) ** 2 < A_sq, "1-tv squared < A^2, so 1-A < tv: tv <= 1-A is false")

# m-full-read frontier arithmetic (r2-open Prop 4.2): m*tv < 1-2^(1-u)
for u, m_min in ((3, 345), (4, 402), (5, 431)):
    check((m_min - 1) * TV < 1 - Fraction(2, 2 ** u) <= m_min * TV,
          f"u={u}: the m-full-read frontier is exactly {m_min}")
# and the numerical comparison of the two frontiers
check(190 < 345 and 333 < 402 and 485 > 431,
      "general total-read frontier smaller at u=3,4 and larger at u=5")


# ================================================================ Block C
# [C] the exact-window statistic: per-read KL and the derived constants.
print("[C] exact-window per-read KL (L=400, L=1000) and derived constants")

D_CLOSE = 24
SCALE = FP


def _sfloor(x: Fraction) -> int:
    return x.numerator * SCALE // x.denominator


def _sceil(x: Fraction) -> int:
    return -((-x.numerator * SCALE) // x.denominator)


# ---- method self-test on a small instance (L = 6, v = AGTC, h = 18):
# segment completeness, the tail bound, and the f-formula against the
# definition of the read law.
L_SM = 6
V_SM = "AGTC"
S_SM = V_SM + "AC" + V_SM + "GT" + V_SM + "CA"
T_SM = V_SM + "GT" + V_SM + "AC" + V_SM + "CA"
H_SM = 3 * L_SM
W_SM = cyclic_windows(S_SM, L_SM)
encS_SM = [encode(w) for w in W_SM]

D_SM = 3
seg_len_sm = -(-L_SM // (D_SM + 1))
seg_sm = [(s * seg_len_sm, min((s + 1) * seg_len_sm, L_SM)) for s in range(D_SM + 1)]
ok_seg = True
for i in range(H_SM):
    for j in range(H_SM):
        dd = enc_hamming(encS_SM[i], encS_SM[j], L_SM)
        if dd <= D_SM:
            ok_seg &= any(W_SM[i][a:b] == W_SM[j][a:b] for a, b in seg_sm if a < b)
check(ok_seg, "segment pigeonhole: a pair at distance <= D shares a segment")

ok_tail = True
for j in range(H_SM):
    ds = [enc_hamming(e, encS_SM[j], L_SM) for e in encS_SM]
    f_scaled = sum((Fraction(57) ** (D_SM - dd) for dd in ds), Fraction(0))
    F = sum(57 ** (D_SM - dd) for dd in ds if dd <= D_SM)
    ok_tail &= Fraction(F) <= f_scaled <= Fraction(F) + Fraction(H_SM, 57)
check(ok_tail, "tail bound: F <= 57^D f <= F + h/57")

ok_law = True
sm_rng = random.Random(506)
sm_samples = W_SM + ["".join(sm_rng.choices(LETTERS, k=L_SM)) for _ in range(6)]
for ys in sm_samples:
    ey = encode(ys)
    dsum = sum(57 ** (L_SM - enc_hamming(e, ey, L_SM)) for e in encS_SM)
    formula = Fraction(19, 20) ** L_SM * dsum / (H_SM * 57 ** L_SM)
    brute = sum(
        (lambda d: Fraction(19, 20) ** (L_SM - d) * Fraction(1, 60) ** d)(
            sum(S_SM[(x + i) % H_SM] != ys[i] for i in range(L_SM)))
        for x in range(H_SM)) / H_SM
    ok_law &= formula == brute
check(ok_law, "p_w = (19/20)^L f_w / h agrees with the read-law definition")


def exact_window_kl(Lv: int, Vv: str):
    """Rigorous KL bracket for the exact-window statistic at (Lv, Vv)."""
    Hv = 3 * Lv
    Sv = Vv + "AC" + Vv + "GT" + Vv + "CA"
    Tv = Vv + "GT" + Vv + "AC" + Vv + "CA"
    Sw = cyclic_windows(Sv, Lv)
    Tw = cyclic_windows(Tv, Lv)
    check(len(set(Sw)) == Hv and len(set(Tw)) == Hv,
          f"L={Lv}: h distinct windows of each truth")
    check(is_primitive(Sv) and is_primitive(Tv), f"L={Lv}: primitive")
    check(len(set(cyclic_windows(Sv, Lv - 1))) == Hv,
          f"L={Lv}: every (L-1)-mer of S occurs once")
    check(len(set(cyclic_windows(Tv, Lv - 1))) == Hv,
          f"L={Lv}: every (L-1)-mer of T occurs once")
    check(6 * Lv <= 5 * Hv, f"L={Lv}: 6L/5 <= h")
    check(Hv * Hv * 3136 ** Lv < Lv * Lv * 3307 ** Lv, f"L={Lv}: h < K")
    encS = [encode(w) for w in Sw]
    encT = [encode(w) for w in Tw]
    # an explicit pair of windows at Hamming distance exactly 2
    check(enc_hamming(encS[Lv - 1], encS[2 * Lv - 1], Lv) == 2,
          f"L={Lv}: dmin(S) <= 2")
    check(enc_hamming(encT[Lv - 1], encT[2 * Lv - 1], Lv) == 2,
          f"L={Lv}: dmin(T) <= 2")
    # close-pair enumeration: a pair at distance <= D_CLOSE shares one of the
    # D_CLOSE+1 segments exactly (pigeonhole), so segment buckets are complete.
    seg_count = D_CLOSE + 1
    seg_len = -(-Lv // seg_count)
    segs = [(s * seg_len, min((s + 1) * seg_len, Lv)) for s in range(seg_count)]
    segs = [sg for sg in segs if sg[0] < sg[1]]
    buckets = {}
    for i, w in enumerate(Sw):
        for si, (a, b) in enumerate(segs):
            buckets.setdefault((si, w[a:b]), []).append(i)
    pow57 = [57 ** e for e in range(D_CLOSE + 1)]

    def sums(enc):
        """For each window w of S: F = sum_{d<=D} 57^(D-d), dmin if F = 0."""
        out = []
        for j, w in enumerate(Sw):
            ew = encS[j]
            cand = set()
            for si, (a, b) in enumerate(segs):
                cand.update(buckets.get((si, w[a:b]), ()))
            F = 0
            dmin = Lv
            for x in cand:
                d = enc_hamming(enc[x], ew, Lv)
                if d <= D_CLOSE:
                    F += pow57[D_CLOSE - d]
                if d < dmin:
                    dmin = d
            if F == 0:
                dmin = min(enc_hamming(enc[x], ew, Lv) for x in range(Hv))
            out.append((F, dmin))
        return out

    fs = sums(encS)
    ft = sums(encT)

    def frange(F, dmin):
        # f in units of 57^-D: [F, F+h/57], or [57^(D-dmin), h 57^(D-dmin)]
        if F > 0:
            return Fraction(F), Fraction(F) + Fraction(Hv, 57)
        return Fraction(57 ** (D_CLOSE - dmin)), Fraction(Hv * 57 ** (D_CLOSE - dmin))

    fsr = [frange(F, d) for F, d in fs]
    ftr = [frange(F, d) for F, d in ft]
    c0 = Fraction(19, 20) ** Lv / (Hv * 57 ** D_CLOSE)
    kl_lo = kl_hi = 0
    p_sum_lo = p_sum_hi = Fraction(0)
    pp_sum_lo = pp_sum_hi = Fraction(0)
    for j in range(Hv):
        p_lo, p_hi = c0 * fsr[j][0], c0 * fsr[j][1]
        pp_lo, pp_hi = c0 * ftr[j][0], c0 * ftr[j][1]
        p_sum_lo += p_lo
        p_sum_hi += p_hi
        pp_sum_lo += pp_lo
        pp_sum_hi += pp_hi
        l_lo = ln_bracket(p_lo / pp_hi)[0]
        l_hi = ln_bracket(p_hi / pp_lo)[1]
        cand = [p_lo * l_lo, p_lo * l_hi, p_hi * l_lo, p_hi * l_hi]
        kl_lo += _sfloor(min(cand))
        kl_hi += _sceil(max(cand))
    # the "other" cell
    po_lo, po_hi = 1 - p_sum_hi, 1 - p_sum_lo
    ppo_lo, ppo_hi = 1 - pp_sum_hi, 1 - pp_sum_lo
    check(po_lo > 0 and ppo_lo > 0, f"L={Lv}: the other cell has positive mass")
    l_lo = ln_bracket(po_lo / ppo_hi)[0]
    l_hi = ln_bracket(po_hi / ppo_lo)[1]
    cand = [po_lo * l_lo, po_lo * l_hi, po_hi * l_lo, po_hi * l_hi]
    kl_lo += _sfloor(min(cand))
    kl_hi += _sceil(max(cand))
    return Fraction(kl_lo, SCALE), Fraction(kl_hi, SCALE), po_lo, ppo_lo


kl400_lo, kl400_hi, _, _ = exact_window_kl(400, V_BLOCK)
check(kl400_lo > Fraction(73, 10 ** 13) and kl400_hi < Fraction(731, 10 ** 13),
      "L=400: KL in (7.30, 7.31) x 10^-12")

# 880000 reads suffice for the unrestricted two-point test:
# 880000 tv^2/2 > 3 ln 2 (the LR test has each error <= e^{-n tv^2/2}).
check(880000 * TV ** 2 / 2 > 3 * _LN2[1], "880000 suffices at u=3")

# exact-window needed reads: n >= 2 Lambda_u / KL (Jensen D_B <= KL/2)
n_win_lo = 2 * LAM[3][0] / kl400_hi
check(n_win_lo > Fraction(11, 10) * 10 ** 11, "L=400: n_win >= 1.1e11")
check(n_win_lo < Fraction(12, 10) * 10 ** 11, "L=400: n_win < 1.2e11")
check(n_win_lo / 880000 > 128000, "L=400: suboptimality > 1.28e5")
check(n_win_lo / (4 * 1200 ** 4 * 1203) < Fraction(1, 10 ** 4),
      "L=400: forced constant of order 10^-5 (no constraint)")

V_1000 = "".join(random.Random(506).choices("ACGT", k=998))
kl1000_lo, kl1000_hi, _, _ = exact_window_kl(1000, V_1000)
check(kl1000_lo > Fraction(12587, 10 ** 29) and kl1000_hi < Fraction(12588, 10 ** 29),
      "L=1000: KL in (1.2587, 1.2588) x 10^-25")
N_UB_1000 = 4 * 3000 ** 4 * 3003
check(N_UB_1000 == 972972000000000000, "(Upoly) at B=h=3000 is 9.72972 x 10^17")
forced_lo = 2 * LAM[3][0] / (kl1000_hi * N_UB_1000)
check(forced_lo > 67 * 10 ** 5, "L=1000: max(c_q,C_0) >= 6.7e6")


# ================================================================ Block D
# [D] repair completeness in the note, the audit and the gap map.
print("[D] repair completeness and the frontier comparison")

import pathlib

HERE = pathlib.Path(__file__).resolve().parent
NOTE = (HERE / "r2-full-506.md").read_text(encoding="utf-8")
AUDIT = (HERE / "r2-full-audit-506.md").read_text(encoding="utf-8")
GAP = (HERE / "m2-gap-map-506.md").read_text(encoding="utf-8")

for old in ("636", "954", "1272"):
    check(old not in NOTE, f"note: the withdrawn number {old} is gone")
check("190" in NOTE and "333" in NOTE and "485" in NOTE,
      "note: the corrected frontier is stated")
check("Lambda_u" in NOTE and "estimate" in NOTE,
      "note: Lambda_u and the estimate label are present")
check("not directly comparable" in NOTE,
      "note: the m-full-read comparison is scoped")
check("101 exact checks" in NOTE and "96 exact checks" not in NOTE,
      "note: the ledger check count is the repaired 101")
check("not proved in this note" in NOTE,
      "note: the sup-norm ball radius is labelled not proved")
check("first connector letter" in NOTE,
      "note: the repaired common-window sentence is present")

start = GAP.index("### O2.")
end = GAP.index("### O3.")
o2 = GAP[start:end]
for old in ("636", "954", "1272"):
    check(old not in o2, f"gap map O2: the withdrawn number {old} is gone")
check("190" in o2 and "333" in o2 and "485" in o2,
      "gap map O2: the corrected frontier is stated")
check("OPEN" in o2, "gap map O2: the leaf is still OPEN")
check("withdrawn" in o2, "gap map O2: the withdrawal is recorded")

allowed = ("FAIL", "pre-repair", "replaced", "withdrawn", "numerically correct",
           "invalid", "not `3.79")
for line in AUDIT.splitlines():
    if any(old in line for old in ("636", "954", "1272")):
        check(any(mark in line for mark in allowed),
              "audit: every occurrence of a withdrawn number is repair documentation")

tree_line = [ln for ln in GAP.splitlines() if "(E13)" in ln and "middle-band branch" in ln]
check(len(tree_line) == 1 and "[OPEN]" in tree_line[0], "gap-map tree: O2 (E13) is OPEN")
entry = GAP[GAP.index("ENTRY E13"):GAP.index("ENTRY E14")]
check("LABEL: OPEN" in entry, "gap-map entry E13 is labelled OPEN")

print(f"all {CHECKS} exact checks passed")
