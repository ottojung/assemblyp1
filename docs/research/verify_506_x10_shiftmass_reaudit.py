#!/usr/bin/env python3
"""Independent re-audit checker for the Theorem S repair of the shift-mass
note (#506 milestone 2, exactly eps = 1/20, gap-map leaf O4, slice B = L,
L >= 400).

Audited: docs/research/x10-shiftmass-506.md (repair record
docs/research/x10-shiftmass-repair-506.md), against the earlier audit
docs/research/x10-shiftmass-audit-506.md and the scope lock
docs/research/joint-input-linear-goal-506.md.

This checker is written from the definitions; it shares no code with
verify_506_x10_shiftmass_repair.py or verify_506_x10_shiftmass_audit.py.
Standard library only, exact integer / Fraction arithmetic, its own
rational atanh-series bounds with explicit remainders for every log
comparison, no floating point in any decision, no randomness.

Blocks:
  [A] channel and vote constants;
  [B] Lemma 4.2a (second moment) on exhaustive toys, including a
      counterexample search over every 16-mer of the toy alphabet;
  [C] Lemma 4.2b (least partial period per class) from chain-length subset
      sums, plus an exhaustive binary 16-mer census (soundness and
      sharpness) and class coverage;
  [D] B_m validity, B_eff, K_{m,L}, the cap/finite split and every finite
      range 400 <= L < L1(m);
  [E] the remaining concentration boundaries, the failure budget and N_q;
  [F] the witness S451 rechecked from the literal word;
  [G] note / repair-record / gap-map status.

Where the note's argument is symbolic, the checker tests the arithmetic and
the finite instances; its docstring and the review note record which
statements are proofs and which are finite evidence.
"""

import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


def dec(x, digits=6):
    """Exact decimal truncation of a Fraction (no floating point)."""
    x = Fraction(x)
    sign = "-" if x < 0 else ""
    x = abs(x)
    whole = x.numerator // x.denominator
    rest = x - whole
    out = ""
    for _ in range(digits):
        rest *= 10
        d = rest.numerator // rest.denominator
        out += str(d)
        rest -= d
    return "%s%d.%s" % (sign, whole, out)


# =====================================================================
# rigorous log bounds: ln x = 2 atanh((x-1)/(x+1)), atanh tail bounded
# =====================================================================
def _atanh_bounds(z, terms):
    z = Fraction(z)
    part = sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    rem = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return part, part + rem


def ln2_bounds(terms=90):
    lo, hi = _atanh_bounds(Fraction(1, 3), terms)
    return 2 * lo, 2 * hi


LN2_LO, LN2_HI = ln2_bounds()


def ln_int_bounds(x, terms=90):
    """[lo, hi] for ln x, x >= 1 integer, via x = m 2^k and ln m = 2 atanh(z)."""
    assert x >= 1
    if x == 1:
        return Fraction(0), Fraction(0)
    k = x.bit_length() - 1
    m = Fraction(x, 2 ** k)
    z = (m - 1) / (m + 1)
    lo, hi = _atanh_bounds(z, terms)
    return k * LN2_LO + 2 * lo, k * LN2_HI + 2 * hi


def ln_frac_bounds(r, terms=90):
    r = Fraction(r)
    assert r > 0
    ln_lo, ln_hi = ln_int_bounds(r.numerator, terms)
    ld_lo, ld_hi = ln_int_bounds(r.denominator, terms)
    return ln_lo - ld_hi, ln_hi - ld_lo


def entropy_bounds(a, b):
    """[lo, hi] for D(a || b)."""
    a, b = Fraction(a), Fraction(b)
    l1, h1 = ln_frac_bounds(a / b)
    l2, h2 = ln_frac_bounds((1 - a) / (1 - b))
    return a * l1 + (1 - a) * l2, a * h1 + (1 - a) * h2


# =====================================================================
# word helpers
# =====================================================================
ALPH = "ACGT"
Q = Fraction(19, 20)
P = Fraction(1, 60)
Q16 = Q ** 16
KD16 = [Q ** (16 - d) * P ** d for d in range(17)]


def cyc_windows(S, k):
    L = len(S)
    return [S[i:] + S[:i + k - L] if i + k > L else S[i:i + k] for i in range(L)]


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def least_partial_period(w):
    """The note's h: least h in [1,15] with w[s] = w[s+h] (s <= 15-h), else 16."""
    k = len(w)
    for h in range(1, k):
        if all(w[s] == w[s + h] for s in range(k - h)):
            return h
    return k


def primitive(S):
    L = len(S)
    return all(not (L % d == 0 and S == S[:d] * (L // d)) for d in range(1, L))


def kstar(S):
    """min{k >= 9 : the L cyclic k-windows are pairwise distinct}."""
    for k in range(9, len(S) + 1):
        ws = cyc_windows(S, k)
        if len(set(ws)) == len(ws):
            return k
    return None


# =====================================================================
# [A] constants
# =====================================================================
print("== [A] constants ==")
check(Q16 == Fraction(288441413567621167681, 655360000000000000000),
      "[A] q16 = (19/20)^16 exact")
check(Q16 > Fraction(43, 100), "[A] q16 > 43/100")

PLOC = Fraction(0)
for mask in range(1, 1 << 16):
    js = [j for j in range(16) if mask >> j & 1]
    span = max(js) - min(js)
    PLOC += (1 if len(js) % 2 else -1) * Q ** (16 + span)
PLOC_REC = Fraction(2019089894973348173767, 2621440000000000000000)
check(PLOC == PLOC_REC, "[A] p_loc = %s (inclusion-exclusion over 2^16 subsets)"
      % PLOC)
check(PLOC >= Fraction(3, 4), "[A] p_loc >= 3/4")
check(PLOC - Fraction(1, 4) >= Fraction(52, 100), "[A] p_loc - 1/4 >= 0.52")

R0 = 2 * PLOC - Fraction(11, 10)
check(R0 == Fraction(577297894973348173767, 1310720000000000000000),
      "[A] R_0 = 2 p_loc - 11/10 exact")
check(R0 > Fraction(1, 4), "[A] R_0 > 1/4")
MARGIN14 = R0 - Fraction(1, 4)
check(MARGIN14 == Fraction(249617894973348173767, 1310720000000000000000),
      "[A] margin at R = 1/4 = %s" % dec(MARGIN14))
check(MARGIN14 > Fraction(19, 100), "[A] margin at R = 1/4 > 19/100")
check(LN2_LO > Fraction(2, 3) and LN2_HI < Fraction(7, 10),
      "[A] 2/3 < ln 2 < 7/10 (rational series bounds)")

dlo, _ = entropy_bounds(Fraction(1, 4), Fraction(43, 100))
check(dlo >= Fraction(7, 100), "[A] D(1/4||43/100) >= 7/100 (lower %s)" % dec(dlo))
d2lo, _ = entropy_bounds(Fraction(1, 2), Fraction(13, 25))
check(d2lo >= Fraction(1, 1250),
      "[A] D(1/2||13/25) >= 1/1250 (lower %s)" % dec(d2lo))

# =====================================================================
# [B] Lemma 4.2a: X = #{q in Z_L : Y[q..q+15] = w}, h least partial period
# =====================================================================
print("== [B] Lemma 4.2a (sharper second moment) on exhaustive toys ==")
check(least_partial_period("ACAC") == 2, "[B] h(ACAC) = 2")
check(least_partial_period("A" * 15 + "C") == 16, "[B] h(A^15 C) = 16")
check(least_partial_period("ABABABABABABABAB") == 2, "[B] h((AB)^8) = 2")
check(least_partial_period("A" * 16) == 1, "[B] h(A^16) = 1")


def second_moment_toy(S, k, kernel, alphabet):
    """Exact per-read mu, E[X^2], max X for every k-mer w over the read law.

    kernel(a, b) is the substitution probability; the read start is uniform.
    The statement tested is the note's Lemma 4.2a at window length k:
    E[X^2] <= (2k-2h+1) mu + mu^2 and X <= L/h for every w.
    """
    L = len(S)
    words = ["".join(t) for t in itertools.product(alphabet, repeat=k)]
    stats = {w: [Fraction(0), Fraction(0), 0] for w in words}
    reads = ["".join(t) for t in itertools.product(alphabet, repeat=L)]

    def wdw(Y, t):
        return Y[t:] + Y[:t + k - L] if t + k > L else Y[t:t + k]

    for x in range(L):
        Sx = (S + S)[x:x + L]
        for Y in reads:
            pr = Fraction(1)
            for a, b in zip(Y, Sx):
                pr *= kernel(a, b)
            pr /= L
            if pr == 0:
                continue
            wins = [wdw(Y, t) for t in range(L)]
            for w in words:
                X = wins.count(w)
                if X:
                    stats[w][0] += pr * X
                    stats[w][1] += pr * X * X
                    stats[w][2] = max(stats[w][2], X)
    tested = 0
    for w in words:
        mu, ex2, xmax = stats[w]
        h = least_partial_period(w)
        assert ex2 <= (2 * (k - h) + 1) * mu + mu * mu, (S, w, h, ex2, mu)
        assert xmax * h <= L, (S, w, h, xmax, L)
        tested += 1
    return tested


def dna_kernel(a, b):
    return Q if a == b else P


def bin_kernel(a, b):
    return Q if a == b else Fraction(1, 20)


tot = 0
for S in ("ACGT", "AACG"):
    for k in (2, 3):
        if k < len(S):
            tot += second_moment_toy(S, k, dna_kernel, ALPH)
check(tot > 0, "[B] DNA channel toys (S = ACGT, AACG; k = 2, 3): no counterexample "
      "among %d (S, k, w) instances" % tot)

tot = 0
for S in ("ACAC", "AACC", "ACACAC"):
    for k in (2, 3, 4):
        if k < len(S):
            tot += second_moment_toy(S, k, bin_kernel, "AC")
check(tot > 0, "[B] binary channel toys (S = ACAC, AACC, ACACAC; k = 2..4): no "
      "counterexample among %d (S, k, w) instances" % tot)

# =====================================================================
# [C] Lemma 4.2b and class coverage
# =====================================================================
print("== [C] Lemma 4.2b (least period per class) and coverage ==")


def chain_lengths(h):
    return [len(range(r, 16, h)) for r in range(h)]


def subset_sums(lens):
    s = {0}
    for x in lens:
        s |= {y + x for y in list(s)}
    return s


HMIN = {}
for m in range(1, 17):
    HMIN[m] = min((h for h in range(1, 16) if m in subset_sums(chain_lengths(h))),
                  default=16)
HMIN_TABLE = {1: 9, 2: 6, 3: 5, 4: 4, 5: 3, 6: 3, 7: 5, 8: 2,
              9: 5, 10: 3, 11: 3, 12: 4, 13: 5, 14: 6, 15: 9, 16: 1}
check(HMIN == HMIN_TABLE,
      "[C] h_min(m) table reproduced from exact chain-length subset sums: %s"
      % [HMIN[m] for m in range(1, 17)])

# exhaustive census over every binary 16-mer: soundness and sharpness
attained = {}
for tup in itertools.product("AC", repeat=16):
    w = "".join(tup)
    m = w.count("A")
    if m == 0:
        continue
    h = least_partial_period(w)
    assert h >= HMIN[m], (w, m, h, HMIN[m])
    attained[m] = min(attained.get(m, 99), h)
check(attained == HMIN,
      "[C] over all binary 16-mers: h(w) >= h_min(m) and h = h_min(m) is attained "
      "for every m = 1..16")
check(sorted(HMIN) == list(range(1, 17)),
      "[C] every class m = 1..16 of a competing c-word (m = #c in a 16-mer) "
      "is covered by the table")

# =====================================================================
# [D] B_m, B_eff, K_{m,L}, cap/finite split
# =====================================================================
print("== [D] per-class Bernstein exponent and cap/finite split ==")


def Bm(m, L):
    """The note's B_m(L), an upper bound on mean_S(w) for a competing w."""
    if m == 16:
        return 17 * Q * P ** 15 + (L - 16) * P ** 16
    return (m + 1) * Q ** (17 - m) * P ** (m - 1) + (L - m) * Q ** (16 - m) * P ** m


def Bsharp(m, L):
    """The direct split bound before the note's weakening: m q^{17-m}p^{m-1}
    + (L-16) q^{16-m}p^m (valid for m >= 2)."""
    return m * Q ** (17 - m) * P ** (m - 1) + (L - 16) * Q ** (16 - m) * P ** m


def B_eff(m, L):
    if m == 1:
        return Fraction(3, 16)          # (S3)
    return min(Bm(m, L), Fraction(3, 16))


def Nm(m):
    return comb(16, m) * 3 ** (16 - m)


def K(m, L):
    h = HMIN[m]
    C = 33 - 2 * h
    B = B_eff(m, L)
    t = Fraction(1, 4) - B
    assert t > 0
    return 16 * L * t * t / (C * B + Fraction(L, h) * t / 3)


def Kcap(m, L):
    h = HMIN[m]
    C = 33 - 2 * h
    return Fraction(L) / (3 * C + Fraction(L, 3 * h))


# B_m is an upper bound: exhaustive on a binary truth with a unique singleton
S20 = "A" * 19 + "C"
win20 = cyc_windows(S20, 16)
ints20 = [sum(1 << (15 - i) for i, ch in enumerate(e) if ch == "C") for e in win20]
worst_margin = {}
for wi in range(1 << 16):
    w = "".join("C" if (wi >> (15 - i)) & 1 else "A" for i in range(16))
    m = w.count("C")
    if m == 0:
        continue
    mean = sum(KD16[(e ^ wi).bit_count()] for e in ints20)
    assert mean <= Bm(m, 20), (w, m, mean, Bm(m, 20))
    mgn = Bm(m, 20) - mean
    worst_margin[m] = min(worst_margin.get(m, mgn), mgn)
check(True, "[D] B_m(L) is an upper bound for every class on the binary truth A^19 C "
      "(all 2^16 words; smallest margin %s)" % dec(min(worst_margin.values())))
for m in range(2, 17):
    check(Bm(m, 400) >= Bsharp(m, 400),
          "[D] m=%d: displayed B_m >= direct split bound (q >= (16-m)p)" % m)

L1 = {}
for m in range(1, 17):
    need = 10 * LN2_HI + ln_int_bounds(Nm(m))[1]
    L = 400
    while not (Kcap(m, L) >= LN2_HI and 5 * Kcap(m, L) >= need):
        L += 1
        assert L < 100000
    L1[m] = L
L1_TABLE = {1: 400, 2: 489, 3: 601, 4: 768, 5: 1135, 6: 1085, 7: 555,
            8: 2730, 9: 487, 10: 730, 11: 627, 12: 412, 13: 400,
            14: 400, 15: 400, 16: 400}
check(L1 == L1_TABLE,
      "[D] L1(m) recomputed by search with rational log upper bounds: %s"
      % [L1[m] for m in range(1, 17)])
check(max(L1.values()) <= 2730, "[D] L1(m) <= 2730")

for m in range(1, 17):
    need = 10 * LN2_HI + ln_int_bounds(Nm(m))[1]
    check(15 * HMIN[m] >= need,
          "[D] m=%d: limit 15 h_min = %d >= 10 ln2 + ln N_m (upper bounds)"
          % (m, 15 * HMIN[m]))
    check(Kcap(m, L1[m]) >= LN2_HI and 5 * Kcap(m, L1[m]) >= need,
          "[D] m=%d: capped exponent suffices at L1(m) = %d" % (m, L1[m]))

# Kcap is increasing in L: exact comparison on a finite window plus the
# derivative identity checked symbolically in the note
for m in range(1, 17):
    prev = Kcap(m, 400)
    for L in range(401, 3000):
        cur = Kcap(m, L)
        assert cur > prev
        prev = cur
check(True, "[D] Kcap_m(L) increasing on 400 <= L < 3000 for every m "
      "(the note proves it for all L)")

count_finite = 0
worst = {}
for m in range(1, 17):
    need = 10 * LN2_HI + ln_int_bounds(Nm(m))[1]
    for L in range(400, L1[m]):
        kval = K(m, L)
        assert kval >= LN2_HI
        assert 5 * kval >= need
        count_finite += 1
        mgn = 5 * kval - need
        if m not in worst or mgn < worst[m][0]:
            worst[m] = (mgn, L)
check(True, "[D] every finite range 400 <= L < L1(m) evaluated exactly: %d "
      "(m, L) instances all satisfy K >= ln2 and 5K >= 10ln2 + lnN_m" % count_finite)
check(min(v[0] for v in worst.values()) > 0,
      "[D] smallest finite-range margin 5K - need = %s (m=%d, L=%d)"
      % (dec(min(worst.values())[0]), min(worst, key=lambda k: worst[k][0]),
         min(worst.values())[1]))

# the audit's failing point, explicitly: m = 1, L = 400, u = 3
need1 = 10 * LN2_HI + ln_int_bounds(Nm(1))[1]
check(5 * K(1, 400) >= need1,
      "[D] audit FAIL case m=1, L=400, u=3: 5K = %s >= %s = 10ln2 + ln N_1"
      % (dec(5 * K(1, 400)), dec(need1)))
# the audit's crossing point L = 1517 (m = 2) is covered by the cap
check(B_eff(2, 1517) == Fraction(3, 16),
      "[D] m=2 at L=1517: B_eff = 3/16 (cap, B_2(L) >= 3/16)")
check(5 * K(2, 1517) >= 10 * LN2_HI + ln_int_bounds(Nm(2))[1],
      "[D] m=2 at L=1517: exponent sufficient")
check(Bm(2, 1676) <= Fraction(1, 4) < Bm(2, 1677),
      "[D] B_2(1676) <= 1/4 < B_2(1677) (the note's L >= 1677 remark)")

# =====================================================================
# [E] remaining boundaries, budget, N_q
# =====================================================================
print("== [E] E2, E4, E5, budget, N_q ==")
check(Fraction(7 * 12800, 100) * 5 >= 7 * LN2_HI
      and Fraction(7 * 12800, 100) >= LN2_HI,
      "[E] E2: 896(u+2) >= 0.7(u+7) >= (u+7) ln 2 by u=3 value and slope")
check(Fraction(12800, 1250) * 5 >= 6 * LN2_HI
      and Fraction(12800, 1250) >= LN2_HI,
      "[E] E4: (256/25)(u+2) >= 0.7(u+3) >= (u+3) ln 2")
ln400_hi = ln_int_bounds(400)[1]
check(Fraction(324, 625) * 5 > Fraction(1, 400),
      "[E] E5: L-derivative (324/625)(u+2) - 1/L > 0 at u=3, L=400")
check(Fraction(324, 625) * 400 * 5 >= 7 * LN2_HI + ln400_hi,
      "[E] E5: boundary L=400, u=3 exponent >= 7 ln2 + ln 400")
check(Fraction(324, 625) * 400 >= LN2_HI,
      "[E] E5: u-slope at L=400 exceeds ln 2")
check(Fraction(1, 2) + Fraction(3, 8) + Fraction(1, 16) == Fraction(15, 16),
      "[E] failure budget (1/2+3/8+1/16) 2^-u = (15/16) 2^-u <= 2^-u")
check(32 * 5 <= 44 * (3 + Fraction(2, 3)) and 32 <= 44,
      "[E] N_q: 32(u+2) <= 44(u+ln L) via u=3 value 160 <= 484/3 and slopes")
check(44 * (3 + Fraction(2, 3)) == Fraction(484, 3),
      "[E] 44(3+2/3) = 484/3 exact (the audit's R-8 value)")

# =====================================================================
# [F] the witness S451
# =====================================================================
print("== [F] witness S451 ==")
S451 = (
    "AAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAG"
    "CAAAAAAGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAAAGAGAAACAAGAAGAGAA"
    "GAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAA"
    "GCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAG"
    "ACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAGAAAAAG"
    "AGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAA"
    "AGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAG"
    "CAA"
)
Lw = len(S451)
check(Lw == 451, "[F] L = 451")
check(set(S451) <= set(ALPH), "[F] DNA letters")
cntw = Counter(S451)
check(sorted(cntw.items()) == [("A", 334), ("C", 33), ("G", 83), ("T", 1)],
      "[F] counts A:334 C:33 G:83 T:1")
check(primitive(S451), "[F] primitive")
check(sorted(a for a, m in cntw.items() if m == 1) == ["T"],
      "[F] SING with unique singleton T")
cw = "T"
pw = S451.index(cw)
check(pw == 287, "[F] c* = T at p = 287")
check(kstar(S451) == 19, "[F] k* = 19")
for k in (16, 17, 18):
    ws = cyc_windows(S451, k)
    check(len(set(ws)) < len(ws), "[F] H^(%d) fails" % k)
ws19 = cyc_windows(S451, 19)
check(len(set(ws19)) == len(ws19), "[F] H^(19) holds (outside H^(16))")

w9 = cyc_windows(S451, 9)
pref = Counter(w[:8] for w in w9)
loops = Counter(w[:8] for w in w9 if w[:8] == w[1:])
nover = sum(1 for v in pref if pref[v] - loops.get(v, 0) > 1)
check(nover == 102, "[F] R1mult fails: 102 vertices with non-loop out-multiplicity > 1")

inv60 = [Fraction(1, 60) ** d for d in range(10)]
occ = Counter(w9)
uniq = [w for w, m in occ.items() if m == 1]
wmin = None
for a in uniq:
    W = sum(inv60[hamming(w, a)] for w in w9 if w != a)
    wmin = W if wmin is None or W < wmin else wmin
check(wmin == Fraction(51023908327, 933120000000),
      "[F] A_dag excluded: %d unique 9-mers, min exact W = %s > 1/20"
      % (len(uniq), dec(wmin)))
check(wmin > Fraction(1, 20), "[F] every unique 9-mer has W > 1/20")


def phi_best(S, k):
    """BEST: Phi_k = t_w prod_v (outdeg-1)! / prod_e mult! by Matrix-Tree."""
    ws = cyc_windows(S, k)
    out, inn = defaultdict(list), defaultdict(list)
    for idx, e in enumerate(ws):
        out[e[:-1]].append(idx)
        inn[e[1:]].append(idx)
    verts = sorted(set(out) | set(inn))
    assert all(len(out[v]) == len(inn[v]) for v in verts)
    branch = sorted(v for v in verts if len(out[v]) != 1 or len(inn[v]) != 1)
    succ = {}
    for v in verts:
        if len(out[v]) == 1 and len(inn[v]) == 1:
            succ[inn[v][0]] = out[v][0]
    cond = Counter()
    for b in branch:
        for e0 in out[b]:
            cur = e0
            while ws[cur][1:] not in branch:
                cur = succ[cur]
            cond[(b, ws[cur][1:])] += 1
    root = branch[0]
    others = [v for v in branch if v != root]
    ix = {v: i for i, v in enumerate(others)}
    n = len(others)
    M = [[Fraction(0)] * n for _ in range(n)]
    for v in others:
        M[ix[v]][ix[v]] += sum(mm for (a, b), mm in cond.items() if a == v)
        for (a, b), mm in cond.items():
            if a == v and b != root:
                M[ix[v]][ix[b]] -= mm
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
        assert piv is not None
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        det *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for cc in range(i, n):
                M[r][cc] -= f * M[i][cc]
    prod_out = 1
    for v in verts:
        prod_out *= factorial(len(out[v]) - 1)
    prod_mult = 1
    for mm in Counter(ws).values():
        prod_mult *= factorial(mm)
    return det * prod_out / prod_mult, det, prod_out, prod_mult


def phi_transition_systems(S, k):
    """Brute force: count single-cycle transition systems at branch vertices."""
    ws = cyc_windows(S, k)
    out, inn = defaultdict(list), defaultdict(list)
    for idx, e in enumerate(ws):
        out[e[:-1]].append(idx)
        inn[e[1:]].append(idx)
    verts = sorted(set(out) | set(inn))
    branch = sorted(v for v in verts if len(out[v]) != 1 or len(inn[v]) != 1)
    prod_mult = 1
    for mm in Counter(ws).values():
        prod_mult *= factorial(mm)
    single = 0
    for combo in itertools.product(*[list(itertools.permutations(range(len(out[v]))))
                                     for v in branch]):
        nxt = {}
        for v, perm in zip(branch, combo):
            for ii, oi in enumerate(perm):
                nxt[inn[v][ii]] = out[v][oi]
        for v in verts:
            if v not in branch:
                nxt[inn[v][0]] = out[v][0]
        cur, seen = 0, 0
        while True:
            cur = nxt[cur]
            seen += 1
            if cur == 0:
                break
        if seen == len(ws):
            single += 1
    return single, prod_mult, len(branch)


phi, trees, prod_out, prod_mult = phi_best(S451, 16)
check(trees == 16, "[F] BEST Matrix-Tree arborescence count t_w = 16")
check(prod_out == 1, "[F] prod_v (outdeg-1)! = 1")
check(prod_mult == 8, "[F] prod_e mult(e)! = 8")
check(phi == 2, "[F] Phi_16 = 16/8 = 2 (not in E_16)")
single, pm, nbranch = phi_transition_systems(S451, 16)
check(nbranch == 7 and single == 16 and pm == 8,
      "[F] brute-force transition systems: 7 branch vertices, 16 of 2^7 single "
      "cycles, ratio 16/8 = 2")

win16 = cyc_windows(S451, 16)
W16 = [win16[(pw - j) % Lw] for j in range(16)]
check(len(set(W16)) == 16, "[F] the 16 anchor windows are pairwise distinct")
R451 = sum(sum(KD16[hamming(e, w)] for e in win16) - Q16 for w in W16)
check(R451 == Fraction(191106613061356235145671, 7255941120000000000000000),
      "[F] R(S451) exact = %s <= 1/4" % dec(R451))
check(R451 <= Fraction(1, 4), "[F] condition (S2)")
rd = [sum(KD16[hamming(win16[(pw - j - d) % Lw], W16[j])] for j in range(16))
      for d in range(1, Lw)]
check(sum(rd) == R451, "[F] R(S451) = sum_{d != 0} r_d")
check(all(x >= 0 for x in rd), "[F] every r_d(S451) >= 0")

Wset = set(W16)
score = defaultdict(Fraction)
for e, mult_e in Counter(win16).items():
    cands = set()
    for o in range(16):
        for ch in ALPH:
            x = list(e)
            x[o] = ch
            cands.add("".join(x))
    for x in cands:
        if cw in x:
            score[x] += mult_e * KD16[hamming(e, x)]
score = {k: v for k, v in score.items() if k not in Wset}
bk, bv = max(score.items(), key=lambda kv: kv[1])
tail = Lw * Q ** 14 * P ** 2
check(bv == Fraction(15181127029874798299, 983040000000000000000),
      "[F] distance <= 1 maximum over competing c-words = %s" % dec(bv))
check(bv + tail <= Fraction(3, 16),
      "[F] sup competing c-word mean <= %s + %s = %s <= 3/16 (condition (S3))"
      % (dec(bv), dec(tail), dec(bv + tail)))

# =====================================================================
# [G] status of note, repair record and gap map
# =====================================================================
print("== [G] note, repair record and gap map ==")
ROOT = Path(__file__).resolve().parent
NOTE = ROOT / "x10-shiftmass-506.md"
text = " ".join(NOTE.read_text().split())
for needle in ["Theorem S", "H_SM", "R(S) <= 1/4", "N_q = 32 L (u+2)",
               "C_0 = 4.4 x 10^9", "S451", "Phi_16(S451) = 2",
               "33 - 2h", "h_min", "oracle", "unconditional",
               "O4 stays", "as a leaf", "not a promise-certified"]:
    check(needle in text, "[G] note contains %r" % needle)
for m in range(1, 17):
    check(str(L1_TABLE[m]) in text, "[G] note contains L1(%d) = %d" % (m, L1_TABLE[m]))
check("0.054671" not in text, "[G] note does not print the wrong A_dag decimal")
check("162.67" not in text, "[G] note does not print the wrong 44(3+2/3)")
check("0.440215" not in text and "0.440126" in text,
      "[G] q16 decimal is 0.440126... (repair R1)")
check("m q^{17-m} p^{m-1} + (L-16) q^{16-m} p^m" in text,
      "[G] B_m display now derives the direct split bound first (repair R2)")
REC = ROOT / "x10-shiftmass-repair-506.md"
check(REC.is_file(), "[G] repair record exists")
rectext = " ".join(REC.read_text().split())
for needle in ["x10-shiftmass-audit-506.md", "second moment", "4.4", "S451", "O4"]:
    check(needle in rectext, "[G] repair record contains %r" % needle)
GAP = ROOT / "m2-gap-map-506.md"
gaptext = " ".join(GAP.read_text().split())
check("x10-shiftmass-repair-506.md" in gaptext, "[G] gap map cites the repair record")
check("O4 stays **OPEN**" in gaptext, "[G] gap map keeps O4 OPEN")
REV = ROOT / "x10-shiftmass-reaudit-review-506.md"
check(REV.is_file(), "[G] re-audit review note exists")
revtext = " ".join(REV.read_text().split())
import re as _re
_overall = [" ".join(l.split()) for l in REV.read_text().splitlines()
            if l.startswith("Overall for merge into")]
check(len(_overall) == 1, "[G] the review note has exactly one Overall line")
_quotes = _re.findall(r"AUDIT-STATUS: <<(.*?)>>", gaptext)
check(_overall[0] in _quotes,
      "[G] the O4 AUDIT-STATUS quote is the review's Overall line, verbatim")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
