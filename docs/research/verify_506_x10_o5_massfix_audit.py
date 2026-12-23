#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o5-massfix-506.md.

Packet: #506 milestone 2, exactly eps = 1/20, gap-map leaf O5 (entry E23),
slice B = L.  This file is written from the definitions: no repository
module is imported and nothing is taken from the audited verifier.
Standard library only (fractions.Fraction, itertools, math.isqrt), exact
arithmetic, no randomness, one process.

  [A] the union over the 16 anchor offsets equals the run criterion
      (r_- + r_+ >= 16), exhaustively on short circular words;
  [B] the conditional staircase probability against direct enumeration of
      every read under an explicit fixed-letter conditioning;
  [C] the F1_140 per-origin values by two independent exact formulas
      (run-length sum and inclusion-exclusion over the 16 offset events),
      plus the pinned displays and far statistics;
  [D] the close-origin counts, the X_{b,c} statistics and T2/T3 counts;
  [E] the sharp per-origin mass M_16 = p_loc/57 and the attained 1/60;
  [F] the corrected mass-replaced table and the required-mass thresholds;
  [G] document pins and status (O5 OPEN, eps = 1/20, no numpy, no axiom).
"""

from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o5-massfix-506.md"
PACKET_VERIFIER = HERE / "verify_506_x10_o5_massfix.py"

COUNT = 0


def ok(condition, message):
    global COUNT
    COUNT += 1
    if not condition:
        raise SystemExit("FAIL: " + message)


def digits(x, nd):
    """Truncate a non-negative Fraction to nd decimal places (string)."""
    assert x >= 0
    whole, rest = divmod(x.numerator, x.denominator)
    out = str(whole)
    if nd:
        frac = rest * 10 ** nd // x.denominator
        out += "." + str(frac).rjust(nd, "0")
    return out


# ---------------------------------------------------------------------------
# [A] the 16-offset union is the run event
# ---------------------------------------------------------------------------
print("=== [A] union over the anchor offsets vs the run criterion ===")


def agreement(word, read, origin, width):
    """agree[u] for u in [-(width-1), width-1] on a circular word."""
    h = len(word)
    return {u: read[(origin + u) % h] == word[u % h]
            for u in range(-(width - 1), width)}


def union_literal(agree, width):
    return any(all(agree[u] for u in range(-j, width - j))
               for j in range(width))


def run_event(agree, width):
    """The maximal run around 0 meets [-j, width-1-j] for some j."""
    if not agree[0]:
        return False
    right = 0
    while right < width and agree[right]:
        right += 1
    left = 0
    while left + 1 < width and agree[-1 - left]:
        left += 1
    return left + right >= width


cases = 0
mismatch = 0
for h in (5, 6):
    for width in (2, 3):
        if h < 2 * width - 1:
            continue
        for letters in product("AB", repeat=h):
            word = "".join(letters)
            for read in product("AB", repeat=h):
                for origin in range(h):
                    agree = agreement(word, read, origin, width)
                    cases += 1
                    if union_literal(agree, width) != run_event(agree, width):
                        mismatch += 1
ok(mismatch == 0, "[A] run criterion differs from the literal union "
                  "on %d of %d cases" % (mismatch, cases))
ok(cases >= 20000, "[A] exhaustive case count is %d" % cases)

mut_mismatch = 0
for letters in product("AB", repeat=5):
    word = "".join(letters)
    for read in product("AB", repeat=5):
        for origin in range(5):
            agree = agreement(word, read, origin, 3)
            if union_literal(agree, 3) != run_event(agree, 2):
                mut_mismatch += 1
ok(mut_mismatch > 0, "[A] the mutation width -> width-1 is caught")


# ---------------------------------------------------------------------------
# [B] the conditional staircase probability
# ---------------------------------------------------------------------------
print("=== [B] conditional staircase vs direct read enumeration ===")


def match_prob(a, b):
    return Fraction(3, 4) if a == b else Fraction(1, 4)


def staircase(q, width=16):
    """P(r_- + r_+ >= width) for match probabilities q[u], |u| < width."""
    left = []
    acc = Fraction(1)
    for i in range(width):
        if i < width - 1:
            left.append(acc * (1 - q[-1 - i]))
            acc *= q[-1 - i]
        else:
            left.append(acc)
    right = []
    acc = Fraction(1)
    for j in range(width):
        acc *= q[j]
        if j < width - 1:
            right.append(acc * (1 - q[j + 1]))
        else:
            right.append(acc)
    return sum(left[i] * right[j]
               for i in range(width) for j in range(width)
               if i + j >= width - 1)


def interval(q, lo, hi):
    out = Fraction(1)
    for u in range(lo, hi + 1):
        out *= q[u]
    return out


def incl_excl(q, width=16):
    """Inclusion-exclusion over the width offset events, grouped by
    (min, max): only consecutive (m, m+1) pairs survive."""
    total = Fraction(0)
    for m in range(width):
        total += interval(q, -m, width - 1 - m)
    for m in range(width - 1):
        total -= interval(q, -(m + 1), width - 1 - m)
    return total


# both formulas against literal enumeration of every read pattern
for width in (2, 3):
    for qvals in product((Fraction(1, 5), Fraction(7, 10)), repeat=2 * width - 1):
        q = {u: qvals[u + width - 1] for u in range(-(width - 1), width)}
        direct = Fraction(0)
        for pattern in product((0, 1), repeat=2 * width - 1):
            agree = {u: bool(pattern[u + width - 1])
                     for u in range(-(width - 1), width)}
            weight = Fraction(1)
            for u in range(-(width - 1), width):
                weight *= q[u] if agree[u] else (1 - q[u])
            if union_literal(agree, width):
                direct += weight
        ok(staircase(q, width) == direct,
           "[B] staircase != enumeration, width %d" % width)
        ok(incl_excl(q, width) == direct,
           "[B] inclusion-exclusion != enumeration, width %d" % width)


def conditional(word, fixed, origin, width):
    """P[O_origin | fixed letters] by enumerating every read, and the
    staircase formula with the induced q."""
    h = len(word)
    total = Fraction(0)
    for read in product("AB", repeat=h):
        if any(read[x] != fixed[x] for x in fixed):
            continue
        weight = Fraction(1)
        for x in range(h):
            if x not in fixed:
                weight *= match_prob(read[x], word[x])
        if union_literal(agreement(word, read, origin, width), width):
            total += weight
    q = {}
    for u in range(-(width - 1), width):
        x = (origin + u) % h
        if x in fixed:
            q[u] = Fraction(1) if fixed[x] == word[u % h] else Fraction(0)
        else:
            q[u] = match_prob(word[x], word[u % h])
    return total, staircase(q, width)


WORD7 = "AABABBA"
for fixed, origin in (({0: "A", 3: "B"}, 1), ({2: "A"}, 4),
                      ({1: "B"}, 0), ({5: "A", 6: "B"}, 3)):
    for width in (2, 3):
        total, formula = conditional(WORD7, fixed, origin, width)
        ok(total == formula,
           "[B] conditional identity, fixed %r origin %d width %d"
           % (fixed, origin, width))

# normalization of the conditional law
norm = Fraction(0)
for read in product("AB", repeat=len(WORD7)):
    if all(read[x] == WORD7[x] for x in (2, 4)):
        weight = Fraction(1)
        for x in range(len(WORD7)):
            if x not in (2, 4):
                weight *= match_prob(read[x], WORD7[x])
        norm += weight
ok(norm == 1, "[B] the conditional weights normalize")


# ---------------------------------------------------------------------------
# [C] F1_140 per-origin values
# ---------------------------------------------------------------------------
print("=== [C] F1_140 per-origin values ===")

L = 400
S = "AC" + "A" * 140 + "G" + "T" * 257
P_SING = 1


def Z(v):
    return S[(P_SING + v) % L]


def cyc(a, b):
    d = (a - b) % L
    return min(d, L - d)


def kappa(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def qvec(d, fixed=None):
    q = {}
    for u in range(-15, 16):
        x = (d + u) % L
        if fixed is not None and x in fixed:
            q[u] = Fraction(1) if fixed[x] == Z(u) else Fraction(0)
        else:
            q[u] = kappa(Z(x), Z(u))
    return q


ok(len(S) == 400 and S.count("C") == 1, "[C] F1_140 is a length-400 word "
                                        "with a unique C")
ok(Z(0) == "C" and Z(1) == "A" and Z(-1) == "A" and Z(-2) == "T"
   and Z(140) == "A" and Z(141) == "G" and Z(142) == "T",
   "[C] Z = C A^140 G T^257 A in Z-coordinates")

P_LOC = staircase(qvec(0))
ok(P_LOC == incl_excl(qvec(0)), "[C] two formulas agree at c = 0")
ok(P_LOC == Fraction(7, 4) * Fraction(19, 20) ** 16,
   "[C] p_loc = (7/4)(19/20)^16")
ok(P_LOC == Fraction(2019089894973348173767, 2621440000000000000000),
   "[C] p_loc exact fraction")
ok(digits(P_LOC, 18) == "0.770221670140589971", "[C] p_loc display")

MU = Fraction(19, 20) ** 15 / 60
P100 = staircase(qvec(100))
ok(P100 == incl_excl(qvec(100)), "[C] two formulas agree at c = 100")
ok(P100 == Fraction(1526124681847463510519645953,
                    188073993830400000000000000000),
   "[C] P[O_100] exact fraction")
ok(digits(P100, 18) == "0.008114490742530204", "[C] P[O_100] display")
ok(digits(MU, 18) == "0.007721520502662556", "[C] mu* display")
ok(P100 > MU, "[C] P[O_100] > mu*")
RATIO = P100 / MU
ok(RATIO == Fraction(80322351676182290027349787,
                     76432484177845509626704980),
   "[C] exact ratio P[O_100]/mu*")
ok(digits(RATIO, 15) == "1.050892857142857", "[C] ratio display")

prods = [interval(qvec(100), -j, 15 - j) for j in range(16)]
ok(max(prods) == MU, "[C] max_j prod_j at c = 100 is mu*")
ok(prods[0] == MU and prods[1] == MU,
   "[C] the offsets j = 0 and j = 1 attain mu*")
ok(sum(prods) < 16 * MU,
   "[C] the correct 16-offset union bound is below 16 mu*: for j >= 2 the "
   "window reaches Z(-2) = T, a second mismatch")
ok(P100 < sum(prods), "[C] the union bound is strict at c = 100")

FV = {c: incl_excl(qvec(c)) for c in range(1, L)}
best = max(FV.values())
ok(best == Fraction(2872176717488694872641, 353894400000000000000000),
   "[C] max over c != 0 of P[O_c]")
ok([c for c in FV if FV[c] == best] == [2], "[C] the maximum is at c = 2")
ok(digits(best, 18) == "0.008115914570811786", "[C] max display")

FAR = [c for c in range(1, L) if cyc(c, 0) >= 31]
NEAR = [c for c in range(1, L) if 1 <= cyc(c, 0) <= 30]
ok(len(FAR) == 339 and len(NEAR) == 60, "[C] 339 far and 60 near origins")
far_best = max(FV[c] for c in FAR)
ok(far_best == P100, "[C] max over far c equals P[O_100]")
ok([c for c in FAR if FV[c] == far_best] == list(range(31, 126)),
   "[C] the far maximum is attained exactly on the far origins 31..125")
far_min = min(FV[c] for c in FAR)
ok(far_min == Fraction(7, 12538266255360000000000000000),
   "[C] exact far minimum")
far_mean = sum(FV[c] for c in FAR) / len(FAR)
ok(far_mean == Fraction(1367289259208413668708164154179,
                        573813755176550400000000000000000),
   "[C] exact far mean")
ok(digits(far_mean, 18) == "0.002382810183397795", "[C] far mean display")


# ---------------------------------------------------------------------------
# [D] close-origin counts
# ---------------------------------------------------------------------------
print("=== [D] close-origin counts ===")


def Nset(x):
    return {y for y in range(L) if cyc(x, y) <= 30}


NSETS = {x: Nset(x) for x in range(L)}
ok(all(len(NSETS[x]) == 61 for x in (0, 1, 100, 399)),
   "[D] every N(x) has 61 origins")
bad = 0
for x in range(L):
    for y in range(x + 1, L):
        t = cyc(x, y)
        if t <= 60 and len(NSETS[x] | NSETS[y]) != 61 + t:
            bad += 1
ok(bad == 0, "[D] |N(x) union N(y)| = 61 + cyc(x,y) on all close pairs")

FAR_SET = set(FAR)
close_far = [(b, c) for b in FAR for c in FAR if b < c and cyc(b, c) <= 30]
ok(len(close_far) == 9705, "[D] 9705 close far pairs")
unions = [len(NSETS[b] | NSETS[c]) for b, c in close_far]
ok(max(unions) == 91, "[D] max |N(b) union N(c)| = 91")
ok(NSETS[100] | NSETS[130] == set(range(70, 161)),
   "[D] N(100) union N(130) = [70,160]")
XS = {}
for b, c in close_far:
    XS[(b, c)] = len(((NSETS[b] | NSETS[c]) & FAR_SET) - {b, c})
xs = list(XS.values())
ok(max(xs) == 89, "[D] max X_{b,c} = 89")
ok(min(xs) == 30, "[D] min X_{b,c} = 30")
ok(XS[(100, 130)] == 89 and XS[(309, 339)] == 89,
   "[D] X = 89 at (100,130) and (309,339)")
ok(XS[(31, 32)] == 30, "[D] X = 30 at (31,32)")
XMEAN = Fraction(sum(xs), len(xs))
ok(XMEAN == Fraction(138575, 1941), "[D] exact mean X = 138575/1941")
ok(digits(XMEAN, 12) == "71.393611540443", "[D] mean display")
ok(all(x <= 61 + cyc(b, c) - 2 for (b, c), x in XS.items()),
   "[D] X_{b,c} <= 61 + t - 2 <= 89")

near_pairs = [(a, b) for a in NEAR for b in NEAR if a < b]
t2 = {(a, b): len((NSETS[a] | NSETS[b]) & FAR_SET) for a, b in near_pairs}
ok(max(t2.values()) == 60, "[D] T2 close count max = 60")
ok(t2[(30, 370)] == 60, "[D] T2 count 60 at (30,370)")
nf = [(a, b) for a in NEAR for b in FAR if cyc(a, b) <= 30]
ok(len(nf) == 930, "[D] 930 near-far close pairs")
t3 = {(a, b): len(((NSETS[a] | NSETS[b]) & FAR_SET) - {b}) for a, b in nf}
ok(max(t3.values()) == 59, "[D] T3 close count max = 59")
ok(t3[(370, 340)] == 59, "[D] T3 count 59 at (370,340)")


# ---------------------------------------------------------------------------
# [E] sharp per-origin mass
# ---------------------------------------------------------------------------
print("=== [E] sharp per-origin mass ===")

q_sharp = {u: (Fraction(1, 60) if u == 0 else Fraction(19, 20))
           for u in range(-15, 16)}
M16 = staircase(q_sharp)
ok(M16 == incl_excl(q_sharp), "[E] two formulas agree on the sharp mass")
ok(M16 == P_LOC / 57, "[E] M_16 = p_loc/57")
ok(M16 < Fraction(1, 60), "[E] M_16 < 1/60")
ok(digits(M16, 18) == "0.013512660879659473", "[E] M_16 display")


def ZA(v):
    return "C" if v % L == 0 else "A"


fixedA = {}
for x in range(84, 100):
    fixedA[x] = "C" if x == 84 else "A"
for x in range(45, 61):
    fixedA[x] = "C" if x == 60 else "A"
ok(set(range(84, 100)).isdisjoint(range(45, 61)),
   "[E] the two alignment windows are disjoint")


def qfixedA(d, fixed):
    q = {}
    for u in range(-15, 16):
        x = (d + u) % L
        if x in fixed:
            q[u] = Fraction(1) if fixed[x] == ZA(u) else Fraction(0)
        else:
            q[u] = kappa(ZA(x), ZA(u))
    return q


q_attain = qfixedA(100, fixedA)
ok(all(q_attain[u] == 1 for u in range(-15, 0)),
   "[E] the fixed window forces r_- = 15")
ok(staircase(q_attain) == Fraction(1, 60),
   "[E] 1/60 is attained at the all-A word, close far pair (60,84), d = 100")
ok((cyc(60, 84), cyc(60, 0), cyc(84, 0), cyc(100, 60), cyc(100, 84))
   == (24, 60, 84, 40, 16), "[E] the attaining geometry")


# ---------------------------------------------------------------------------
# [F] corrected mass-replaced table and required constants
# ---------------------------------------------------------------------------
print("=== [F] corrected table ===")

NNSUM = Fraction("0.004772077715")
NFCLOSE = Fraction("0.017251918822")
FFCLOSE = Fraction("0.077316078224")
S_FAR = Fraction("0.807772652171")
SIG0_NEAR = Fraction("0.168674284541")
T2D = Fraction("0.002894131396569749")
T1 = Fraction("0.000011299202894421")
FFFAR = Fraction("0.163989460451")
S2 = Fraction("0.321530983717791")

TFAR = Fraction("0.006261562929628340")

T2U = T2D + NNSUM
T3U = SIG0_NEAR * (FFFAR + FFCLOSE) + NFCLOSE * S_FAR + NFCLOSE
T4D = P_LOC * FFCLOSE * S_FAR
T4M = P_LOC * FFCLOSE * Fraction(89, 60)
TOTAL = T1 + T2U + T3U + T4D + T4M
S3U = TFAR + TOTAL

ok(digits(T2U, 18) == "0.007666209111569749", "[F] T2 display")
ok(digits(T3U, 17) == "0.07188958613567196", "[F] T3 display")
ok(digits(T4D, 18) == "0.048103280588727724", "[F] T4 disjoint display")
ok(digits(T4M, 18) == "0.088333269699307839", "[F] T4 mass display")
ok(digits(TOTAL, 17) == "0.21600364473817169", "[F] total display")
ok(digits(S3U, 17) == "0.22226520766780003", "[F] S_3 display")
ok(T4M == Fraction(89, 60) * P_LOC * FFCLOSE, "[F] T4 mass term form")

W_END_HI = Fraction("0.0685823965707656")
KREQ_LO = Fraction("0.2529485871470254")
KREQ_HI = Fraction("0.2529485871470259")
ok(S2 - KREQ_LO == W_END_HI, "[F] window end = S_2 - K_req lower bracket")
ok(S2 - KREQ_HI == Fraction("0.0685823965707651"),
   "[F] window end lower value")
ok(S2 - Fraction("0.2529485873560845") == Fraction("0.0685823963617065"),
   "[F] conservative window end (R-O5S3-1 bracket)")
BUDGET = W_END_HI - TFAR
ok(digits(BUDGET, 16) == "0.0623208336411372", "[F] window budget")
ok(S3U > W_END_HI, "[F] the corrected bound does not close the window")
ok(T4M > BUDGET, "[F] the T4 mass term alone exceeds the budget")

# K_req formula consistency from the displayed imports
P_DISP = Fraction("0.335228692430462")
S400 = Fraction("0.0294352505628868")
SIG0_DISP = Fraction("0.790838285790941")
K_FORMULA = SIG0_DISP + (P_DISP + Fraction(1, 10) + S400 - 2 * P_LOC) / 2
ok(abs(K_FORMULA - Fraction("0.25294858714702565")) < Fraction(1, 10 ** 14),
   "[F] K_req formula is consistent with the bracket at display precision")

# rigorous s(400) bracket: ln 2 = 2 atanh(1/3), |remainder| <= 3^-2N-3/...
ln2 = Fraction(0)
for k in range(60):
    ln2 += 2 * Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
rem = 2 * Fraction(1, 3) ** 121 / (121 * (1 - Fraction(1, 9)))
ok(abs(float(ln2) - 0.6931471805599453) < 1e-15, "[F] ln 2 series")
ok(rem < Fraction(1, 10 ** 50), "[F] ln 2 remainder")


def sqrt_fraction(x, nd):
    return Fraction(isqrt(x.numerator * 10 ** (2 * nd) // x.denominator), 10 ** nd)


S400_EXACT = sqrt_fraction(ln2 / 800, 30)
ok(digits(S400_EXACT, 16) == "0.0294352505628868",
   "[F] s(400) display is the truncation of sqrt(ln2/800)")
ok(abs(S400_EXACT - S400) < Fraction(1, 10 ** 15),
   "[F] s(400) display is consistent with sqrt(ln2/800)")

W_LB = 60 * NNSUM + 60 * NFCLOSE + P_LOC * FFCLOSE * 30
ok(digits(W_LB, 18) == "3.107955359172293378", "[F] mass weight at X >= 30")
M_UB = BUDGET / W_LB
ok(digits(M_UB, 18) == "0.020052036287205380", "[F] required mass, X >= 30")

W_89 = 60 * NNSUM + 60 * NFCLOSE + P_LOC * FFCLOSE * 89
ok(digits(W_89, 18) == "6.621435974178470356", "[F] mass weight at X = 89")
M_89 = BUDGET / W_89
ok(digits(M_89, 18) == "0.009411981613077438", "[F] required mass, X = 89")

W_MEAN = 60 * NNSUM + 60 * NFCLOSE + P_LOC * FFCLOSE * XMEAN
M_MEAN = BUDGET / W_MEAN
ok(digits(M_MEAN, 18) == "0.011182703986839298",
   "[F] required mass at the exact mean count")

M_T4 = BUDGET / (P_LOC * FFCLOSE * 89)
ok(digits(M_T4, 18) == "0.011758656327580273",
   "[F] required mass for the T4 close mass alone")

ok(M_89 < M_MEAN < M_T4 < Fraction(1, 60) < M_UB,
   "[F] the required masses bracket the sharp mass 1/60")


# ---------------------------------------------------------------------------
# [G] document pins and status
# ---------------------------------------------------------------------------
print("=== [G] document pins ===")

note_text = NOTE.read_text(encoding="utf-8")
ver_text = PACKET_VERIFIER.read_text(encoding="utf-8")
ok(bool(note_text), "[G] note exists")
ok("O5 stays **OPEN**" in note_text, "[G] the note keeps O5 OPEN")
ok("no milestone is completed" in note_text,
   "[G] the note claims no milestone")
ok(all(token not in note_text
       for token in ("O5 is proved", "O5 is closed", "closes O5")),
   "[G] the note does not close O5")
ok("eps = 1/20" in note_text, "[G] the note states eps = 1/20")
ok("1/40" not in note_text and "1/10 noise" not in note_text,
   "[G] no other noise rate")
ok("import numpy" not in ver_text and "np." not in ver_text,
   "[G] the packet verifier imports no numpy")
ok(all(token not in note_text and token not in ver_text
       for token in ("axiom", "sorry", "admit", "native_decide")),
   "[G] no axiom/sorry/admit in the packet")

print("OK: x10-o5-massfix audit: %d checks passed" % COUNT)
