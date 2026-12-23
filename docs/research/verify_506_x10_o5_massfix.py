#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o5-massfix-506.md.

O5 / E23 mass-lemma repair at the slice B = L, exactly eps = 1/20,
word F1_140 = A C A^140 G T^257 (L = 400, singleton C at p = 1).

Standard library only (fractions.Fraction), no numpy, no randomness,
one process.  Every decision is an exact rational comparison; the note's
decimal displays are pinned at their printed precision.
"""

from fractions import Fraction
from pathlib import Path
import itertools
import re

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o5-massfix-506.md"

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL: " + msg)
        raise SystemExit(1)


def dec(s):
    return Fraction(s)


def trunc(fr, nd):
    """Exact decimal truncation of a non-negative Fraction to nd digits."""
    assert fr >= 0
    scaled = (fr.numerator * 10 ** nd) // fr.denominator
    s = str(scaled).rjust(nd + 1, "0")
    return s[:-nd] + "." + s[-nd:] if nd else s


def run_prob(q, w=16):
    """Exact P(r_- + r_+ >= w) for match probabilities q[u], u in [-(w-1),w-1]."""
    px = []
    acc = Fraction(1)
    for i in range(w):
        if i < w - 1:
            px.append(acc * (1 - q[-1 - i]))
            acc *= q[-1 - i]
        else:
            px.append(acc)
    py = []
    acc = Fraction(1)
    for j in range(w):
        acc *= q[j]
        if j < w - 1:
            py.append(acc * (1 - q[j + 1]))
        else:
            py.append(acc)
    return sum(px[i] * py[j] for i in range(w) for j in range(w)
               if i + j >= w - 1)


# ---------------------------------------------------------------------------
# [0] the word, the channel, the window convention
# ---------------------------------------------------------------------------
print("=== [0] word, channel, conventions ===")

L = 400
S = "AC" + "A" * 140 + "G" + "T" * 257
check(len(S) == L, "[0] F1_140 has length 400")
check(S.count("C") == 1, "[0] F1_140 is in SING (exactly one C)")
P_SING = 1


def Z(v):
    return S[(P_SING + v) % L]


def cyc(a, b):
    d = (a - b) % L
    return min(d, L - d)


def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


check(all(Z(v) == S[(P_SING + v) % L] for v in range(-3 * L, 3 * L, 37)),
      "[0] Z is the p-shifted truth (circular indices)")
check(K("A", "A") + 3 * K("A", "C") == 1, "[0] channel row sums to 1")
check(Z(0) == "C" and Z(1) == "A", "[0] Z = C A^140 G T^257 A in Z-coordinates")

W = 16  # anchor window length


# ---------------------------------------------------------------------------
# [E] exhaustive validation of the union/run identity and of the probability
#     formula on small words (literal definition vs. the run formula)
# ---------------------------------------------------------------------------
print("=== [E] exhaustive small-scale validation ===")


def run_criterion(agree, w):
    """agree[u] for u in [-(w-1), w-1]; returns A_0 and r_- + r_+ >= w."""
    if not agree[0]:
        return False
    rp = 0
    while rp + 0 < w and agree[rp]:
        rp += 1
    rm = 0
    while rm + 1 < w and agree[-1 - rm]:
        rm += 1
    return rm + rp >= w


def literal_union(agree, w):
    return any(all(agree[u] for u in range(-j, w - j)) for j in range(w))


for word, w, alpha in (("ABAA", 2, "AB"), ("ABBA", 3, "AB"),
                       ("AABAAB", 3, "AB"), ("ABABAB", 2, "AB")):
    h = len(word)
    n_read = 0
    for read in itertools.product(alpha, repeat=h):
        for d in range(h):
            agree = {u: read[(d + u) % h] == word[u % h]
                     for u in range(-(w - 1), w)}
            check(run_criterion(agree, w) == literal_union(agree, w),
                  "[E] union/run identity, word %s w=%d read=%s d=%d"
                  % (word, w, "".join(read), d))
            n_read += 1
    check(n_read == len(alpha) ** h * h, "[E] enumeration count %d" % n_read)

# probability form: alphabet {A,B}, channel 3/4 on match, 1/4 off.
for word, w, alpha in (("ABAA", 2, "AB"), ("ABBA", 3, "AB"), ("AABAAB", 3, "AB")):
    h = len(word)
    for d in range(h):
        tot = Fraction(0)
        for read in itertools.product(alpha, repeat=h):
            wt = Fraction(1)
            for x in range(h):
                wt *= Fraction(3, 4) if read[x] == word[x] else Fraction(1, 4)
            agree = {u: read[(d + u) % h] == word[u % h]
                     for u in range(-(w - 1), w)}
            if literal_union(agree, w):
                tot += wt
        q = {u: (Fraction(3, 4) if word[(d + u) % h] == word[u % h]
                 else Fraction(1, 4)) for u in range(-(w - 1), w)}
        check(tot == run_prob(q, w),
              "[E] probability formula, word %s w=%d d=%d" % (word, w, d))

# a mutated criterion (threshold w-1 instead of w) must be refuted
caught = False
for word, w, alpha in (("ABBA", 3, "AB"),):
    h = len(word)
    for read in itertools.product(alpha, repeat=h):
        for d in range(h):
            agree = {u: read[(d + u) % h] == word[u % h]
                     for u in range(-(w - 1), w)}
            if literal_union(agree, w) != run_criterion(agree, w - 1) and not caught:
                caught = True
check(caught, "[E] mutation w -> w-1 is caught by the exhaustive comparison")


# ---------------------------------------------------------------------------
# [U] the F1_140 staircase: exact per-origin hit probabilities
# ---------------------------------------------------------------------------
print("=== [U] exact union over the anchor offsets at F1_140 ===")


def qvec(d, fixed=None):
    q = {}
    for u in range(-15, 16):
        x = d + u
        if fixed is not None and x in fixed:
            q[u] = Fraction(1) if fixed[x] == Z(u) else Fraction(0)
        else:
            q[u] = K(Z(x), Z(u))
    return q


P_LOC = Fraction(2019089894973348173767, 2621440000000000000000)
check(run_prob(qvec(0)) == P_LOC,
      "[U] exact staircase at c = 0 equals the audited p_loc fraction")
check(P_LOC == Fraction(7, 4) * Fraction(19, 20) ** 16,
      "[U] p_loc = (7/4)(19/20)^16")

MU = Fraction(19, 20) ** 15 / 60
P100 = run_prob(qvec(100))
check(P100 == Fraction(1526124681847463510519645953,
                       188073993830400000000000000000),
      "[U] exact P[O_100] fraction")
check(P100 > MU, "[U] P[O_100] > mu* (Lemma 2.2 as stated is false)")
check(P100 / MU == Fraction(80322351676182290027349787, 76432484177845509626704980),
      "[U] exact ratio P[O_100]/mu*")
check(trunc(P100, 18) == "0.008114490742530204",
      "[U] P[O_100] display 0.008114490742530204")
check(trunc(MU, 18) == "0.007721520502662556",
      "[U] mu* display 0.0077215205026625565")

# the 16-offset union bound sum_j prod_j is only an upper bound: the windows
# overlap and agree on their overlaps, so the sum over-counts.  The term for
# offset j is the probability of M_j = {read[c+u] = Z[u] : u in [-j, 15-j]}.
def prods(d):
    out = []
    for j in range(16):
        pr = Fraction(1)
        for u in range(-j, 16 - j):
            pr *= K(Z(d + u), Z(u))
        out.append(pr)
    return out


check(max(prods(100)) == MU, "[U] max_j prod_j at c = 100 is mu*")
check(prods(100)[0] == MU and prods(100)[1] == MU,
      "[U] the offsets j = 0, 1 attain mu*")
check(sum(prods(100)) < 16 * MU,
      "[U] union bound sum_j prod_j < 16 mu* at c = 100")
check(P100 < sum(prods(100)), "[U] the union bound is strict at c = 100")

vals = [(run_prob(qvec(d)), d) for d in range(1, L)]
vmax = max(vals)
check(vmax[1] == 2 and vmax[0] ==
      Fraction(2872176717488694872641, 353894400000000000000000),
      "[U] max over c != 0 of P[O_c] is at c = 2")
far = [d for d in range(1, L) if cyc(d, 0) >= 31]
near = [d for d in range(1, L) if 1 <= cyc(d, 0) <= 30]
check(len(far) == 339 and len(near) == 60, "[U] 339 far and 60 near origins")
far_vals = [(run_prob(qvec(d)), d) for d in far]
check(max(far_vals)[0] == P100, "[U] max over far c of P[O_c] equals P[O_100]")
FAR_MIN = min(far_vals)[0]
check(FAR_MIN == Fraction(7, 12538266255360000000000000000),
      "[U] exact far minimum P[O_c]")
FAR_MEAN = sum(v for v, d in far_vals) / len(far_vals)
check(FAR_MEAN == Fraction(1367289259208413668708164154179,
                           573813755176550400000000000000000),
      "[U] exact far mean P[O_c] = 0.002382810183397795")

# M_16: sharp mass at a far origin when no fixed window overlaps
M16 = run_prob({u: (Fraction(19, 20) if u != 0 else Fraction(1, 60))
                for u in range(-15, 16)})
check(M16 == P_LOC / 57, "[U] M_16 = p_loc/57")
check(M16 < Fraction(1, 60), "[U] M_16 < 1/60")


# ---------------------------------------------------------------------------
# [C] close-origin counts (Lemma 2.3 repair)
# ---------------------------------------------------------------------------
print("=== [C] close-origin counts ===")


def Nset(x):
    return {y for y in range(1, L) if cyc(x, y) <= 30}


close_far = [(b, c) for b in far for c in far if b < c and cyc(b, c) <= 30]
check(len(close_far) == 9705, "[C] 9705 close far pairs")
nu = [len(Nset(b) | Nset(c)) for b, c in close_far]
check(max(nu) == 91, "[C] max |N(b) union N(c)| = 91 over close far pairs")
check(Nset(100) | Nset(130) == set(range(70, 161)),
      "[C] N(100) union N(130) = [70,160] (91 origins)")
check(all(n == 61 + cyc(b, c) for n, (b, c) in zip(nu, close_far)),
      "[C] |N(b) union N(c)| = 61 + cyc(b,c) exactly")
XS = []
for b, c in close_far:
    st = (Nset(b) | Nset(c)) - {b, c}
    XS.append(len([d for d in st if d in far]))
check(max(XS) == 89, "[C] max X_{b,c} = 89")
check(min(XS) == 30, "[C] min X_{b,c} = 30")
Xmap = dict(zip(close_far, XS))
check(Xmap[(100, 130)] == 89 and Xmap[(309, 339)] == 89,
      "[C] X = 89 at (100,130) and (309,339)")
check(Xmap[(31, 32)] == 30, "[C] X = 30 at (31,32)")
XMEAN = Fraction(sum(XS), len(XS))
check(XMEAN == Fraction(138575, 1941), "[C] exact mean X = 138575/1941")
check(abs(XMEAN - Fraction("71.39361154044308")) < Fraction(1, 10 ** 10),
      "[C] mean X_{b,c} = 71.39361154044308")
near_pairs_all = [(a, b) for a in near for b in near if a < b]
t2 = [len((Nset(a) | Nset(b)) & set(far)) for a, b in near_pairs_all]
check(max(t2) == 60, "[C] T2 close count max = 60")
check(len((Nset(30) | Nset(370)) & set(far)) == 60, "[C] T2 count 60 at (30,370)")
nf = [(a, b) for a in near for b in far if cyc(a, b) <= 30]
check(len(nf) == 930, "[C] 930 near-far close pairs")
t3 = [len(((Nset(a) | Nset(b)) & set(far)) - {b}) for a, b in nf]
check(max(t3) == 59, "[C] T3 close count max = 59")
check(len(((Nset(370) | Nset(340)) & set(far)) - {340}) == 59,
      "[C] T3 count 59 at (370,340)")


# ---------------------------------------------------------------------------
# [M] the sharp per-origin mass: attainment of 1/60
# ---------------------------------------------------------------------------
print("=== [M] sharp per-origin mass ===")


def ZA(v):
    return "C" if v % L == 0 else "A"


def qA(d, fixed=None):
    q = {}
    for u in range(-15, 16):
        x = d + u
        if fixed is not None and x in fixed:
            q[u] = Fraction(1) if fixed[x] == ZA(u) else Fraction(0)
        else:
            q[u] = K(ZA(x), ZA(u))
    return q


check(run_prob(qA(100)) == M16, "[M] all-A word attains M_16 at c = 100, D empty")
# one alignment window per origin: M_0 at b = 84 is [84,99], M_15 at c = 60 is [45,60]
fixedA = {}
consistent = True
for lo, hi, org in ((84, 99, 84), (45, 60, 60)):
    for x in range(lo, hi + 1):
        v = ZA(x - org)
        if x in fixedA and fixedA[x] != v:
            consistent = False
        fixedA[x] = v
check(consistent, "[M] the fixed alignment windows are consistent")
check(all(fixedA[x] == ZA(u) for x in fixedA for u in range(-15, 16)
          if x == 100 + u), "[M] the fixed windows match at d = 100")
check(run_prob(qA(100, fixedA)) == Fraction(1, 60),
      "[M] 1/60 attained: all-A word, close far pair (60,84), d = 100")
check(cyc(60, 84) == 24 and cyc(60, 0) == 60 and cyc(84, 0) == 84
      and cyc(100, 60) == 40 and cyc(100, 84) == 16,
      "[M] the attaining geometry: close far pair, far 4th origin close to one of them")
check(M16 < Fraction(1, 60), "[M] M_16 is below the attained value 1/60")


# ---------------------------------------------------------------------------
# [T] corrected mass-replaced table
# ---------------------------------------------------------------------------
print("=== [T] corrected mass-replaced table ===")

# imported audited 12-digit displays, used at their recorded precision
NNSUM = dec("0.004772077715")
NFCLOSE = dec("0.017251918822")
FFCLOSE = dec("0.077316078224")
S_FAR = dec("0.807772652171")
SIG0_NEAR = dec("0.168674284541")
T2D = dec("0.002894131396569749")
T1 = dec("0.000011299202894421")
FFFAR = dec("0.163989460451")
S2 = dec("0.321530983717791")
KREQ_LO = dec("0.2529485873560844")
KREQ_HI = dec("0.2529485873560845")
TRIPLE_FAR = dec("0.006261562929628340")  # exact-input value per the audit

# conservative window end: the repaired s3ub bracket (R-O5S3-1)
WINDOW_END_CONS = S2 - KREQ_HI
# exact-input window end: R-O5S3N-2 / R-O5O3C-3 (the s3ub note still carries
# the older rounded-P value; both are audited forms, the exact-input one is
# the larger and is used wherever an upper bound on a required constant
# must be valid under either)
WINDOW_END_EXACT_HI = dec("0.0685823965707656")
check(WINDOW_END_CONS > 0 and TRIPLE_FAR < WINDOW_END_CONS,
      "[T] the window [Triple_far, S_2-K_req) is nonempty")
BUDGET_CONS = WINDOW_END_CONS - TRIPLE_FAR
BUDGET_MAX = WINDOW_END_EXACT_HI - TRIPLE_FAR
check(trunc(BUDGET_CONS, 16) == "0.0623208334320781",
      "[T] conservative window budget 0.0623208334320781")
check(trunc(BUDGET_MAX, 16) == "0.0623208336411372",
      "[T] exact-input window budget 0.0623208336411372")

MFAR = Fraction(1, 60)


def table(nnsum, nfclose, ffclose, s_far, sig0_near, t2d, t1, ff_far,
          m_far, x_count, triple_far):
    t2u = t2d + nnsum * (60 * m_far)
    t3u = sig0_near * (ff_far + ffclose) + nfclose * s_far + nfclose * (60 * m_far)
    t4d = P_LOC * ffclose * s_far
    t4m = P_LOC * ffclose * (x_count * m_far)
    total = t1 + t2u + t3u + t4d + t4m
    return t2u, t3u, t4d, t4m, total, triple_far + total


T2U, T3U, T4D, T4M, TOTAL, S3U = table(NNSUM, NFCLOSE, FFCLOSE, S_FAR,
                                      SIG0_NEAR, T2D, T1, FFFAR, MFAR, 89,
                                      TRIPLE_FAR)
check(trunc(T2U, 18) == "0.007666209111569749",
      "[T] corrected T2 bound 0.007666209111569749")
check(trunc(T3U, 17) == "0.07188958613567196",
      "[T] corrected T3 bound 0.07188958613567197")
check(trunc(T4D, 18) == "0.048103280588727724",
      "[T] exact T4 disjoint part 0.048103280588727725")
check(trunc(T4M, 18) == "0.088333269699307839",
      "[T] T4 close-mass part 0.088333269699307840")
check(trunc(TOTAL, 17) == "0.21600364473817169",
      "[T] corrected near-involved bound 0.21600364473817169")
check(trunc(S3U, 17) == "0.22226520766780003",
      "[T] corrected S_3 upper bound 0.22226520766780003")
check(S3U > WINDOW_END_EXACT_HI,
      "[T] the corrected mass bound does NOT close the window")
check(T4M > BUDGET_MAX,
      "[T] the T4 close-mass term alone exceeds the window budget")
check(T4M == Fraction(89, 60) * P_LOC * FFCLOSE,
      "[T] T4 mass term = (89/60) p_loc FFCLOSE_sum")

# the per-origin constant that a closing argument would need (D = 0)
X_MIN = 30
W_LB = 60 * NNSUM + 60 * NFCLOSE + P_LOC * FFCLOSE * X_MIN
check(trunc(W_LB, 18) == "3.107955359172293378",
      "[T] mass weight at X >= 30 is 3.107955359172293378")
M_REQ_UB = BUDGET_MAX / W_LB
check(trunc(M_REQ_UB, 18) == "0.020052036287205380",
      "[T] required mass <= 0.02005203628720522 (D = 0, X >= 30)")
W_89 = 60 * NNSUM + 60 * NFCLOSE + P_LOC * FFCLOSE * 89
check(trunc(W_89, 18) == "6.621435974178470356",
      "[T] mass weight at X <= 89 is 6.621435974178470356")
M_REQ_X89 = BUDGET_MAX / W_89
check(trunc(M_REQ_X89, 18) == "0.009411981613077438",
      "[T] required mass 0.009411981613077363 if X = 89 throughout")
W_MEAN = 60 * NNSUM + 60 * NFCLOSE + P_LOC * FFCLOSE * XMEAN
M_REQ_MEAN = BUDGET_MAX / W_MEAN
check(trunc(M_REQ_MEAN, 18) == "0.011182703986839298",
      "[T] required mass 0.011182703986839208 at the exact mean count")
check(MFAR > M_REQ_MEAN and MFAR > M_REQ_X89,
      "[T] the sharp uniform mass 1/60 exceeds the required mass (mean, X=89)")
check(MFAR < M_REQ_UB,
      "[T] only the optimistic X >= 30 threshold exceeds 1/60")

# robustness: every strict conclusion survives a +-1e-9 perturbation of all
# imported displays (they are 12-digit roundings).
EPS = Fraction(1, 10 ** 9)
for sgn in (1, -1):
    def pert(x):
        return max(Fraction(0), x + sgn * EPS)
    t2u, t3u, t4d, t4m, tot, s3u = table(pert(NNSUM), pert(NFCLOSE),
                                        pert(FFCLOSE), pert(S_FAR),
                                        pert(SIG0_NEAR), pert(T2D), pert(T1),
                                        pert(FFFAR), MFAR, 89, TRIPLE_FAR)
    budget = pert(WINDOW_END_EXACT_HI) - pert(TRIPLE_FAR)
    check(s3u > budget, "[T] robustness: no closure under %+d eps" % sgn)
    if sgn > 0:
        w89 = 60 * pert(NNSUM) + 60 * pert(NFCLOSE) + P_LOC * pert(FFCLOSE) * 89
        check(budget / w89 < MFAR,
              "[T] robustness: required mass (X = 89) < 1/60 under + eps")


# ---------------------------------------------------------------------------
# [P] note pins and semantic mutations
# ---------------------------------------------------------------------------
print("=== [P] note pins ===")

text = NOTE.read_text(encoding="utf-8") if NOTE.exists() else ""
check(bool(text), "[P] note exists")
for token in [
    "O5 stays **OPEN**",
    "0.008114490742530204",
    "0.007721520502662556",
    "1.050892857142857",
    "0.013512660879659473",
    "0.016666666666666666",
    "0.21600364473817169",
    "0.22226520766780003",
    "0.0623208336411372",
    "0.088333269699307839",
    "0.020052036287205380",
    "0.011182703986839298",
    "0.007666209111569749",
    "0.07188958613567196",
    "0.136436550288035563",
    "0.048103280588727724",
    "0.009411981613077438",
    "0.011758656327580273",
    "0.008115914570811786",
    "0.0685823965707656",
    "3.107955359172293378",
    "6.621435974178470356",
    "91",
    "89",
    "59",
    "30",
    "71.393611540443",
    "9705",
]:
    check(token in text, "[P] note contains %r" % token)
check("O5 is proved" not in text and "O5 is closed" not in text
      and "closes O5" not in text,
      "[P] the note does not claim O5 closed")
check("eps = 1/20" in text or "eps=1/20" in text, "[P] the note states eps = 1/20")
check("1/40" not in text and "1/10 noise" not in text, "[P] no other noise rate")

# semantic mutations of the note text must break the pins
mut = text.replace("0.008114490742530204", "0.007721520502662556")
check(mut != text and "0.008114490742530204" not in mut,
      "[P] mutation: replacing the exact P[O_100] by mu* changes the note")
mut2 = text.replace("1.050892857142857", "1.0")
check(mut2 != text, "[P] mutation: replacing the ratio by 1 changes the note")
mut3 = text.replace("0.21600364473817169", "0.172281859845")
check(mut3 != text, "[P] mutation: restoring the failed table value changes the note")

# verifier-side mutation: the run threshold 16 -> 15 changes p_loc
q0 = qvec(0)
p_mut = run_prob(q0, 15)
check(p_mut != P_LOC, "[P] verifier mutation: threshold 16 -> 15 changes p_loc")
# verifier-side mutation: count 60 -> 61 in the T2 weight changes the T2 bound
check(T2D + NNSUM * (61 * MFAR) != T2U, "[P] verifier mutation: T2 count 60 -> 61")


print("ALL CHECKS PASSED (%d checks)" % CHECKS)
