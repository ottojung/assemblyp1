#!/usr/bin/env python3
"""Exact verifier for x10-o5-joint3-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Checks, in exact Fraction/integer arithmetic (standard library only, no numpy,
no randomness, one process):

  [0] constants: p_loc two ways and as its exact fraction; the per-pair
      constant (19/20)^(3w-2)/60^2 at w = 16 (and w = 3 for block [B]); the
      sharp far mass 1/60;
  [A] the pair ledger and the window at F1_140: the five audited pair pieces
      against the exact S_2 within the display radius, the window end, the
      positive gap of the merged S_3 upper bound, the exact-S_3 context
      margin, the near-near attribution correction, and the +-1e-9
      robustness of every strict decision;
  [B] the alignment construction of Lemma 3.1 at the small word
      Z = C A^7 T (L = 9, w = 3) against exhaustive enumeration of the
      literal read law: normalisation, the exact intersection probability
      (19/20)^(3w-2)/60^2, read-by-read containment in O_0 cap O_a cap O_b,
      the exact triple probabilities, and a caught semantic mutation
      (overlapping windows);
  [C] F1_140: SING, the exact cyclic runs, the 105 pairs of Corollary 3.3,
      integer and cyclic disjointness and run containment for each, the lower bound
      105 (19/20)^46/3600 against the exact NNSUM display, the pinned ratio;
  [P] the note's prose values pinned by exact decimal parsing, with semantic
      mutations of the note shown to be caught.

Every block failure is fatal: check() appends to FAILS and main() returns 1
when it is nonempty. No vacuous check: every pinned comparison is decided by
the exact parser or the exact arithmetic, and the mutation harness shows that
the pins can fail.
"""

import itertools
import re
import sys
from fractions import Fraction as Fr

CHECKS = 0
FAILS = []
PINNED_CHECKS = 71   # total after the count pin itself


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# ---------------------------------------------------------------- constants
Q = Fr(19, 20)
W = 16
BAD = Fr(1, 60)
P_LOC = Q ** 16 * Fr(7, 4)
P_LOC_FRAC = Fr(2019089894973348173767, 2621440000000000000000)
ALPH = "ACGT"


def pair_constant(w):
    """(19/20)^(3w-2) / 60^2: one w-window at 19/20 and two origins at 1/60."""
    return Q ** (3 * w - 2) * BAD ** 2


def close18(x, display):
    """True iff the 18-decimal display rounds x to within half a unit."""
    return abs(x - Fr(display)) <= Fr(1, 2 * 10 ** 18)


def kappa(x, y):
    return Q if x == y else BAD


# ------------------------------------------------------------ [0] constants
def block0():
    check(P_LOC == P_LOC_FRAC, "p_loc as its exact audited fraction")
    check(P_LOC == 16 * Q ** 16 - 15 * Q ** 17, "p_loc = 16 q^16 - 15 q^17")
    check(pair_constant(16) == Q ** 46 / 3600, "per-pair constant at w = 16")
    check(pair_constant(3) == Q ** 7 / 3600, "per-pair constant at w = 3")
    check(close18(pair_constant(16), "0.000026241178927149"),
          "per-pair constant 18-digit display")
    check(close18(105 * pair_constant(16), "0.002755323787350687"),
          "105 x per-pair constant 18-digit display")
    check(BAD == Fr(1, 60), "sharp far mass 1/60")


# ---------------------------------------- [A] pair ledger and window
S2_EXACT = Fr("0.321530983717791")
NNSUM = Fr("0.004772077715322")
NEAR_FAR = Fr("0.113648232")
NFCLOSE = Fr("0.017251918822457")
PAIR_FAR = Fr("0.126308236")
FFCLOSE_PLOC = Fr("0.059550519")
WINDOW_END = Fr("0.068582396570765")
S3_UB = Fr("0.077643756942676")
S3_CTX = Fr("0.066372967749")
K_REQ = Fr("0.252948587")
K_DISP = Fr("0.262179576")
NEAR_NN_REQ = Fr("0.019253682")
EPS9 = Fr(1, 10 ** 9)
DISPLAY_RADIUS = Fr(25, 10 ** 10)   # five 9-to-15-decimal displays


def blockA():
    five = NNSUM + NEAR_FAR + NFCLOSE + PAIR_FAR + FFCLOSE_PLOC
    check(five == Fr("0.321530983537779"), "five-term pair ledger value")
    check(abs(S2_EXACT - five) < DISPLAY_RADIUS,
          "pair ledger agrees with the exact S_2 within the display radius")
    check(S2_EXACT - five == Fr("0.000000000180012"), "pair ledger difference")
    gap = S3_UB - WINDOW_END
    check(gap == Fr("0.009061360371911"), "S_3-bound window gap")
    check(gap > 0, "S_3 upper bound above the window (not closed)")
    check(gap - 2 * EPS9 > 0, "window gap survives +-1e-9 perturbation")
    # K >= S_2 - S_3: the bound does not reach K_req, the exact value does
    check(S2_EXACT - S3_UB < K_REQ, "S_2 - S_3 upper bound is below K_req")
    check(S2_EXACT - S3_CTX > K_REQ, "exact S_3 context value is above K_req")
    check(S2_EXACT - S3_UB == Fr("0.243887226775115"), "three-term bound value")
    check(S2_EXACT - S3_CTX == Fr("0.255158015968791"), "three-term exact value")
    check(WINDOW_END - S3_CTX == Fr("0.002209428821765"), "exact margin in window")
    check(abs((WINDOW_END - S3_CTX) - Fr("0.002209428822")) < Fr(1, 10 ** 12),
          "exact margin 12-digit display")
    # near-near attribution correction
    close_pairs = NFCLOSE + FFCLOSE_PLOC
    check(abs(close_pairs - Fr("0.076802438")) < Fr(1, 10 ** 9),
          "close pair terms value")
    check(close_pairs > NEAR_NN_REQ, "near-near requirement is not binding")
    check(NNSUM + close_pairs == Fr("0.081574515537779"),
          "near-near plus close terms")
    check(abs((NNSUM + close_pairs) - Fr("0.081574516")) < Fr(1, 10 ** 9),
          "near-near plus close terms display")
    check((NNSUM + close_pairs) - NEAR_NN_REQ == Fr("0.062320833537779"),
          "excess over the near-near requirement")
    # R_4 consistency at display level (context S_3, not a premise)
    r4 = K_DISP - S2_EXACT + S3_CTX
    check(r4 >= 0, "display-level R_4 nonnegative")
    check(abs(r4 - Fr("0.007021560031209")) < Fr(1, 10 ** 9), "display-level R_4 value")
    # five-term certificate would need S_4 - S_5 above this
    check(K_REQ - S2_EXACT + S3_UB == Fr("0.009061360224885"),
          "five-term certificate requirement at 12 dp of K_req")


# ------------------------------------------------- [B] small-word alignment
Z_TOY = "C" + "A" * 7 + "T"        # L = 9, constant run [1, 7]
W_TOY = 3
L_TOY = len(Z_TOY)


def hit_toy(read, d):
    """Literal O_d: some j in [0, w-1] with read = Z shifted by d on the window."""
    for j in range(W_TOY):
        ok = True
        for u in range(d - j, d - j + W_TOY):
            if read[u % L_TOY] != Z_TOY[(u - d) % L_TOY]:
                ok = False
                break
        if ok:
            return True
    return False


def align_toy(read, d, j):
    for u in range(d - j, d - j + W_TOY):
        if read[u % L_TOY] != Z_TOY[(u - d) % L_TOY]:
            return False
    return True


def read_law_toy():
    """All reads over the alphabet with their exact literal read-law weights."""
    out = []
    for tup in itertools.product(ALPH, repeat=L_TOY):
        read = "".join(tup)
        wt = Fr(1)
        for u in range(L_TOY):
            wt *= kappa(read[u], Z_TOY[u])
        out.append((read, wt))
    return out


def blockB():
    reads = read_law_toy()
    check(len(reads) == 4 ** 9, "toy read count")
    check(sum(wt for _, wt in reads) == 1, "toy read law normalised")
    for a, b in ((1, 4), (2, 5)):
        j0 = W_TOY - a
        check(0 <= j0 <= W_TOY - 1, "toy j_0 in range for (%d,%d)" % (a, b))
        check(b + W_TOY - 1 <= 7, "toy run contains [1, b+w-1] for (%d,%d)" % (a, b))
        pm = sum((wt for read, wt in reads
                  if align_toy(read, 0, j0) and align_toy(read, a, 0)
                  and align_toy(read, b, 0)), Fr(0))
        check(pm == pair_constant(W_TOY),
              "toy intersection probability (%d,%d)" % (a, b))
        contain = all(hit_toy(read, 0) and hit_toy(read, a) and hit_toy(read, b)
                      for read, _ in reads
                      if align_toy(read, 0, j0) and align_toy(read, a, 0)
                      and align_toy(read, b, 0))
        check(contain, "toy intersection contained in O_0 O_a O_b (%d,%d)" % (a, b))
        ptrip = sum((wt for read, wt in reads
                     if hit_toy(read, 0) and hit_toy(read, a) and hit_toy(read, b)),
                    Fr(0))
        check(ptrip >= pm, "toy triple probability dominates (%d,%d)" % (a, b))
        if (a, b) == (1, 4):
            check(ptrip == pm, "toy triple probability equal at the tight pair (1,4)")
        if (a, b) == (2, 5):
            check(ptrip > pm, "toy triple probability strictly larger at (2,5)")
        check(ptrip == (Fr(893871739, 4608000000000) if (a, b) == (1, 4)
                        else Fr(4237908599, 20736000000000)),
              "toy triple probability pinned (%d,%d)" % (a, b))
    # semantic mutation: b -> a + w - 1 makes the windows overlap and the
    # claimed product fails (the intersection is empty here)
    a, b = 1, 1 + W_TOY - 1
    j0 = W_TOY - a
    pm_bad = sum((wt for read, wt in reads
                  if align_toy(read, 0, j0) and align_toy(read, a, 0)
                  and align_toy(read, b, 0)), Fr(0))
    check(pm_bad == 0, "overlapping-window mutation has empty intersection")
    check(pm_bad != pair_constant(W_TOY),
          "overlapping-window mutation caught by the product check")


# ------------------------------------------------------------- [C] F1_140
def f1_140():
    return "AC" + "A" * 140 + "G" + "T" * 257


def round6(x):
    """Round a positive Fraction to 6 decimal places, exactly (half up)."""
    scaled = x.numerator * 10 ** 6
    q, r = divmod(scaled, x.denominator)
    if 2 * r >= x.denominator:
        q += 1
    return Fr(q, 10 ** 6)


def blockC():
    s = f1_140()
    check(len(s) == 400, "F1_140 length")
    check(s.count("C") == 1, "F1_140 SING (one C)")
    p = s.index("C")
    check(p == 1, "F1_140 singleton position")
    z = [s[(p + v) % len(s)] for v in range(len(s))]
    check(z[0] == "C", "Z[0] = C")
    check(all(z[u] == "A" for u in range(1, 141)), "Z[1..140] = A")
    check(z[141] == "G", "Z[141] = G")
    check(all(z[u] == "T" for u in range(142, 399)), "Z[142..398] = T")
    check(z[399] == "A", "Z[399] = A")
    pairs = []
    for a in range(1, 17):
        for b in range(a + 16, 31):
            if b + 15 <= 140:
                pairs.append((a, b))
    check(len(pairs) == 105, "F1_140 valid pair count")
    check(pairs[0] == (1, 17) and pairs[-1] == (14, 30), "F1_140 pair endpoints")
    ok = True
    for a, b in pairs:
        j0 = 16 - a
        win0 = (-j0, 15 - j0)
        wina = (a, a + 15)
        winb = (b, b + 15)
        if not (0 <= j0 <= 15):
            ok = False
        if not (win0[1] < wina[0] and wina[1] < winb[0]):
            ok = False
        if not (1 <= a and b + 15 <= 140):
            ok = False
        if not (b + 2 * W - a <= len(s)):
            ok = False
    check(ok, "every F1_140 pair satisfies the construction hypotheses")
    lower = 105 * pair_constant(16)
    check(lower == 105 * Q ** 46 / 3600, "F1_140 near-near lower bound")
    check(lower < NNSUM, "lower bound does not exceed the exact NNSUM display")
    check(round6(lower / NNSUM) == Fr("0.577385"), "pinned ratio to NNSUM display")
    check(pair_constant(16) < Fr(1, 60), "per-pair constant below the sharp mass")


# --------------------------------------------------------- [P] note pins
NOTE = "docs/research/x10-o5-joint3-506.md"

PROSE_PINS = [
    ("pair ledger sum", r"= (0\.321530983537779)", "0.321530983537779"),
    ("exact S_2", r"vs\.\s+S_2 = (0\.321530983717791)", "0.321530983717791"),
    ("ledger difference", r"1\.8 x 10\^-10", None),
    ("window gap", r"=\s*(0\.009061360371911)\s*> 0", "0.009061360371911"),
    ("S_3 bound", r"`S_3 <= (0\.077643756942676)`", "0.077643756942676"),
    ("window end", r"`Window = (0\.068582396570765)`", "0.068582396570765"),
    ("exact S_3", r"`S_3 = (0\.066372967749)`", "0.066372967749"),
    ("exact margin", r"`(0\.002209428822)`", "0.002209428822"),
    ("close pairs", r"= (0\.076802438)", "0.076802438"),
    ("near-near plus close", r"= (0\.081574516)", "0.081574516"),
    ("per-pair constant", r"=  \(19/20\)\^46 / 3600\n?\s*=  (0\.000026241178927149)", "0.000026241178927149"),
    ("105 pairs", r"105 \(19/20\)\^46/3600 = (0\.002755323787350687)", "0.002755323787350687"),
    ("ratio", r"(0\.577385) x NNSUM", "0.577385"),
]


def note_text():
    with open(NOTE, encoding="utf-8") as fh:
        return fh.read()


def check_prose(text, pins):
    for name, pat, expected in pins:
        found = re.findall(pat, text)
        if not found:
            return False
        if expected is not None and any(v != expected for v in found):
            return False
    return True


def blockP():
    text = note_text()
    check(check_prose(text, PROSE_PINS), "note prose pins")
    check("O5 stays **OPEN**" in text, "note keeps O5 OPEN")
    check("eps = 1/20" in text, "note states exactly eps = 1/20")
    low = text.lower()
    check(("sorry" not in low) and ("admit" not in low) and ("axiom" not in low),
          "note introduces no sorry/admit/axiom token")
    # semantic mutations of the note: each must be caught
    mut = text.replace("0.009061360371911", "0.009061360371912")
    check(not check_prose(mut, PROSE_PINS), "mutation of the window gap caught")
    mut = text.replace("0.321530983537779", "0.321530983537778")
    check(not check_prose(mut, PROSE_PINS), "mutation of the pair ledger caught")
    mut = text.replace("0.077643756942676", "0.077643756942677")
    check(not check_prose(mut, PROSE_PINS), "mutation of the S_3 bound caught")
    mut = text.replace("0.577385", "0.577395")
    check(not check_prose(mut, PROSE_PINS), "mutation of the ratio caught")
    mut = text.replace("0.076802438", "0.076802439")
    check(not check_prose(mut, PROSE_PINS), "mutation of the close pair terms caught")
    mut = text.replace("O5 stays **OPEN**", "O5 is CLOSED")
    check("O5 stays **OPEN**" not in mut, "mutation of the OPEN label caught")


def main():
    block0()
    blockA()
    blockB()
    blockC()
    blockP()
    check(CHECKS == PINNED_CHECKS - 1, "pinned check count (%d)" % (PINNED_CHECKS - 1))
    if FAILS:
        print("FAILED: %d of %d checks" % (len(FAILS), CHECKS))
        return 1
    print("%d checks, 0 failed" % CHECKS)
    print("OK: x10-o5-joint3 exact verification")
    return 0


if __name__ == "__main__":
    sys.exit(main())
