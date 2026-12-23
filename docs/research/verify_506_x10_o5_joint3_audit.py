#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-joint3-506.md (#506 milestone 2, eps = 1/20, O5).

Written from the definitions for the audit; it imports no repository module and
shares no code with verify_506_x10_o5_joint3.py. Standard library only, exact
Fraction/integer arithmetic, no numpy, no randomness, one process.

Checks:
  [0] exact constants: p_loc as (19/20)^16 (7/4), its audited fraction and its
      inclusion-exclusion form; the per-pair constant and its per-origin
      factorisation; the sharp far mass;
  [A] the pair-ledger arithmetic from the imported displays, the display
      radius, the window gap (also against the upper end of the window
      bracket), the exact-S_3 context margin, the near-near attribution, the
      display-level R_4, the five-term requirement, and C(399,4);
  [B] exhaustive enumeration of the literal read law on small circular words:
      normalisation, the alignment-intersection product of Lemma 3.1, the
      containment in the triple-hit event, the exact triple probabilities, and
      an overlapping-window instance where the product equality fails (the
      repaired hypothesis);
  [C] F1_140: SING, the exact runs, the 105 pairs (by an independent filter),
      run containment, integer and cyclic disjointness, the per-pair constant,
      the aggregate lower bound against NNSUM, and the pinned ratio;
  [D] document hygiene: O5 stays OPEN, exactly eps = 1/20, no numpy in the
      target verifier, no sorry/admit/axiom tokens, the repaired values present,
      the E23 label still OPEN, and the target verifier's pinned count.

Every failure is fatal (main returns 1). The default run is a few seconds and a
few tens of MB.
"""

import itertools
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

CHECKS = 0
FAILS = []
PINNED_CHECKS = 72

Q = F(19, 20)
BAD = F(1, 60)
W = 16
ALPH = "ACGT"


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def kappa(x, y):
    return Q if x == y else BAD


def round_half_up(x, places):
    scale = 10 ** places
    n = x.numerator * scale
    d = x.denominator
    q, r = divmod(n, d)
    if 2 * r >= d:
        q += 1
    return F(q, scale)


# ---------------------------------------------------------------- [0] constants
def block_constants():
    ploc = Q ** W * F(7, 4)
    check(ploc == F(2019089894973348173767, 2621440000000000000000),
          "p_loc equals the audited exact fraction")
    check(ploc == 16 * Q ** W - 15 * Q ** (W + 1),
          "p_loc equals 16 q^16 - 15 q^17")
    check(abs(ploc - F("0.770221670140590")) <= F(1, 2 * 10 ** 15),
          "p_loc 15-digit display")
    pair = Q ** (3 * W - 2) * BAD ** 2
    check(pair == Q ** 46 / 3600, "per-pair constant is (19/20)^46/3600")
    check(pair == Q ** W * (Q ** (W - 1) / 60) ** 2,
          "per-pair constant factorises into one window and two close-origin factors")
    check(abs(Q ** (W - 1) - F("0.463291230")) <= F(1, 2 * 10 ** 9),
          "per-close-origin factor (19/20)^15 display")
    check(abs(pair - F("0.000026241178927149")) <= F(1, 2 * 10 ** 18),
          "per-pair constant 18-digit display")
    check(BAD == F(1, 60), "sharp far mass 1/60")


# ------------------------------------------------------- [A] ledger arithmetic
def block_ledger():
    nns = F("0.004772077715322")
    near_far = F("0.113648232")
    nfclose = F("0.017251918822457")
    pair_far = F("0.126308236")
    ffclose = F("0.059550519")
    s2 = F("0.321530983717791")
    five = nns + near_far + nfclose + pair_far + ffclose
    check(five == F("0.321530983537779"), "five-term ledger sum")
    diff = s2 - five
    check(diff == F("0.000000000180012"), "ledger difference 1.80012e-10")
    radius = 3 * F(5, 10 ** 10) + 2 * F(5, 10 ** 16)
    check(diff < radius, "difference within the actual display radii")
    window = F("0.068582396570765")
    window_hi = F("0.0685823965707656")
    s3ub = F("0.077643756942676")
    s3ctx = F("0.066372967749")
    check(s3ub - window == F("0.009061360371911"), "window gap display")
    check(s3ub - window_hi > 0,
          "window gap positive even at the upper end of the window bracket")
    check(window - s3ctx == F("0.002209428821765"), "exact-S_3 context margin")
    check(abs((window - s3ctx) - F("0.002209428822")) <= F(1, 2 * 10 ** 12),
          "context margin 12-digit rounding")
    close = nfclose + ffclose
    check(abs(close - F("0.076802438")) <= F(5, 10 ** 10),
          "close pair terms against their display")
    check(close > F("0.019253682"),
          "close terms alone exceed the order-3 lower-bound target")
    check(abs((nns + close) - F("0.081574516")) <= F(5, 10 ** 10),
          "near-near plus close against their display")
    check((nns + close) - F("0.019253682") == F("0.062320833537779"),
          "excess over the lower-bound target")
    kreq = F("0.252948587")
    check(abs((s2 - window) - kreq) <= F(5, 10 ** 10),
          "K_req display consistent with S_2 minus the window")
    r4 = F("0.262179576") - s2 + s3ctx
    check(r4 >= 0, "display-level R_4 nonnegative")
    check(r4 == F("0.007021560031209"), "display-level R_4 value")
    check(kreq - s2 + s3ub == F("0.009061360224885"),
          "five-term certificate requirement at the K_req display")
    n4 = 399 * 398 * 397 * 396 // 24
    check(n4 == 1040232501, "C(399,4) = 1040232501 (repaired)")


# --------------------------------------------- [B] exhaustive small-word audit
def union_spans(Z, origins, w):
    L = len(Z)
    out = set()
    for d in origins:
        out.update((d + k) % L for k in range(-w + 1, w))
    return sorted(out)


def align_ok(asg, Z, d, j, w):
    L = len(Z)
    for k in range(w):
        u = (d - j + k) % L
        if asg[u] != Z[(u - d) % L]:
            return False
    return True


def hit_ok(asg, Z, d, w):
    return any(align_ok(asg, Z, d, j, w) for j in range(w))


def enumerate_counts(Z, positions, predicates):
    """Count assignments on `positions` by number of matches with Z and predicate."""
    names = list(predicates)
    counts = {name: [0] * (len(positions) + 1) for name in names}
    for letters in itertools.product(ALPH, repeat=len(positions)):
        asg = dict(zip(positions, letters))
        m = sum(1 for u, c in asg.items() if c == Z[u])
        for name, pred in predicates.items():
            if pred(asg):
                counts[name][m] += 1
    return counts


def counts_prob(counts):
    n = len(counts) - 1
    return sum(F(cnt) * Q ** m * BAD ** (n - m) for m, cnt in enumerate(counts))


def block_small_words():
    Z = "C" + "A" * 7 + "T"
    w = 3
    pairs = [(1, 4), (2, 5)]
    positions = union_spans(Z, [0, 1, 2, 4, 5], w)
    predicates = {"all": lambda asg: True}
    for a, b in pairs:
        j0 = w - a
        predicates["align_%d_%d" % (a, b)] = (
            lambda asg, a=a, b=b, j0=j0:
            align_ok(asg, Z, 0, j0, w) and align_ok(asg, Z, a, 0, w)
            and align_ok(asg, Z, b, 0, w))
        predicates["trip_%d_%d" % (a, b)] = (
            lambda asg, a=a, b=b:
            hit_ok(asg, Z, 0, w) and hit_ok(asg, Z, a, w) and hit_ok(asg, Z, b, w))
        predicates["miss_%d_%d" % (a, b)] = (
            lambda asg, a=a, b=b, j0=j0:
            align_ok(asg, Z, 0, j0, w) and align_ok(asg, Z, a, 0, w)
            and align_ok(asg, Z, b, 0, w)
            and not (hit_ok(asg, Z, 0, w) and hit_ok(asg, Z, a, w)
                     and hit_ok(asg, Z, b, w)))
    counts = enumerate_counts(Z, positions, predicates)
    check(counts_prob(counts["all"]) == 1, "toy read law normalised")
    pins = {(1, 4): F(893871739, 4608000000000),
            (2, 5): F(4237908599, 20736000000000)}
    for a, b in pairs:
        pa = counts_prob(counts["align_%d_%d" % (a, b)])
        check(pa == Q ** (3 * w - 2) * BAD ** 2,
              "toy alignment intersection equals the product (%d,%d)" % (a, b))
        check(sum(counts["miss_%d_%d" % (a, b)]) == 0,
              "toy alignment intersection contained in O_0 O_a O_b (%d,%d)" % (a, b))
        trip = counts_prob(counts["trip_%d_%d" % (a, b)])
        check(trip == pins[(a, b)],
              "toy triple probability pinned (%d,%d)" % (a, b))
        if (a, b) == (1, 4):
            check(trip == pa, "toy triple equals the intersection at (1,4)")
        else:
            check(trip > pa, "toy triple strictly larger at (2,5)")

    # An overlapping-window instance: the product equality needs the repaired
    # cyclic hypothesis b + 2w - a <= L.
    Z2 = "C" + "A" * 7
    w2 = 2
    a2 = 1
    for b2, disjoint in ((5, True), (6, False)):
        check((b2 + 2 * w2 - a2 <= len(Z2)) == disjoint,
              "cyclic condition decides disjointness (b = %d)" % b2)
        positions2 = union_spans(Z2, [0, a2, b2], w2)
        j0 = w2 - a2
        preds2 = {
            "align": lambda asg, b=b2, j0=j0:
                align_ok(asg, Z2, 0, j0, w2) and align_ok(asg, Z2, a2, 0, w2)
                and align_ok(asg, Z2, b, 0, w2),
            "trip": lambda asg, b=b2:
                hit_ok(asg, Z2, 0, w2) and hit_ok(asg, Z2, a2, w2)
                and hit_ok(asg, Z2, b, w2),
        }
        c2 = enumerate_counts(Z2, positions2, preds2)
        pa2 = counts_prob(c2["align"])
        trip2 = counts_prob(c2["trip"])
        prod2 = Q ** (3 * w2 - 2) * BAD ** 2
        if disjoint:
            check(pa2 == prod2, "disjoint case has the product equality")
        else:
            check(pa2 != prod2, "overlapping case refutes the product equality")
            check(pa2 == prod2 / Q,
                  "overlapping case has exactly one doubly counted 19/20")
            check(trip2 >= prod2,
                  "overlapping case still has the lower-bound direction")


# ------------------------------------------------------------- [C] F1_140
def block_f1():
    s = "AC" + "A" * 140 + "G" + "T" * 257
    check(len(s) == 400, "F1_140 length")
    check([i for i, c in enumerate(s) if c == "C"] == [1], "F1_140 has one C at 1")
    Z = [s[(1 + v) % 400] for v in range(400)]
    check(Z[0] == "C", "Z[0] = C")
    check(all(Z[u] == "A" for u in range(1, 141)), "Z[1..140] = A")
    check(Z[141] == "G", "Z[141] = G")
    check(all(Z[u] == "T" for u in range(142, 399)), "Z[142..398] = T")
    check(Z[399] == "A", "Z[399] = A")
    near = set(range(1, 31)) | set(range(370, 400))
    pairs = []
    for a in range(1, 400):
        if a not in near or a > W:
            continue
        for b in range(a + W, 400):
            if b not in near:
                continue
            if b + W - 1 > 140:
                continue
            if any(Z[u] != "A" for u in range(1, b + W)):
                continue
            if b + 2 * W - a > 400:
                continue
            pairs.append((a, b))
    check(len(pairs) == 105, "F1_140 run-subclass pair count")
    check(set(pairs) == {(a, b) for a in range(1, 15) for b in range(a + 16, 31)},
          "F1_140 pair set equals {1 <= a <= 14, a+16 <= b <= 30}")
    ok = True
    for a, b in pairs:
        j0 = W - a
        if not (0 <= j0 <= W - 1):
            ok = False
        if not (b + W - 1 < 400 + a - W):
            ok = False
        if not (a + W - 1 < b):
            ok = False
    check(ok, "every F1_140 pair satisfies the repaired cyclic hypotheses")
    pair = Q ** 46 / 3600
    lower = 105 * pair
    check(abs(lower - F("0.002755323787350687")) <= F(1, 2 * 10 ** 18),
          "105 times the per-pair constant display")
    nns = F("0.004772077715322")
    check(lower < nns, "lower bound does not exceed the NNSUM display")
    ratio = lower / nns
    check(round_half_up(ratio, 6) == F("0.577385"), "pinned ratio to NNSUM")
    check(ratio > F("0.5773845"), "ratio rounds up from above the boundary")


# --------------------------------------------------------- [D] document hygiene
def block_docs():
    note = (HERE / "x10-o5-joint3-506.md").read_text(encoding="utf-8")
    check("O5 stays **OPEN**" in note, "note keeps O5 OPEN")
    check("eps = 1/20" in note, "note states exactly eps = 1/20")
    rates = set(re.findall(r"eps\s*=\s*([0-9]+/[0-9]+)", note))
    check(rates == {"1/20"}, "no other noise rate appears")
    low = note.lower()
    check("import numpy" not in low, "note imports no numpy")
    for token in ("sorry", "admit", "axiom"):
        check(re.search(r"\b%s\b" % token, low) is None,
              "note contains no %s token" % token)
    check("1040232501" in note, "repaired C(399,4) present")
    check("1047465000" not in note, "wrong C(399,4) removed")
    check("b + 2w - a <= L" in note, "repaired cyclic hypothesis stated")
    ver = (HERE / "verify_506_x10_o5_joint3.py").read_text(encoding="utf-8")
    check(re.search(r"^\s*(?:import|from)\s+numpy", ver, re.M) is None,
          "target verifier imports no numpy")
    m = re.search(r"PINNED_CHECKS\s*=\s*(\d+)", ver)
    check(m is not None, "target verifier declares a pinned check count")
    if m is not None:
        run = subprocess.run([sys.executable, str(HERE / "verify_506_x10_o5_joint3.py")],
                             cwd=str(ROOT), capture_output=True, text=True, timeout=900)
        check(run.returncode == 0, "target verifier exits 0")
        check(("%s checks, 0 failed" % m.group(1)) in run.stdout,
              "target verifier prints the pinned count")
        check("OK: x10-o5-joint3" in run.stdout, "target verifier prints OK")
    gap = (HERE / "m2-gap-map-506.md").read_text(encoding="utf-8")
    e23 = gap.split("ENTRY E23", 1)[1].split("\n\n", 1)[0]
    check("LABEL: OPEN" in e23, "E23 label stays OPEN")
    check("### O5." in gap, "O5 section present")
    o5 = gap.split("### O5.", 1)[1].split("### O6.", 1)[0]
    check("O5 stays **OPEN**" in o5, "O5 section keeps the OPEN statement")


def main():
    block_constants()
    block_ledger()
    block_small_words()
    block_f1()
    block_docs()
    check(CHECKS == PINNED_CHECKS - 1,
          "pinned audit check count (%d before this pin)" % (PINNED_CHECKS - 1))
    if FAILS:
        print("FAILED: %d of %d audit checks" % (len(FAILS), CHECKS))
        return 1
    print("OK: x10-o5-joint3 audit: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
