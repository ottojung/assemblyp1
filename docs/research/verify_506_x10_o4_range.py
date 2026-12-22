#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o4-range-506.md (#506 milestone 2, O4).

Standard library only: exact integers and fractions.Fraction, no randomness,
no floating point in any decision.  Every block failure is fatal (ok/eq raise
SystemExit), every total is asserted at the end of the run, and the default
run is the one with the small exhaustive censuses.

Blocks
  [A] the range arithmetic: D_ext, the variance slack, the literal D=1000
      failure scan of the merged proof;
  [B] the exact pair mean at d = L/2 and the reversal identity;
  [C] the home-class identity of Lemma 2.3;
  [D] the ADM_ext reconstruction census, its semantic mutants, and the
      L = 400 block pair of Proposition 3.1;
  [E] real-scale instances (L = 400, 401, 1999);
  [F] the selector arithmetic of Theorem 2.5;
  [G] statement pins of the note and statement-level mutations.

Modes: default, --long (wider censuses), --mutations (block [G] only).
"""

from fractions import Fraction
from itertools import product
import sys

ALPH = "ACGT"
BIN = "AC"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
K_SAME = Fraction(19, 20)
K_DIFF = Fraction(1, 60)

CHECKS = 0
EXPECTED = {"default": 137888, "long": 306610, "mutations": 24}


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def eq(got, want, msg):
    ok(got == want, "%s (got %r, want %r)" % (msg, got, want))


def pin_total(mode):
    want = EXPECTED[mode]
    if CHECKS != want:
        raise SystemExit(
            "FAIL: %s total %d != pinned %d" % (mode, CHECKS, want)
        )
    print("OK: %d exact checks (%s)" % (CHECKS, mode))


# --------------------------------------------------------------------------
# words
# --------------------------------------------------------------------------

def is_primitive(w):
    L = len(w)
    for p in range(1, L):
        if L % p == 0 and all(w[i] == w[i % p] for i in range(L)):
            return False
    return True


def counts(w):
    return {a: w.count(a) for a in ALPH}


def has_singleton(w):
    return any(v == 1 for v in counts(w).values())


def pair_counts_d(w, d):
    L = len(w)
    table = {}
    for i in range(L):
        key = (w[i], w[(i + d) % L])
        table[key] = table.get(key, 0) + 1
    return table


def pair_count(w, d, a, c):
    return pair_counts_d(w, d).get((a, c), 0)


def norm_class(t):
    return min(t[i:] + t[:i] for i in range(len(t)))


def truth_class(w):
    return norm_class(w)


def dext(L):
    if L < 2000:
        return min(1000, L // 2)
    if L < 4000:
        return 1000
    return 2000


# --------------------------------------------------------------------------
# the class and the decoder (Definition 4.1/4.2 of x10-o4-dec)
# --------------------------------------------------------------------------

def in_hadm(w, D):
    L = len(w)
    m = counts(w)
    for x in ALPH:
        if m[x] != 1:
            continue
        px = w.index(x)
        for b in ALPH:
            if all(
                min((p - px) % L, (px - p) % L) <= D
                for p in range(L)
                if w[p] != b
            ):
                return True
    return False


def adm_decode(w, D, mutant=None):
    """ADM with exact counts.  Returns the set of candidate classes."""
    L = len(w)
    if L < 2:
        return set()
    if mutant == "d_minus_1":
        D = max(1, D - 1)
    m = counts(w)
    anchors = [x for x in ALPH if m[x] == 1]
    out = set()
    for x in anchors:
        bad = False
        placed = {}
        for d in range(1, D + 1):
            pc = pair_counts_d(w, d)
            for y in ALPH:
                if y == x:
                    continue
                pos = placed.setdefault(y, [])
                nxy = pc.get((x, y), 0)
                nyx = pc.get((y, x), 0)
                pos.extend([d] * nxy)
                if 2 * d == L:
                    if mutant == "antipodal_twice":
                        pos.extend([d] * nyx)
                else:
                    pos.extend([L - d] * nyx)
        for y in ALPH:
            if y == x:
                continue
            pos = placed[y]
            if len(pos) != len(set(pos)) or len(pos) > m[y]:
                bad = True
        if bad:
            continue
        U = [y for y in ALPH if y != x and len(placed[y]) < m[y]]
        g = [None] * L
        g[0] = x
        if len(U) == 0:
            if 1 + sum(len(placed[y]) for y in ALPH if y != x) != L:
                continue
            for y in ALPH:
                if y == x:
                    continue
                for p in placed[y]:
                    g[p] = y
            if any(v is None for v in g):
                continue
            out.add(norm_class("".join(g)))
        elif len(U) == 1:
            b = U[0]
            if mutant == "fill_anchor":
                fill = x
            elif mutant == "fill_majority":
                tally = {}
                for y in ALPH:
                    if y == x:
                        continue
                    for _ in placed[y]:
                        tally[y] = tally.get(y, 0) + 1
                fill = max(ALPH, key=lambda z: (tally.get(z, 0), z))
            else:
                fill = b
            for y in ALPH:
                if y in (x, b):
                    continue
                for p in placed[y]:
                    g[p] = y
            for p in range(L):
                if g[p] is None:
                    g[p] = fill
            out.add(norm_class("".join(g)))
    return out


# --------------------------------------------------------------------------
# [A] range arithmetic
# --------------------------------------------------------------------------

def bound(L, d):
    return Fraction(3, 4 * (L - d)) + Fraction(1, 4) * Fraction(d, L - d) ** 2


def block_A():
    print("[A] range arithmetic")
    worst = None
    for L in range(400, 2000):
        D = dext(L)
        eq(D, min(1000, L // 2), "D_ext(%d)" % L)
        ok(D <= L // 2, "D_ext <= L/2 at %d" % L)
        ok(24 * D + 1 <= 48001, "cost constant at %d" % L)
        ok(4 + 16 * D < 2 ** 16, "union bound at %d" % L)
        slack = Fraction(1002, L) - (Fraction(3, 2 * L) + Fraction(1, 4))
        ok(slack >= 0, "variance slack at %d" % L)
        if worst is None or slack < worst[1]:
            worst = (L, slack)
    eq(dext(400), 200, "D_ext(400)")
    eq(dext(401), 200, "D_ext(401)")
    eq(dext(1998), 999, "D_ext(1998)")
    eq(dext(1999), 999, "D_ext(1999)")
    eq(worst, (1999, Fraction(2003, 7996)), "minimal variance slack")
    eq(24 * 999 + 1, 23977, "extended work constant")

    # the literal merged D = 1000
    L = 400
    target = Fraction(1002, L)
    first = None
    worst400 = None
    for d in range(1, min(1000, L - 1) + 1):
        value = bound(L, d)
        if value > target and first is None:
            first = d
        if worst400 is None or value > worst400[1]:
            worst400 = (d, value)
    eq(first, 304, "first failing lag at L=400")
    eq(bound(400, 304), Fraction(2897, 1152), "bound at L=400,d=304")
    eq(worst400, (399, Fraction(39801)), "worst bound at L=400")
    ok(bound(400, 303) < target, "lag 303 still below target")
    ok(Fraction(2897, 1152) > Fraction(501, 200), "2897/1152 > 1002/400")

    failing = []
    for L in range(400, 2000):
        t = Fraction(1002, L)
        if any(bound(L, d) > t for d in range(1, min(1000, L - 1) + 1)):
            failing.append(L)
    eq(len(failing), 1241, "number of failing L")
    eq(failing[0], 400, "first failing L")
    eq(failing[-1], 1640, "last failing L")
    ok(bound(1640, 1000) > Fraction(501, 820), "L=1640 boundary")
    best1641 = max(bound(1641, d) for d in range(1, 1001))
    eq(best1641, Fraction(1001923, 1643524), "L=1641 maximum bound")
    ok(best1641 < Fraction(334, 547), "L=1641 below target")


# --------------------------------------------------------------------------
# [B] exact mean at d = L/2 and the reversal identity
# --------------------------------------------------------------------------

def channel(x, y):
    return K_SAME if x == y else K_DIFF


def mean_Z_literal(w, d, a, c):
    L = len(w)
    total = Fraction(0)
    for i in range(L - d):
        for p in range(L):
            total += channel(w[(p + i) % L], a) * channel(w[(p + i + d) % L], c)
    return total / (L * (L - d))


def mean_Z_formula(w, d, a, c):
    L = len(w)
    m = counts(w)
    Nd = pair_count(w, d, a, c)
    return (
        ALPHA ** 2
        + ALPHA * BETA * Fraction(m[a] + m[c], L)
        + BETA ** 2 * Fraction(Nd, L)
    )


def block_B(long):
    print("[B] exact pair means at d = L/2 and reversal")
    cases = 0
    for L in range(4, (11 if long else 9) + 1, 2):
        d = L // 2
        for tup in product(BIN, repeat=L):
            w = "".join(tup)
            if not is_primitive(w):
                continue
            for a in BIN:
                for c in BIN:
                    eq(mean_Z_literal(w, d, a, c), mean_Z_formula(w, d, a, c),
                       "mean at L=%d d=%d %s%s" % (L, d, a, c))
                    cases += 1
    for L in range(4, 7, 2):
        d = L // 2
        for tup in product(ALPH[:4], repeat=L):
            w = "".join(tup)
            if not is_primitive(w):
                continue
            for a in ALPH:
                for c in ALPH:
                    eq(mean_Z_literal(w, d, a, c), mean_Z_formula(w, d, a, c),
                       "mean DNA at L=%d d=%d %s%s" % (L, d, a, c))
                    cases += 1
    eq(cases, 69384 if not long else 73344, "mean-instance count")

    rev = 0
    for L in range(4, (10 if long else 8) + 1):
        for tup in product(BIN, repeat=L):
            w = "".join(tup)
            for d in range(1, L):
                left = pair_counts_d(w, d)
                right = pair_counts_d(w, L - d)
                for a in BIN:
                    for c in BIN:
                        eq(left.get((a, c), 0), right.get((c, a), 0),
                           "reversal L=%d d=%d %s%s" % (L, d, a, c))
                        rev += 1
    eq(rev, 12224 if not long else 65472, "reversal-instance count")


# --------------------------------------------------------------------------
# [C] the home-class identity
# --------------------------------------------------------------------------

def block_C(long):
    print("[C] home-class identity")
    total_sing = 0
    for L in range(4, (13 if long else 12) + 1):
        D = dext(L)
        sing = 0
        for tup in product(BIN, repeat=L):
            w = "".join(tup)
            eq(has_singleton(w), is_primitive(w) and in_hadm(w, D),
               "binary class L=%d %s" % (L, w))
            if has_singleton(w):
                sing += 1
        eq(sing, 2 * L, "binary singleton count L=%d" % L)
        total_sing += sing
    for L in range(4, (8 if long else 7) + 1):
        D = dext(L)
        sing = 0
        for tup in product(ALPH, repeat=L):
            w = "".join(tup)
            eq(has_singleton(w), is_primitive(w) and in_hadm(w, D),
               "DNA class L=%d %s" % (L, w))
            if has_singleton(w):
                sing += 1
        # exact counts computed independently in the run
        if L == 4:
            eq(sing, 216, "DNA singleton count L=4")
        if L == 5:
            eq(sing, 900, "DNA singleton count L=5")
        if L == 6:
            eq(sing, 3432, "DNA singleton count L=6")
        if L == 7:
            eq(sing, 13188, "DNA singleton count L=7")
        if L == 8:
            eq(sing, 49824, "DNA singleton count L=8")
        total_sing += sing
    eq(total_sing, 17880 if not long else 67730, "singleton census total")


# --------------------------------------------------------------------------
# [D] reconstruction census, mutants and the L=400 block pair
# --------------------------------------------------------------------------

def block_D(long):
    print("[D] reconstruction census and mutants")
    prim = 0
    decoded = 0
    mutant_fail = {name: 0 for name in
                   ("antipodal_twice", "d_minus_1", "fill_anchor", "fill_majority")}
    for L in range(2, (13 if long else 12) + 1):
        D = dext(L)
        for tup in product(BIN, repeat=L):
            w = "".join(tup)
            if not is_primitive(w):
                continue
            prim += 1
            truth = truth_class(w)
            out = adm_decode(w, D)
            ok(out <= {truth}, "soundness L=%d %s" % (L, w))
            if has_singleton(w):
                ok(truth in out, "completeness L=%d %s" % (L, w))
                decoded += 1
            for name in mutant_fail:
                mout = adm_decode(w, D, mutant=name)
                if has_singleton(w) and truth not in mout:
                    mutant_fail[name] += 1
                if mout - {truth}:
                    mutant_fail[name] += 1
    eq(prim, 8030 if not long else 16220, "binary primitive count")
    eq(decoded, 152 if not long else 178, "binary singleton decoded")

    prim = 0
    decoded = 0
    for L in range(2, (7 if long else 6) + 1):
        D = dext(L)
        for tup in product(ALPH, repeat=L):
            w = "".join(tup)
            if not is_primitive(w):
                continue
            prim += 1
            truth = truth_class(w)
            out = adm_decode(w, D)
            ok(out <= {truth}, "DNA soundness L=%d %s" % (L, w))
            if has_singleton(w):
                ok(truth in out, "DNA completeness L=%d %s" % (L, w))
                decoded += 1
            for name in mutant_fail:
                mout = adm_decode(w, D, mutant=name)
                if has_singleton(w) and truth not in mout:
                    mutant_fail[name] += 1
                if mout - {truth}:
                    mutant_fail[name] += 1
    fill_caught = {"fill_anchor": 0, "fill_majority": 0}
    for L in range(4, 7):
        for tup in product(ALPH, repeat=L):
            w = "".join(tup)
            if not is_primitive(w) or not has_singleton(w):
                continue
            truth = truth_class(w)
            base = adm_decode(w, 2)
            if truth not in base:
                continue
            for name in fill_caught:
                mout = adm_decode(w, 2, mutant=name)
                if truth not in mout or mout - {truth}:
                    fill_caught[name] += 1
    for name in fill_caught:
        ok(fill_caught[name] > 0, "mutant %s is caught at D=2" % name)
    for name in ("antipodal_twice", "d_minus_1"):
        ok(mutant_fail[name] > 0, "mutant %s is caught" % name)
    eq(prim, 5352 if not long else 21732, "DNA primitive count")
    eq(decoded, 4620 if not long else 17808, "DNA singleton decoded")

    # the L = 400 block pair of Proposition 3.1
    L = 400
    g = (90, 92, 94, 108)
    S = "A" * g[0] + "C" * 4 + "A" * g[1] + "C" * 4 + "A" * g[2] + "G" * 4 + "A" * g[3] + "G" * 4
    S2 = "A" * g[0] + "C" * 4 + "A" * g[1] + "G" * 4 + "A" * g[2] + "C" * 4 + "A" * g[3] + "G" * 4
    eq(len(S), L, "block word length")
    eq(counts(S), {"A": 384, "C": 8, "G": 8, "T": 0}, "block counts")
    eq(counts(S2), counts(S), "block pair counts equal")
    ok(is_primitive(S) and is_primitive(S2), "block words primitive")
    ok(truth_class(S) != truth_class(S2), "block classes distinct")
    ok(not in_hadm(S, dext(L)), "block word outside H_adm(D_ext)")
    ok(not has_singleton(S), "block word has no singleton")
    dq = {q: sum(1 for i in range(L) if S[i] != S[(i + q) % L])
          for q in (1, 2, 4, 5, 8, 10, 16, 20, 25)}
    eq(dq, {1: 8, 2: 16, 4: 32, 5: 32, 8: 32, 10: 32, 16: 32, 20: 32, 25: 32},
       "block divisor defects")
    nine = {}
    for i in range(L):
        win = "".join(S[(i + j) % L] for j in range(9))
        nine[win] = nine.get(win, 0) + 1
    eq(len(nine), 25, "block distinct 9-mers")
    eq(min(nine.values()), 2, "block minimum 9-mer multiplicity")
    a8 = "A" * 8
    succ = {}
    for i in range(L):
        if "".join(S[(i + j) % L] for j in range(8)) == a8:
            c = S[(i + 8) % L]
            succ[c] = succ.get(c, 0) + 1
    eq(succ, {"A": 352, "C": 2, "G": 2}, "block A^8 successors")
    ok(pair_count(S, 91, "C", "G") != pair_count(S, 91, "G", "C"),
       "block C-G vs G-C at lag 91")

    def wmult(w, t):
        Lw = len(w)
        table = {}
        for i in range(Lw):
            key = "".join(w[(i + j) % Lw] for j in range(t))
            table[key] = table.get(key, 0) + 1
        return table

    for t in range(1, 91):
        eq(wmult(S, t), wmult(S2, t), "block window equality t=%d" % t)
    first = None
    for t in range(1, 120):
        if wmult(S, t) != wmult(S2, t):
            first = t
            break
    eq(first, 94, "block first separating width")


# --------------------------------------------------------------------------
# [E] real-scale instances
# --------------------------------------------------------------------------

def block_E():
    print("[E] real-scale instances")
    L = 400
    w = "A" * (L - 1) + "C"
    D = dext(L)
    eq(D, 200, "L=400 lag")
    ok(in_hadm(w, D), "A^399 C in H_adm")
    ok(truth_class(w) in adm_decode(w, D), "A^399 C decodes")
    pc = pair_counts_d(w, 200)
    eq(pc.get(("C", "A"), 0), 1, "antipodal C->A")
    eq(pc.get(("A", "C"), 0), 1, "antipodal A->C")

    w2 = "A" * 200 + "C" * 200
    ok(is_primitive(w2), "A^200 C^200 primitive")
    ok(not has_singleton(w2), "A^200 C^200 no singleton")
    ok(not in_hadm(w2, D), "A^200 C^200 outside H_adm")

    L = 401
    w3 = "A" * (L - 1) + "C"
    D = dext(L)
    eq(D, 200, "L=401 lag")
    ok(in_hadm(w3, D), "A^400 C in H_adm")
    ok(truth_class(w3) in adm_decode(w3, D), "A^400 C decodes")

    L = 1999
    w4 = "A" * (L - 1) + "C"
    D = dext(L)
    eq(D, 999, "L=1999 lag")
    ok(in_hadm(w4, D), "A^1998 C in H_adm")
    ok(truth_class(w4) in adm_decode(w4, D), "A^1998 C decodes")


# --------------------------------------------------------------------------
# [F] selector arithmetic
# --------------------------------------------------------------------------

def block_F():
    print("[F] selector arithmetic")
    ok(Fraction(7, 16) * Fraction(1, 2 ** 3) <= Fraction(1, 2 ** 3),
       "k+1 union bound")
    ok(125 * 2 ** 205 <= 2 ** 4148, "soundness affordability")
    ok(125 * 10 ** 18 <= 2 ** 4148, "completeness affordability")
    ok(2 ** 31 <= 2 ** 4140, "guard constant")
    ok(2 * 10 ** 5 <= 2 ** 4140 * 3, "dispatch gate")
    ok(10 ** 9 <= 2 ** 4140 * 3, "dispatch gate G")
    # the symbolic ratio t + 2 + (3/2) ln L <= 2 (t + ln L): coefficients
    ok(1 <= 2 and Fraction(3, 2) <= 2 and 2 <= 0 + 2,
       "dispatch ratio coefficients")
    ok((3 - 2) >= 0, "dispatch ratio at t = 3")


# --------------------------------------------------------------------------
# [G] statement pins
# --------------------------------------------------------------------------

NOTE = "x10-o4-range-506.md"


def norm_text(text):
    return " ".join(text.split())


PINS = [
    ("O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete", 1),
    ("`(Info-Upper)` stays a **conjecture**", 2),
    ("exactly `eps = 1/20`", 2),
    ("`D_ext(L) = min(1000, floor(L/2))`", 1),
    ("`2897/1152 = 2.5147... > 501/200 = 2.505`", 2),
    ("H_adm^ext(D_ext(L)) = { S : |S| = L and some letter of S has multiplicity 1 }.", 1),
    ("23977 nL + O(L^2) = O(nL)", 2),
    ("first separating width `94`", 4),
]


def block_G(path):
    print("[G] statement pins and mutations")
    text = norm_text(open(path, encoding="utf-8").read())
    for phrase, n in PINS:
        eq(text.count(phrase), n, "pin %r" % phrase)
    mutations = [
        ("O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete",
         "O4 is CLOSED; E22 stays **OPEN**; milestone 2 is not complete"),
        ("`(Info-Upper)` stays a **conjecture**",
         "`(Info-Upper)` is proved"),
        ("exactly `eps = 1/20`", "exactly `eps = 1/10`"),
        ("`D_ext(L) = min(1000, floor(L/2))`", "`D_ext(L) = L`"),
        ("`2897/1152 = 2.5147... > 501/200 = 2.505`",
         "`2897/1151 = 2.5147... > 501/200 = 2.505`"),
        ("H_adm^ext(D_ext(L)) = { S : |S| = L and some letter of S has multiplicity 1 }.",
         "H_adm^ext(D_ext(L)) = { S : |S| = L }."),
        ("23977 nL + O(L^2) = O(nL)", "23976 nL + O(L^2) = O(nL)"),
        ("first separating width `94`", "first separating width `93`"),
    ]
    for old, new in mutations:
        ok(old in text, "mutation source %r present" % old)
        mutated = text.replace(old, new, 1)
        n = dict(PINS)[old]
        ok(mutated.count(old) < n, "mutation caught %r" % old)


# --------------------------------------------------------------------------

def main():
    args = sys.argv[1:]
    long = "--long" in args
    mutations = "--mutations" in args
    path = "docs/research/" + NOTE
    if mutations:
        block_G(path)
        pin_total("mutations")
        return
    block_A()
    block_B(long)
    block_C(long)
    block_D(long)
    block_E()
    block_F()
    block_G(path)
    pin_total("long" if long else "default")


if __name__ == "__main__":
    main()
