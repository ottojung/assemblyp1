#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-range-506.md (#506, O4).

Written from the definitions of the merged notes; no code of the audited
verifier (verify_506_x10_o4_range.py) is reused in any check.  Standard
library only: exact integers and fractions.Fraction, no randomness, no
floating point in any decision.  Every check failure is fatal (raises).

Blocks
  [A] range arithmetic: D_ext, the variance slack, the literal D = 1000
      failure scan (first lag, worst lag, exact failing set, boundaries);
  [B] the reversal identity and the antipodal symmetry of the pair counts;
  [C] the exact mean of the pair statistic against its closed form;
  [D] the home-class identity at D = floor(L/2);
  [E] the ADM decoder census on exact counts (sound; complete on
      singleton-letter words);
  [F] real-scale instances (L = 400, 401, 1999);
  [G] the L = 400 block pair of Proposition 3.1;
  [H] selector arithmetic and the repaired 2^4120 display;
  [I] exact full-line pins of the note with statement mutations;
  [J] a black-box mutation matrix on verify_506_x10_o4_range.py.

Peak memory is a few MB; the default run is well under 20 minutes.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NOTE = HERE / "x10-o4-range-506.md"
TARGET_VERIFIER = HERE / "verify_506_x10_o4_range.py"

ALPH = "ACGT"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
K_SAME = Fraction(19, 20)
K_DIFF = Fraction(1, 60)

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def eq(got, want, msg):
    check(got == want, "%s (got %r, want %r)" % (msg, got, want))


# --------------------------------------------------------------------------
# words, counts, classes
# --------------------------------------------------------------------------

def multiplicities(word):
    return {a: word.count(a) for a in ALPH}


def has_singleton_letter(word):
    return any(v == 1 for v in multiplicities(word).values())


def minimal_period(word):
    n = len(word)
    for p in range(1, n + 1):
        if n % p == 0 and all(word[i] == word[i % p] for i in range(n)):
            return p
    return n


def is_primitive(word):
    return minimal_period(word) == len(word)


def least_rotation(word):
    """Booth's algorithm: the lexicographically least rotation, O(n)."""
    n = len(word)
    doubled = word + word
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = doubled[i + k], doubled[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = i + k + 1
            if i == j:
                i += 1
        else:
            j = j + k + 1
            if i == j:
                j += 1
        k = 0
    start = min(i, j)
    return doubled[start:start + n]


def lag_table(word, d):
    n = len(word)
    table = {}
    for i in range(n):
        key = (word[i], word[(i + d) % n])
        table[key] = table.get(key, 0) + 1
    return table


def lag_count(word, d, a, c):
    return lag_table(word, d).get((a, c), 0)


def window_multiset(word, width):
    n = len(word)
    return sorted("".join(word[(i + t) % n] for t in range(width))
                  for i in range(n))


def multiplier_map(word, width):
    table = {}
    n = len(word)
    for i in range(n):
        key = "".join(word[(i + t) % n] for t in range(width))
        table[key] = table.get(key, 0) + 1
    return table


# --------------------------------------------------------------------------
# the home class (Definition 4.1) and the decoder (Definition 4.2)
# --------------------------------------------------------------------------

def in_home_class(word, D):
    n = len(word)
    mult = multiplicities(word)
    for x in ALPH:
        if mult[x] != 1:
            continue
        px = word.index(x)
        for b in ALPH:
            far = False
            for p in range(n):
                if word[p] == b:
                    continue
                if min((p - px) % n, (px - p) % n) > D:
                    far = True
                    break
            if not far:
                return True
    return False


def adm_decoder(word, D):
    """Return the set of candidate rotation classes of ADM at lag D."""
    n = len(word)
    if n < 2:
        return set()
    mult = multiplicities(word)
    candidates = set()
    for x in ALPH:
        if mult[x] != 1:
            continue
        placed = {y: [] for y in ALPH if y != x}
        for d in range(1, D + 1):
            table = lag_table(word, d)
            for y in placed:
                n_xy = table.get((x, y), 0)
                n_yx = table.get((y, x), 0)
                placed[y].extend([d] * n_xy)
                if 2 * d != n:
                    placed[y].extend([n - d] * n_yx)
                # at the antipodal lag the two directions are one position
        bad = False
        for y, positions in placed.items():
            if len(set(positions)) != len(positions):
                bad = True
            if len(positions) > mult[y]:
                bad = True
        if bad:
            continue
        missing = [y for y in placed if len(placed[y]) < mult[y]]
        if len(missing) >= 2:
            continue
        g = [None] * n
        g[0] = x
        if not missing:
            if 1 + sum(len(placed[y]) for y in placed) != n:
                continue
            for y, positions in placed.items():
                for p in positions:
                    g[p] = y
            if any(v is None for v in g):
                continue
        else:
            b = missing[0]
            for y, positions in placed.items():
                if y == b:
                    continue
                for p in positions:
                    g[p] = y
            for p in range(n):
                if g[p] is None:
                    g[p] = b
        candidates.add(least_rotation("".join(g)))
    return candidates


# --------------------------------------------------------------------------
# [A] range arithmetic
# --------------------------------------------------------------------------

def displayed_bound(L, d):
    return Fraction(3, 4 * (L - d)) + Fraction(1, 4) * Fraction(d, L - d) ** 2


def block_A():
    print("[A] range arithmetic")
    worst = None
    for L in range(400, 2000):
        D = min(1000, L // 2)
        eq(D, L // 2, "D_ext(%d) is floor(L/2)" % L)
        check(D <= L // 2, "D_ext <= L/2 at %d" % L)
        check(4 + 16 * D < 2 ** 16, "union bound at %d" % L)
        check(24 * D + 1 <= 23977, "work constant at %d" % L)
        slack = Fraction(1002, L) - (Fraction(3, 2 * L) + Fraction(1, 4))
        check(slack > 0, "variance slack at %d" % L)
        if worst is None or slack < worst[1]:
            worst = (L, slack)
    eq(worst, (1999, Fraction(2003, 7996)), "minimal variance slack")
    eq((min(1000, 400 // 2), min(1000, 401 // 2), min(1000, 1998 // 2),
        min(1000, 1999 // 2)), (200, 200, 999, 999), "D_ext boundary values")

    target = Fraction(1002, 400)
    first = None
    worst400 = None
    for d in range(1, min(1000, 399) + 1):
        value = displayed_bound(400, d)
        if value > target and first is None:
            first = d
        if worst400 is None or value > worst400[1]:
            worst400 = (d, value)
    eq(first, 304, "first failing lag at L=400")
    eq(displayed_bound(400, 304), Fraction(2897, 1152), "L=400,d=304")
    eq(Fraction(2897, 1152) > Fraction(501, 200), True, "2897/1152 > 501/200")
    check(displayed_bound(400, 303) < target, "lag 303 below target")
    eq(worst400, (399, Fraction(39801)), "worst lag at L=400")

    failing = []
    for L in range(400, 2000):
        bound = Fraction(1002, L)
        if any(displayed_bound(L, d) > bound
               for d in range(1, min(1000, L - 1) + 1)):
            failing.append(L)
    eq(failing, list(range(400, 1641)), "failing L set is exactly [400,1640]")
    check(displayed_bound(1640, 1000) > Fraction(501, 820), "L=1640 boundary")
    eq(displayed_bound(1640, 1000), Fraction(3131, 5120), "L=1640 value")
    best1641 = max(displayed_bound(1641, d) for d in range(1, 1001))
    eq(best1641, Fraction(1001923, 1643524), "L=1641 maximum")
    check(best1641 < Fraction(334, 547), "L=1641 boundary")


# --------------------------------------------------------------------------
# [B] reversal identity and antipodal symmetry
# --------------------------------------------------------------------------

def block_B():
    print("[B] reversal identity")
    instances = 0
    for L in range(4, 10):
        for letters in product("AC", repeat=L):
            word = "".join(letters)
            for d in range(1, L):
                forward = lag_table(word, d)
                backward = lag_table(word, L - d)
                for a in "AC":
                    for c in "AC":
                        eq(forward.get((a, c), 0), backward.get((c, a), 0),
                           "reversal L=%d d=%d %s%s" % (L, d, a, c))
                        instances += 1
    eq(instances, 28608, "reversal instances")
    for L in range(4, 11, 2):
        for letters in product("AC", repeat=L):
            word = "".join(letters)
            table = lag_table(word, L // 2)
            for a in "AC":
                for c in "AC":
                    eq(table.get((a, c), 0), table.get((c, a), 0),
                       "antipodal L=%d %s%s" % (L, a, c))


# --------------------------------------------------------------------------
# [C] exact mean against the closed form
# --------------------------------------------------------------------------

def mean_literal(word, d, a, c):
    L = len(word)
    total = Fraction(0)
    for start in range(L):
        for i in range(L - d):
            x = word[(start + i) % L]
            y = word[(start + i + d) % L]
            total += (K_SAME if x == a else K_DIFF) * (K_SAME if y == c else K_DIFF)
    return total / (L * (L - d))


def mean_closed(word, d, a, c):
    L = len(word)
    mult = multiplicities(word)
    return (ALPHA ** 2
            + ALPHA * BETA * Fraction(mult[a] + mult[c], L)
            + BETA ** 2 * Fraction(lag_count(word, d, a, c), L))


def block_C():
    print("[C] exact pair mean")
    instances = 0
    for L in range(3, 8):
        for letters in product("AC", repeat=L):
            word = "".join(letters)
            for d in range(1, L):
                for a in "AC":
                    for c in "AC":
                        eq(mean_literal(word, d, a, c),
                           mean_closed(word, d, a, c),
                           "mean L=%d d=%d %s%s" % (L, d, a, c))
                        instances += 1
    for L in range(4, 6):
        for letters in product(ALPH, repeat=L):
            word = "".join(letters)
            for d in range(1, L):
                for a in ALPH:
                    for c in ALPH:
                        eq(mean_literal(word, d, a, c),
                           mean_closed(word, d, a, c),
                           "DNA mean L=%d d=%d %s%s" % (L, d, a, c))
                        instances += 1
    eq(instances, 82944, "mean instances")


# --------------------------------------------------------------------------
# [D] home-class identity
# --------------------------------------------------------------------------

def block_D():
    print("[D] home-class identity")
    total = 0
    for L in range(4, 13):
        D = L // 2
        sing = 0
        for letters in product("AC", repeat=L):
            word = "".join(letters)
            eq(has_singleton_letter(word),
               is_primitive(word) and in_home_class(word, D),
               "binary home L=%d %s" % (L, word))
            if has_singleton_letter(word):
                sing += 1
        eq(sing, 2 * L, "binary singleton count L=%d" % L)
        total += sing
    for L in range(4, 8):
        D = L // 2
        sing = 0
        for letters in product(ALPH, repeat=L):
            word = "".join(letters)
            eq(has_singleton_letter(word),
               is_primitive(word) and in_home_class(word, D),
               "DNA home L=%d %s" % (L, word))
            if has_singleton_letter(word):
                sing += 1
        total += sing
    eq(total, 17880, "singleton census total")


# --------------------------------------------------------------------------
# [E] decoder census
# --------------------------------------------------------------------------

def block_E():
    print("[E] decoder census")
    prim = 0
    decoded = 0
    for L in range(2, 13):
        D = L // 2
        for letters in product("AC", repeat=L):
            word = "".join(letters)
            if not is_primitive(word):
                continue
            prim += 1
            truth = least_rotation(word)
            out = adm_decoder(word, D)
            check(out <= {truth}, "binary soundness L=%d %s" % (L, word))
            if has_singleton_letter(word):
                check(truth in out, "binary completeness L=%d %s" % (L, word))
                decoded += 1
    eq(prim, 8030, "binary primitive count")
    eq(decoded, 152, "binary decoded")
    prim = 0
    decoded = 0
    for L in range(2, 7):
        D = L // 2
        for letters in product(ALPH, repeat=L):
            word = "".join(letters)
            if not is_primitive(word):
                continue
            prim += 1
            truth = least_rotation(word)
            out = adm_decoder(word, D)
            check(out <= {truth}, "DNA soundness L=%d %s" % (L, word))
            if has_singleton_letter(word):
                check(truth in out, "DNA completeness L=%d %s" % (L, word))
                decoded += 1
    eq(prim, 5352, "DNA primitive count")
    eq(decoded, 4620, "DNA decoded")


# --------------------------------------------------------------------------
# [F] real-scale instances
# --------------------------------------------------------------------------

def block_F():
    print("[F] real-scale instances")
    L = 400
    word = "A" * (L - 1) + "C"
    D = L // 2
    check(in_home_class(word, D), "A^399 C in the home class")
    check(least_rotation(word) in adm_decoder(word, D), "A^399 C decodes")
    table = lag_table(word, 200)
    eq(table.get(("C", "A"), 0), 1, "antipodal C->A")
    eq(table.get(("A", "C"), 0), 1, "antipodal A->C")
    eq(table.get(("C", "A"), 0), table.get(("A", "C"), 0), "antipodal symmetry")

    word2 = "A" * 200 + "C" * 200
    check(is_primitive(word2), "A^200 C^200 primitive")
    check(not has_singleton_letter(word2), "A^200 C^200 no singleton")
    check(not in_home_class(word2, D), "A^200 C^200 outside the home class")

    L = 401
    word3 = "A" * (L - 1) + "C"
    D = L // 2
    eq(D, 200, "L=401 lag")
    check(least_rotation(word3) in adm_decoder(word3, D), "A^400 C decodes")

    L = 1999
    word4 = "A" * (L - 1) + "C"
    D = L // 2
    eq(D, 999, "L=1999 lag")
    check(least_rotation(word4) in adm_decoder(word4, D), "A^1998 C decodes")


# --------------------------------------------------------------------------
# [G] the L = 400 block pair
# --------------------------------------------------------------------------

BLOCK_L = 400
BLOCK_GAPS = (90, 92, 94, 108)


def block_word(swap):
    g0, g1, g2, g3 = BLOCK_GAPS
    if swap:
        return ("A" * g0 + "C" * 4 + "A" * g1 + "G" * 4
                + "A" * g2 + "C" * 4 + "A" * g3 + "G" * 4)
    return ("A" * g0 + "C" * 4 + "A" * g1 + "C" * 4
            + "A" * g2 + "G" * 4 + "A" * g3 + "G" * 4)


def block_G():
    print("[G] the L = 400 block pair")
    S = block_word(False)
    S2 = block_word(True)
    eq(len(S), BLOCK_L, "block word length")
    eq(len(S2), BLOCK_L, "block mate length")
    eq(multiplicities(S), {"A": 384, "C": 8, "G": 8, "T": 0}, "block counts")
    eq(multiplicities(S2), multiplicities(S), "block mate counts")
    check(is_primitive(S) and is_primitive(S2), "block words primitive")
    check(least_rotation(S) != least_rotation(S2), "block classes distinct")
    check(not has_singleton_letter(S), "block word has no singleton")
    check(not in_home_class(S, BLOCK_L // 2), "block word outside the home class")

    dq = {q: sum(1 for i in range(BLOCK_L) if S[i] != S[(i + q) % BLOCK_L])
          for q in (1, 2, 4, 5, 8, 10, 16, 20, 25)}
    eq(dq, {1: 8, 2: 16, 4: 32, 5: 32, 8: 32, 10: 32, 16: 32, 20: 32, 25: 32},
       "block divisor defects")
    eq(minimal_period(S), 400, "block minimal period")

    nine = multiplier_map(S, 9)
    eq(len(nine), 25, "block distinct 9-mers")
    eq(min(nine.values()), 2, "block minimum 9-mer multiplicity")

    a8 = "A" * 8
    succ = {}
    for i in range(BLOCK_L):
        if "".join(S[(i + t) % BLOCK_L] for t in range(8)) == a8:
            c = S[(i + 8) % BLOCK_L]
            succ[c] = succ.get(c, 0) + 1
    eq(succ, {"A": 352, "C": 2, "G": 2}, "block A^8 successors")

    check(lag_count(S, 91, "C", "G") != lag_count(S, 91, "G", "C"),
          "block C-G vs G-C at lag 91")

    for width in range(1, 91):
        eq(window_multiset(S, width), window_multiset(S2, width),
           "block window equality width=%d" % width)
    first = None
    for width in range(1, 120):
        if window_multiset(S, width) != window_multiset(S2, width):
            first = width
            break
    eq(first, 94, "block first separating width")


# --------------------------------------------------------------------------
# [H] selector arithmetic and the repaired display
# --------------------------------------------------------------------------

def block_H():
    print("[H] selector arithmetic")
    for ti in range(3, 61):
        check(Fraction(7, 2 ** (ti + 4)) <= Fraction(1, 2 ** ti),
              "k+1 union bound at ti=%d" % ti)
    check(125 * 2 ** 205 <= 2 ** 4148, "C_0 affordability")
    check(125 * 10 ** 18 <= 2 ** 4148, "c_q affordability")
    check(2 ** 31 == 4 * 2 ** 29, "guard constant identity")
    check(2 ** 31 <= 2 ** 4120, "guard constant at the repaired bound")
    check(2 * 10 ** 5 <= 2 ** 18, "dispatch ratio")
    check(2 ** 18 <= 2 ** 4120, "dispatch at the repaired bound")
    check(2 ** 4120 * 10 ** 8 <= 2 ** 4148, "repaired yardstick route")
    check(not (2 ** 4140 * 10 ** 8 <= 2 ** 4148),
          "the displayed 2^4140 is false")
    check(272 ** 5 < 400 * 100 ** 5, "e < 2.72 gives e^5 < 400")
    for t in range(3, 30):
        lhs = t + 2 + Fraction(3, 2) * 5
        check(lhs <= 2 * (t + 5), "dispatch ratio at t=%d" % t)
        check(t + 8 + 5 <= 4 * (t + 5), "guard ratio at t=%d" % t)


# --------------------------------------------------------------------------
# [I] exact full-line pins and statement mutations
# --------------------------------------------------------------------------

PINS = [
    ("`10^13 N*(L,L,2^-v)` and worst-case `O(nL)` under the envelope `n >= L`; (4) records that this does", 1),
    ("Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),", 1),
    ("O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete;", 1),
    ("`(Info-Upper)` stays a **conjecture**.", 2),
    ("`2897/1152 = 2.5147... > 501/200 = 2.505`; at `d = 399` it equals `39801`.", 1),
    ("The bound exceeds `1002/L` for exactly `L = 400..1640` (for some", 1),
    ("`L = 1640`: `3131/5120 > 501/820`, and `L = 1641`: `1001923/1643524 <", 1),
    ("D_ext(L) = min(1000, floor(L/2))          for 400 <= L < 2000,", 1),
    ("H_adm^ext(D_ext(L)) = { S : |S| = L and some letter of S has multiplicity 1 }.", 1),
    ("dispatch gate follows from `n >= 2^4148 N* >= 2^4120 L(t + ln L)` and", 1),
    ("`v + ln L = ti+7+ln L <= 4(t+ln L)` and `4*2^29 <= 2^31 <= 2^4120`. Each", 1),
    ("slice `(P-sound)`, and `O(nL)` under the envelope `n >= L`, and the selector at tag `27` has `k = 6`", 1),
]

MUTANTS = [
    ("`n >= L`; (4) records", "`n >= 2L`; (4) records"),
    ("`eps = 1/20`", "`eps = 1/10`"),
    ("O4 stays **OPEN**", "O4 stays **CLOSED**"),
    ("**conjecture**.", "**theorem**."),
    ("2897/1152", "2897/1153"),
    ("L = 400..1640", "L = 400..1641"),
    ("3131/5120", "3131/5121"),
    ("floor(L/2)", "floor(L/3)"),
    ("multiplicity 1 }", "multiplicity 2 }"),
    ("2^4120 L(t + ln L)", "2^4140 L(t + ln L)"),
    ("2^31 <= 2^4120", "2^31 <= 2^4140"),
    ("envelope `n >= L`, and", "envelope `n >= 2L`, and"),
]


def pin_lines(lines):
    stripped = [line.strip() for line in lines]
    for pin, want in PINS:
        n = stripped.count(pin)
        if n != want:
            raise SystemExit("FAIL: pin %r occurs %d times, want %d" % (pin, n, want))


def block_I():
    print("[I] exact line pins")
    eq(len(PINS), 12, "pin count")
    eq(len(MUTANTS), len(PINS), "mutant count")
    lines = NOTE.read_text(encoding="utf-8").splitlines()
    pin_lines(lines)
    for (pin, _), (old, new) in zip(PINS, MUTANTS):
        check(old in pin, "mutant source %r in its pin" % old)
        mutated = [new.join(line.split(old, 1)) if old in line else line
                   for line in lines]
        failed = False
        try:
            pin_lines(mutated)
        except SystemExit:
            failed = True
        check(failed, "mutant %r is caught" % new)


# --------------------------------------------------------------------------
# [J] black-box mutation matrix on the target verifier
# --------------------------------------------------------------------------

SOURCE_MUTANTS = [
    ("A pin", 'eq(first, 304, "first failing lag at L=400")',
     'eq(first, 305, "first failing lag at L=400")'),
    ("A failing", 'eq(len(failing), 1241, "number of failing L")',
     'eq(len(failing), 1240, "number of failing L")'),
    ("B mean", "+ BETA ** 2 * Fraction(Nd, L)",
     "+ BETA ** 2 * Fraction(Nd, L) + Fraction(1, 10 ** 6)"),
    ("C hypothesis", "eq(has_singleton(w), is_primitive(w) and in_hadm(w, D),",
     "eq(is_primitive(w), is_primitive(w) and in_hadm(w, D),"),
    ("D soundness", 'ok(out <= {truth}, "soundness L=%d %s" % (L, w))',
     'ok(out == {truth}, "soundness L=%d %s" % (L, w))'),
    ("E antipodal", 'eq(pc.get(("C", "A"), 0), 1, "antipodal C->A")',
     'eq(pc.get(("C", "A"), 0), 2, "antipodal C->A")'),
    ("F constant", 'ok(125 * 2 ** 205 <= 2 ** 4148, "soundness affordability")',
     'ok(125 * 2 ** 205 >= 2 ** 4148, "soundness affordability")'),
]

NOTE_MUTANTS = [
    ("note O4", "O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete",
     "O4 is **CLOSED**; E22 stays **OPEN**; milestone 2 is not complete", False),
    ("note conjecture", "`(Info-Upper)` stays a **conjecture**",
     "`(Info-Upper)` stays a **theorem**", False),
    ("note eps", "exactly `eps = 1/20`", "exactly `eps = 1/19`", False),
    ("note D_ext", "`D_ext(L) = min(1000, floor(L/2))`",
     "`D_ext(L) = min(999, floor(L/2))`", False),
    ("note 2897", "`2897/1152 = 2.5147... > 501/200 = 2.505`",
     "`2897/1152 = 2.5147... > 501/199 = 2.505`", False),
    ("note 23977", "23977 nL + O(L^2) =", "23978 nL + O(L^2) =", False),
    ("note width", "first separating width `94`", "first separating width `93`", False),
    ("note class", "H_adm^ext(D_ext(L)) = { S : |S| = L and some letter of S has multiplicity 1 }.",
     "H_adm^ext(D_ext(L)) = { S : |S| = L and some letter of S has multiplicity 2 }.", False),
    ("note range", "`L = 400..1640`", "`L = 400..1641`", True),
    ("note tag 27", "Tag `27` is free", "Tag `28` is free", True),
]


def run_target(source_mutation=None, note_mutation=None):
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source = TARGET_VERIFIER.read_text(encoding="utf-8")
        if source_mutation is not None:
            old, new = source_mutation
            check(old in source, "source mutation source %r present" % old)
            source = source.replace(old, new, 1)
        script = tmp / "target_verifier.py"
        script.write_text(source, encoding="utf-8")
        cwd = ROOT
        args = []
        if note_mutation is not None:
            old, new = note_mutation
            text = NOTE.read_text(encoding="utf-8")
            check(old in text, "note mutation source %r present" % old)
            note_dir = tmp / "docs" / "research"
            note_dir.mkdir(parents=True)
            (note_dir / "x10-o4-range-506.md").write_text(
                text.replace(old, new, 1), encoding="utf-8")
            cwd = tmp
            args = ["--mutations"]
        proc = subprocess.run([sys.executable, str(script)] + args,
                              cwd=str(cwd), capture_output=True, text=True,
                              timeout=600)
        return proc.returncode


def block_J():
    print("[J] black-box mutation matrix")
    eq(len(SOURCE_MUTANTS), 7, "source mutant count")
    eq(len(NOTE_MUTANTS), 10, "note mutant count")
    caught = 0
    survived = []
    for name, old, new in SOURCE_MUTANTS:
        code = run_target(source_mutation=(old, new))
        print("  source %-14s exit %d" % (name, code))
        if code != 0:
            caught += 1
        else:
            survived.append(name)
    for name, old, new, expect_survive in NOTE_MUTANTS:
        code = run_target(note_mutation=(old, new))
        print("  note   %-14s exit %d" % (name, code))
        if expect_survive:
            if code == 0:
                survived.append(name)
            else:
                caught += 1
        elif code != 0:
            caught += 1
        else:
            survived.append(name)
    eq(caught, 15, "caught mutations")
    eq(sorted(survived), sorted(["note range", "note tag 27"]),
       "surviving mutations")


# --------------------------------------------------------------------------

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    block_J()
    print("OK: %d exact checks (independent audit)" % CHECKS)


if __name__ == "__main__":
    main()
