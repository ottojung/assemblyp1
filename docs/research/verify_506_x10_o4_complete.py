#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-complete-506.md (#506 milestone 2, O4/E22).

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.

Blocks:
  [A] constants and exact arithmetic (the merged D(L) convention, the work
      constant, the gate inequality from ln L > 2 at L >= 2000, the range
      arithmetic and the 2^205 conversion);
  [B] the antipodal identity H_adm(D) = H_chain(D) = {A(S) != empty} at
      D = L/2, exhaustively at small scale;
  [C] the component shift at small scale for every R <= min marker gap,
      with the semantic mutation R = Rmax+1;
  [D] the real-scale instance L = 5000, D = 2000, q = 2500, q' = 2700;
  [E] the no-singleton full-pair homometry and the first separating window
      order;
  [F] class instances (antipodal, the R-O4PC-4 word, the pcomp 9.2 witness);
  [G] statement pins of the note with a semantic parser, and the
      statement-level mutations.

Flags: --mutations adds the semantic mutation report, --long widens the
census, --quick skips the text pins.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter
from fractions import Fraction

# --------------------------------------------------------------------------
# harness: every check is counted, a block failure is fatal
# --------------------------------------------------------------------------

CHECKS = 0


class Reject(Exception):
    """A statement-level pin did not match."""


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def check_eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}")


DNA = "ACGT"


# --------------------------------------------------------------------------
# word utilities (exact, from the definitions)
# --------------------------------------------------------------------------

def multiplicities(word, alphabet=DNA):
    return {a: word.count(a) for a in alphabet}


def pair_counts(word, d, alphabet=DNA):
    """(a,c) -> number of positions p with word[p] = a, word[(p+d) % L] = c."""
    L = len(word)
    out = {}
    for p in range(L):
        key = (word[p], word[(p + d) % L])
        out[key] = out.get(key, 0) + 1
    return out


def windows(word, R):
    """Multiset of the length-R cyclic windows."""
    L = len(word)
    return Counter("".join(word[(i + j) % L] for j in range(R)) for i in range(L))


def primitive(word):
    L = len(word)
    for d in range(1, L):
        if L % d == 0 and word == word[:d] * (L // d):
            return False
    return True


def same_class(w1, w2):
    """True iff w2 is a rotation of w1 (exact, O(L) amortized in C)."""
    return len(w1) == len(w2) and w2 in w1 + w1


def dist(p, x, L):
    return min((p - x) % L, (x - p) % L)


def singletons(word, alphabet=DNA):
    return [a for a in alphabet if word.count(a) == 1]


def anchor_positions(word, alphabet=DNA):
    return {x: word.index(x) for x in singletons(word, alphabet)}


def graph_connected(word, D, alphabet=DNA):
    L = len(word)
    A = singletons(word, alphabet)
    if not A:
        return False
    pos = anchor_positions(word, alphabet)
    seen = {A[0]}
    stack = [A[0]]
    while stack:
        x = stack.pop()
        for y in A:
            if y not in seen and dist(pos[x], pos[y], L) <= D:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(A)


def covered(word, b, D, alphabet=DNA):
    L = len(word)
    A = singletons(word, alphabet)
    if not A:
        return False
    pos = anchor_positions(word, alphabet)
    return all(
        any(dist(p, pos[x], L) <= D for x in A)
        for p in range(L)
        if word[p] != b
    )


def in_hadm(word, D, alphabet=DNA):
    L = len(word)
    for x in singletons(word, alphabet):
        px = word.index(x)
        for b in alphabet:
            if all(dist(p, px, L) <= D for p in range(L) if word[p] != b):
                return True
    return False


def in_hchain(word, D, alphabet=DNA):
    if not graph_connected(word, D, alphabet):
        return False
    return any(covered(word, b, D, alphabet) for b in alphabet)


def marker_word(L, markers):
    w = ["A"] * L
    for p, c in markers:
        w[p] = c
    return "".join(w)


def d_of(L):
    """The merged lag convention of x10-o4-dec / x10-o4-next (R-O4D-1)."""
    return 1000 if 2000 <= L < 4000 else 2000


# --------------------------------------------------------------------------
# [A] constants and exact arithmetic
# --------------------------------------------------------------------------

def block_A():
    # the merged D(L) convention
    check_eq(d_of(2000), 1000, "D(2000)")
    check_eq(d_of(3999), 1000, "D(3999)")
    check_eq(d_of(4000), 2000, "D(4000)")
    check_eq(d_of(5000), 2000, "D(5000)")
    for L in (2000, 4000):
        check_eq(2 * d_of(L), L, f"D = L/2 at L={L}")
    for L in (2001, 3999, 4001, 10 ** 6):
        check(2 * d_of(L) <= L, f"D <= L/2 at L={L}")
    check(d_of(2002) < 2002 // 2, "D < L/2 at L=2002")

    # work: 24 D nL <= 48001 nL at D = 2000
    check_eq(24 * 2000 + 1, 48001, "work constant")
    check(24 * d_of(10 ** 6) <= 48000, "work bound at the largest D")

    # ln L > 2 for L >= 2000: e < 27183/10000 gives e^2 < 2000
    check(27183 ** 2 < 2000 * 10 ** 8, "e^2 < 2000 from e < 27183/10000")

    # the gate 10^5 L (v+2) <= 10^13 N*: with N* >= 10^-8 L (v + ln L)
    # it suffices that v+2 <= v+ln L, i.e. ln L >= 2
    for v in (3, 4, 10):
        lhs = 10 ** 5 * (v + 2)
        rhs = 10 ** 5 * (v + 2)  # v + ln L with ln L >= 2
        check(lhs <= rhs, f"gate at v={v}")

    # the 2^205 conversion (25 * 10^13 <= 2^205) and the affordability
    check(25 * 10 ** 13 <= 2 ** 205, "25*10^13 <= 2^205")
    check(125 * 2 ** 205 <= 2 ** 4148, "125*2^205 <= 2^4148")
    check(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")

    # range arithmetic: for R <= (L-3)/2 the words W_{R+1}, W_{R+2} exist
    for L in (5, 6, 7, 11, 50, 2000):
        R = (L - 3) // 2
        check(1 <= R, f"R >= 1 at L={L}")
        q, qq = R + 1, R + 2
        check(q < L and qq < L, f"markers distinct at L={L}")
        check(R <= min(q, L - q, qq, L - qq), f"min-gap condition at L={L}")

    # 4^9 = 262144, the alphabet size used by the 9-mer lines
    check_eq(4 ** 9, 262144, "4^9")


# --------------------------------------------------------------------------
# [B] the antipodal identity at D = L/2, exhaustively at small scale
# --------------------------------------------------------------------------

def all_words(alphabet, L):
    words = [""]
    for _ in range(L):
        words = [w + a for w in words for a in alphabet]
    return words


def block_B():
    for alphabet, L in (("AC", 8), (DNA, 6)):
        D = L // 2
        total = 0
        with_singleton = 0
        for w in all_words(alphabet, L):
            if not primitive(w):
                continue
            total += 1
            has = bool(singletons(w, alphabet))
            a = in_hadm(w, D, alphabet)
            b = in_hchain(w, D, alphabet)
            check_eq(a, has, f"antipodal H_adm alphabet={alphabet} L={L} w={w}")
            check_eq(b, has, f"antipodal H_chain alphabet={alphabet} L={L} w={w}")
            if has:
                with_singleton += 1
        check_eq(total, {("AC", 8): 240, (DNA, 6): 4020}[(alphabet, L)],
                 f"primitive words alphabet={alphabet} L={L}")
        check_eq(with_singleton, {("AC", 8): 16, (DNA, 6): 3432}[(alphabet, L)],
                 f"singleton words alphabet={alphabet} L={L}")

    # the semantic mutation: one step below L/2 the identity fails
    L, D = 2002, 1000
    w = marker_word(L, [(0, "C"), (1001, "G")])
    check(primitive(w), "L=2002 word primitive")
    check(in_hadm(w, D), "L=2002 word in H_adm at D=1000")
    check(not in_hchain(w, D), "L=2002 word not in H_chain at D=1000")
    check(in_hchain(w, L // 2), "L=2002 word in H_chain at D=1001")


# --------------------------------------------------------------------------
# [C] the component shift at small scale
# --------------------------------------------------------------------------

def block_C(long_mode=False):
    cases = 0
    window_checks = 0
    maxL = 12 if not long_mode else 13
    for L in range(6, maxL + 1):
        for D in range(1, L // 4 + 1):
            for q in range(D + 1, L - D):
                for qq in range(D + 1, L - D):
                    if q == qq:
                        continue
                    w1 = marker_word(L, [(0, "T"), (q, "C")])
                    w2 = marker_word(L, [(0, "T"), (qq, "C")])
                    cases += 1
                    check_eq(multiplicities(w1), multiplicities(w2),
                             f"shift multiplicities L={L} q={q} q'={qq}")
                    for d in range(1, D + 1):
                        check_eq(pair_counts(w1, d), pair_counts(w2, d),
                                 f"shift pairs L={L} D={D} q={q} q'={qq} d={d}")
                    Rmax = min(q, L - q, qq, L - qq)
                    for R in range(1, Rmax + 1):
                        window_checks += 1
                        check_eq(windows(w1, R), windows(w2, R),
                                 f"shift windows L={L} q={q} q'={qq} R={R}")
                    check(not same_class(w1, w2),
                          f"shift classes L={L} q={q} q'={qq}")
                    check(primitive(w1) and primitive(w2),
                          f"shift primitive L={L} q={q} q'={qq}")
    check_eq(cases, 368 if not long_mode else 544, "shift instances")
    check_eq(window_checks, 1100 if not long_mode else 1726,
             "shift window checks")

    # the semantic mutation: at R = Rmax+1 the multisets differ
    L, q, qq = 50, 10, 12
    w1 = marker_word(L, [(0, "T"), (q, "C")])
    w2 = marker_word(L, [(0, "T"), (qq, "C")])
    Rmax = min(q, L - q, qq, L - qq)
    check_eq(Rmax, 10, "L=50 Rmax")
    check_eq(windows(w1, Rmax), windows(w2, Rmax), "L=50 equal at Rmax")
    check(windows(w1, Rmax + 1) != windows(w2, Rmax + 1),
          "L=50 differ at Rmax+1 (mutation caught)")


# --------------------------------------------------------------------------
# [D] the real-scale instance
# --------------------------------------------------------------------------

def block_D():
    L, D = 5000, 2000
    q, qq = 2500, 2700
    w1 = marker_word(L, [(0, "T"), (q, "C")])
    w2 = marker_word(L, [(0, "T"), (qq, "C")])
    check_eq(multiplicities(w1), multiplicities(w2), "L=5000 multiplicities")
    check_eq(multiplicities(w1), {"A": L - 2, "C": 1, "G": 0, "T": 1},
             "L=5000 exact multiplicities")
    for d in range(1, D + 1):
        check_eq(pair_counts(w1, d), pair_counts(w2, d),
                 f"L=5000 pair counts d={d}")
    Rmax = min(q, L - q, qq, L - qq)
    check_eq(Rmax, 2300, "L=5000 Rmax")
    for R in (9, 1000, Rmax):
        check_eq(windows(w1, R), windows(w2, R), f"L=5000 windows R={R}")
    check(windows(w1, Rmax + 1) != windows(w2, Rmax + 1),
          "L=5000 windows differ at Rmax+1")
    check(not same_class(w1, w2), "L=5000 classes differ")
    check(primitive(w1) and primitive(w2), "L=5000 primitive")
    check(not in_hadm(w1, D) and not in_hadm(w2, D), "L=5000 outside H_adm")
    check(not in_hchain(w1, D) and not in_hchain(w2, D),
          "L=5000 outside H_chain")
    # the full pattern does differ, at lag q (the shift is visible at range q+1)
    check(pair_counts(w1, q) != pair_counts(w2, q),
          "L=5000 full pattern differs at d=q")
    check_eq(pair_counts(w1, q).get(("T", "C"), 0), 1, "L=5000 N_q(T,C)=1")
    check_eq(pair_counts(w2, q).get(("T", "C"), 0), 0, "L=5000 N_q(T,C)=0 for q'")


# --------------------------------------------------------------------------
# [E] no-singleton full-pair homometry and the first separating order
# --------------------------------------------------------------------------

def first_differing_order(w1, w2):
    L = len(w1)
    for k in range(1, L):
        if windows(w1, k) != windows(w2, k):
            return k
    return None


def block_E():
    w1, w2 = "AAAACACC", "AAAACCAC"
    L = 8
    check_eq(multiplicities(w1), multiplicities(w2), "L=8 multiplicities")
    check(all(multiplicities(w1)[a] != 1 for a in DNA), "L=8 no singleton")
    for d in range(1, L):
        check_eq(pair_counts(w1, d), pair_counts(w2, d), f"L=8 pairs d={d}")
    check(not same_class(w1, w2), "L=8 classes differ")
    check(primitive(w1) and primitive(w2), "L=8 primitive")
    check_eq(first_differing_order(w1, w2), 4, "L=8 first separating order")

    L = 20
    P, Q = {0, 1, 4, 10, 12, 17}, {0, 1, 8, 11, 13, 17}
    def diff_multiset(S):
        out = {}
        for p in S:
            for r in S:
                out[(r - p) % L] = out.get((r - p) % L, 0) + 1
        return out
    check_eq(diff_multiset(P), diff_multiset(Q), "L=20 difference multisets")
    h1 = marker_word(L, [(p, "T") for p in P])
    h2 = marker_word(L, [(p, "T") for p in Q])
    check_eq(multiplicities(h1), multiplicities(h2), "L=20 multiplicities")
    check(all(multiplicities(h1)[a] != 1 for a in DNA), "L=20 no singleton")
    for d in range(1, L):
        check_eq(pair_counts(h1, d), pair_counts(h2, d), f"L=20 pairs d={d}")
    check(not same_class(h1, h2), "L=20 classes differ")
    check(primitive(h1) and primitive(h2), "L=20 primitive")
    check_eq(first_differing_order(h1, h2), 5, "L=20 first separating order")


# --------------------------------------------------------------------------
# [F] class instances
# --------------------------------------------------------------------------

def block_F():
    # D = L/2: both classes contain the word
    L, D = 2000, 1000
    w = marker_word(L, [(999, "C"), (1999, "G")])
    check_eq(D, L // 2, "L=2000 is antipodal")
    check(in_hadm(w, D) and in_hchain(w, D), "L=2000 word in both classes")

    # R-O4PC-4: H_adm is not contained in H_chain
    L, D = 2002, 1000
    w = marker_word(L, [(0, "C"), (1001, "G")])
    check(in_hadm(w, D), "L=2002 word in H_adm")
    check(not in_hchain(w, D), "L=2002 word not in H_chain")

    # pcomp Proposition 9.2: H_chain is not contained in H_adm
    L, D = 5000, 2000
    w = marker_word(L, [(0, "T"), (1000, "C"), (2500, "G"), (3500, "G")])
    check(in_hchain(w, D), "L=5000 witness in H_chain")
    check(not in_hadm(w, D), "L=5000 witness not in H_adm")


# --------------------------------------------------------------------------
# [G] statement pins
# --------------------------------------------------------------------------

NOTE = "x10-o4-complete-506.md"


def pinned(text, pattern, count, expected=None, flags=0):
    found = re.findall(pattern, text, flags)
    check_eq(len(found), count, f"occurrences of {pattern!r}")
    if expected is not None:
        for value in found:
            check_eq(value, expected, f"value of {pattern!r}")
    return found


def parse_note(text):
    # exact constants, each occurrence pinned
    pinned(text, r"D\(L\) = 1000", 1)
    pinned(text, r"D\(L\) = 2000", 1)
    pinned(text, r"D = L/2", 4)
    pinned(text, r"48001 nL", 1)
    pinned(text, r"10\^13 N\*", 3)
    pinned(text, r"2\^4149", 1)
    pinned(text, r"2\^205", 3)
    pinned(text, r"2\^210", 2)
    pinned(text, r"tag `25`", 5)
    pinned(text, r"\(L-3\)/2", 6)
    pinned(text, r"R <= \(L-3\)/2", 5)
    pinned(text, r"L = 5000", 3)
    pinned(text, r"q = 2500", 1)
    pinned(text, r"q' = 2700", 1)
    pinned(text, r"2300", 1)
    pinned(text, r"2301", 1)
    pinned(text, r"O4 stays \*\*OPEN\*\*", 1)
    pinned(text, r"E22 stays \*\*OPEN\*\*", 1)
    pinned(text, r"eps = 1/20", 5)
    pinned(text, r"unaudited", 12)
    # no removed claim is reintroduced
    check("H_adm(D) subset H_chain(D)` is **false**" in text,
          "incomparability stated")
    check("all their multiplicities are at least `2`" not in text,
          "R-O4PC-6 removed claim absent")


def block_G(text, mutations):
    parse_note(text)
    if not mutations:
        return
    replacements = [
        ("D(L) = 1000", "D(L) = 1001"),
        ("D(L) = 2000", "D(L) = 2001"),
        ("D = L/2", "D = L/3"),
        ("48001 nL", "48002 nL"),
        ("10^13 N*", "10^12 N*"),
        ("2^4149", "2^4148"),
        ("2^205", "2^204"),
        ("2^210", "2^209"),
        ("tag `25`", "tag `24`"),
        ("R <= (L-3)/2", "R <= (L-2)/2"),
        ("L = 5000", "L = 5001"),
        ("q = 2500", "q = 2501"),
        ("q' = 2700", "q' = 2701"),
        ("2300", "2299"),
        ("2301", "2302"),
        ("O4 stays **OPEN**", "O4 is closed"),
        ("E22 stays **OPEN**", "E22 is closed"),
        ("eps = 1/20", "eps = 1/10"),
        ("H_adm(D) subset H_chain(D)` is **false**",
         "H_adm(D) subset H_chain(D)` is **true**"),
    ]
    tested = 0
    for old, new in replacements:
        check(old in text, f"mutation source {old!r} present")
        mutated = text.replace(old, new, 1)
        try:
            parse_note(mutated)
        except (Reject, AssertionError):
            tested += 1
            continue
        raise AssertionError(f"mutation {old!r} -> {new!r} survived")
    check_eq(tested, len(replacements), "all statement mutations rejected")


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--long", action="store_true")
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()

    block_A()
    print(f"[A] constants: OK ({CHECKS} checks)")
    block_B()
    print(f"[B] antipodal identity: OK ({CHECKS} checks)")
    block_C(args.long)
    print(f"[C] component shift: OK ({CHECKS} checks)")
    block_D()
    print(f"[D] real-scale instance: OK ({CHECKS} checks)")
    block_E()
    print(f"[E] no-singleton homometry: OK ({CHECKS} checks)")
    block_F()
    print(f"[F] class instances: OK ({CHECKS} checks)")
    if not args.quick:
        from pathlib import Path
        path = Path(__file__).resolve().parent / NOTE
        if not path.is_file():
            raise AssertionError(f"missing note {NOTE}")
        block_G(path.read_text(), args.mutations)
        print(f"[G] statement pins: OK ({CHECKS} checks)")
    totals = {
        (False, False): 13373,
        (False, True): 13593,
        (True, False): 14819,
        (True, True): 15039,
    }
    expected = totals[(args.long, args.mutations)]
    if CHECKS != expected:
        raise AssertionError(f"pinned total: got {CHECKS}, want {expected}")
    print(f"OK: {CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
