#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-complete-506.md.

#506 milestone 2, exactly eps = 1/20, gap-map leaf O4 / entry E22.
Written from the definitions; it shares no code with
verify_506_x10_o4_complete.py.  Standard library only, exact integers and
fractions.Fraction, no randomness, no floating point in any decision.

Blocks:
  [A] exact arithmetic: the merged D(L) convention, an exact e bound and an
      exact ln 2000 lower bound (atanh series), the gate reduction
      10^5 L (v+2) <= 10^13 N*, the 2^205 conversion chain, the work
      constant 48001 and the R-range arithmetic;
  [B] the antipodal identity at D = L/2, exhaustively over all primitive
      words at small instances (two by default, four with --long), with
      primitive/singleton counts by independent formulas (Mobius,
      inclusion-exclusion);
  [C] the component shift at small scale for every R <= the marker gap,
      the semantic mutation at Rmax+1, and the exact min-gap threshold of
      the pair (R+1, R+2) for L = 6..54;
  [D] the real-scale instance L = 5000, D = 2000, q = 2500, q' = 2700;
  [E] the no-singleton homometry at L = 8 and L = 20 and the first
      separating window order;
  [F] class instances: antipodal, H_adm \\ H_chain at L = 2002,
      H_chain \\ H_adm at L = 5000;
  [G] whole-statement pins of the note (normalized exact text, counted) and
      statement-level mutations, every mutation rejected;
  [H] the O4/E22 gap-map entry: labels OPEN, the packet paragraph labelled
      unaudited, this audit's AUDIT-STATUS appended, no label upgraded.

Flags: --long widens [B] to binary L = 12 and DNA L = 5; --mutations adds
the [G] statement-mutation matrix (the pins themselves run always).
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-complete-506.md"
MAP = HERE / "m2-gap-map-506.md"

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise SystemExit(f"FAIL: {msg}: got {got!r}, want {want!r}")


DNA = "ACGT"


# ---------------------------------------------------------------------------
# word utilities (own implementation)
# ---------------------------------------------------------------------------

def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canonical(w):
    return min(rotations(w))


def same_class(w1, w2):
    return len(w1) == len(w2) and canonical(w1) == canonical(w2)


def primitive(w):
    # w is not a proper power iff it occurs in w+w only at the shifts 0 and L
    return w not in (w + w)[1:-1]


def letter_counts(w):
    return Counter(w)


def singletons(w):
    c = Counter(w)
    return [a for a in sorted(c) if c[a] == 1]


def cdist(p, x, L):
    d = (p - x) % L
    return min(d, L - d)


def pair_counts(w, d):
    L = len(w)
    return Counter(zip(w, w[d:] + w[:d]))


def window_counts(w, k):
    L = len(w)
    ww = w + w
    return Counter(ww[i:i + k] for i in range(L))


def in_hadm(w, D):
    L = len(w)
    for x in singletons(w):
        px = w.index(x)
        for b in DNA:
            if all(cdist(p, px, L) <= D for p in range(L) if w[p] != b):
                return True
    return False


def in_hchain(w, D):
    L = len(w)
    A = singletons(w)
    if not A:
        return False
    pos = {x: w.index(x) for x in A}
    covered = any(
        all(any(cdist(p, pos[x], L) <= D for x in A)
            for p in range(L) if w[p] != b)
        for b in DNA
    )
    if not covered:
        return False
    parent = {x: x for x in A}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i, x in enumerate(A):
        for y in A[i + 1:]:
            d = cdist(pos[x], pos[y], L)
            if 1 <= d <= D:
                rx, ry = find(x), find(y)
                if rx != ry:
                    parent[rx] = ry
    return len({find(x) for x in A}) == 1


def marker_word(L, markers):
    w = ["A"] * L
    for p, c in markers:
        w[p] = c
    return "".join(w)


def all_words(alphabet, L):
    words = [""]
    for _ in range(L):
        words = [w + a for w in words for a in alphabet]
    return words


def mobius(n):
    result, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            result = -result
        p += 1
    if n > 1:
        result = -result
    return result


def primitive_count(q, L):
    return sum(mobius(d) * q ** (L // d) for d in range(1, L + 1) if L % d == 0)


def falling(n, t):
    out = 1
    for i in range(t):
        out *= n - i
    return out


def singleton_formula(q, L):
    """Inclusion-exclusion: words with at least one letter of multiplicity 1."""
    from math import comb
    total = 0
    for t in range(1, min(q, L) + 1):
        term = comb(q, t) * falling(L, t) * (q - t) ** (L - t)
        total += term if t % 2 == 1 else -term
    return total


def d_of(L):
    return 1000 if 2000 <= L < 4000 else 2000


# ---------------------------------------------------------------------------
# [A] exact arithmetic
# ---------------------------------------------------------------------------

def atanh_partial(x, terms):
    return sum((x ** (2 * k + 1)) / (2 * k + 1) for k in range(terms))


def ln2000_lower(terms=40):
    # ln 2000 = 10 ln 2 + 3 ln 5, ln 2 = 2 atanh(1/3),
    # ln 5 = 2 atanh(1/9) + 2 ln 2  =>  ln 2000 = 20 atanh(1/3) + 6 atanh(1/9)
    return 20 * atanh_partial(Fraction(1, 3), terms) + 6 * atanh_partial(Fraction(1, 9), terms)


def e_upper(terms=20):
    from math import factorial
    s = sum(Fraction(1, factorial(k)) for k in range(terms + 1))
    return s + Fraction(1, factorial(terms)) / terms


def block_A():
    # the merged lag convention, exactly
    for L in list(range(2000, 4400)) + [10 ** 6]:
        D = d_of(L)
        eq(D, 1000 if L < 4000 else 2000, f"D({L})")
        ok(2 * D <= L, f"D <= L/2 at L={L}")
    for L in range(2000, 4400):
        eq(2 * d_of(L) == L, L in (2000, 4000), f"D = L/2 iff L in {{2000,4000}} at L={L}")
    eq(d_of(2000), 1000, "D(2000)")
    eq(d_of(4000), 2000, "D(4000)")

    # exact bounds for e and ln 2000
    eu = e_upper()
    ok(eu < Fraction(27183, 10000), "e < 27183/10000 by the exact series")
    lnl = ln2000_lower()
    ok(lnl > 2, "ln 2000 > 2 by the exact atanh series")
    ok(Fraction(27183, 10000) ** 2 < 2000, "e^2 < 2000 from the same bound")

    # the gate: 10^13 N* >= 10^5 L (v + ln L) >= 10^5 L (v+2)
    eq(Fraction(10 ** 13) * Fraction(1, 10 ** 8), Fraction(10 ** 5), "10^13 * 10^-8")
    for v in range(3, 65):
        ok(Fraction(v) + lnl >= Fraction(v + 2), f"v + ln L >= v+2 at v={v}")

    # the 2^205 conversion chain of the imported branches
    ok(25 * 10 ** 13 <= 2 ** 205, "25*10^13 <= 2^205")
    ok(25 * 2 ** 200 <= 2 ** 205, "25*2^200 <= 2^205")
    ok(125 * 2 ** 205 <= 2 ** 4148, "125*2^205 <= 2^4148")
    ok(125 * 10 ** 18 <= 2 ** 4148, "125*10^18 <= 2^4148")
    ok(125 * 2 ** 210 <= 2 ** 4148, "125*2^210 <= 2^4148")
    ok(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")

    # work constant
    eq(24 * 2000 + 1, 48001, "24 D + 1 at D = 2000")

    # range arithmetic: R = (L-3)//2 leaves the pair (R+1, R+2) inside the gap
    for L in range(5, 3000):
        R = (L - 3) // 2
        ok(R >= 1, f"R >= 1 at L={L}")
        ok(R + 2 <= L - 1, f"markers exist at L={L}")
        ok(R <= min(R + 1, L - R - 1, R + 2, L - R - 2), f"min-gap at L={L}")


# ---------------------------------------------------------------------------
# [B] the antipodal identity, exhaustive
# ---------------------------------------------------------------------------

def block_B(long_mode):
    instances = [("AC", 8), ("ACGT", 6)]
    if long_mode:
        instances += [("AC", 12), ("ACGT", 5)]
    for alphabet, L in instances:
        D = L // 2
        total = single = adm = chain = 0
        for w in all_words(alphabet, L):
            if not primitive(w):
                continue
            total += 1
            has = bool(singletons(w))
            if has:
                single += 1
            a = in_hadm(w, D)
            c = in_hchain(w, D)
            eq(a, has, f"antipodal H_adm {alphabet} L={L} w={w}")
            eq(c, has, f"antipodal H_chain {alphabet} L={L} w={w}")
            adm += a
            chain += c
        eq(total, primitive_count(len(alphabet), L), f"primitive count {alphabet} L={L}")
        eq(single, singleton_formula(len(alphabet), L), f"singleton formula {alphabet} L={L}")
        eq(adm, single, f"H_adm count {alphabet} L={L}")
        eq(chain, single, f"H_chain count {alphabet} L={L}")

    # one step below L/2 the identity fails at L = 2002
    L, D = 2002, 1000
    w = marker_word(L, [(0, "C"), (1001, "G")])
    ok(primitive(w), "L=2002 witness primitive")
    ok(in_hadm(w, D), "L=2002 witness in H_adm at D=1000")
    ok(not in_hchain(w, D), "L=2002 witness not in H_chain at D=1000")
    ok(in_hchain(w, L // 2), "L=2002 witness in H_chain at D=L/2")
    # connectivity is the only failing H_chain condition there
    A = singletons(w)
    pos = {x: w.index(x) for x in A}
    ok(any(all(any(cdist(p, pos[x], L) <= D for x in A)
               for p in range(L) if w[p] != b) for b in DNA),
       "L=2002 witness has coverage from A(S)")


# ---------------------------------------------------------------------------
# [C] component shift
# ---------------------------------------------------------------------------

def block_C():
    cases = checks = 0
    for L in range(6, 13):
        for D in range(1, L // 4 + 1):
            for q in range(D + 1, L - D):
                for qq in range(D + 1, L - D):
                    if q == qq:
                        continue
                    w1 = marker_word(L, [(0, "T"), (q, "C")])
                    w2 = marker_word(L, [(0, "T"), (qq, "C")])
                    cases += 1
                    eq(letter_counts(w1), letter_counts(w2), f"shift counts L={L} q={q} q'={qq}")
                    for d in range(1, D + 1):
                        eq(pair_counts(w1, d), pair_counts(w2, d),
                           f"shift pairs L={L} D={D} q={q} q'={qq} d={d}")
                    Rmax = min(q, L - q, qq, L - qq)
                    for R in range(1, Rmax + 1):
                        checks += 1
                        eq(window_counts(w1, R), window_counts(w2, R),
                           f"shift windows L={L} q={q} q'={qq} R={R}")
                    ok(not same_class(w1, w2), f"shift classes L={L} q={q} q'={qq}")
                    ok(primitive(w1) and primitive(w2), f"shift primitive L={L} q={q} q'={qq}")
    eq(cases, 368, "shift instances")
    eq(checks, 1100, "shift window checks")

    # semantic mutation: one step beyond the marker gap
    L, q, qq = 50, 10, 12
    w1 = marker_word(L, [(0, "T"), (q, "C")])
    w2 = marker_word(L, [(0, "T"), (qq, "C")])
    Rmax = min(q, L - q, qq, L - qq)
    eq(Rmax, 10, "L=50 Rmax")
    eq(window_counts(w1, Rmax), window_counts(w2, Rmax), "L=50 equal at Rmax")
    ok(window_counts(w1, Rmax + 1) != window_counts(w2, Rmax + 1),
       "L=50 differ at Rmax+1")

    # exact min-gap threshold of the pair (R+1, R+2): the largest R that still
    # satisfies the lemma is floor((L-2)/2) (so Corollary 3.5 is not sharp at
    # even L), and one width above the gap the window multisets differ.
    for L in range(6, 55):
        R = (L - 2) // 2
        w1 = marker_word(L, [(0, "T"), (R + 1, "C")])
        w2 = marker_word(L, [(0, "T"), (R + 2, "C")])
        g = min(R + 1, L - R - 1, R + 2, L - R - 2)
        ok(R <= g, f"min-gap at the largest R L={L}")
        eq(window_counts(w1, g), window_counts(w2, g), f"min-gap equality L={L}")
        ok(window_counts(w1, g + 1) != window_counts(w2, g + 1),
           f"min-gap visibility L={L}")
        if L % 2 == 0:
            ok(g == R, f"sharp threshold at even L={L}")


# ---------------------------------------------------------------------------
# [D] the real-scale instance
# ---------------------------------------------------------------------------

def block_D():
    L, D, q, qq = 5000, 2000, 2500, 2700
    w1 = marker_word(L, [(0, "T"), (q, "C")])
    w2 = marker_word(L, [(0, "T"), (qq, "C")])
    eq(letter_counts(w1), letter_counts(w2), "L=5000 letter counts")
    eq(letter_counts(w1), Counter({"A": L - 2, "T": 1, "C": 1}), "L=5000 exact counts")
    for d in range(1, D + 1):
        eq(pair_counts(w1, d), pair_counts(w2, d), f"L=5000 pair counts d={d}")
    Rmax = min(q, L - q, qq, L - qq)
    eq(Rmax, 2300, "L=5000 Rmax")
    for R in (9, 1000, Rmax):
        eq(window_counts(w1, R), window_counts(w2, R), f"L=5000 windows R={R}")
    ok(window_counts(w1, Rmax + 1) != window_counts(w2, Rmax + 1),
       "L=5000 windows differ at Rmax+1")
    ok(not same_class(w1, w2), "L=5000 classes differ")
    ok(primitive(w1) and primitive(w2), "L=5000 primitive")
    ok(not in_hadm(w1, D) and not in_hadm(w2, D), "L=5000 outside H_adm")
    ok(not in_hchain(w1, D) and not in_hchain(w2, D), "L=5000 outside H_chain")
    ok(pair_counts(w1, q) != pair_counts(w2, q), "L=5000 full pattern differs at d=q")
    eq(pair_counts(w1, q).get(("T", "C"), 0), 1, "L=5000 N_q(T,C)=1")
    eq(pair_counts(w2, q).get(("T", "C"), 0), 0, "L=5000 N_q(T,C)=0 for q'")


# ---------------------------------------------------------------------------
# [E] no-singleton homometry
# ---------------------------------------------------------------------------

def first_differing_order(w1, w2):
    for k in range(1, len(w1)):
        if window_counts(w1, k) != window_counts(w2, k):
            return k
    return None


def block_E():
    w1, w2 = "AAAACACC", "AAAACCAC"
    L = len(w1)
    eq(letter_counts(w1), letter_counts(w2), "L=8 counts")
    ok(all(letter_counts(w1)[a] != 1 for a in DNA), "L=8 no singleton")
    for d in range(1, L):
        eq(pair_counts(w1, d), pair_counts(w2, d), f"L=8 pairs d={d}")
    ok(not same_class(w1, w2), "L=8 classes differ")
    ok(primitive(w1) and primitive(w2), "L=8 primitive")
    eq(first_differing_order(w1, w2), 4, "L=8 first separating order")

    L = 20
    P, Q = {0, 1, 4, 10, 12, 17}, {0, 1, 8, 11, 13, 17}

    def difference_multiset(S):
        out = Counter()
        for p in S:
            for r in S:
                out[(r - p) % L] += 1
        return out

    eq(difference_multiset(P), difference_multiset(Q), "L=20 difference multisets")
    h1 = marker_word(L, [(p, "T") for p in sorted(P)])
    h2 = marker_word(L, [(p, "T") for p in sorted(Q)])
    eq(letter_counts(h1), letter_counts(h2), "L=20 counts")
    ok(all(letter_counts(h1)[a] != 1 for a in DNA), "L=20 no singleton")
    for d in range(1, L):
        eq(pair_counts(h1, d), pair_counts(h2, d), f"L=20 pairs d={d}")
    ok(not same_class(h1, h2), "L=20 classes differ")
    ok(primitive(h1) and primitive(h2), "L=20 primitive")
    eq(first_differing_order(h1, h2), 5, "L=20 first separating order")


# ---------------------------------------------------------------------------
# [F] class instances
# ---------------------------------------------------------------------------

def block_F():
    L, D = 2000, 1000
    w = marker_word(L, [(999, "C"), (1999, "G")])
    ok(in_hadm(w, D) and in_hchain(w, D), "L=2000 word in both classes")

    L, D = 2002, 1000
    w = marker_word(L, [(0, "C"), (1001, "G")])
    ok(in_hadm(w, D), "L=2002 word in H_adm")
    ok(not in_hchain(w, D), "L=2002 word not in H_chain")

    L, D = 5000, 2000
    w = marker_word(L, [(0, "T"), (1000, "C"), (2500, "G"), (3500, "G")])
    ok(in_hchain(w, D), "L=5000 witness in H_chain")
    ok(not in_hadm(w, D), "L=5000 witness not in H_adm")


# ---------------------------------------------------------------------------
# [G] whole-statement pins and statement-level mutations
# ---------------------------------------------------------------------------

def normalized(text):
    return re.sub(r"\s+", " ", text).strip()


PINS = [
    # 00 P1 scope
    'The anchor boundary outside `H_adm(D)`: the exact residual of E22 and the local-statistic obstruction at the slice (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)',
    # 01 P2 no new decoder
    'It proves **no new decoder**: `H_chain(D)` (tag `25`, an unaudited registration) remains the last registered anchor class, and the parts of E22 outside it are not decoded.',
    # 02 P3 labels
    'O4 stays **OPEN**, E22 stays **OPEN**, no leaf is upgraded and milestone 2 is not complete.',
    # 03 P4 no lower bound
    'No general lower bound is claimed.',
    # 04 P5 lag convention
    'The lag bound is the merged convention `D(L) = 1000` for `2000 <= L < 4000` and `D(L) = 2000` for `L >= 4000` (R-O4D-1 in force).',
    # 05 P6 incomparability
    'The classes are incomparable (R-O4PC-4 in force: `H_adm(D) subset H_chain(D)` is **false**).',
    # 06 P7 repaired connectivity
    'so connectivity is automatic at those two lengths; at every other length it is a genuine condition, and it already bites at `L = 2002` (R-O4PC-4).',
    # 07 P8 Proposition 2.2
    '**Proposition 2.2 (the antipodal identity; proved here).** *Let `L >= 2000` be even with `D = D(L) = L/2`. Then* `H_adm(D) = H_chain(D) = {S in H_10(L) : A(S) != empty}`.',
    # 08 P9 Lemma 3.2
    "**Lemma 3.2 (component shift at every local range; proved here).** *Let `L >= 2`, `1 <= R <= L` and `q, q' in Z_L` with* `R <= min(q, L-q, q', L-q')`. *Then `W_R(W_q) = W_R(W_{q'})`; hence every `R`-local statistic agrees on the two words.*",
    # 09 P10 Theorem 3.4
    '*Let `F` be any statistic, `S_1, S_2` distinct rotation classes with `F(S_1) = F(S_2)`, and `K` a promise class containing both. Then every exact-estimate branch for `F` on `K` with failure `eta` has, for one of the two truths, error at least `1/2 - eta`; in particular it is not `(P-complete)` with error `eps` on `K` if `eta < 1/2 - eps`.*',
    # 10 P11 Corollary 3.5
    '*Let `L >= 5` and `1 <= R <= (L-3)/2`. Then `W_{R+1}` and `W_{R+2}` are primitive, lie in `H_10(L)`, are distinct rotation classes, and every `R`-local statistic agrees on them. Hence no `R`-local statistic has an exact-estimate branch that is `(P-complete)` on `H_10(L)` with error `eps < 1/2 - eta`.*',
    # 11 P12 repaired remark
    'For its pair the exact condition of Lemma 3.2 is the min-gap condition, and at even `L` the next value `R = (L-2)/2` still satisfies it with equality, so the corollary is not sharp there.',
    # 12 P13 decoded
    "* **Decoded (imported):** `(U_aud''' u WIDE2 u H_adm(D)) cap {|S| = L}` by the audited selector branches (`U_aud''' cap {h = L}` is empty at `L >= 2000`, Theorem CHAR of x10-o4-next, so this is `(WIDE2 u H_adm(D)) cap {|S| = L}` there), and `H_chain(D) cap {|S| = L}` at the unaudited tag `25`.",
    # 13 P14 not decoded
    '* **Not decoded:** everything else in the three pieces.',
    # 14 P15 no new decoder
    '* **No new decoder is proved here.** The registered slice-correct set does not grow; no anchor class beyond `H_chain(D)` is registered, and its registration is unaudited (R-O4NP-9 records tag `23` unaudited; tag `25` is the connected-anchor registration of pcomp, also unaudited).',
    # 15 P16 O4 open
    '* **O4 stays OPEN.** A decoder for the residual needs a statistic that is not `R`-local with `R` below the marker gap and not the pair pattern: the recorded live routes are order-`k` separation on `RES \\ H_R1`, a certified `10`-mer classification on `NP1-home` (`RIG` refuted in its audited interface form, R-O4NP in force), and the whole-read likelihood.',
    # 16 P17 ledger result
    '- **Result.** The anchor method reaches `H_chain(D)` (imported, tag `25`, unaudited) and no further: no new decoder is proved.',
    # 17 P18 failed approaches
    '- **Failed approaches.** The `D`-bounded pair counts cannot align singleton components farther than `D` apart (pcomp Theorem 7.3; generalized here to every `R`-local statistic below the gap); the full pair pattern cannot decode the no-singleton part (pcomp Theorem 8.3); `D > L/2` double counts the annulus in `ADM` (x10-o4-var Theorem 3.2); the `10`-mer tag `23` interface is blocked by the audited `RIG` refutation (x10-o4-np1, R-O4NP). None of these is retried here.',
    # 18 P19 honesty
    '**Open:** Section 4, E22 as a whole, and O4. **This note is not independently audited and not Lean-checked. No leaf is upgraded; O4 stays OPEN; E22 stays OPEN; `(Info-Upper)` stays a conjecture; no general lower bound and no milestone completion is claimed.**',
    # 19 P20 removed claims
    'No claim removed by an earlier audit is reintroduced: `H_adm subset H_chain` is not claimed (R-O4PC-4), no multiplicity claim beyond "no multiplicity `1`" for the no-singleton instances (R-O4PC-6), the obstructions are exact-estimate model statements only (R-O4PC-9), and `D(L)` is the merged convention (R-O4D-1).',
    # 20 P21 epistemic class
    '- **Epistemic class.** Analytical research note: new lemmas proved from audited imports, with exact finite verification; not Lean-checked; unaudited.',
    # 21 P22 exact residual
    "* **The exact residual of E22 (Section 4; no new decoder).** Decoded at the slice by registered branches: `U_aud'''`, `WIDE2`, `H_adm(D)` and `H_chain(D)` (the last at the unaudited tag `25`), plus `NP1-home` at the branch level (pe16, unregistered).",
    # 22 P23 Result theorem 3.4 summary
    'Theorem 3.4: no exact-estimate branch for any such statistic is `(P-complete)` on a promise class containing both.',
    # 23 P24 ledger question
    '- **Question.** At exactly `eps = 1/20`, gap-map leaf O4/E22, slice `B = L`: where does the `(P-complete)` anchor decoder stop outside `H_adm(D)`, and which front ends are exactly obstructed on the residual?',
    # 24 P25 Result local obstruction
    "* **The local-statistic obstruction (Section 3; proved here).** For an integer `1 <= R <= L` call a statistic `R`-local if it is a function of the multiset of length-`R` cyclic windows of `S` (so pair counts at lags `<= R-1` and `k`-mer spectra for `k <= R` are `R`-local). Lemma 3.2: for `W_q = T` at `0`, `C` at `q`, `A` elsewhere and `R <= min(q, L-q, q', L-q')`, every `R`-local statistic agrees on `W_q` and `W_{q'}`.",
]


def check_pins_body(body):
    for pin in PINS:
        eq(body.count(normalized(pin)), 1, f"pin {normalized(pin)[:70]!r}")


def check_pins(text):
    check_pins_body(normalized(text))


# (pin index, exact fragment of that statement, replacement) -- the mutation is
# applied to the pinned statement, so it is a statement-level mutation.
MUTATIONS = [
    (7, "A(S) != empty", "A(S) == empty"),
    (6, "so connectivity is automatic at those two lengths; at every other length it is a genuine condition, and it already bites at `L = 2002` (R-O4PC-4).",
     "so the connectivity condition only bites at `L > 4000`."),
    (8, "R <= min(q, L-q, q', L-q')", "R <= max(q, L-q, q', L-q')"),
    (22, "is `(P-complete)` on a promise class containing both",
     "is `(P-sound)` on a promise class containing both"),
    (10, "1 <= R <= (L-3)/2", "1 <= R <= (L-2)/2"),
    (2, "milestone 2 is not complete", "milestone 2 is complete"),
    (1, "no new decoder", "a new decoder"),
    (18, "no milestone completion is claimed", "milestone completion is claimed"),
    (9, "eta < 1/2 - eps", "eta < 1/2 + eps"),
    (11, "at even `L` the next value `R = (L-2)/2` still satisfies it with equality",
     "at even `L` the next value `R = (L-2)/2` already violates it"),
    (14, "also unaudited", "audited"),
    (12, "at the unaudited tag `25`", "at the audited tag `25`"),
    (15, "not `R`-local with `R` below the marker gap", "`R`-local for every `R`"),
    (13, "* **Not decoded:** everything else in the three pieces.",
     "* **Decoded:** everything else in the three pieces."),
    (4, "for `2000 <= L < 4000`", "for `2000 <= L <= 4000`"),
    (19, "`H_adm subset H_chain` is not claimed", "`H_adm subset H_chain` is claimed"),
    (23, "which front ends are exactly obstructed on the residual?",
     "which front ends are all decoded on the residual?"),
    (21, "(pe16, unregistered)", "(pe16, registered)"),
    (5, "is **false**", "is **true**"),
    (3, "No general lower bound is claimed.", "A general lower bound is claimed."),
    (17, "None of these is retried here.", "One of these is retried here."),
    (23, "slice `B = L`", "slice `B > L`"),
    (20, "not Lean-checked; unaudited.", "Lean-checked and audited."),
    (16, "no further", "further"),
    (0, "gap-map leaf O4)", "gap-map leaf O5)"),
]


def block_G(text, run_mutations):
    body = normalized(text)
    check_pins_body(body)
    if not run_mutations:
        return
    caught = 0
    for index, old, new in MUTATIONS:
        pin = normalized(PINS[index])
        ok(old in pin, f"mutation source in pin {index}: {old[:60]!r}")
        mutated = body.replace(pin, pin.replace(old, new, 1), 1)
        ok(mutated != body, f"mutation applied: {old[:60]!r}")
        try:
            check_pins_body(mutated)
        except SystemExit:
            caught += 1
            continue
        raise SystemExit(f"FAIL: mutation survived: {old[:60]!r} -> {new[:60]!r}")
    eq(caught, len(MUTATIONS), "statement mutations rejected")


# ---------------------------------------------------------------------------
# [H] the gap-map entries
# ---------------------------------------------------------------------------

def block_H(map_text):
    m = re.search(r"ENTRY E22\nNODE: ([^\n]*)\nLABEL: ([^\n]*)\n", map_text)
    ok(m is not None, "E22 entry present")
    eq(m.group(2).strip(), "OPEN", "E22 LABEL")
    ok("[OPEN] (E22)" in map_text, "E22 tree line OPEN")
    ok("### O4. `X10'` decoder remainder at `B = L` (E22)" in map_text, "O4 section present")
    o4_start = map_text.index("### O4.")
    o4_end = map_text.index("### O5.", o4_start)
    o4 = map_text[o4_start:o4_end]

    # the packet's paragraph is labelled unaudited and keeps O4 OPEN
    packet = o4.index("O4 anchor boundary and local-statistic packet")
    ok("unaudited" in o4[packet:packet + 300], "packet paragraph labelled unaudited")
    ok("O4 stays OPEN" in o4[packet:packet + 20000].replace("*", ""),
       "packet paragraph keeps O4 OPEN")

    # this audit's paragraph and AUDIT-STATUS are appended and keep O4 OPEN
    ok("O4 anchor boundary and local-statistic audit" in o4, "audit paragraph present")
    tail = o4[o4.rindex("AUDIT-STATUS:"):]
    ok("Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4CP-" in tail,
       "AUDIT-STATUS names the repairs")
    ok("O4 stays OPEN" in tail.replace("*", ""), "AUDIT-STATUS keeps O4 OPEN")

    # no label upgrade anywhere in the O4 entry
    plain = o4.replace("*", "").lower()
    for bad in ("o4 is closed", "e22 is closed", "milestone 2 is complete"):
        ok(bad not in plain, f"no upgrade: {bad!r}")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--long", action="store_true")
    ap.add_argument("--mutations", action="store_true")
    args = ap.parse_args()

    block_A()
    print(f"[A] exact arithmetic: OK ({CHECKS} checks)")
    block_B(args.long)
    print(f"[B] antipodal identity: OK ({CHECKS} checks)")
    block_C()
    print(f"[C] component shift and threshold: OK ({CHECKS} checks)")
    block_D()
    print(f"[D] real-scale instance: OK ({CHECKS} checks)")
    block_E()
    print(f"[E] no-singleton homometry: OK ({CHECKS} checks)")
    block_F()
    print(f"[F] class instances: OK ({CHECKS} checks)")
    text = NOTE.read_text()
    block_G(text, args.mutations)
    print(f"[G] statement pins: OK ({CHECKS} checks)")
    block_H(MAP.read_text())
    print(f"[H] gap-map entries: OK ({CHECKS} checks)")

    totals = {
        (False, False): 29787,
        (False, True): 30162,
        (True, False): 39875,
        (True, True): 40250,
    }
    expected = totals[(args.long, args.mutations)]
    if CHECKS != expected:
        raise SystemExit(f"FAIL: pinned total: got {CHECKS}, want {expected}")
    print(f"OK: {CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
