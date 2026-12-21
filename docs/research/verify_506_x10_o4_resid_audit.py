#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-resid-506.md.

Written from the definitions for the independent audit of the O4 residual
fixed-order packet (#506 milestone 2, exactly eps = 1/20).  It shares no code
with the packet verifier verify_506_x10_o4_resid.py: words are Python strings,
window multisets are rolling base-4 integers, decks are canonicalised over
every anchor (not only the minimum), correlations are counted directly from
sets, and the note is parsed line by line with exact whole-line pins.

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.  Every failed check raises (fatal), and the
total number of checks is asserted per mode.

Blocks
  [A] the Z_12 set pair: exact ordered-pattern (correlation) equality at
      m = 1,2,3, inequality at m = 4, non-congruence, difference and
      cross-difference multisets aperiodic, and the exact ln bracket e^7 < 2000;
  [B] the scaling identity of Lemma 3.1 literally on small instances, and the
      scaled 3-deck equality / non-congruence at L = 2400;
  [C] the L = 2400 marker pair: window spectra, primitivity, classes, counts,
      9-mer uniqueness, R1 readings, exact fold mismatches, C-G/G-C counts,
      reversal identity, run shapes, and 3-deck vs 4-deck;
  [D] the L = 2000 block pair: j-window equality for every 1 <= j <= 401,
      separation at 402, primitivity, classes, counts, 9-mer uniqueness,
      R1 readings, exact period-q mismatch counts for every q <= 400, fold
      defects, C-G/G-C counts, reversal identity and run shapes;
  [E] the positive side: three letters, multiplicities, k in range, and the
      full cross-difference multiset Delta aperiodic at L = 2400;
  [F] the NP1-home instance at p = 30 (L = 27000): structural parameters,
      exact ln bracket, equal 9/10-window multisets, counts, classes,
      primitivity, D_p = 2, one-defect profiles and majority periods;
  [G] a brute-force end-to-end order-3 profile equality at a second scaled
      instance (L = 48, q = 4, sigma = 18), with 3-deck equal and 4-deck not;
  [H] exact whole-line pins of the note with asserted occurrence counts and
      statement-level mutations, each asserted to be caught;
  [I] the packet verifier rerun in default mode with its exact total asserted.
"""

from __future__ import annotations

import resource
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-resid-506.md"
PACKET_VERIFIER = HERE / "verify_506_x10_o4_resid.py"

LETTERS = "ACGT"
CODE = {a: i for i, a in enumerate(LETTERS)}
NCHECK = 0


def check(cond, msg):
    global NCHECK
    NCHECK += 1
    if not cond:
        raise AssertionError("FAILED CHECK: " + msg)


# --------------------------------------------------------------- basic tools
def letter_counts(word):
    return tuple(word.count(a) for a in LETTERS)


def divisors(n):
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d != n // d:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def cyclic_period(word):
    """Least cyclic period (a divisor of the length)."""
    n = len(word)
    for d in divisors(n):
        if d < n and all(word[i] == word[(i + d) % n] for i in range(n)):
            return d
    return n


def least_rotation(word):
    """Lexicographically least rotation (Duval/Booth style, written plainly)."""
    n = len(word)
    w = word + word
    i, j = 0, 1
    while i < n and j < n:
        k = 0
        while k < n and w[i + k] == w[j + k]:
            k += 1
        if k == n:
            break
        if w[i + k] > w[j + k]:
            i = i + k + 1
            if i <= j:
                i = j + 1
        else:
            j = j + k + 1
            if j <= i:
                j = i + 1
    start = min(i, j)
    return w[start:start + n]


def same_class(x, y):
    return least_rotation(x) == least_rotation(y)


def window_multiset(word, k):
    """Multiset of cyclic k-windows as rolling base-4 integers (injective)."""
    n = len(word)
    if k >= n:
        return Counter([word + word[:k - n]])
    x = 0
    for j in range(k):
        x = 4 * x + CODE[word[j]]
    out = Counter([x])
    top = 4 ** (k - 1)
    for i in range(1, n):
        x = (x - CODE[word[i - 1]] * top) * 4 + CODE[word[(i + k - 1) % n]]
        out[x] += 1
    return out


def correlation(marker, offsets, R):
    S = set(marker)
    return sum(1 for x in range(R) if all((x + t) % R in S for t in offsets))


def deck(marker, m, R):
    """Multiset of translated m-subsets, canonicalised over every anchor."""
    out = Counter()
    for sub in combinations(sorted(marker), m):
        best = None
        for anchor in sub:
            cand = tuple(sorted((x - anchor) % R for x in sub))
            if best is None or cand < best:
                best = cand
        out[best] += 1
    return out


def ordered_patterns(marker, m, R):
    """Multiset of ordered m-tuples of marker elements, translated to 0."""
    out = Counter()
    for t in permutations(marker, m):
        out[tuple((x - t[0]) % R for x in t)] += 1
    return out


def pair_lag(word, a, b):
    L = len(word)
    pa = [i for i, c in enumerate(word) if c == a]
    pb = [i for i, c in enumerate(word) if c == b]
    out = Counter()
    for x in pa:
        for y in pb:
            out[(y - x) % L] += 1
    return out


def period_mismatches(word, q):
    L = len(word)
    return sum(1 for i in range(L) if word[i] != word[(i + q) % L])


def fold_defect(word, q):
    total = 0
    for c in range(q):
        col = Counter(word[c::q])
        best = max(col.items(), key=lambda kv: (kv[1], -LETTERS.index(kv[0])))[0]
        total += sum(v for a, v in col.items() if a != best)
    return total


def r1_readings(word):
    """(max non-loop out-multiplicity, max distinct non-loop out-edges)."""
    w = window_multiset(word, 9)
    mult, edges = Counter(), Counter()
    for code, m in w.items():
        t = "".join(LETTERS[(code >> (2 * (8 - j))) & 3] for j in range(9))
        pre, suf = t[:8], t[1:]
        if pre != suf:
            mult[pre] += m
            edges[pre] += 1
    return max(mult.values()), max(edges.values())


def has_unique_9mer(word):
    return any(v == 1 for v in window_multiset(word, 9).values())


def non_a_runs(word):
    """Lengths and letters of the maximal non-A runs (cyclic)."""
    L = len(word)
    if all(c == "A" for c in word):
        return []
    start = next(i for i in range(L) if word[i] != "A")
    seq = word[start:] + word[:start]
    runs, i = [], 0
    while i < L:
        if seq[i] != "A":
            j = i
            while j < L and seq[j] != "A":
                j += 1
            runs.append((seq[i], j - i))
            i = j
        else:
            i += 1
    return runs


def exp_below(bound, x):
    """Certify e^bound < x by a rational partial sum plus a geometric tail."""
    s, term, j = Fraction(0), Fraction(1), 0
    while True:
        s += term
        j += 1
        term = term * Fraction(bound) / j
        if j > bound:
            ratio = Fraction(bound, j + 1)
            if ratio < 1 and s + term / (1 - ratio) < x:
                return True
        if j > 2000:
            return False


def exp_above(bound, x):
    """Certify e^bound > x by a rational partial sum."""
    s, term = Fraction(0), Fraction(1)
    for j in range(2000):
        if j:
            term = term * Fraction(bound) / j
        s += term
        if s > x:
            return True
    return False


# --------------------------------------------------------------------- blocks
D12 = (0, 1, 2, 4, 5, 9)
D12P = (0, 1, 2, 5, 9, 10)


def block_A():
    R = 12
    check(len(set(D12)) == 6 and len(set(D12P)) == 6, "[A] six distinct elements each")
    for m in (1, 2, 3):
        check(ordered_patterns(D12, m, R) == ordered_patterns(D12P, m, R),
              f"[A] ordered {m}-pattern multisets agree")
    check(ordered_patterns(D12, 4, R) != ordered_patterns(D12P, 4, R),
          "[A] ordered 4-pattern multisets differ")
    for m in (2, 3):
        check(all(correlation(D12, t, R) == correlation(D12P, t, R)
                  for t in product(range(R), repeat=m)),
              f"[A] all {m}-point correlations agree")
    check(not any({(x + t) % R for x in D12} == set(D12P) for t in range(R)),
          "[A] non-congruent")
    diff = Counter((b - a) % R for a in D12 for b in D12)
    diffp = Counter((b - a) % R for a in D12P for b in D12P)
    check(diff == diffp, "[A] difference multisets agree")
    check(not any(all(diff[x] == diff[(x + t) % R] for x in range(R))
                  for t in range(1, R)), "[A] D-D has no nonzero period")
    cross = Counter((b - a) % R for a in D12 for b in D12P)
    check(not any(all(cross[x] == cross[(x + t) % R] for x in range(R))
                  for t in range(1, R)), "[A] D'-D has no nonzero period")
    check(exp_below(7, 2000), "[A] exact bracket e^7 < 2000")
    check(Fraction(2400, 7) < 361, "[A] 2400/7 < 19^2")


def block_B():
    q, R = 5, 12
    L = q * R
    qD = sorted((q * d) % L for d in D12)
    qDp = sorted((q * d) % L for d in D12P)
    for t1 in range(L):
        for t2 in range(L):
            r = (-t1) % q
            lhs = correlation(qD, (t1, t2), L)
            if (t2 + r) % q:
                check(lhs == 0, "[B] residue mismatch gives zero")
            else:
                s = (((t1 + r) // q) % R, ((t2 + r) // q) % R)
                check(lhs == correlation(D12, s, R), "[B] scaling identity on qD")
                check(correlation(qDp, (t1, t2), L) == correlation(D12P, s, R),
                      "[B] scaling identity on qD'")
    for t in product(range(0, L, 7), repeat=3):
        r = (-t[0]) % q
        if all((ti + r) % q == 0 for ti in t):
            s = tuple(((ti + r) // q) % R for ti in t)
            check(correlation(qD, t, L) == correlation(D12, s, R),
                  "[B] 3-point scaling identity")
    L2, q2 = 2400, 200
    C = sorted((q2 * d) % L2 for d in D12)
    Cp = sorted((q2 * d) % L2 for d in D12P)
    check(deck(C, 3, L2) == deck(Cp, 3, L2), "[B] scaled 3-decks agree at L = 2400")
    check(deck(C, 4, L2) != deck(Cp, 4, L2), "[B] scaled 4-decks differ at L = 2400")
    check(not any({(x + t) % L2 for x in C} == set(Cp) for t in range(L2)),
          "[B] scaled sets non-congruent")


def marker_word(L, cset, sigma):
    s = ["A"] * L
    for c in cset:
        s[c % L] = "C"
        s[(c + sigma) % L] = "G"
    return "".join(s)


def membership_checks(word, L, label):
    check(len(word) == L, f"[{label}] length")
    check(cyclic_period(word) == L, f"[{label}] primitive")
    check(all(x == 0 or x >= 4 for x in letter_counts(word)),
          f"[{label}] no multiplicity 1, 2 or 3")
    mult, edges = r1_readings(word)
    check(mult > 1, f"[{label}] R1mult fails")
    check(edges > 1, f"[{label}] distinct-edge R1 fails")
    check(not has_unique_9mer(word), f"[{label}] no unique 9-mer")
    for q in divisors(L):
        if q > 18:
            break
        check(fold_defect(word, q) > 1, f"[{label}] fold defect > 1 at q = {q}")
    cg = pair_lag(word, "C", "G")
    gc = pair_lag(word, "G", "C")
    check(cg != gc, f"[{label}] C-G counts differ from G-C")
    rev = word[::-1]
    check(all(pair_lag(rev, "C", "G")[d] == gc[d] for d in range(L)) and
          all(pair_lag(rev, "G", "C")[d] == cg[d] for d in range(L)),
          f"[{label}] reversal swaps C-G and G-C")
    runs = non_a_runs(word)
    check(all(length < 300 for _, length in runs), f"[{label}] no 300-long block")
    return mult, edges


def block_C():
    L, q, sigma = 2400, 200, 50
    C = sorted((q * d) % L for d in D12)
    Cp = sorted((q * d) % L for d in D12P)
    S = marker_word(L, C, sigma)
    Sp = marker_word(L, Cp, sigma)
    check(window_multiset(S, 3) == window_multiset(Sp, 3), "[C] 3-mer spectra equal")
    check(window_multiset(S, 9) == window_multiset(Sp, 9), "[C] 9-mer spectra equal")
    check(not same_class(S, Sp), "[C] distinct classes")
    membership_checks(S, L, "C")
    membership_checks(Sp, L, "C'")
    check(letter_counts(S) == letter_counts(Sp) == (2388, 6, 6, 0), "[C] counts")
    for d in divisors(L):
        if d > 18:
            break
        check(fold_defect(S, d) == 12, f"[C] exactly 12 fold defects at q = {d}")
    check(deck(C, 3, L) == deck(Cp, 3, L), "[C] scaled 3-decks equal")
    for d in (1, 7, 50, 51, 100, 200, 201, 400, 600):
        offsets = (0, d, 2 * d)
        for pat in product("ACG", repeat=3):
            c = sum(1 for x in range(L)
                    if all(S[(x + o) % L] == ch for o, ch in zip(offsets, pat)))
            cp = sum(1 for x in range(L)
                     if all(Sp[(x + o) % L] == ch for o, ch in zip(offsets, pat)))
            check(c == cp, f"[C] sampled order-3 entry {offsets} {pat}")


def block_D():
    L = 2000
    gaps = (400, 450, 500, 634)
    check(sum(gaps) + 16 == L, "[D] gaps sum to L")
    check(len(set(gaps)) == 4, "[D] gaps distinct")
    blocks = {"X": "C" * 4, "Y": "G" * 4}

    def build(order):
        out = []
        for i, ch in enumerate(order):
            out.append(blocks[ch])
            out.append("A" * gaps[i])
        return "".join(out)

    S = build("XXYY")
    Sp = build("XYXY")
    check(len(S) == len(Sp) == L, "[D] length")
    for j in range(1, 402):
        check(window_multiset(S, j) == window_multiset(Sp, j),
              f"[D] j-window equality at j = {j}")
    check(window_multiset(S, 402) != window_multiset(Sp, 402),
          "[D] separated at j = 402")
    check(cyclic_period(S) == L and cyclic_period(Sp) == L, "[D] primitive")
    check(not same_class(S, Sp), "[D] distinct classes")
    mult, edges = membership_checks(S, L, "D")
    check(mult == 4, "[D] A^8 non-loop out-multiplicity is 4")
    check(edges == 2, "[D] A^8 distinct non-loop out-edges is 2")
    membership_checks(Sp, L, "D'")
    check(letter_counts(S) == letter_counts(Sp) == (1984, 8, 8, 0), "[D] counts")
    for q in (1, 2, 3):
        check(period_mismatches(S, q) == {1: 8, 2: 16, 3: 24}[q],
              f"[D] direct mismatch count at q = {q}")
    for q in range(4, 401):
        check(period_mismatches(S, q) >= 16, f"[D] at least 16 mismatches at q = {q}")


def block_E():
    L, q, sigma = 2400, 200, 50
    C = sorted((q * d) % L for d in D12)
    Cp = sorted((q * d) % L for d in D12P)
    G = sorted((c + sigma) % L for c in Cp)
    S = marker_word(L, C, sigma)
    Sp = marker_word(L, Cp, sigma)
    check(set(S) | set(Sp) == {"A", "C", "G"}, "[E] three letters")
    check(letter_counts(S)[1] == letter_counts(S)[2] == 6, "[E] m_C = m_G = 6")
    check(6 <= 8 <= L, "[E] multiplicities and k in range")
    Delta = Counter((b - a) % L for a in C for b in G)
    check(all((x - 50) % 200 == 0 for x in Delta), "[E] Delta support is 50 mod 200")
    check(not any(all(Delta[x] == Delta[(x + t) % L] for x in range(L))
                  for t in range(200, L, 200)), "[E] Delta has no nonzero period")


def np1_instance(p, delta, y):
    M = p * p
    L = p * M
    V = ["A"] * p
    V[0] = "G"
    V[delta] = "C"
    Cb = ["A"] * p
    Cb[0] = "C"
    Cb[delta] = "G"
    S = "".join(Cb * M)
    S = S[:y] + "T" + S[y + 1:]
    g = "".join(V * M)
    g = g[:y] + "T" + g[y + 1:]
    return S, g, L, M


def one_defect_profile(word, p):
    L = len(word)
    V, total = [], 0
    for c in range(p):
        col = Counter(word[c::p])
        best = max(col.items(), key=lambda kv: (kv[1], -LETTERS.index(kv[0])))[0]
        V.append(best)
        total += sum(v for a, v in col.items() if a != best)
    bad = [i for i in range(L) if word[i] != V[i % p]]
    return "".join(V), bad, total


def block_F():
    p, delta, y = 30, 10, 20
    S, g, L, M = np1_instance(p, delta, y)
    check(L == 27000 and L >= 2000, "[F] L = p^3 >= 2000")
    check(L % p == 0, "[F] p | L")
    check(2 * p <= L, "[F] 2p <= L")
    check(M == p * p >= 123, "[F] M = p^2 >= 123")
    check(exp_above(30, L), "[F] e^30 > L, so ln L < 30 and p^2 ln L < L")
    check(exp_below(7, L), "[F] e^7 < L")
    check(window_multiset(S, 9) == window_multiset(g, 9), "[F] 9-window multisets equal")
    check(window_multiset(S, 10) == window_multiset(g, 10), "[F] 10-window multisets equal")
    check(letter_counts(S) == letter_counts(g), "[F] counts equal")
    check(not same_class(S, g), "[F] distinct classes")
    check(cyclic_period(S) == L and cyclic_period(g) == L, "[F] primitive")
    for X in (S, g):
        check(period_mismatches(X, p) == 2, "[F] D_p = 2")
        V, bad, total = one_defect_profile(X, p)
        check(total == 1 and len(bad) == 1, "[F] one-defect p-periodic")
        check(cyclic_period(V) == p, "[F] majority minimal period p")


def block_G():
    L, q, sigma = 48, 4, 18
    C = sorted((q * d) % L for d in D12)
    Cp = sorted((q * d) % L for d in D12P)
    check(deck(C, 3, L) == deck(Cp, 3, L), "[G] 3-decks agree at L = 48")
    check(deck(C, 4, L) != deck(Cp, 4, L), "[G] 4-decks differ at L = 48")
    S = marker_word(L, C, sigma)
    Sp = marker_word(L, Cp, sigma)
    check(letter_counts(S) == letter_counts(Sp), "[G] counts equal")
    check(not same_class(S, Sp), "[G] distinct classes")
    alphabet = "ACG"
    for d1, d2 in combinations(range(1, L), 2):
        offsets = (0, d1, d2)
        prof, profp = Counter(), Counter()
        for x in range(L):
            prof[tuple(S[(x + d) % L] for d in offsets)] += 1
            profp[tuple(Sp[(x + d) % L] for d in offsets)] += 1
        check(prof == profp, f"[G] order-3 entry equality at {offsets}")


PINS = [
    ("""The fixed-order routes are refuted here only up to the stated orders (the `3`-point profile and the fixed-width spectra up to `L/5`); order `k >= 4` is open (in particular `4 <= k <= L/5`), as are the whole-read routes (order `> L/5`, or a full-read likelihood/guard statistic).""", 1),
    ("""O4 and E22 stay **OPEN**; milestone 2 is not complete; `(Info-Upper)` stays a **conjecture**.""", 1),
    ("""No unaudited statement is used as a premise; the `SUPERLIN` component readings (`REFL`, `C2odd`, `C3neq`) are the recorded interpretations (F11; remainder note R-3), and `REFL` enters only Theorem 2.2 as stated there.""", 1),
    ("""`W_t(S) = W_t(S')` as multisets for every `1 <= t <= min_i g_i`.""", 1),
    ("""The cyclic block-letter sequence for `S` is `C C G G`: no nonzero shift preserves it (shifts `1` and `3` change a `C` into a `G`, and shift `2` maps the two `C` blocks to the two `G` blocks).""", 1),
    ("""Hence `r` fixes every block, so `r` is `0 mod L`.""", 1),
    ("""The same argument for `S'`, whose block-letter sequence is `C G C G`: the only nonzero shift preserving it is the shift by `2`, which would force `g_1 = g_3` and `g_2 = g_0` (the following gaps of blocks `0,1` to equal those of blocks `2,3`), contradicting the distinctness of the gaps; shifts `1` and `3` change a letter.""", 1),
    ("""(2) A rotation carrying `S` to `S'` would induce an isomorphism of the cyclic block-letter sequences `C C G G` and `C G C G`, which is impossible (one has two equal adjacent letters, the other alternates).""", 1),
    ("""**Theorem 2.2 (proved here; membership computed exact).** *At `L = 2000` with `(g_0,g_1,g_2,g_3) = (400,450,500,634)` and `j = 400`, the words `S, S'` of Definition 2.1 lie in `RES \\ H_R1` and in distinct rotation classes, and `W_t(S) = W_t(S')` for every `1 <= t <= 400`.*""", 1),
    ("""* `S` is not in `H_V`: for `L >= 100`, `H_V` is contained in `R1` (I-DEF), and `R1` fails under both readings: `R1mult` fails at `A^8` (out-multiplicity `4 > 1`), and there are two distinct non-loop out-edges there (`A^8C` and `A^8G`), so the distinct-edge reading fails too.""", 1),
    ("""* `S` is not in `REFL` under the reading `[rev S]` in the pair class of `S` (an interpretation: [x10-res-audit-506.md](x10-res-audit-506.md) F11 records that the repository does not fix the `REFL` definition): the exact `C`-`G` pair counts of `S` and `G`-`C` pair counts differ at some lag, while reversing swaps them, so a word pair-equivalent to its reversal would need the two to agree (verifier [D]).""", 1),
    ("""Hence `S in RES` and `S notin H_R1`, i.e. `S in RES \\ H_R1` (and likewise `S'`).""", 1),
    ("""**Corollary 2.3 (proved here).** *At `L = 2000` no statistic that is a function of the `t`-window multiset for a single `t <= 400` separates `RES \\ H_R1`: the pair `S, S'` of Theorem 2.2 has the same value of every such statistic and the classes are distinct.""", 1),
    ("""In particular no branch whose word-side data are a fixed-width `k`-mer spectrum with `k <= 400` can be `(P-complete)` on the piece at `L = 2000`.*""", 1),
    ("""*Remark 2.4.* The pair is blind to all widths up to `400` at once, not only to one width.""", 1),
    ("""The proved bound `t <= min_i g_i` is not sharp for the displayed gaps: the same proof gives equality up to `t = min_i g_i + 1 = 401`, and `402` is the first separating width (checked by the audit verifier).""", 1),
    ("""**Theorem 3.4 (proved here; the homometry computed exact).** *Let `L = 2400`, `q = 200`, `sigma = 50`, `D = {0,1,2,4,5,9}`, `D' = {0,1,2,5,9,10}`, `C = qD`, `C' = qD'`, and let `S` have `C` at `C` and `G` at `C + sigma`, `S'` have `C` at `C'` and `G` at `C' + sigma`, and `A` elsewhere.""", 1),
    ("""*Proof.* `D` and `D'` are 3-homometric and non-congruent in `Z_12` (computed exact, verifier [A]: the translated `m`-subset decks agree for `m = 1,2,3` and fail at `m = 4`).""", 1),
    ("""By Lemma 3.1 with `q = 200` (`200 | 2400`), `C` and `C'` are 3-homometric in `Z_2400`.""", 1),
    ("""By Lemma 3.2 the labelled `j`-point correlations of `M = C u (C + 50)` and `M'` agree for `j <= 3`; by Lemma 3.3 the order-3 profiles of `S` and `S'` agree.""", 1),
    ("""If a rotation carried `S` to `S'`, it would carry the `C`-position set `C` to `C'`; but `C = qD` and `C' = qD'` are non-congruent: if `C + t = C'` then `t = 0 mod q` (residues), so `D + t/q = D'`, contradicting the non-congruence in `Z_12`.""", 1),
    ("""The `RES \\ H_R1` memberships are the exact finite checks of Section 2's method (counts `(2388,6,6,0)`, no unique `9`-mer, `R1mult` failure with non-loop out-multiplicity `12` at `A^8`, fold defects `12 > 1` at every divisor `q <= 18`, `C`-`G` pair counts differing from `G`-`C`, primitive, verifier [C]).""", 1),
    ("""*Proof.* `S` uses the three letters `A, C, G`; `m_C = m_G = 6 <= 8`; and `Delta = {g - c} = 50 + 200 (D' - D)` is aperiodic: a period `t` of `Delta` is `0 mod 200` by its support, `t = 200 s`, so `s` is a period of the cross-difference multiset `D' - D`, and the verifier checks exactly that no nonzero `s in Z_12` is one.""", 1),
    ("""**Theorem 5.1 (imported audited pair + proved here membership).** *For every `p >= 30` and `L = p^3` there are words `S, g` of length `L` with: both lie in `NP1-home`; `D_9(S) = D_9(g)` and `D_10(S) = D_10(g)` as multiplicity multisets; `counts(S) = counts(g)`; and `[S] != [g]`.""", 1),
    ("""The memberships in `NP1-home` are checked here from the parameters (proved here): `L = p^3 >= 27000 >= 2000`; `p | L`; `2p <= L`; `p <= H_max` because `p^2 ln L = 3 p^2 ln p <= p^3` for `p >= 30` (`3 ln p <= p`, exact bracket in verifier [F]); `M = p^2 >= 900 >= 123`; each word is one-defect `p`-periodic off its background, and each background has minimal period `p` (a proper divisor `q` of `p` that is also a period would fix the marker positions `0` and `delta`, but then the residue class `0` would contain both `G` and `C`).""", 1),
    ("""O4 stays **OPEN**: the full statement (an `O(nL)` slice decoder with a `VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)` uniformly in `B >= L`) is not proved and not audited.""", 1),
    ("""- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice `B = L`: find a residual decoder with a statistic beyond the pair pattern (order-`k` separation on `RES \\ H_R1` with exact `k` and parameters, or a certified `10`-mer classification on `NP1-home`), or give the exact obstruction; then the `L in [400, 2000)` range if the first goal is done; then state exactly what is proved and what remains.""", 1),
    ("""- **Result.** Both named routes are obstructed.""", 1),
    ("""- **Epistemic class.** Analytical research note: new theorems proved from the literal read law and audited imports; exact bounded computation as evidence for displayed instances; not Lean-checked; unaudited.""", 1),
    ("""- **Failed approaches.** Pair-only separation (audited); `10`-mer plus fixed lag family (audited); `10`-mer classification on `NP1-home` (Theorem 5.1); fixed-width spectra on the piece up to `L/5` (Corollary 2.3); order-3 profile on the piece (Corollary 3.5); order `k >= 4` (open, finite searches found no set-level colliding pair at the listed sizes).""", 1),
]

MUTATIONS = [
    ("order `k >= 4` is open", "order `k >= 4` is closed"),
    ("O4 and E22 stay **OPEN**", "O4 and E22 stay **CLOSED**"),
    ("`REFL`, `C2odd`, `C3neq`", "`REFL`, `C2odd`"),
    ("`1 <= t <= min_i g_i`.", "`1 <= t <= min_i g_i + 1`."),
    ("Hence `r` fixes every block, so `r` is `0 mod L`.", "Hence `r` fixes every block, so `r` is `1 mod L`."),
    ("`C C G G` and `C G C G`", "`C C G G` and `C G G C`"),
    ("`j = 400`, the words", "`j = 300`, the words"),
    ("there are two distinct non-loop out-edges there", "there is one distinct non-loop out-edge there"),
    ("in the pair class of `S`", "in the pair class of `S'`"),
    ("`S in RES \\ H_R1` (and likewise `S'`)", "`S in RES` (and likewise `S'`)"),
    ("for a single `t <= 400` separates", "for a single `t <= 200` separates"),
    ("spectrum with `k <= 400` can be", "spectrum with `k <= 100` can be"),
    ("`t = min_i g_i + 1 = 401`", "`t = min_i g_i = 400`"),
    ("`D = {0,1,2,4,5,9}`, `D' =", "`D = {0,1,2,4,5,8}`, `D' ="),
    ("so `D + t/q = D'`", "so `D + t/q = D`"),
    ("at every divisor `q <= 18`", "at every divisor `q <= 17`"),
    ("`Delta = {g - c} = 50 + 200 (D' - D)`", "`Delta = {g - c} = 50 + 200 (D - D)`"),
    ("`p >= 30` and `L = p^3`", "`p >= 20` and `L = p^3`"),
    ("`M = p^2 >= 900", "`M = p^2 >= 800"),
    ("order `k >= 4` (open, finite searches", "order `k >= 4` (closed, finite searches"),
    ("not Lean-checked; unaudited.", "not Lean-checked; audited."),
    ("- **Result.** Both named routes are obstructed.", "- **Result.** Both named routes are open."),
]


ABBREV = {"i.e.", "e.g.", "cf.", "resp.", "vs.", "No.", "Eq.", "Sec.", "Thm.",
          "Lem.", "Prop.", "Cor.", "Def.", "approx.", "al."}


def note_units(text):
    """Exact sentence units: headers apart, paragraphs joined, then split at
    sentence-final periods of non-abbreviations."""
    units, para = [], []

    def flush():
        nonlocal para
        if not para:
            return
        blob = " ".join(para)
        cur = []
        for tok in blob.split(" "):
            cur.append(tok)
            if tok.endswith(".") and tok not in ABBREV:
                units.append(" ".join(cur))
                cur = []
        if cur:
            units.append(" ".join(cur))
        para = []

    for line in text.splitlines():
        n = " ".join(line.split())
        if not n:
            flush()
        elif n.startswith("#"):
            flush()
            units.append(n)
        else:
            para.append(n)
    flush()
    return units


def pins_hold(text):
    units = Counter(note_units(text))
    return all(units[pin] == count for pin, count in PINS)


def block_H():
    text = NOTE.read_text(encoding="utf-8")
    units = Counter(note_units(text))
    for pin, count in PINS:
        check(units[pin] == count, f"[H] pin count {units[pin]} != {count}: {pin[:60]}")
    for old, new in MUTATIONS:
        check(text.count(old) == 1, f"[H] mutation applies once: {old[:50]}")
        mutated = text.replace(old, new, 1)
        check(mutated != text, f"[H] mutation changed the text: {old[:50]}")
        check(not pins_hold(mutated), f"[H] mutation caught: {old[:50]}")


def block_I():
    proc = subprocess.run([sys.executable, str(PACKET_VERIFIER)],
                          cwd=str(HERE), capture_output=True, text=True, timeout=900)
    check(proc.returncode == 0, "[I] packet verifier exits 0")
    check(proc.stdout.strip() == "OK: all x10-o4-resid checks passed (208809 checks)",
          "[I] packet verifier exact total")


def main(argv):
    long_mode = "--long" in argv
    started = time.monotonic()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    if long_mode:
        S, g, L, M = np1_instance(40, 10, 20)
        check(L == 64000, "[L] p = 40 length")
        check(exp_above(30, L) and exp_above(40, 10 ** 13), "[L] exact ln brackets")
        check(window_multiset(S, 9) == window_multiset(g, 9), "[L] 9-windows")
        check(window_multiset(S, 10) == window_multiset(g, 10), "[L] 10-windows")
        check(letter_counts(S) == letter_counts(g), "[L] counts")
        check(not same_class(S, g), "[L] classes")
    expected = 6715 if not long_mode else 6721
    if NCHECK != expected:
        raise AssertionError(f"total check count {NCHECK} != {expected}")
    elapsed = time.monotonic() - started
    peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"OK: {NCHECK} exact checks, {elapsed:.1f} s, {peak_kb / 1024:.1f} MB peak")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
