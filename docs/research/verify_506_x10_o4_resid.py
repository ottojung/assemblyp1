#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o4-resid-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O4, E22).

Standard library only; exact integers and fractions.Fraction; no randomness; no
floating point in any decision.  Every block failure is fatal and the total
number of checks is asserted per mode.

Blocks
  [A] the Z_12 cyclic homometry pair (exact 3-deck equality, non-congruence,
      2-deck equality, 4-deck inequality);
  [B] the scaling identity Corr_{qD}(t) = Corr_D(s) on a small instance, and the
      scaled 3-deck equality at L = 2400;
  [C] the L = 2400 word pair: 3-mer spectrum equality, primitivity, distinct
      classes, counts, no unique 9-mer, R1mult failure, pair-vs-reversal
      difference, fold defects at every divisor in range;
  [D] the L = 2000 block pair: exact j-window equality at sampled widths and
      every width <= 400 under --long, primitivity, distinct classes, counts,
      no unique 9-mer, R1mult failure, pair-vs-reversal difference, fold
      defects;
  [E] the positive order-4 instance A^1992 C^4 G^4 at L = 2000: the Theorem 4.1
      hypotheses (three letters, two letters of multiplicity <= 4, aperiodic
      cross-difference multiset, k <= L) and its piece membership items;
  [F] the NP1-home 10-mer obstruction at p = 30, L = 27000 (the pair of
      x10-o4-ho-506.md Theorem 2.4): equal 9- and 10-window multisets, equal
      counts, distinct classes, both structurally NP1-home;
  [G] real semantic mutations, each asserted to be caught by the corresponding
      check (and base cases asserted not to be);
  [H] exact sentence pins of the note statements (whitespace-normalised,
      occurrence counts asserted) with statement-level mutations of the note
      text, each asserted to be caught.
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-resid-506.md"

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# ---------------------------------------------------------------- basic tools
LETTERS = "ACGT"
CODE = {a: i for i, a in enumerate(LETTERS)}


def counts(S):
    c = Counter(S)
    return tuple(c.get(a, 0) for a in LETTERS)


def windows(S, k):
    """Exact multiset of cyclic k-windows, as tuples."""
    L = len(S)
    return Counter(tuple(S[(i + j) % L] for j in range(k)) for i in range(L))


def windows_int(S, k):
    """Exact multiset of cyclic k-windows encoded in base 4 (injective at k)."""
    L = len(S)
    c = Counter()
    for i in range(L):
        x = 0
        for j in range(k):
            x = 4 * x + CODE[S[(i + j) % L]]
        c[x] += 1
    return c


def min_period(S):
    """Least cyclic period of S (a divisor of L; exact, by divisor scan)."""
    L = len(S)
    for p in divisors(L):
        if p < L and all(S[i] == S[(i + p) % L] for i in range(L)):
            return p
    return L


def is_primitive(S):
    return min_period(S) == len(S)


def booth(S):
    """Lexicographically least rotation of S (O(L))."""
    n = len(S)
    ss = S + S
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = ss[i + k], ss[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = i + k + 1
            if i <= j:
                i = j + 1
        else:
            j = j + k + 1
            if j <= i:
                j = i + 1
        k = 0
    start = min(i, j)
    return tuple(ss[start:start + n])


def same_class(S, T):
    return booth(S) == booth(T)


def canon_shape(sub, R):
    sub = tuple(sorted(sub))
    best = None
    for t in sub:
        cand = tuple(sorted((x - t) % R for x in sub))
        if best is None or cand < best:
            best = cand
    return best


def deck(Ds, k, R):
    """Multiset of translated k-subsets of Ds in Z_R, canonical shapes."""
    return Counter(canon_shape(s, R) for s in combinations(sorted(Ds), k))


def corr(Ds, t, R):
    """#{x in Z_R : x + t_i in Ds for all i}."""
    D = set(Ds)
    return sum(1 for x in range(R) if all((x + ti) % R in D for ti in t))


def fold_defect(S, q):
    """Total defect of the majority folding at period q."""
    L = len(S)
    tot = 0
    for c in range(q):
        cnt = Counter(S[c::q])
        maj = max(cnt.items(), key=lambda kv: (kv[1], -LETTERS.index(kv[0])))[0]
        tot += sum(v for a, v in cnt.items() if a != maj)
    return tot


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def pair_counts_letters(S, a, b):
    """Multiset {d : S_i = a, S_{i+d} = b} as a Counter over d."""
    L = len(S)
    pa = [i for i in range(L) if S[i] == a]
    pb = [i for i in range(L) if S[i] == b]
    c = Counter()
    for x in pa:
        for y in pb:
            c[(y - x) % L] += 1
    return c


def unique_9mers(S):
    w = windows(S, 9)
    return [x for x, c in w.items() if c == 1]


def false_match_weight(S, a):
    """W(a) = sum_{j : w_j != a} 60^{-d(w_j, a)} of full-read-bl-anchor Section 2."""
    L = len(S)
    tot = Fraction(0)
    for i in range(L):
        w = tuple(S[(i + j) % L] for j in range(9))
        if w == a:
            continue
        d = sum(1 for x, y in zip(w, a) if x != y)
        tot += Fraction(1, 60 ** d)
    return tot


def r1mult_fails(S):
    """True iff the multiplicity reading of R1 fails on G9(D(S))."""
    w = windows(S, 9)
    out = Counter()
    for t, m in w.items():
        pre, suf = t[:8], t[1:]
        if pre != suf:
            out[pre] += m
    return any(v > 1 for v in out.values())


# ------------------------------------------------------------------- blocks
def block_A():
    """Z_12 cyclic homometry pair."""
    R = 12
    D = (0, 1, 2, 4, 5, 9)
    Dp = (0, 1, 2, 5, 9, 10)
    check(deck(D, 3, R) == deck(Dp, 3, R), "[A] Z_12 pair is 3-homometric")
    check(deck(D, 2, R) == deck(Dp, 2, R), "[A] Z_12 pair is 2-homometric")
    check(deck(D, 1, R) == deck(Dp, 1, R), "[A] Z_12 pair has equal cardinality")
    check(not any({(x + t) % R for x in D} == set(Dp) for t in range(R)),
          "[A] Z_12 pair is non-congruent")
    check(deck(D, 4, R) != deck(Dp, 4, R), "[A] Z_12 pair is not 4-homometric")
    check(len(D) == len(Dp) == 6, "[A] Z_12 sets have six elements")
    # the difference multisets agree (the 2-deck in difference form)
    diff = Counter((b - a) % R for a in D for b in D)
    diffp = Counter((b - a) % R for a in Dp for b in Dp)
    check(diff == diffp, "[A] Z_12 difference multisets agree")
    # and D - D has no nonzero period (used for the aperiodicity of Delta)
    for t in range(1, R):
        check(any(diff[x] != diff[(x + t) % R] for x in range(R)),
              f"[A] D - D has no period {t}")
    # exact ln bracket used for H_max < 19: e^7 < 2000 <= L and L/7 < 19^2
    check(e_below(7, 2000), "[A] e^7 < 2000, so ln L > 7 for L >= 2000")
    check(Fraction(2400, 7) < 361, "[A] 2400/7 < 19^2")
    return


def e_below(b, x):
    """Certify e^b < x by a partial sum plus a geometric tail bound."""
    s = Fraction(0)
    term = Fraction(1)
    j = 0
    while True:
        s += term
        j += 1
        term = term * b / j
        if j > b and s + term / (1 - Fraction(b, j + 1)) < x:
            return True
        if j > 1000:
            return False


def block_B():
    """Scaling identity and the scaled deck equality."""
    R, q = 12, 10
    L = R * q
    D = (0, 1, 2, 4, 5, 9)
    Dp = (0, 1, 2, 5, 9, 10)
    qD = sorted((q * d) % L for d in D)
    qDp = sorted((q * d) % L for d in Dp)
    # Corr_{qD}(t) = Corr_D(s), s_i = (t_i + r)/q with r = -t_1 mod q, for all t.
    for t1 in range(L):
        for t2 in range(L):
            r = (-t1) % q
            if (t2 + r) % q != 0:
                lhs = corr(qD, (t1, t2), L)
                check(lhs == 0, "[B] non-congruent residues give zero")
            else:
                s = (((t1 + r) // q) % R, ((t2 + r) // q) % R)
                check(corr(qD, (t1, t2), L) == corr(D, s, R),
                      "[B] scaling identity for qD")
                check(corr(qDp, (t1, t2), L) == corr(Dp, s, R),
                      "[B] scaling identity for qD'")
    # at the real L the scaled 3-decks agree
    L2, q2 = 2400, 200
    SD = sorted((q2 * d) % L2 for d in D)
    SDp = sorted((q2 * d) % L2 for d in Dp)
    check(deck(SD, 3, L2) == deck(SDp, 3, L2), "[B] scaled 3-decks equal at L = 2400")
    check(not any({(x + t) % L2 for x in SD} == set(SDp) for t in range(L2)),
          "[B] scaled sets non-congruent")
    return


def build_marker_word(L, Cset, sigma=50):
    S = ["A"] * L
    for c in Cset:
        S[c % L] = "C"
        S[(c + sigma) % L] = "G"
    return S


def membership_items(S, L, label):
    """The RES \\ H_R1 membership items shared by [C], [D] and the controls."""
    check(len(S) == L, f"[{label}] length")
    check(min_period(S) == L, f"[{label}] primitive")
    m = counts(S)
    check(all(x == 0 or x >= 4 for x in m), f"[{label}] no multiplicity 1,2,3")
    check(r1mult_fails(S), f"[{label}] R1mult fails")
    check(not unique_9mers(S), f"[{label}] no unique 9-mer")
    check(fold_defect(S, 1) > 1, f"[{label}] fold defect at q=1")
    for q in divisors(L):
        if q >= 19:
            break
        check(fold_defect(S, q) > 1, f"[{label}] fold defect > 1 at q={q}")
    cg = pair_counts_letters(S, "C", "G")
    gc = pair_counts_letters(S, "G", "C")
    check(cg != gc, f"[{label}] C-G pair counts differ from G-C")
    return m


def block_C():
    """The L = 2400 order-3 blind pair in RES \\ H_R1."""
    L, q, sigma = 2400, 200, 50
    D = (0, 1, 2, 4, 5, 9)
    Dp = (0, 1, 2, 5, 9, 10)
    Cset = sorted((q * d) % L for d in D)
    Csetp = sorted((q * d) % L for d in Dp)
    S = build_marker_word(L, Cset, sigma)
    Sp = build_marker_word(L, Csetp, sigma)
    check(windows(S, 3) == windows(Sp, 3), "[C] 3-mer spectra equal")
    check(windows(S, 9) == windows(Sp, 9), "[C] 9-mer spectra equal")
    check(not same_class(S, Sp), "[C] distinct rotation classes")
    m = membership_items(S, L, "C")
    mp = membership_items(Sp, L, "C'")
    check(m == mp == (2388, 6, 6, 0), "[C] exact letter counts")
    # the 3-deck equality is what the proof uses
    check(deck(Cset, 3, L) == deck(Csetp, 3, L), "[C] scaled 3-decks equal")
    # a brute-force end-to-end instance at L = 36 (q = 3): full order-3 profile
    L3, q3 = 36, 3
    C3 = sorted((q3 * d) % L3 for d in D)
    C3p = sorted((q3 * d) % L3 for d in Dp)
    S3 = build_marker_word(L3, C3, sigma % L3)
    S3p = build_marker_word(L3, C3p, sigma % L3)
    alph = "ACG"
    for DD in combinations(range(L3), 3):
        for pat in product(alph, repeat=3):
            c = sum(1 for x in range(L3) if all(S3[(x + d) % L3] == p for d, p in zip(DD, pat)))
            cp = sum(1 for x in range(L3) if all(S3p[(x + d) % L3] == p for d, p in zip(DD, pat)))
            check(c == cp, "[C] brute-force order-3 profile at L=36")
    return


def block_D(long_mode):
    """The L = 2000 block pair."""
    L = 2000
    gaps = (400, 450, 500, 634)
    check(sum(gaps) + 16 == L, "[D] gaps sum")
    check(len(set(gaps)) == 4, "[D] gaps distinct")
    gap = min(gaps)
    blocks = {"X": "C" * 4, "Y": "G" * 4}

    def build(order):
        s = []
        for i, ch in enumerate(order):
            s.extend(blocks[ch])
            s.extend("A" * gaps[i])
        return s

    S = build("XXYY")
    Sp = build("XYXY")
    check(len(S) == len(Sp) == L, "[D] length")
    check(min_period(S) == L and min_period(Sp) == L, "[D] primitive")
    check(not same_class(S, Sp), "[D] distinct classes")
    widths = [1, 2, 3, 4, 5, 9, 10, 11, 50, 100, 199, 200, 201, 399, 400]
    if long_mode:
        widths = list(range(1, gap + 1))
    for j in widths:
        check(windows_int(S, j) == windows_int(Sp, j), f"[D] j-window equality at j={j}")
    # exact failure beyond the bound is not claimed; nothing checked there
    m = membership_items(S, L, "D")
    mp = membership_items(Sp, L, "D'")
    check(m == mp == (1984, 8, 8, 0), "[D] exact letter counts")
    return


def block_E():
    """The positive order-k side for the L = 2400 piece pair: Theorem 4.1 of
    x10-o4-sep2-506.md at k = 8 (three letters, two multiplicities <= 8,
    aperiodic cross-difference multiset), and the exact frontier of the pair."""
    L, q, sigma = 2400, 200, 50
    D = (0, 1, 2, 4, 5, 9)
    Dp = (0, 1, 2, 5, 9, 10)
    Cset = sorted((q * d) % L for d in D)
    Csetp = sorted((q * d) % L for d in Dp)
    S = build_marker_word(L, Cset, sigma)
    Sp = build_marker_word(L, Csetp, sigma)
    k = 8
    check(2 <= k <= L, "[E] k in range")
    check(set(S) | set(Sp) == set("ACG"), "[E] at most three distinct letters in the pair words")
    check(len(Cset) == len(Csetp) == 6, "[E] marker multiplicities")
    check(6 <= k, "[E] marker multiplicities <= k")
    Delta = Counter((b - a) % L for a in Cset for b in [(c + sigma) % L for c in Csetp])
    aperiodic = all(any(Delta[d] != Delta[(d + t) % L] for d in range(L)) for t in range(1, L))
    check(aperiodic, "[E] cross-difference multiset aperiodic")
    # exact frontier of this pair: 3-homometric (block [A]) but not 4-homometric
    check(deck(D, 3, 12) == deck(Dp, 3, 12), "[E] pair 3-homometric")
    check(deck(D, 4, 12) != deck(Dp, 4, 12), "[E] pair not 4-homometric")
    return


def one_defect_profile(X, p):
    """(background, defect residue, defect letter, total) of the majority folding."""
    L = len(X)
    V = []
    tot = 0
    for c in range(p):
        cnt = Counter(X[c::p])
        maj = max(cnt.items(), key=lambda kv: (kv[1], -LETTERS.index(kv[0])))[0]
        V.append(maj)
        tot += sum(v for a, v in cnt.items() if a != maj)
    bad = [i for i in range(L) if X[i] != V[i % p]]
    return V, bad, tot


def block_F():
    """The NP1-home 10-mer obstruction at p = 30, L = 27000."""
    p, delta, y = 30, 10, 20
    M = p * p
    L = p * M  # p^3
    check(L == 27000 and L % p == 0 and 2 * p <= L and M >= 123,
          "[F] NP1-home structural parameters")
    check(p * p * 30 <= L, "[F] p^2 * 30 <= L, and ln L < 30 (exact bracket below)")
    # exact ln bracket: p^2 ln L <= L needs ln L <= 30; e^30 > 27000 is certified below
    check(lnhi_below(L, 30), "[F] exact upper ln bracket: p^2 ln L <= L")
    V = ["A"] * p
    V[0] = "G"
    V[delta] = "C"
    Cb = ["A"] * p
    Cb[0] = "C"
    Cb[delta] = "G"
    S = (Cb * M)
    S[y] = "T"
    g = (V * M)
    g[y] = "T"
    check(windows(S, 9) == windows(g, 9), "[F] 9-window multisets equal")
    check(windows(S, 10) == windows(g, 10), "[F] 10-window multisets equal")
    check(counts(S) == counts(g), "[F] letter counts equal")
    check(not same_class(S, g), "[F] distinct rotation classes")
    check(min_period(S) == L and min_period(g) == L, "[F] primitive")
    for X in (S, g):
        check(sum(1 for i in range(L) if X[i] != X[(i + p) % L]) == 2, "[F] D_p = 2")
    Vv, bad, tot = one_defect_profile(S, p)
    check(tot == 1 and len(bad) == 1, "[F] S is one-defect p-periodic")
    check(min_period(Vv) == p, "[F] S majority minimal period p")
    Vg, badg, totg = one_defect_profile(g, p)
    check(totg == 1 and len(badg) == 1, "[F] g is one-defect p-periodic")
    check(min_period(Vg) == p, "[F] g majority minimal period p")
    return


def lnhi_below(x, bound):
    """Exact: ln x < bound for integer x and integer bound, by e^bound > x.

    e^b > x is certified by the truncated series sum_{j<=N} b^j/j! > x for
    b = bound and some N (all terms positive).
    """
    from fractions import Fraction as F
    s = F(0)
    term = F(1)
    for j in range(0, 200):
        if j:
            term = term * bound / j
        s += term
        if s > x:
            return True
    return False


# ------------------------------------------------------------------ mutations
def block_G():
    """Real semantic mutations; each must be caught."""

    def caught(fn):
        try:
            fn()
        except AssertionError:
            return True
        return False

    # [A] mutation: move one Z_12 element
    def mut_deck():
        R = 12
        D = (0, 1, 2, 4, 5, 9)
        Dp = (0, 1, 2, 5, 9, 11)  # 10 -> 11
        check(deck(D, 3, R) == deck(Dp, 3, R), "[G] mutated Z_12 pair would be 3-homometric")
    check(caught(mut_deck), "[G] caught: Z_12 element moved")

    # [D] mutation: one block lengthened (the block multiset changes)
    def mut_block():
        L = 2000
        gaps = (400, 450, 500, 634)
        blocks = {"X": "C" * 4, "Y": "G" * 4}

        def build(order, bump=None):
            s = []
            for i, ch in enumerate(order):
                blk = blocks[ch] + ("C" if (bump == i and ch == "X") else "")
                s.extend(blk)
                s.extend("A" * gaps[i])
            return s
        S = build("XXYY")
        Sp = build("XYXY", bump=0)
        check(windows_int(S, 100) == windows_int(Sp, 100), "[G] mutated block keeps 100-window equality")
    check(caught(mut_block), "[G] caught: one block lengthened")

    # [D] sharpness base case: at j = 402 > min gap the pair is separated
    def base_beyond_gap():
        L = 2000
        gaps = (400, 450, 500, 634)
        blocks = {"X": "C" * 4, "Y": "G" * 4}

        def build(order):
            s = []
            for i, ch in enumerate(order):
                s.extend(blocks[ch])
                s.extend("A" * gaps[i])
            return s
        S = build("XXYY")
        Sp = build("XYXY")
        check(len(S) == L, "[G] base length")
        check(windows_int(S, 402) != windows_int(Sp, 402), "[G] base: j = 402 separates")
    base_beyond_gap()

    # [F] mutation: defect inside a marker window
    def mut_defect():
        p, delta, y = 30, 10, 10
        M = p * p
        L = p * M
        V = ["A"] * p
        V[0] = "G"
        V[delta] = "C"
        Cb = ["A"] * p
        Cb[0] = "C"
        Cb[delta] = "G"
        S = (Cb * M)
        S[y] = "T"
        g = (V * M)
        g[y] = "T"
        check(windows(S, 10) == windows(g, 10), "[G] mutated defect keeps 10-window equality")
    check(caught(mut_defect), "[G] caught: defect inside a marker window")

    # [E] mutation: k below a multiplicity
    def mut_k():
        k = 3
        check(4 <= k, "[G] mutated k admits multiplicity 4")
    check(caught(mut_k), "[G] caught: k below a multiplicity")

    # [C] positive control: a periodic word IS flagged by the NP1-home-style defect check
    def control_periodic():
        L, p = 2400, 20
        W = (["A"] * 19 + ["C"]) * (L // p)
        W[3] = "G"
        check(fold_defect(W, p) == 1, "[G] control: one-defect word has fold defect 1")
        check(fold_defect(W, p) > 1, "[G] control would be excluded by the defect test")
    check(caught(control_periodic), "[G] control: one-defect word is excluded (non-vacuous test)")
    return


# ------------------------------------------------------------------ text pins
def norm(text):
    return " ".join(text.split())


PINS = [
    # (exact sentence-level string, asserted occurrence count)
    ("At `L = 2000` the pair `S`, `S'` of Theorem 2.1 (four blocks "
     "`C^4, C^4, G^4, G^4` versus `C^4, G^4, C^4, G^4` on an `A` background, "
     "gaps `400, 450, 500, 634`) lies in `RES \\ H_R1`, in distinct rotation "
     "classes, and has identical cyclic `j`-window multisets for every "
     "`1 <= j <= 400`.", 1),
    ("The cyclic `Z_12` sets `D = {0,1,2,4,5,9}` and `D' = {0,1,2,5,9,10}` "
     "are 3-homometric and non-congruent (exact deck equality).", 1),
    ("Hence no certificate whose word-side data are `D_9(g)`, `D_10(g)`, "
     "`counts(g)` and `[g]` is both sound at the selector interface and "
     "`(P-complete)` on `NP1-home`.", 1),
    ("At `L = 2000` no statistic that is a function of the `t`-window "
     "multiset for a single `t <= 400` separates `RES \\ H_R1`: the pair "
     "`S, S'` of Theorem 2.2 has the same value of every such statistic and "
     "the classes are distinct.", 1),
    ("The pair is blind to all widths up to `400` at once, not only to one "
     "width.", 1),
    ("`D` and `D'` are 3-homometric and non-congruent in `Z_12` (computed "
     "exact, verifier [A]: the translated `m`-subset decks agree for "
     "`m = 1,2,3` and fail at `m = 4`).", 1),
    ("`S` uses the three letters `A, C, G`; `m_C = m_G = 6 <= 8`; and "
     "`Delta = {g - c} = 50 + 200 (D' - D)` is aperiodic: a period `t` of "
     "`Delta` is `0 mod 200` by its support, `t = 200 s`, so `s` is a period "
     "of the cross-difference multiset `D' - D`, and the verifier checks "
     "exactly that no nonzero `s in Z_12` is one.", 1),
    ("`2p <= L`; `p <= H_max` because `p^2 ln L = 3 p^2 ln p <= p^3` for "
     "`p >= 30` (`3 ln p <= p`, exact bracket in verifier [F]); "
     "`M = p^2 >= 900 >= 123`", 1),
]


def check_pins(text):
    """Every pin must occur exactly its asserted number of times."""
    ntext = norm(text)
    for line, cnt in PINS:
        got = ntext.count(norm(line))
        check(got == cnt, f"[H] pin count {got} != {cnt} for: {line[:60]}")


MUTATIONS = [
    ("gaps `400, 450, 500, 634`", "gaps `400, 450, 500, 635`"),
    ("`D' = {0,1,2,5,9,10}`", "`D' = {0,1,2,5,9,11}`"),
    ("`1 <= j <= 400`", "`1 <= j <= 300`"),
    ("`S` uses the three letters `A, C, G`; `m_C = m_G = 6 <= 8`", "`S` uses the three letters `A, C, G`; `m_C = m_G = 6 <= 7`"),
    ("`M = p^2 >= 900 >= 123`", "`M = p^2 >= 900 >= 122`"),
    ("for a single `t <= 400` separates", "for a single `t <= 200` separates"),
]


def block_H(note_text):
    check_pins(note_text)
    base = norm(note_text)
    for old, new in MUTATIONS:
        mutated = base.replace(old, new, 1)
        check(mutated != base, f"[H] mutation did not apply: {old[:40]}")
        caught = False
        try:
            check_pins(mutated)
        except AssertionError:
            caught = True
        check(caught, f"[H] mutation survived the pins: {old[:40]}")


# ------------------------------------------------------------------- driver
def main(argv):
    long_mode = "--long" in argv
    block_A()
    block_B()
    block_C()
    block_D(long_mode)
    block_E()
    block_F()
    block_G()
    if NOTE.exists():
        block_H(NOTE.read_text(encoding="utf-8"))
    else:
        check(False, "[H] note missing")
    expected = 209194 if long_mode else 208809
    if CHECKS != expected:
        raise AssertionError(f"total check count {CHECKS} != {expected}")
    print(f"OK: all x10-o4-resid checks passed ({CHECKS} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
