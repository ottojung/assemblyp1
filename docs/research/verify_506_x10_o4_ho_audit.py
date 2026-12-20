#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-ho-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O4, E22).

Written from the definitions by the auditor (no code shared with the audited
note's verifier `verify_506_x10_o4_ho.py`).  Standard library only; exact
integers and `fractions.Fraction`; no randomness; no floating point in any
decision.

Blocks
  [A] exact constants and inequalities (channel, break rates, margins,
      selector bookkeeping) with rigorous rational `ln` brackets;
  [B] Lemma 2.1 (multiplicity decomposition) on an independent parameter
      grid, and its inference on a searched colliding background pair;
  [C] Theorem 2.2 (rigidity below the window length) by the FKM necklace
      generation (each primitive class once), and its sharpness;
  [D] Theorem 2.3 (one-defect rigidity at p <= 10): exhaustive grouping of
      one-defect words at M = 21..23 by (letter counts, 10-window
      multiset); the exact p = 10 counterexample.
  [E] Theorem 2.4 (the isolated two-marker swap) at several parameters,
      including delta = p/2;
  [F] Theorem 2.5 (no fixed lag family separates) at two parameter sets
      (delta = 10 and delta = p/2) and its choice inequalities;
  [G] the p = 17 binary collision pair and the failure of its child lift;
  [H] the p = 16 background collision of x10-np1 Section 6.2 (the audited
      collision behind the 9-window multiplicity argument);
  [I] the slice pair collision of x10-o4-slice Theorem 5.1 at L = 2000
      (all labelled pair counts at every lag) and its RES \\ H_R1 membership;
  [J] Theorem 2.7: the S of Theorem 2.5 is in NP1-home, and both classes
      match the same word-side data;
  [K] the pe16 composite constants and the L = 4000 NP1-home witness;
  [L] exact statement pins of the note (whole-line/paragraph equality);
  [M] --mutations: statement-level note mutations caught by [L], and
      semantic mutations caught by the [B]-[K] computations.

Every check is counted; the total is pinned per mode and asserted.  Any block
failure raises and is fatal.  `--long` adds the quaternary p = 12 census and
the M = 23 binary grouping; `--mutations` runs block [M] instead of [A].
"""

from __future__ import annotations

import ast
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd

# ---------------------------------------------------------------------------
# counting
# ---------------------------------------------------------------------------

CHECKS = 0
MODE = {"mutating": False}


def check(condition, message):
    """Count one check and fail fatally when it does not hold."""
    global CHECKS
    if not condition:
        raise AssertionError(message)
    if not MODE["mutating"]:
        CHECKS += 1


def eq(got, want, message):
    check(got == want, "%s: got %r want %r" % (message, got, want))


# ---------------------------------------------------------------------------
# words (circular, over the DNA alphabet)
# ---------------------------------------------------------------------------

DNA = "ACGT"


def windows(word, k):
    """Cyclic k-window multiplicity map of a circular word."""
    n = len(word)
    if n == 0:
        return Counter()
    reps = (k + n - 1) // n + 1
    doubled = word * reps
    return Counter(doubled[i:i + k] for i in range(n))


def counts(word):
    return Counter(word)


def min_period(word):
    """Least cyclic period of a word (it divides the length)."""
    n = len(word)
    for q in range(1, n + 1):
        if n % q == 0 and word == word[:q] * (n // q):
            return q
    return n


def canonical(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def pair_counts(word, lag):
    n = len(word)
    return Counter((word[i], word[(i + lag) % n]) for i in range(n))


def folded_majority(word, p):
    n = len(word)
    out = []
    for c in range(p):
        tally = Counter(word[x] for x in range(c, n, p))
        best = max(tally.values())
        out.append(min(a for a, m in tally.items() if m == best))
    return "".join(out)


def defect_positions(word, p):
    V = folded_majority(word, p)
    return V, [x for x in range(len(word)) if word[x] != V[x % p]]


def one_defect_profile(word, p):
    V, bad = defect_positions(word, p)
    if len(bad) != 1:
        return None
    return V, bad[0], word[bad[0]]


def is_rotation(word, other):
    """Exact linear-time test whether `other` is a rotation of `word`."""
    n = len(word)
    if len(other) != n:
        return False
    return (word + word).find(other) in range(n)


# ---------------------------------------------------------------------------
# rigorous rational ln brackets: ln x = 2 atanh(z), z = (x-1)/(x+1)
# ---------------------------------------------------------------------------

def _atanh_bracket(z, terms=40):
    """Bracket 2 atanh(z) for 0 <= z <= 1/3."""
    z2 = z * z
    power = z
    lo = Fraction(0)
    for j in range(terms):
        lo += power / (2 * j + 1)
        power *= z2
    rem = power / ((2 * terms + 1) * (1 - z2))
    return 2 * lo, 2 * (lo + rem)


def _ln_unit(m):
    """Bracket ln m for an exact Fraction 1 <= m <= 2."""
    check(1 <= m <= 2, "ln unit domain")
    return _atanh_bracket((m - 1) / (m + 1))


LN2_LO, LN2_HI = _ln_unit(Fraction(2))


def _ln_at(x):
    check(x >= 1, "ln domain")
    if x == 1:
        return Fraction(0), Fraction(0)
    e = x.bit_length() - 1          # 2^e <= x < 2^(e+1)
    m = Fraction(x, 2 ** e)         # 1 <= m < 2
    lo, hi = _ln_unit(m)
    return lo + e * LN2_LO, hi + e * LN2_HI


def ln_lo(x):
    lo, _ = _ln_at(x)
    return lo


def ln_hi(x):
    _, hi = _ln_at(x)
    return hi


# ---------------------------------------------------------------------------
# necklaces: FKM generation, every necklace of length n over k letters once
# ---------------------------------------------------------------------------

def necklaces(n, k):
    """Yield (word tuple, period) for every necklace of length n, k letters."""
    a = [0] * (n + 1)

    def gen(t, p):
        if t > n:
            if n % p == 0:
                yield tuple(a[1:n + 1]), p
        else:
            a[t] = a[t - p]
            yield from gen(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                yield from gen(t + 1, t)

    yield from gen(1, 1)


def primitive_necklaces(n, k):
    for w, p in necklaces(n, k):
        if p == n:
            yield w


def necklace_classes(n, k):
    """Exact number of primitive necklaces, by the inclusion-exclusion formula."""
    total = 0
    for d in range(1, n + 1):
        if n % d:
            continue
        x, mu = d, 1
        f = 2
        while f * f <= x:
            if x % f == 0:
                x //= f
                mu = -mu
                if x % f == 0:
                    mu = 0
                    break
            f += 1
        if x > 1:
            mu = -mu
        total += mu * k ** (n // d)
    assert total % n == 0
    return total // n


def window_census(length, k, window):
    """Exact groups of primitive classes by cyclic window multiset.

    The key is the sorted tuple of window integers packed into bytes, so the
    grouping is exact (no hashing to be re-verified)."""
    per = (window * 2 + 7) // 8  # bytes per encoded window
    groups = {}
    classes = 0
    for w in primitive_necklaces(length, k):
        classes += 1
        doubled = w + w
        wins = sorted(sum(doubled[i + j] << (2 * (window - 1 - j))
                          for j in range(window)) for i in range(length))
        key = b"".join(x.to_bytes(per, "big") for x in wins)
        groups[key] = groups.get(key, 0) + 1
    extra = sum(m - 1 for m in groups.values())
    return classes, len(groups), extra


# ---------------------------------------------------------------------------
# [A] constants
# ---------------------------------------------------------------------------

def block_A():
    alpha = Fraction(1, 60)
    beta = Fraction(14, 15)
    eq(alpha + beta, Fraction(19, 20), "K(a,a) = 19/20")
    eq(3 * alpha, Fraction(1, 20), "3 alpha = 1/20")
    keep_same = Fraction(19, 20) ** 2 + 3 * alpha * alpha
    eq(keep_same, Fraction(271, 300), "Pr[keep|same]")
    eq(1 - keep_same, Fraction(29, 300), "Pr[break|same]")
    keep_diff = 2 * Fraction(19, 20) * alpha + 2 * alpha * alpha
    eq(keep_diff, Fraction(29, 900), "Pr[keep|diff]")
    eq(1 - keep_diff, Fraction(871, 900), "Pr[break|diff]")
    eq(Fraction(871, 900) - Fraction(29, 300), Fraction(196, 225),
       "break gap")
    eq(Fraction(3, 4) / Fraction(196, 225), Fraction(675, 784),
       "acceptance forces |D_p-2| < 1")
    check(Fraction(675, 784) < 1, "675/784 < 1")
    check(Fraction(559, 900) > Fraction(1, 2), "D_p != 2 is rejected")
    # ln brackets are rigorous and non-vacuous
    check(LN2_LO < LN2_HI, "ln 2 bracket")
    check(LN2_LO < Fraction(7, 10) and LN2_HI > Fraction(2, 3), "ln 2 range")
    for p in (30, 40, 60):
        check(3 * ln_hi(p) <= p, "3 ln p <= p at p=%d" % p)
        L = p ** 3
        check(p * p * ln_hi(L) <= L, "p^2 ln L <= L at p=%d" % p)
        check(p * p >= 123, "M = p^2 >= 123 at p=%d" % p)
    check(16 * 16 * ln_hi(2000) <= 2000, "16 <= H_max(2000)")
    check(20 * 20 * ln_hi(4000) <= 4000, "20 <= H_max(4000)")
    # selector bookkeeping
    k, s = 8, 4
    check(2 ** s >= k + 1, "2^s >= k+1")
    check((k + 1) * Fraction(1, 2 ** s) <= 1, "(k+1) 2^-s <= 1")
    check(125 * 2 ** 210 <= 2 ** 4148, "125 * 2^210 <= 2^4148")
    check(125 * 10 ** 18 <= 2 ** 4148, "125 * 10^18 <= 2^4148")
    check(2 ** 210 >= 5 * Fraction(1575, 100) * 10 ** 10,
          "2^210 / 5 >= 1.575e12")
    check(2 ** 210 >= 5 * 2 ** 200, "2^210 / 5 >= 2^200")
    check(10 ** 18 >= 5 * Fraction(315, 100) * 10 ** 10,
          "10^18 >= 5 * 3.15e11")
    check(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "guard gate")
    check(25 * Fraction(63, 20) * 10 ** 10 <= 10 ** 18,
          "shifted decoder scale")
    check(4 * 10 ** 5 <= 2 ** 4148, "gate constant 4 G_=/c_= <= 2^4148")
    check(25 * 10 ** 18 <= 2 ** 4148, "25 * 10^18 <= 2^4148")
    check(25 * 2 ** 210 <= 2 ** 4148, "25 * 2^210 <= 2^4148")


# ---------------------------------------------------------------------------
# [B] Lemma 2.1
# ---------------------------------------------------------------------------

def decomposition_terms(word, p, k):
    L = len(word)
    M = L // p
    U = folded_majority(word, p)
    y = [x for x in range(L) if word[x] != U[x % p]][0]
    m_U = windows(U, k)
    c_U, d_X = Counter(), Counter()
    for x in range(y - k + 1, y + 1):
        c_U["".join(U[(x + t) % p] for t in range(k))] += 1
        d_X["".join(word[(x + t) % L] for t in range(k))] += 1
    return windows(word, k), M, m_U, c_U, d_X


def lemma_2_1_cases():
    cases = 0
    for p, M, k in ((3, 5, 2), (3, 7, 4), (5, 6, 3), (5, 9, 7), (6, 5, 10),
                    (8, 5, 4), (8, 6, 12), (4, 8, 6)):
        L = p * M
        for tup in product("AC", repeat=p):
            U0 = "".join(tup)
            if min_period(U0) != p:
                continue
            for y in (0, 1, L // 2, L - 1):
                for letter in "GT":
                    if letter == U0[y % p]:
                        continue
                    base = (U0 * M)[:L]
                    word = base[:y] + letter + base[y + 1:]
                    if one_defect_profile(word, p) is None:
                        continue
                    cases += 1
                    literal, m, m_U, c_U, d_X = decomposition_terms(word, p, k)
                    for w in set(literal) | set(m_U):
                        eq(literal.get(w, 0),
                           m * m_U.get(w, 0) - c_U.get(w, 0) + d_X.get(w, 0),
                           "decomposition p=%d M=%d k=%d w=%s"
                           % (p, M, k, w))
                    eq(sum(c_U.values()), k, "sum c_U = k")
                    eq(sum(d_X.values()), k, "sum d_X = k")
    return cases


def colliding_backgrounds(p, k):
    """Anagram primitive backgrounds with equal k-window multisets, distinct
    classes, searched deterministically over necklaces."""
    groups = defaultdict(list)
    for w in primitive_necklaces(p, 2):
        word = "".join(DNA[x] for x in w)
        groups[tuple(sorted(windows(word, k).items()))].append(word)
    for key in sorted(groups):
        ws = groups[key]
        for i in range(len(ws)):
            for j in range(i + 1, len(ws)):
                if canonical(ws[i]) != canonical(ws[j]) and \
                        counts(ws[i]) == counts(ws[j]):
                    return ws[i], ws[j]
    return None


def block_B():
    cases = lemma_2_1_cases()
    eq(cases, 4944, "pinned decomposition cases (independent grid)")
    pair = colliding_backgrounds(12, 3)
    check(pair is not None, "a colliding background pair exists")
    U = list("A" * 12)
    U2 = list("A" * 12)
    U[0], U[5] = "C", "G"
    U2[0], U2[5] = "G", "C"
    U, U2 = "".join(U), "".join(U2)
    p, M, k = 12, 30, 3
    L = p * M
    check(counts(U) == counts(U2), "colliding backgrounds are anagrams")
    check(windows(U, k) == windows(U2, k), "colliding backgrounds equal W_k")
    check(canonical(U) != canonical(U2), "colliding backgrounds distinct")
    y = 8
    check(all(U[z % p] == "A" and U2[z % p] == "A"
              for z in range(y - k + 1, y + k)),
          "defect neighbourhood is background A in both")
    W1 = ((U * M)[:L])[:y] + "T" + ((U * M)[:L])[y + 1:]
    W2 = ((U2 * M)[:L])[:y] + "T" + ((U2 * M)[:L])[y + 1:]
    eq(windows(W1, k), windows(W2, k), "children equal D_k")
    eq(counts(W1), counts(W2), "children anagrams")
    check(canonical(W1) != canonical(W2), "children distinct")
    check(M > 2 * k, "M > 2k")
    eq(folded_majority(W1, p), U, "majority of the first child")
    eq(folded_majority(W2, p), U2, "majority of the second child")


# ---------------------------------------------------------------------------
# [C] Theorem 2.2
# ---------------------------------------------------------------------------

def block_C():
    for k in (3, 4, 5):
        for p in range(2, k + 1):
            groups = defaultdict(list)
            for w in primitive_necklaces(p, 2):
                word = "".join(DNA[x] for x in w)
                groups[tuple(sorted(windows(word, k).items()))].append(word)
            eq(sum(1 for ws in groups.values() if len({canonical(x) for x in ws}) > 1),
               0, "binary p=%d <= k=%d is rigid" % (p, k))
            eq(len(groups), necklace_classes(p, 2),
               "binary p=%d k=%d census complete" % (p, k))
    for k in (3, 4):
        for p in range(2, k + 1):
            groups = defaultdict(list)
            for w in primitive_necklaces(p, 3):
                word = "".join(DNA[x] for x in w)
                groups[tuple(sorted(windows(word, k).items()))].append(word)
            eq(sum(1 for ws in groups.values() if len({canonical(x) for x in ws}) > 1),
               0, "ternary p=%d <= k=%d is rigid" % (p, k))
    # sharpness: the marker swap at p = 2k+2
    for k in (1, 2, 3, 5):
        p = 2 * k + 2
        V = ["A"] * p
        V[0], V[k] = "C", "G"
        V = "".join(V)
        C = list(V)
        C[0], C[k] = C[k], C[0]
        C = "".join(C)
        eq(windows(V, k), windows(C, k), "marker swap preserves W_k at k=%d" % k)
        check(canonical(V) != canonical(C), "marker swap classes differ k=%d" % k)
        check(min_period(V) == p and min_period(C) == p,
              "marker swap backgrounds primitive k=%d" % k)


# ---------------------------------------------------------------------------
# [D] Theorem 2.3
# ---------------------------------------------------------------------------

def one_defect_words(p, M, k):
    L = p * M
    for bg in primitive_necklaces(p, k):
        U = "".join(DNA[x] for x in bg)
        base = (U * M)[:L]
        for y in range(L):
            for a in DNA[:k]:
                if a == U[y % p]:
                    continue
                yield base[:y] + a + base[y + 1:], U, y, a


def theorem_2_3_groups(p, M, k):
    """Group one-defect words by (counts, D_10); return multiclass groups."""
    L = p * M
    groups = defaultdict(set)
    for w, U, y, a in one_defect_words(p, M, k):
        eq(min_period(U), p, "background minimal")
        eq(sum(w[i] != w[(i + p) % L] for i in range(L)), 2, "D_p = 2")
        eq(folded_majority(w, p), U, "folded majority is the background")
        key = (tuple(sorted(counts(w).items())), tuple(sorted(windows(w, 10).items())))
        groups[key].add(canonical(w))
    multi = [sorted(cs) for cs in groups.values() if len(cs) > 1]
    prim = [cs for cs in multi if any(min_period(c) == L for c in cs)]
    return len(groups), multi, prim


def block_D(long_mode):
    pinned = {2: 2, 3: 6, 4: 12, 5: 30, 6: 54, 7: 126, 8: 240, 9: 504}
    for p in range(2, 10):
        groups, multi, prim = theorem_2_3_groups(p, 21, 2)
        eq(groups, pinned[p], "pinned group count p=%d" % p)
        eq(len(multi), 0, "no multiclass group p=%d" % p)
        eq(len(prim), 0, "no primitive multiclass group p=%d" % p)
    for p in (4, 5):
        groups, multi, prim = theorem_2_3_groups(p, 21, 3)
        eq(len(multi), 0, "no ternary multiclass group p=%d" % p)
        eq(len(prim), 0, "no ternary primitive multiclass group p=%d" % p)
    if long_mode:
        groups, multi, prim = theorem_2_3_groups(10, 21, 2)
        eq(groups, 934, "pinned group count p=10")
        check(len(prim) > 0, "p = 10 has primitive multiclass groups")
    # the exact counterexample to Theorem 2.3 as stated
    p, M = 10, 21
    L = p * M
    U = "A" * 9 + "C"
    base = (U * M)[:L]
    S = "C" + base[1:]
    g = base[:8] + "C" + base[9:]
    check(min_period(S) == L, "counterexample S primitive")
    eq(sum(S[i] != S[(i + p) % L] for i in range(L)), 2, "counterexample D_p(S) = 2")
    eq(one_defect_profile(g, p)[0], U, "counterexample g majority")
    eq(min_period(U), p, "counterexample majority minimal")
    eq(counts(S), counts(g), "counterexample counts equal")
    eq(windows(S, 10), windows(g, 10), "counterexample D_10 equal")
    check(canonical(S) != canonical(g), "counterexample classes distinct")
    check(M > 20, "counterexample M > 20")
    # the repaired conclusion that does hold at the counterexample
    eq(folded_majority(S, p), U, "counterexample S majority")
    eq(one_defect_profile(S, p)[1] % p, 0, "S defect residue")
    eq(one_defect_profile(g, p)[1] % p, 8, "g defect residue")
    eq(one_defect_profile(S, p)[2], one_defect_profile(g, p)[2],
       "defect letters agree")


# ---------------------------------------------------------------------------
# [E] Theorem 2.4
# ---------------------------------------------------------------------------

def marker_pair(p, delta):
    V = ["A"] * p
    C = ["A"] * p
    V[0], V[delta] = "G", "C"
    C[0], C[delta] = "C", "G"
    return "".join(V), "".join(C)


def child(base, M, y, letter):
    L = len(base) * M
    w = (base * M)[:L]
    return w[:y] + letter + w[y + 1:]


def construction(p, delta, y, letter="T"):
    V, C = marker_pair(p, delta)
    M = p * p
    L = p ** 3
    return dict(p=p, delta=delta, y=y, L=L, M=M, V=V, C=C,
                S=child(C, M, y, letter), g=child(V, M, y, letter))


def check_construction(inst, lags=()):
    p, L, M = inst["p"], inst["L"], inst["M"]
    V, C, S, g = inst["V"], inst["C"], inst["S"], inst["g"]
    eq(len(S), L, "truth length")
    eq(M * p, L, "L = pM")
    eq(min_period(V), p, "background V minimal")
    eq(min_period(C), p, "background C minimal")
    eq(counts(V), counts(C), "backgrounds anagrams")
    eq(windows(V, 9), windows(C, 9), "backgrounds equal W_9")
    eq(windows(V, 10), windows(C, 10), "backgrounds equal W_10")
    eq(windows(S, 9), windows(g, 9), "children equal D_9")
    eq(windows(S, 10), windows(g, 10), "children equal D_10")
    eq(counts(S), counts(g), "children anagrams")
    eq(sum(S[i] != S[(i + p) % L] for i in range(L)), 2, "D_p(S) = 2")
    eq(sum(g[i] != g[(i + p) % L] for i in range(L)), 2, "D_p(g) = 2")
    prof_S, prof_g = one_defect_profile(S, p), one_defect_profile(g, p)
    check(prof_S is not None and prof_g is not None, "both one-defect")
    eq(prof_S[0], C, "majority of S is C")
    eq(prof_g[0], V, "majority of g is V")
    check(not is_rotation(S, g), "children distinct classes")
    check(p * p * ln_hi(L) <= L, "p <= H_max")
    for lam in lags:
        eq(pair_counts(S, lam), pair_counts(g, lam),
           "pair counts equal at lag %d" % lam)
    return canonical(V) != canonical(C)


def block_E():
    for p, delta, y in ((30, 10, 20), (40, 10, 20), (40, 12, 26)):
        inst = construction(p, delta, y)
        check(check_construction(inst, lags=(1, 5, 7, 15)),
              "backgrounds distinct at delta=%d" % delta)
    # delta = p/2: the proof's stated reason (2 delta != 0 mod p) is false,
    # the children are still distinct.
    for p in (40, 60):
        inst = construction(p, p // 2, p // 2 + 10)
        check(2 * inst["delta"] % inst["p"] == 0, "2 delta = 0 mod p at delta=p/2")
        check(not check_construction(inst, lags=(1, 7)),
              "backgrounds are one class at delta=p/2 (p=%d)" % p)
        check(not is_rotation(inst["S"], inst["g"]),
              "children distinct at delta=p/2 (p=%d)" % p)
    # the verifier's own separating lags really do separate
    V, C = marker_pair(30, 10)
    check(pair_counts(V, 10) != pair_counts(C, 10), "lag delta separates")
    check(pair_counts(V, 20) != pair_counts(C, 20), "lag p-delta separates")


# ---------------------------------------------------------------------------
# [F] Theorem 2.5
# ---------------------------------------------------------------------------

def check_no_fixed_lag(p, delta, y, lags):
    inst = construction(p, delta, y)
    check_construction(inst, lags=lags)
    S, g = inst["S"], inst["g"]
    for lam in lags:
        eq(pair_counts(S, lam), pair_counts(g, lam),
           "D: pair counts equal at lambda=%d" % lam)
    check(not is_rotation(S, g), "D: distinct classes")
    return inst


def block_F():
    p, delta, y = 60, 10, 41
    lags = [15, 100, 133, 777]
    for lam in lags:
        for z in (y, y + lam, y - lam):
            check(z % p not in (0, delta), "defect neighbourhood clean")
        check((delta - lam) % p != 0 and (delta + lam) % p != 0,
              "delta avoids +-lambda")
    inst = check_no_fixed_lag(p, delta, y, lags)
    check(pair_counts(inst["S"], delta) != pair_counts(inst["g"], delta),
          "lag delta separates")
    check(pair_counts(inst["S"], p - delta) != pair_counts(inst["g"], p - delta),
          "lag p-delta separates")
    # delta = p/2 instance (2 delta = 0 mod p), still all equalities hold
    inst = check_no_fixed_lag(60, 30, 43, [7, 23, 49, 101])
    check(is_rotation(inst["V"], inst["C"]),
          "delta=p/2 backgrounds one class")
    # the choice inequalities of the proof
    for m in range(1, 9):
        p0 = 8 * m + 51
        delta_choices = p0 // 2 - 9
        check(delta_choices > 2 * m + 9, "delta interval count m=%d" % m)
        y_choices = p0 // 2 - 19
        check(y_choices > 4 * m + 2, "y interval count m=%d" % m)
    # L > max(Lambda) is NOT implied by p = 8m+51
    p0 = 8 * 1 + 51
    check(p0 ** 3 < 10 ** 6, "p = 8m+51 does not give L > max Lambda")
    # but a larger p repairs it: p = 101 > 8m+51 and 101^3 > 10^6
    check(101 > 8 * 1 + 51 and 101 ** 3 > 10 ** 6, "a larger p gives L > max Lambda")
    inst = check_no_fixed_lag(101, 10, 21, [10 ** 6])
    check(len(inst["S"]) > 10 ** 6, "repaired instance has L > max Lambda")


# ---------------------------------------------------------------------------
# [G] the p = 17 pair
# ---------------------------------------------------------------------------

def block_G():
    V = "00000010001000001"
    C = "00000010000010001"
    eq(len(V), 17, "pair length")
    eq(windows(V, 10), windows(C, 10), "p=17 W_10 equal")
    eq(counts(V), counts(C), "p=17 anagrams")
    eq(min_period(V), 17, "p=17 V minimal")
    eq(min_period(C), 17, "p=17 C minimal")
    check(canonical(V) != canonical(C), "p=17 distinct classes")
    eq(sorted(k for k, m in counts(V).items() if m), ["0", "1"], "p=17 alphabet")
    eq(counts(V)["1"], 3, "p=17 three markers")
    # defect windows of y = 0 cover all of Z_17
    covered = set()
    for start in range(-9, 1):
        covered |= {(start + j) % 17 for j in range(10)}
    eq(covered, set(range(17)), "defect windows cover Z_17")
    for m in [i for i, x in enumerate(V) if x == "1"] + \
             [i for i, x in enumerate(C) if x == "1"]:
        check(m in covered, "marker %d is in a defect window" % m)
    # the child lift fails exactly as recorded
    S = child(C, 289, 0, "2")
    g = child(V, 289, 0, "2")
    eq(len(S), 17 * 289, "child length")
    check(windows(S, 10) != windows(g, 10),
          "p=17 child 10-window multisets differ")
    eq(counts(S), counts(g), "p=17 children anagrams")
    eq(sum(S[i] != S[(i + 17) % len(S)] for i in range(len(S))), 2,
       "p=17 child D_p = 2")
    eq(sum(g[i] != g[(i + 17) % len(g)] for i in range(len(g))), 2,
       "p=17 child D_p = 2")


# ---------------------------------------------------------------------------
# [H] the p = 16 background collision (x10-np1 Section 6.2)
# ---------------------------------------------------------------------------

def block_H():
    C = "0000001000001001"
    V = "0000001001000001"
    eq(len(C), 16, "p=16 length")
    eq(counts(C), counts(V), "p=16 equal counts")
    eq(windows(C, 9), windows(V, 9), "p=16 equal W_9")
    check(canonical(C) != canonical(V), "p=16 distinct classes")
    eq(min_period(C), 16, "p=16 C primitive")
    eq(min_period(V), 16, "p=16 V primitive")
    # W_9 does not determine the background; the 10-window multisets differ
    check(windows(C, 10) != windows(V, 10), "p=16 W_10 differ")
    # the pinned RIG child pair of x10-np1 Section 6.3 (R-O4NP in force)
    L = 2000
    S = (C * (L // 16))[:L]
    S = S[:3] + "1" + S[4:]
    g = (V * (L // 16))[:L]
    g = g[:2] + "1" + g[3:]
    eq(windows(S, 9), windows(g, 9), "RIG pair equal 9-mer spectra")
    eq(counts(S), counts(g), "RIG pair equal counts")
    eq(sum(S[i] != S[(i + 16) % L] for i in range(L)), 2, "RIG pair D_16(S) = 2")
    eq(sum(g[i] != g[(i + 16) % L] for i in range(L)), 2, "RIG pair D_16(g) = 2")
    eq(one_defect_profile(S, 16)[0], C, "RIG pair S majority")
    eq(one_defect_profile(g, 16)[0], V, "RIG pair g majority")
    check(not is_rotation(S, g), "RIG pair distinct classes")
    check(windows(S, 10) != windows(g, 10), "RIG pair 10-mer multisets differ")


# ---------------------------------------------------------------------------
# [I] the slice collision (x10-o4-slice Theorem 5.1)
# ---------------------------------------------------------------------------

def marked_word(L, positions, delta):
    w = ["A"] * L
    for x in positions:
        w[x] = "C"
        w[(x + delta) % L] = "G"
    return "".join(w)


def difference_multiset(P, modulus=2000):
    """D_P(d) = #{(a,b) in P x P : b - a = d}, including d = 0."""
    c = Counter()
    for a in P:
        for b in P:
            c[(b - a) % modulus] += 1
    return c


def block_I():
    L = 2000
    P = {0, 100, 400, 600}
    Pp = {0, 200, 500, 600}
    delta = 50
    S = marked_word(L, P, delta)
    Sp = marked_word(L, Pp, delta)
    eq(min_period(S), L, "slice S primitive")
    eq(min_period(Sp), L, "slice S' primitive")
    check(canonical(S) != canonical(Sp), "slice distinct classes")
    eq(counts(S), counts(Sp), "slice equal counts")
    eq(windows(S, 9), windows(Sp, 9), "slice equal D_9")
    eq(windows(S, 10), windows(Sp, 10), "slice equal D_10")
    for d in range(1, L):
        eq(pair_counts(S, d), pair_counts(Sp, d), "slice pair counts at lag %d" % d)
    # the proof's pair formulas against the literal counts
    DP = difference_multiset(P)
    eq(DP, difference_multiset(Pp), "difference multisets agree")
    for d in (1, 37, 50, 100, 333, 999):
        NC, NG = Counter((S[i], S[(i + d) % L]) for i in range(L)), None
        CC = sum(1 for i in range(L) if S[i] == "C" and S[(i + d) % L] == "C")
        GG = sum(1 for i in range(L) if S[i] == "G" and S[(i + d) % L] == "G")
        CG = sum(1 for i in range(L) if S[i] == "C" and S[(i + d) % L] == "G")
        GC = sum(1 for i in range(L) if S[i] == "G" and S[(i + d) % L] == "C")
        CA = sum(1 for i in range(L) if S[i] == "C" and S[(i + d) % L] == "A")
        AC = sum(1 for i in range(L) if S[i] == "A" and S[(i + d) % L] == "C")
        GA = sum(1 for i in range(L) if S[i] == "G" and S[(i + d) % L] == "A")
        AG = sum(1 for i in range(L) if S[i] == "A" and S[(i + d) % L] == "G")
        eq(CC, DP[d], "N_d(C,C) = D_P(d) at %d" % d)
        eq(GG, DP[d], "N_d(G,G) = D_P(d) at %d" % d)
        eq(CG, DP[(d - delta) % L], "N_d(C,G) = D_P(d-delta) at %d" % d)
        eq(GC, DP[(d + delta) % L], "N_d(G,C) = D_P(d+delta) at %d" % d)
        eq(CA, 4 - DP[d] - DP[(d - delta) % L], "N_d(C,A) at %d" % d)
        eq(AC, 4 - DP[d] - DP[(d + delta) % L], "N_d(A,C) at %d" % d)
        eq(GA, 4 - DP[d] - DP[(d + delta) % L], "N_d(G,A) at %d" % d)
        eq(AG, 4 - DP[d] - DP[(d - delta) % L], "N_d(A,G) at %d" % d)
    # membership: not R1mult (A^8 has 8 non-loop out-edges), not A_dag
    spec9 = windows(S, 9)
    spec10 = windows(S, 10)
    nonloop = Counter()
    for e in spec9:
        for x in DNA:
            f = e[1:] + x
            if f != e and f in spec9:
                nonloop[e] += spec10.get(e + x, 0)
    eq(nonloop["AAAAAAAAA"], 8, "A^8 non-loop out-multiplicity 8")
    check(any(m > 1 for m in nonloop.values()), "R1mult fails")
    eq([w for w, m in spec9.items() if m == 1], [], "no unique 9-mer")
    mults = [counts(S)[x] for x in DNA]
    eq(mults, [1992, 4, 4, 0], "slice multiplicity vector")
    check(not any(m in (1, 2, 3) for m in mults), "not SING/C2odd/C3neq")
    check(pair_counts(S, 50) != pair_counts(S[::-1], 50),
          "not pair-equivalent to the reversal")
    check(counts(S)["G"] < L // 8 or counts(S)["C"] < L // 8,
          "not H_ACAG^bal (a block is too short)")
    for q in [d for d in range(1, int((L / 7.5) ** 0.5) + 2) if L % d == 0]:
        V = folded_majority(S, q)
        bad = sum(1 for x in range(L) if S[x] != V[x % q])
        check(bad != 1, "not NP1-home at divisor q=%d" % q)
    # at L = 1000 the statistics equality only
    L2 = 1000
    S2 = marked_word(L2, P, delta)
    Sp2 = marked_word(L2, Pp, delta)
    eq(windows(S2, 9), windows(Sp2, 9), "L=1000 D_9 equal")
    eq(windows(S2, 10), windows(Sp2, 10), "L=1000 D_10 equal")
    for d in range(1, L2):
        eq(pair_counts(S2, d), pair_counts(Sp2, d), "L=1000 pairs at %d" % d)


# ---------------------------------------------------------------------------
# [J] Theorem 2.7 data
# ---------------------------------------------------------------------------

def block_J():
    p, delta, y = 60, 10, 41
    lags = [15, 100, 133, 777]
    inst = construction(p, delta, y)
    S, g = inst["S"], inst["g"]
    # S is in NP1-home
    eq(len(S), p ** 3, "S length")
    eq(p, 60, "p")
    check(len(S) >= 2000, "L >= 2000")
    check(len(S) % p == 0, "p | L")
    check(2 * p <= len(S), "2p <= L")
    check(p * p * ln_hi(len(S)) <= len(S), "p <= H_max")
    prof = one_defect_profile(S, p)
    check(prof is not None, "S one-defect")
    eq(min_period(prof[0]), p, "S majority minimal")
    # the two classes share every word-side statistic of the collision
    eq(windows(S, 9), windows(g, 9), "data: D_9")
    eq(windows(S, 10), windows(g, 10), "data: D_10")
    eq(counts(S), counts(g), "data: counts")
    for lam in lags:
        eq(pair_counts(S, lam), pair_counts(g, lam), "data: pairs at %d" % lam)
    check(not is_rotation(S, g), "S and g distinct")
    # both classes are Euler circuits of G10(T_S), so a Q equal to both
    # pair-count vectors can never have a unique matching class
    T = windows(S, 10)
    check(windows(S, 10) == T and windows(g, 10) == T,
          "both classes in C(T)")
    Q = {lam: pair_counts(S, lam) for lam in lags}
    for lam in lags:
        eq(Q[lam], pair_counts(g, lam), "Q matches both classes at %d" % lam)


# ---------------------------------------------------------------------------
# [K] pe16 composite and the NP1-home witness
# ---------------------------------------------------------------------------

def block_K():
    L, p, M = 4000, 20, 200
    S = (("A" * 19 + "C") * M)[:L]
    S = "C" + S[1:]
    prof = one_defect_profile(S, p)
    check(prof is not None, "witness one-defect")
    eq(prof[0], "A" * 19 + "C", "witness majority")
    eq(prof[1], 0, "witness defect position")
    eq(sum(S[i] != S[(i + p) % L] for i in range(L)), 2, "witness D_p = 2")
    eq(min_period(S), L, "witness primitive")
    check(p * p * ln_hi(L) <= L, "witness p <= H_max")
    eq(counts(S)["C"], 201, "witness C count")
    mult = sorted(counts(S).values(), reverse=True)
    eq(mult, [3799, 201], "witness multiplicity vector")
    check(mult[0] != L - 4, "witness not a WIDE2 four-marker vector")
    check(1 not in mult, "witness has no singleton anchor, so not H_adm")
    # k arithmetic of Theorem 3.4
    k = 7 + 1
    eq(k, 8, "k = 8 after this branch")
    check(2 ** 4 >= k + 1, "2^4 >= 9")


# ---------------------------------------------------------------------------
# [N] citations of the repaired imports, and the gap-map entry
# ---------------------------------------------------------------------------

GAP_MAP = "m2-gap-map-506.md"
REVIEW = "x10-o4-ho-506-review.md"

AUDIT_STATUS = ("AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
                "**PASS with repairs** R-O4H-1-R-O4H-9 (applied on this audit "
                "branch); every packet item passes after the repairs, the "
                "repaired note is unaudited, and O4 stays **OPEN**.>>")

IMPORT_ROWS = {
    "(I-RIG)": "| (I-RIG) | profile rigidity `RIG(L)` is the exact tag-`23` interface clause and is **REFUTED** at `L = 2000` | [x10-o4-np1-506.md](x10-o4-np1-506.md) Theorems 5.1, Section 6.3 + [review](x10-o4-np1-506-review.md) (R-O4NP-1--9) | imported audited (refutation) |",
    "(I-REG)": "| (I-REG) | tag registry `0`-`20`; `21` by [x10-o4-dec-506.md](x10-o4-dec-506.md) (audited, R-O4D-1--7); `22` by [x10-o4-slice-506.md](x10-o4-slice-506.md) (audited, R-O4SL-1--7); `23` by [x10-o4-np1-506.md](x10-o4-np1-506.md) (unaudited) | x10-o4-reg (I-REG) row; those notes and reviews | imported audited / `23` unaudited |",
    "(I-PE)": "| (I-PE) | break-rate branch: slice `(P-sound)` for every truth at `C_0 = 1.575 x 10^12`, and `(P-complete)` on `NP1-home` at the same constant, `B = L >= 2000`, `O(nL)` | [x10-pe16-506.md](x10-pe16-506.md) Theorems A, B + [audit](x10-pe16-audit-506.md) (R-A1--R-A6) + [reaudit](x10-pe16-reaudit-506.md) (R-B1--R-B2) | imported audited |",
    "(I-CUR)": "| (I-CUR) | current selector composition: `k = 6` at `L >= 400` (`7` at `L >= 2000` after tag `21`), `s = 4`, `C_0^comp = 2^4148`, final `C = 2^4149`, `G = 10^9`, `G_= = 10^5`, unconditional set `U_aud'''` | [x10-o4-reg-506.md](x10-o4-reg-506.md) (I-CUR) + Theorem REG; [x10-o4-dec-506.md](x10-o4-dec-506.md) Theorem 8.1; [x9-word-soundness-506.md](x9-word-soundness-506.md) Section 6 | imported audited |",
}

O4_PROGRESS_START = "**Progress, not a closure (2026-12-20, O4 higher-order and tag-composition packet; unaudited).**"
O4_AUDIT_START = "**Independent audit (2026-12-20, O4 higher-order and tag-composition audit).**"
O4_PROGRESS_REQUIRED = [
    "has **not** been independently audited",
    "`25497` exact checks in about `100` s default, `25470` with `--mutations`, `25498` with `--long`, `25471` with both, about `350` MB peak, `11` mutation checks caught (a mix of semantic and constant-level)",
    "a partial one-defect `10`-mer rigidity at `p <= 10` (Theorem 2.3; its unconditional form is refuted, R-O4H-1)",
    "the slice half of the full `(P-sound)` for `B > L` (E22 item 4) is O5's",
    "**O4 stays OPEN; E22 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**",
]


def _entry_lines(lines, name):
    start = lines.index(name)
    out = []
    for line in lines[start + 1:]:
        if line.startswith("ENTRY "):
            break
        out.append(line)
    return out


def block_N():
    import pathlib
    here = pathlib.Path(__file__).resolve().parent
    gap = (here / GAP_MAP).read_text()
    note = (here / NOTE).read_text()
    review = (here / REVIEW).read_text()
    glines = gap.splitlines()
    nlines = [line.rstrip() for line in note.splitlines()]
    # tree line and E22 entry keep OPEN
    check("    - `X10'` decoder remainder [OPEN] (E22)" in glines,
          "O4 tree line for E22 is OPEN")
    e22 = _entry_lines(glines, "ENTRY E22")
    check("LABEL: OPEN" in e22, "E22 keeps LABEL: OPEN")
    check("STATUS: <<After Sections 4-6, `X10'` (both clauses on the full `H_10`) is open with the following exact remaining content at `L>=400`.>>" in e22,
          "E22 keeps its exact OPEN status quote")
    check(any(q.startswith("AUDIT-STATUS:") and "O4 stays **OPEN**" in q for q in e22),
          "E22 audit status keeps O4 OPEN")
    # the author's O4 paragraph: still unaudited, still OPEN, corrected text
    prog = [line for line in glines if line.startswith(O4_PROGRESS_START)]
    eq(len(prog), 1, "one author O4 progress paragraph")
    for required in O4_PROGRESS_REQUIRED:
        check(required in prog[0], "O4 paragraph has: %s" % required[:50])
    # this audit's paragraph and its AUDIT-STATUS
    aud = [line for line in glines if line.startswith(O4_AUDIT_START)]
    eq(len(aud), 1, "one audit O4 paragraph")
    i = glines.index(aud[0])
    eq(glines[i + 1], AUDIT_STATUS, "gap-map AUDIT-STATUS is exact")
    check(AUDIT_STATUS in [line.rstrip() for line in review.splitlines()],
          "the same AUDIT-STATUS is in the review")
    # the citation rows are exact (repaired forms)
    for tag, expected in IMPORT_ROWS.items():
        rows = [line for line in nlines if line.startswith("| %s |" % tag)]
        eq(len(rows), 1, "one row for %s" % tag)
        eq(rows[0], expected, "exact import row %s" % tag)
    # the target verifier's own structure, audited from its source
    src = (here / "verify_506_x10_o4_ho.py").read_text()
    m = re.search(r"PINNED = (\{.*?\})", src, re.S)
    check(m is not None, "PINNED dict present")
    eq(ast.literal_eval(m.group(1)),
       {"default": 25497, "default-mutations": 25470,
        "long": 25498, "long-mutations": 25471},
       "the target's four pinned counts")
    m = re.search(r"^PINS = (\[.*?^\])$", src, re.M | re.S)
    check(m is not None, "PINS list present")
    eq(len(ast.literal_eval(m.group(1))), 10, "the target has ten text pins")
    check("check(pin in text" in src, "[I] is a substring test")
    check("raise AssertionError(message)" in src, "check failures are fatal")
    main_src = src[src.index("def main"):]
    check(main_src.count("block_A()") == 1 and
          main_src.index("block_A()") > main_src.index("else:"),
          "block_A runs only in the non-mutation branch")
    check("eq(1, 1," in src, "a vacuous check is present in [G]")
    eq(src.count("@mutation"), 11, "eleven mutation functions")


# ---------------------------------------------------------------------------
# [L] exact statement pins (whole lines / normalized paragraphs)
# ---------------------------------------------------------------------------

NOTE = "x10-o4-ho-506.md"

STATEMENT_PINS = [
    ("Theorem 2.2", "**Theorem 2.2 (proved here).** *", "then `[U] = [U']`.*",
     "**Theorem 2.2 (proved here).** *Let `k >= p >= 2`, and let `U, U'` be words of length `p` with minimal cyclic period exactly `p`. If `W_k(U) = W_k(U')` then `[U] = [U']`.*"),
    ("Theorem 2.3", "**Theorem 2.3 (partial", "occurs exactly once in `V`, then `[g] = [S]`.*",
     "**Theorem 2.3 (partial one-defect rigidity at `p <= 10`; proved here, repaired by R-O4H-1).** *Let `p | L`, `p <= 10`, `M = L/p > 20`. Let `S` be primitive with `D_p(S) = 2`, and `g` one-defect `p`-periodic whose majority `V` has minimal period `p`, with `counts(g) = counts(S)` and `D_10(g) = D_10(S)`, and let `C` be the majority background of `S`. Then `W_10(C) = W_10(V)` and `[C] = [V]`, the defect letters of `S` and `g` agree, and the background letters at the two defect positions agree. If that common background letter occurs exactly once in `V`, then `[g] = [S]`.*"),
    ("Theorem 2.4", "**Theorem 2.4 (proved here).** *", "candidates in general.*",
     "**Theorem 2.4 (proved here).** *For every `p >= 30` and `L = p^3` (`M = p^2`) there are primitive one-defect `S, g` of length `L` with: `p | L`, `p <= H_max(L)`, `D_p(S) = D_p(g) = 2`, `D_9(S) = D_9(g)`, `D_10(S) = D_10(g)`, `counts(S) = counts(g)`, majority backgrounds of minimal period `p`, and `[S] != [g]`. Hence `RIG10` is false for every `p >= 30`: the `10`-mer multiset is not a rigid invariant of one-defect candidates in general.*"),
    ("Theorem 2.5", "**Theorem 2.5 (proved here).** *", "and `[S] != [g]`.*",
     "**Theorem 2.5 (proved here).** *For every finite set `Lambda` of positive integers there are `L > max(Lambda)` and `S`, `g` with: `S, g` primitive one-defect `p`-periodic words of length `L`, `p | L`, `p <= H_max(L)`, `D_p(S) = D_p(g) = 2`, `D_9(S) = D_9(g)`, `D_10(S) = D_10(g)`, `counts(S) = counts(g)`, `N_lambda(a,c;S) = N_lambda(a,c;g)` for every ordered pair `(a,c)` and every `lambda in Lambda`, and `[S] != [g]`.*"),
    ("Theorem 2.7", "**Theorem 2.7 (soundness limit", "(R-O4SL-3).*",
     "**Theorem 2.7 (soundness limit; proved here modulo imports).** *Tag `24` is `(P-sound)` on the slice `{S : E(T_S) <= 1}` with a separating `Lambda` and a completing enumeration (the audited tag-`22` clause, (I-CLASS)), and it is not certified at the selector interface: by Theorem 2.5 no predicate that is a function of `D_9(g)`, `D_10(g)`, `counts(g)` and `N_lambda(g)` alone is both sound and `(P-complete)` on `NP1-home`, `check_24` itself is not both sound and `(P-complete)` there (its step 5 has no unique matching class at the collision), and the general `(P-sound)` clause for `E(T_S) > 1` is open (R-O4SL-3).*"),
    ("Theorem 3.2", "**Theorem 3.2 (`(P-sound)`", "at most `2^-u`.*",
     "**Theorem 3.2 (`(P-sound)`, every truth, every `B >= L`; proved here modulo (I-PE), (I-GUARD-S), (I-STAB)).** *For every `L >= 2000`, `B >= L`, `u >= 3`, every `S in C_506` with `|S| <= B` and every `n >= 2^210 N*(B,L,2^-u)`, the composite branch returns a verified `(g,C)` with `g` not a rotation of `S` with probability at most `2^-u`.*"),
    ("Theorem 3.3", "**Theorem 3.3 (`(P-complete)`", "in `O(nL)` work.*",
     "**Theorem 3.3 (`(P-complete)` on `NP1-home`, every `B >= L`; proved here modulo (I-NP), (I-GUARD-C), (I-PE)).** *For every `S in NP1-home`, `B >= |S| = L >= 2000`, `u >= 3` and `n >= 10^18 N*(B,L,2^-u)`, the composite returns a verified rotation of `S` with probability at least `1 - 2^-u`, in `O(nL)` work.*"),
    ("Theorem 3.4", "**Theorem 3.4 (proved here modulo", "unchanged.*",
     "**Theorem 3.4 (proved here modulo (I-SEL), (I-CUR), Theorems 3.2, 3.3).** *Append `out_PEG` to the `FULLREAD` family of the selector, scheduled iff `n >= G_= L (ti+b)` and `L >= 2000`, at the design exponent `u = ti+4` (`s = 4`). Then `k = 8`, and for every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, `n >= 2^4148 N*(B,L,delta)`, the selector returns a rotation of `S` with probability at least `1 - delta` for every `S in U_aud''' u WIDE2 u H_adm(D) u NP1-home`, in worst-case `O(nL)` word-RAM. Hence `N_A <= ceil(2^4148 N*) <= 2^4149 N*` with the final constant `C = 2^4149` unchanged.*"),
    ("Lemma 2.1", "**Lemma 2.1 (multiplicity decomposition", "c_{U'} - d_{X'}`.*",
     "**Lemma 2.1 (multiplicity decomposition; proved here).** *Let `k >= 1`, `p | L`, `M = L/p`, `X` one-defect `p`-periodic with background `U` and defect `(y, a)`. For every `k`-mer `w`,* ``` D_k(X)(w) = M m_U(w) - c_U(w) + d_X(w), ``` *where `m_U(w)` is the multiplicity of `w` among the `p` cyclic `k`-windows of `U`, `c_U(w) = #{x in [y-k+1, y] : U_{x..x+k-1} = w}` and `d_X(w) = #{x in [y-k+1, y] : X_{x..x+k-1} = w}` (all indices mod `L`, and `sum_w c_U = sum_w d_X = k`). Consequently, if `X, X'` are one-defect with backgrounds `U, U'` and `D_k(X) = D_k(X')` with `M > 2k`, then `W_k(U) = W_k(U')` and `c_U - d_X = c_{U'} - d_{X'}`.*"),
]

EXACT_LINE_PINS = [
    "Status: **research note; partial and unaudited.** It works in the slice",
    "**OPEN** and E22 stays **OPEN**. Not Lean-checked. Exactly `eps = 1/20`",
    "`(Info-Upper)` stays a **conjecture**. O4 stays **OPEN** and E22 stays",
    "O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete.",
    "symmetric substitution; no other noise rate is considered. No general lower",
    "V = 00000010001000001,   C = 00000010000010001,",
]


def parse_note(text):
    """Exact statement parser: delimited statements compared in full, and
    whole lines compared exactly (not substrings)."""
    norm = " ".join(text.split())
    for name, start, end, expected in STATEMENT_PINS:
        check(norm.count(start) >= 1, "statement start present: %s" % name)
        i = norm.index(start)
        j = norm.find(end, i)
        check(j >= 0, "statement end present: %s" % name)
        j += len(end)
        eq(norm[i:j], expected, "exact statement: %s" % name)
    lines = [line.rstrip() for line in text.splitlines()]
    for pin in EXACT_LINE_PINS:
        check(pin in lines, "exact line: %s" % pin)


def block_L():
    import pathlib
    path = pathlib.Path(__file__).resolve().parent / NOTE
    check(path.is_file(), "the note exists")
    parse_note(path.read_text())


# ---------------------------------------------------------------------------
# [M] mutations
# ---------------------------------------------------------------------------

NOTE_MUTATIONS = [
    # (old, new) statement-level mutations that survive the target's
    # substring pins but are caught by the exact parser of [L]
    ("`[U] = [U']`.*", "`[U]` is a rotation of `[U']`.*"),
    ("For every `p >= 30` and `L = p^3`", "For every `p >= 31` and `L = p^3`"),
    ("`D_p(S) = D_p(g) = 2`, `D_9(S) = D_9(g)`, `D_10(S) = D_10(g)`",
     "`D_p(S) = D_p(g) = 4`, `D_9(S) = D_9(g)`, `D_10(S) = D_10(g)`"),
    ("there are `L > max(Lambda)` and `S`, `g` with",
     "there are `L >= max(Lambda)` and `S`, `g` with"),
    ("by Theorem 2.5 no predicate", "by Theorem 2.4 no predicate"),
    ("`n >= 2^210 N*(B,L,2^-u)`", "`n >= 2^211 N*(B,L,2^-u)`"),
    ("and `n >= 10^18 N*(B,L,2^-u)`, the composite",
     "and `n >= 10^19 N*(B,L,2^-u)`, the composite"),
    ("(`s = 4`). Then `k = 8`", "(`s = 5`). Then `k = 8`"),
    ("`D_k(X) = D_k(X')` with `M > 2k`", "`D_k(X) = D_k(X')` with `M > k`"),
    ("O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete.",
     "O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is complete."),
    ("symmetric substitution; no other noise rate is considered. No general lower",
     "symmetric substitution; other noise rates are considered. No general lower"),
    ("V = 00000010001000001,   C = 00000010000010001,",
     "V = 00000010001000000,   C = 00000010000010001,"),
]


def apply_mutation(text, old, new):
    check(text.count(old) >= 1, "mutation source present: %s" % old[:40])
    return text.replace(old, new, 1)


def target_pins():
    """The target verifier's own [I] pin list, read from its source."""
    import pathlib
    path = pathlib.Path(__file__).resolve().parent / "verify_506_x10_o4_ho.py"
    text = path.read_text()
    m = re.search(r"^PINS = (\[.*?^\])$", text, re.M | re.S)
    check(m is not None, "PINS list found in the target verifier")
    return ast.literal_eval(m.group(1))


def block_M():
    import pathlib
    note = (pathlib.Path(__file__).resolve().parent / NOTE).read_text()
    pins = target_pins()
    check(len(pins) >= 8, "the target has a pin list")
    caught = 0
    for old, new in NOTE_MUTATIONS:
        mutated = apply_mutation(note, old, new)
        norm = " ".join(mutated.split())
        check(all(pin in norm for pin in pins),
              "mutation survives the target's substring pins: %s" % old[:40])
        try:
            parse_note(mutated)
        except AssertionError:
            caught += 1
        else:
            raise AssertionError("my exact parser missed: %s" % old[:40])
    eq(caught, len(NOTE_MUTATIONS), "every note mutation caught by [L]")
    # semantic mutations: each bad parameter must be rejected by the
    # corresponding computation
    semantic = 0
    MODE["mutating"] = True
    try:
        # a too-small M breaks the Lemma 2.1 inference
        p, M, k = 12, 2, 3
        U = list("A" * 12)
        U2 = list("A" * 12)
        U[0], U[5] = "C", "G"
        U2[0], U2[5] = "G", "C"
        U, U2 = "".join(U), "".join(U2)
        L = p * M
        y = 8
        W1 = ((U * M)[:L])[:y] + "T" + ((U * M)[:L])[y + 1:]
        W2 = ((U2 * M)[:L])[:y] + "T" + ((U2 * M)[:L])[y + 1:]
        check(M <= 2 * k, "mutation: M not larger than 2k")
        check(windows(W1, k) == windows(W2, k),
              "mutation: equal D_k with unequal backgrounds at M <= 2k")
        check(not is_rotation(U, U2), "mutation: backgrounds are distinct")
        semantic += 1
        # markers sharing a window break the swap
        V, C = marker_pair(30, 9)
        check(windows(V, 10) != windows(C, 10), "mutation: delta = 9 separates")
        semantic += 1
        # a defect inside a marker window breaks D_10
        inst = construction(30, 10, 20)
        S = child(inst["C"], inst["M"], 6, "T")
        g = child(inst["V"], inst["M"], 6, "T")
        check(windows(S, 10) != windows(g, 10),
              "mutation: defect at 6 is seen by marker windows")
        semantic += 1
        # a lag congruent to delta separates
        inst = construction(60, 15, 41)
        check(pair_counts(inst["S"], 15) != pair_counts(inst["g"], 15),
              "mutation: a marker lag separates")
        semantic += 1
        # the p = 16 census is one class more than pinned
        eq(necklace_classes(16, 2), 4080, "mutation: p=16 primitive classes")
        semantic += 1
        # the p=17 pair is a real collision: one bit change breaks it
        V17 = "00000010001000001"
        C17 = "00000010001000000"
        check(windows(V17, 10) != windows(C17, 10),
              "mutation: changed p=17 pair is not a collision")
        semantic += 1
        # k = 16 exceeds the selector budget
        check(not ((16 + 1) * Fraction(1, 2 ** 4) <= 1),
              "mutation: k = 16 exceeds the budget")
        semantic += 1
        # a too-small soundness constant
        check(not (2 ** 50 >= 5 * 2 ** 200), "mutation: 2^50 is too small")
        semantic += 1
        # the L = 4000 witness is not a WIDE2 vector
        L, p, M = 4000, 20, 200
        S = (("A" * 19 + "C") * M)[:L]
        S = "C" + S[1:]
        mult = sorted(counts(S).values(), reverse=True)
        check(mult[0] != L - 4, "mutation: witness not a WIDE2 vector")
        semantic += 1
        # a too-small delta in Theorem 2.4
        V, C = marker_pair(30, 8)
        check(windows(V, 10) != windows(C, 10),
              "mutation: delta = 8 is too small")
        semantic += 1
    finally:
        MODE["mutating"] = False
    eq(semantic, 10, "semantic mutations run")
    global CHECKS
    CHECKS += len(NOTE_MUTATIONS) + semantic


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

PINNED = {
    "default": 186624,
    "long": 248996,
    "default-mutations": 183778,
    "long-mutations": 246150,
}


def main(argv):
    mut = "--mutations" in argv
    long_mode = "--long" in argv
    if mut:
        block_B()
        block_C()
        block_D(long_mode)
        block_E()
        block_F()
        block_G()
        block_H()
        # block_I is slow; skip it in mutation mode
        block_J()
        block_K()
        block_N()
        block_L()
        block_M()
    else:
        block_A()
        block_B()
        block_C()
        block_D(long_mode)
        block_E()
        block_F()
        block_G()
        block_H()
        block_I()
        block_J()
        block_K()
        block_N()
        block_L()
    mode = ("long" if long_mode else "default") + ("-mutations" if mut else "")
    print("OK: %d exact checks passed (%s)" % (CHECKS, mode))
    if mode in PINNED and CHECKS != PINNED[mode]:
        raise AssertionError("pinned count %d != %d" % (PINNED[mode], CHECKS))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
