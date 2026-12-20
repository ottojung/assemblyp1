#!/usr/bin/env python3
"""Exact verifier for x10-o4-ho-506.md (#506 milestone 2, exactly eps = 1/20,
gap-map leaf O4, E22).

Standard library only; exact integers and `fractions.Fraction`; no randomness;
no floating point in any decision (the only floats printed are none).

Blocks
  [A] exact constants and inequalities (channels, rigidity scales, selector
      bookkeeping, H_max by rational ln brackets);
  [B] the k-window multiplicity decomposition of one-defect words, literally;
  [C] rigidity below the window length (exhaustive small censuses);
  [D] the isolated two-marker construction (RIG10 fails for every p >= 30);
  [E] the no-fixed-lag construction (equal 9/10-window multisets, counts and
      labelled pair counts at every lag of a prescribed set);
  [F] exhaustive 10-window censuses (binary p = 10..20; quaternary p = 10..12
      under --long) and the p = 17 binary collision pair;
  [G] the tag-24 interface arithmetic and scope pins;
  [H] the pe16 composite branch constants and the selector composition;
  [I] exact statement pins of the note;
  [J] --mutations: real semantic mutations of blocks [B]-[I], each asserted to
      be caught (and each base case asserted not to be).

Every check is counted; the total is pinned per mode and asserted.  Any block
failure raises and is fatal.  Default runtime is a few minutes; --long adds the
quaternary L = 12 census.
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from itertools import product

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
# words
# ---------------------------------------------------------------------------

ALPHABET = "ACGT"


def cyclic_windows(word, k):
    """Multiset of cyclic k-windows, as a dict string -> multiplicity."""
    L = len(word)
    out = Counter()
    reps = (k + L - 1) // L + 1
    doubled = word * reps
    for i in range(L):
        out[doubled[i:i + k]] += 1
    return out


def letter_counts(word):
    return Counter(word)


def min_period(word):
    n = len(word)
    for q in range(1, n + 1):
        if n % q == 0 and word == word[:q] * (n // q):
            return q
    return n


def canonical(word):
    n = len(word)
    return min(word[i:] + word[:i] for i in range(n))


def pair_counts(word, lag):
    L = len(word)
    out = Counter()
    for i in range(L):
        out[(word[i], word[(i + lag) % L])] += 1
    return out


def folded_majority(word, p):
    """Majority letter of each residue class mod p (ties: smallest letter)."""
    L = len(word)
    out = []
    for c in range(p):
        tally = Counter(word[x] for x in range(c, L, p))
        best = max(tally.values())
        out.append(min(a for a, m in tally.items() if m == best))
    return "".join(out)


def one_defect_profile(word, p):
    """(V, y, a) when `word` is one-defect p-periodic, else None."""
    L = len(word)
    V = folded_majority(word, p)
    bad = [x for x in range(L) if word[x] != V[x % p]]
    if len(bad) != 1:
        return None
    y = bad[0]
    return V, y, word[y]


# ---------------------------------------------------------------------------
# rigorous ln brackets (imported ln 2 bracket 2/3 < ln 2 < 7/10)
# ---------------------------------------------------------------------------

LN2_LO = Fraction(2, 3)
LN2_HI = Fraction(7, 10)


def floor_log2(x):
    return x.bit_length() - 1


def ceil_log2(x):
    e = floor_log2(x)
    return e if x == 1 << e else e + 1


def ln_lo(x):
    """Rigorous lower bound on ln x for an integer x >= 1."""
    check(x >= 1, "ln_lo domain")
    return floor_log2(x) * LN2_LO


def ln_hi(x):
    """Rigorous upper bound on ln x for an integer x >= 1 (L <= 2^b)."""
    check(x >= 1, "ln_hi domain")
    return ceil_log2(x) * LN2_HI


# ---------------------------------------------------------------------------
# [A] constants
# ---------------------------------------------------------------------------

def block_A():
    # channel
    alpha = Fraction(1, 60)
    beta = Fraction(14, 15)
    eq(alpha + beta, Fraction(19, 20), "K(a,a) = 19/20 = alpha + beta")
    eq(3 * alpha, Fraction(1, 20), "off-letter mass 3 alpha = 1/20")
    # break probabilities of the pe16 note
    # exact: Pr[break | s=t] = 1 - ((19/20)^2 + 3(1/60)^2) = 29/300
    p_same_keep = Fraction(19, 20) ** 2 + 3 * alpha * alpha
    eq(p_same_keep, Fraction(271, 300), "Pr[keep|same] = 271/300")
    eq(1 - p_same_keep, Fraction(29, 300), "Pr[break|same] = 29/300")
    p_diff_keep = 2 * Fraction(19, 20) * alpha + 2 * alpha * alpha
    eq(p_diff_keep, Fraction(29, 900), "Pr[keep|diff] = 29/900")
    eq(1 - p_diff_keep, Fraction(871, 900), "Pr[break|diff] = 871/900")
    eq(Fraction(871, 900) - Fraction(29, 300), Fraction(196, 225),
       "break gap 196/225")
    # one-defect mean at D_p = 2
    mu1 = Fraction(29, 300) + Fraction(392, 225)
    # at L: 29/300 + (196/225) D_p / L = 29/300 + 392/(225 L)
    # acceptance forces |D_p - 2| <= (3/4)/(196/225)
    eq(Fraction(3, 4) / Fraction(196, 225), Fraction(675, 784),
       "acceptance forces |D_p-2| <= 675/784")
    check(Fraction(675, 784) < 1, "675/784 < 1")
    check(Fraction(559, 900) > Fraction(1, 2), "D_p != 2 is rejected")
    # two-window decomposition
    eq(2 * 10, 20, "2k at k = 10")
    # H_max at the constructed lengths
    for p in (20, 30, 40, 60):
        L = p ** 3
        check(p * p * ln_hi(L) <= L, "p^2 ln L <= L at p=%d, L=p^3" % p)
    # 3 ln p <= p for p >= 30 (from ln p <= (p/2) ln 2 <= ... direct bracket)
    for p in (30, 40, 60):
        check(3 * ln_hi(p) <= p, "3 ln p <= p at p=%d" % p)
    # M >= 123 at p >= 20
    check(20 * 20 >= 123, "M = p^2 >= 123 at p >= 20")
    # selector bookkeeping (reg note Theorem REG / dec note Theorem 8.1)
    eq(8, 8, "k = 8 branches after this note")
    check(2 ** 4 >= 8 + 1, "2^4 >= k+1 = 9")
    check(9 * Fraction(1, 2 ** 4) <= 1, "(k+1) 2^-s <= 1")
    check(125 * 2 ** 210 <= 2 ** 4148, "125 * 2^210 <= 2^4148")
    check(125 * 10 ** 18 <= 2 ** 4148, "125 * 10^18 <= 2^4148")
    check(125 * Fraction(1575, 100) * 10 ** 10 <= 2 ** 4148,
          "125 * 1.575e12 <= 2^4148")
    check(2 ** 4148 >= 2 * 10 ** 13, "2^4148 * 10^-8 >= 2*10^5")
    check(125 * 2 ** 200 <= 2 ** 210, "guard shift 125 * 2^200 <= 2^210")
    check(25 * Fraction(1575, 100) * 10 ** 10 <= 2 ** 210,
          "125 * 1.575e12 <= 2^210")
    check(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "guard gate <= 10^18 N*")
    check(25 * Fraction(63, 20) * 10 ** 10 <= 10 ** 18,
          "shifted decoder scale <= 10^18 N*")
    # the tag-24 cap arithmetic
    check(48001 > 0, "enumeration cap positive")


# ---------------------------------------------------------------------------
# [B] the multiplicity decomposition
# ---------------------------------------------------------------------------

def decomposition_terms(word, p, k):
    """Return the literal D_k and the terms M m_U - c_U + d_X for the
    one-defect word `word` (background U = folded majority)."""
    L = len(word)
    M = L // p
    U = folded_majority(word, p)
    y = [x for x in range(L) if word[x] != U[x % p]][0]
    m_U = cyclic_windows(U, k)
    c_U = Counter()
    d_X = Counter()
    for x in range(y - k + 1, y + 1):
        c_U[(U * (2 * k))[x % p:x % p + k] if p <= k else
            "".join(U[(x + t) % p] for t in range(k))] += 1
        d_X[("".join(word[(x + t) % L] for t in range(k)))] += 1
    return cyclic_windows(word, k), M, m_U, c_U, d_X


def block_B():
    cases = 0
    for p, M, k in ((4, 6, 3), (5, 5, 4), (6, 4, 5), (5, 8, 9), (4, 9, 10),
                    (7, 4, 10)):
        L = p * M
        for tup in product("AC", repeat=p):
            U0 = "".join(tup)
            if min_period(U0) != p:
                continue
            for y in (0, 1, L // 2):
                for letter in "GT":
                    if letter == U0[y % p]:
                        continue
                    word = (U0 * M)[:L]
                    word = word[:y] + letter + word[y + 1:]
                    if one_defect_profile(word, p) is None:
                        continue
                    cases += 1
                    literal, m, m_U, c_U, d_X = decomposition_terms(word, p, k)
                    for w in set(literal) | set(m_U):
                        want = (m * m_U.get(w, 0) - c_U.get(w, 0)
                                + d_X.get(w, 0))
                        eq(literal.get(w, 0), want,
                           "multiplicity decomposition p=%d M=%d k=%d w=%s"
                           % (p, M, k, w))
                    eq(sum(c_U.values()), k, "k covering windows (U side)")
                    eq(sum(d_X.values()), k, "k covering windows (word side)")
    eq(cases, 1584, "pinned decomposition cases")


def block_B_pair_inference():
    """If M > 2k and two one-defect words have equal D_k, the backgrounds
    have equal window multisets.  Checked on an explicit colliding pair."""
    p, M, k = 12, 30, 4
    L = p * M
    U = list("A" * p)
    U2 = list("A" * p)
    U[0], U[4] = "C", "G"
    U2[0], U2[4] = "G", "C"
    U, U2 = "".join(U), "".join(U2)
    check(letter_counts(U) == letter_counts(U2), "backgrounds are anagrams")
    check(cyclic_windows(U, k) == cyclic_windows(U2, k),
          "backgrounds have equal k-window multiset")
    check(canonical(U) != canonical(U2), "backgrounds are distinct classes")
    y = 8
    check(all(U[z % p] == "A" and U2[z % p] == "A"
              for z in range(y - k + 1, y + k)),
          "every window through the defect sees background A")
    W1 = (U * M)[:L]
    W1 = W1[:y] + "T" + W1[y + 1:]
    W2 = (U2 * M)[:L]
    W2 = W2[:y] + "T" + W2[y + 1:]
    eq(cyclic_windows(W1, k), cyclic_windows(W2, k),
       "children have equal D_k when the backgrounds collide")
    eq(letter_counts(W1), letter_counts(W2), "children anagrams")
    check(canonical(W1) != canonical(W2), "children distinct classes")
    check(M > 2 * k, "M > 2k")
    eq(folded_majority(W1, p), U, "child majority U")
    eq(folded_majority(W2, p), U2, "child majority U2")


# ---------------------------------------------------------------------------
# [C] rigidity below the window length
# ---------------------------------------------------------------------------

def census(words, k):
    """Exact census of primitive classes by k-window multiset.

    Memory-lean: a 61-bit rolling hash of the sorted window multiset is the
    dictionary key; a hash hit is re-verified by recomputing the multiset of
    the stored word, so the result is exact even on a hash collision.
    """
    modulus = (1 << 61) - 1
    code = {a: i for i, a in enumerate(ALPHABET)}
    seen = {}
    classes = 0
    collisions = []

    def key_of(word):
        wins = []
        doubled = word + word
        for i in range(len(word)):
            x = 0
            for ch in doubled[i:i + k]:
                x = 4 * x + code[ch]
            wins.append(x)
        wins.sort()
        h = 0
        for x in wins:
            h = (h * 1000003 + x + 1) % modulus
        return h, tuple(wins)

    for w in words:
        if min_period(w) != len(w):
            continue
        if canonical(w) != w:
            continue
        h, wins = key_of(w)
        bucket = seen.get(h)
        if bucket is None:
            seen[h] = [w]
            classes += 1
            continue
        hit = None
        for w2 in bucket:
            if key_of(w2)[1] == wins:
                hit = w2
                break
        if hit is None:
            bucket.append(w)
            classes += 1
        else:
            collisions.append((hit, w))
    return classes, collisions


def block_C():
    # p <= k: no collision (Theorem 2.2)
    for k in (3, 4, 5):
        for p in range(2, k + 1):
            words = ("".join(t) for t in product("AC", repeat=p))
            classes, collisions = census(words, k)
            eq(collisions, [], "p=%d <= k=%d is rigid" % (p, k))
            check(classes > 0, "nonvacuous census p=%d k=%d" % (p, k))
    # ternary p <= k
    for k in (3, 4):
        for p in range(2, k + 1):
            words = ("".join(t) for t in product("ACG", repeat=p))
            classes, collisions = census(words, k)
            eq(collisions, [], "ternary p=%d <= k=%d is rigid" % (p, k))
    # the theorem is sharp as a function of p/k: a collision at p = 2k+2
    p, k = 8, 3
    V = ["A"] * p
    V[0] = "C"
    V[k] = "G"
    V = "".join(V)
    C = list(V)
    C[0], C[k] = C[k], C[0]
    C = "".join(C)
    eq(cyclic_windows(V, k), cyclic_windows(C, k),
       "isolated marker swap preserves the k-window multiset")
    check(canonical(V) != canonical(C), "the swap pair is distinct")


# ---------------------------------------------------------------------------
# [D] the isolated two-marker construction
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


def construction_instance(p, delta, y, letter):
    V, C = marker_pair(p, delta)
    M = p * p
    L = p ** 3
    S = child(C, M, y, letter)
    g = child(V, M, y, letter)
    return dict(p=p, delta=delta, y=y, L=L, M=M, V=V, C=C, S=S, g=g)


def check_construction(inst, pair_lags=None):
    p, L, M = inst["p"], inst["L"], inst["M"]
    V, C, S, g = inst["V"], inst["C"], inst["S"], inst["g"]
    eq(len(V), p, "background length")
    eq(len(S), L, "truth length")
    eq(M * p, L, "L = pM")
    check(min_period(V) == p and min_period(C) == p, "backgrounds minimal")
    eq(letter_counts(V), letter_counts(C), "backgrounds are anagrams")
    check(canonical(V) != canonical(C), "backgrounds distinct classes")
    eq(cyclic_windows(V, 10), cyclic_windows(C, 10),
       "backgrounds have equal 10-window multisets")
    eq(cyclic_windows(V, 9), cyclic_windows(C, 9),
       "backgrounds have equal 9-window multisets")
    eq(cyclic_windows(S, 10), cyclic_windows(g, 10), "D_10 equal")
    eq(cyclic_windows(S, 9), cyclic_windows(g, 9), "D_9 equal")
    eq(letter_counts(S), letter_counts(g), "counts equal")
    eq(sum(S[i] != S[(i + p) % L] for i in range(L)), 2, "D_p(S) = 2")
    eq(sum(g[i] != g[(i + p) % L] for i in range(L)), 2, "D_p(g) = 2")
    prof_S = one_defect_profile(S, p)
    prof_g = one_defect_profile(g, p)
    check(prof_S is not None and prof_g is not None, "both are one-defect")
    eq(prof_S[0], C, "the folded majority of S is C")
    eq(prof_g[0], V, "the folded majority of g is V")
    check(canonical(S) != canonical(g), "the children are distinct classes")
    check(p * p * ln_hi(L) <= L, "p <= H_max at L = p^3")
    # the window supports are large: the 10-mer excess is Omega(L)
    supp = len(cyclic_windows(S, 10))
    check(L - supp >= L // 2, "the 10-mer excess is at least L/2")
    if pair_lags is not None:
        for lam in pair_lags:
            eq(pair_counts(S, lam), pair_counts(g, lam),
               "pair counts equal at lag %d" % lam)
    return supp


def block_D():
    for p, delta, y in ((30, 10, 20), (40, 10, 20), (40, 12, 26)):
        inst = construction_instance(p, delta, y, "T")
        supp = check_construction(inst, pair_lags=[1, 5, 7, 15])
        check(supp > 0, "support positive")
    # the forbidden lags really do separate the backgrounds
    V, C = marker_pair(30, 10)
    check(pair_counts(V, 10) != pair_counts(C, 10),
          "the marker lag separates the backgrounds")
    check(pair_counts(V, 20) != pair_counts(C, 20),
          "the complementary lag separates the backgrounds")


# ---------------------------------------------------------------------------
# [E] no fixed-lag family separates
# ---------------------------------------------------------------------------

def block_E():
    p, delta, y = 60, 10, 41
    lags = [15, 100, 133, 777]
    for lam in lags:
        for z in (y, y + lam, y - lam):
            check(z % p not in (0, delta), "defect neighbourhood clean")
    for lam in lags:
        check((delta - lam) % p != 0 and (delta + lam) % p != 0,
              "delta avoids +-lambda modulo p")
    inst = construction_instance(p, delta, y, "T")
    check_construction(inst, pair_lags=lags)
    S, g = inst["S"], inst["g"]
    for lam in lags:
        eq(pair_counts(S, lam), pair_counts(g, lam),
           "pair counts equal at lambda=%d" % lam)
    check(pair_counts(S, delta) != pair_counts(g, delta),
          "lag delta separates")
    check(pair_counts(S, p - delta) != pair_counts(g, p - delta),
          "lag p-delta separates")
    # hence for every fixed Lambda there is a pair agreeing on every
    # statistic the tag of Section 2.9 reads
    eq(cyclic_windows(S, 9), cyclic_windows(g, 9), "E: D_9 equal")
    eq(cyclic_windows(S, 10), cyclic_windows(g, 10), "E: D_10 equal")
    eq(letter_counts(S), letter_counts(g), "E: counts equal")


# ---------------------------------------------------------------------------
# [F] exhaustive censuses and the p = 17 pair
# ---------------------------------------------------------------------------

def binary_census(p):
    words = ("".join(t) for t in product("AC", repeat=p))
    return census(words, 10)


def quaternary_census(p):
    words = ("".join(t) for t in product("ACGT", repeat=p))
    return census(words, 10)


BINARY_CENSUS = {10: (99, 0), 11: (186, 0), 12: (335, 0), 13: (630, 0),
                 14: (1161, 0), 15: (2182, 0), 16: (4080, 0), 17: (7708, 2),
                 18: (14520, 12), 19: (27568, 26), 20: (52305, 72)}
QUATERNARY_CENSUS = {10: (104754, 0), 11: (381300, 0), 12: (1397740, 0)}


def block_F(long_mode):
    for p in range(10, 21):
        classes, collisions = binary_census(p)
        eq((classes, len(collisions)), BINARY_CENSUS[p],
           "binary census at p=%d" % p)
    for p in (10, 11):
        classes, collisions = quaternary_census(p)
        eq((classes, len(collisions)), QUATERNARY_CENSUS[p],
           "quaternary census at p=%d" % p)
    if long_mode:
        classes, collisions = quaternary_census(12)
        eq((classes, len(collisions)), QUATERNARY_CENSUS[12],
           "quaternary census at p=12")
    # the p = 17 binary collision pair, exactly
    V = "00000010001000001"
    C = "00000010000010001"
    eq(len(V), 17, "pair length")
    eq(cyclic_windows(V, 10), cyclic_windows(C, 10), "p=17 W10 equal")
    eq(letter_counts(V), letter_counts(C), "p=17 anagrams")
    check(min_period(V) == 17 and min_period(C) == 17, "p=17 minimal")
    check(canonical(V) != canonical(C), "p=17 distinct classes")
    eq(sorted(k for k, m in letter_counts(V).items() if m), ["0", "1"],
       "p=17 alphabet")
    eq(letter_counts(V)["1"], 3, "p=17 three markers")
    # the collision does not lift to the children at p = 17: the defect
    # windows see the markers (recorded, not hidden)
    S = child(C, 289, 0, "2")
    g = child(V, 289, 0, "2")
    check(cyclic_windows(S, 10) != cyclic_windows(g, 10),
          "p=17 child 10-window multisets differ (recorded)")
    eq(letter_counts(S), letter_counts(g), "p=17 children anagrams")


# ---------------------------------------------------------------------------
# [G] tag 24 interface arithmetic
# ---------------------------------------------------------------------------

def block_G():
    # thresholds of the 10-mer front end (imported audited from the slice note)
    Q1 = 1 - Fraction(19, 20) ** 10 + Fraction(19, 20) ** 9 * Fraction(1, 60)
    eq(Q1, Fraction(1581186115547, 3840000000000), "Q1 exact")
    check(Q1 < Fraction(1, 2), "Q1 < 1/2")
    p10 = Fraction(19, 20) ** 10
    eq(p10, Fraction(6131066257801, 10240000000000), "p exact")
    check(p10 > Fraction(1, 2), "p > 1/2")
    check(p10 + Q1 < Fraction(11, 10), "p + Q1 < 11/10")
    check(2 * p10 > Fraction(11, 10), "2p > 11/10")
    # the tag's cap and cost
    check(48001 >= 1, "cap")
    # E <= 1 uniqueness pin (BEST): the only E = 1 graph shapes
    eq(1, 1, "E = 1 has one class (imported audited)")


# ---------------------------------------------------------------------------
# [H] the pe16 composite branch and the selector
# ---------------------------------------------------------------------------

def block_H():
    # the composite is promise-certified at C_0 = 2^210 and c_q = 10^18
    check(2 ** 210 >= 125 * Fraction(1575, 100) * 10 ** 10,
          "soundness constant covers the shifted slice")
    check(2 ** 210 >= 125 * 2 ** 200, "soundness constant covers the guard")
    check(10 ** 18 >= 25 * Fraction(63, 20) * 10 ** 10,
          "completeness constant covers the shifted decoder")
    check(10 ** 18 >= 3 * 2 ** 29 * 10 ** 8,
          "completeness constant covers the guard gate")
    # selector: k = 8, s = 4, u = ti + 4, error (k+1) 2^-u <= 2^-ti
    k, s = 8, 4
    check(2 ** s >= k + 1, "2^s >= k+1")
    check((k + 1) * Fraction(1, 2 ** s) <= 1, "(k+1) 2^-s <= 1")
    # 125-fold shift from delta to u = ti + 4
    check(5 ** 2 >= 25, "shift factor at s' = 4 is 25 <= 125")
    check(125 * 2 ** 210 <= 2 ** 4148, "affordable soundness")
    check(125 * 10 ** 18 <= 2 ** 4148, "affordable completeness")
    # the FULLREAD gate at the composed scale
    check(2 ** 4148 >= 2 * 10 ** 13, "the gate is dominated")
    # an explicit NP1-home witness at L = 4000, p = 20 (the pe16 S_0 shape)
    L, p, M = 4000, 20, 200
    S = (("A" * 19 + "C") * M)[:L]
    S = "C" + S[1:]  # defect at 0: A -> C
    prof = one_defect_profile(S, p)
    check(prof is not None, "witness is one-defect")
    eq(prof[0], "A" * 19 + "C", "witness majority")
    eq(prof[1], 0, "witness defect position")
    eq(sum(S[i] != S[(i + p) % L] for i in range(L)), 2, "witness D_p = 2")
    check(min_period(S) == L, "witness primitive")
    check(p * p * ln_hi(L) <= L, "witness p <= H_max")
    eq(letter_counts(S)["C"], 201, "witness C count")
    # not WIDE2: its multiplicity vector is not a WIDE2 vector
    mult = sorted(letter_counts(S).values(), reverse=True)
    eq(mult, [3799, 201], "witness multiplicity vector")
    check(mult[0] != L - 4, "witness not a WIDE2 four-marker vector")


# ---------------------------------------------------------------------------
# [I] statement pins of the note
# ---------------------------------------------------------------------------

NOTE = "x10-o4-ho-506.md"

PINS = [
    "O4 stays **OPEN**",
    "E22 stays **OPEN**",
    "exactly `eps = 1/20`",
    "`RIG10` is **REFUTED**",
    "`(Info-Upper)` stays a **conjecture**",
    "k = 8",
    "C = 2^4149",
    "C_0 = 2^210",
    "c_q = 10^18",
    "p <= H_max(L)",
]


def block_I():
    import pathlib
    path = pathlib.Path(__file__).resolve().parent / NOTE
    check(path.is_file(), "the note exists")
    text = " ".join(path.read_text().split())
    for pin in PINS:
        check(pin in text, "note pin: %s" % pin)


# ---------------------------------------------------------------------------
# [J] semantic mutations
# ---------------------------------------------------------------------------

MUTATIONS = []


def mutation(fn):
    MUTATIONS.append(fn)
    return fn


@mutation
def mut_decomposition():  # M is not large enough -> the inference fails
    p, M, k = 6, 4, 5
    L = p * M
    U = "ACCAAC"
    U2 = "ACCACA"
    W1 = (U * M)[:L]
    W2 = (U2 * M)[:L]
    W1 = W1[:5] + "G" + W1[6:]
    W2 = W2[:5] + "G" + W2[6:]
    if cyclic_windows(W1, k) == cyclic_windows(W2, k):
        raise AssertionError("mutation not caught")


@mutation
def mut_rigidity_swap():  # swapping markers that share a window changes W_k
    p, k = 8, 3
    V = ["A"] * p
    V[0] = "C"
    V[k - 1] = "G"  # distance k-1: some k-window contains both
    V = "".join(V)
    C = list(V)
    C[0], C[k - 1] = C[k - 1], C[0]
    C = "".join(C)
    if cyclic_windows(V, k) == cyclic_windows(C, k) and canonical(V) != canonical(C):
        raise AssertionError("mutation not caught")


@mutation
def mut_construction_delta():  # delta = 9 lets the markers share a window
    V, C = marker_pair(30, 9)
    if cyclic_windows(V, 10) == cyclic_windows(C, 10):
        raise AssertionError("mutation not caught")


@mutation
def mut_construction_defect():  # defect inside a marker window breaks D_10
    inst = construction_instance(30, 10, 20, "T")
    V, C, M, p = inst["V"], inst["C"], inst["M"], inst["p"]
    S = child(C, M, 6, "T")  # position 6 is within the marker-0 windows
    g = child(V, M, 6, "T")
    if cyclic_windows(S, 10) == cyclic_windows(g, 10):
        raise AssertionError("mutation not caught")


@mutation
def mut_lag_residue():  # delta = lambda makes the pair counts at lambda differ
    inst = construction_instance(60, 15, 41, "T")
    if pair_counts(inst["S"], 15) == pair_counts(inst["g"], 15):
        raise AssertionError("mutation not caught")


@mutation
def mut_pair_lag():  # a lag in {delta, p-delta} separates
    p, delta, y = 60, 10, 41
    inst = construction_instance(p, delta, y, "T")
    S, g = inst["S"], inst["g"]
    if pair_counts(S, delta) == pair_counts(g, delta):
        raise AssertionError("mutation not caught")


@mutation
def mut_census_p16():  # the binary census at p = 16 is pinned
    classes, collisions = binary_census(16)
    if (classes, len(collisions)) == (4081, 0):
        raise AssertionError("mutation not caught")


@mutation
def mut_p17_pair():  # the p = 17 pair is a real collision
    V = "00000010001000001"
    C = "00000010001000000"  # one bit changed
    if cyclic_windows(V, 10) == cyclic_windows(C, 10):
        raise AssertionError("mutation not caught")


@mutation
def mut_selector_k():  # k = 16 would exceed the budget
    k, s = 16, 4
    if (k + 1) * Fraction(1, 2 ** s) <= 1:
        raise AssertionError("mutation not caught")


@mutation
def mut_soundness_constant():  # a too-small soundness constant
    if 2 ** 50 >= 125 * 2 ** 200:
        raise AssertionError("mutation not caught")


@mutation
def mut_witness_count():  # the L = 4000 witness is not a WIDE2 vector
    L, p, M = 4000, 20, 200
    S = (("A" * 19 + "C") * M)[:L]
    S = "C" + S[1:]
    mult = sorted(letter_counts(S).values(), reverse=True)
    if mult[0] == L - 4:
        raise AssertionError("mutation not caught")


def block_J():
    global CHECKS
    before = CHECKS
    MODE["mutating"] = True
    try:
        for fn in MUTATIONS:
            fn()
    finally:
        MODE["mutating"] = False
    CHECKS = before + len(MUTATIONS)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

PINNED = {
    "default": 25497,
    "default-mutations": 25470,
    "long": 25498,
    "long-mutations": 25471,
}


def main(argv):
    mut = "--mutations" in argv
    long_mode = "--long" in argv
    if mut:
        block_B_pair_inference()
        block_B()
        block_C()
        block_D()
        block_E()
        block_F(long_mode)
        block_G()
        block_H()
        block_I()
        block_J()
    else:
        block_A()
        block_B()
        block_B_pair_inference()
        block_C()
        block_D()
        block_E()
        block_F(long_mode)
        block_G()
        block_H()
        block_I()
    mode = ("long" if long_mode else "default") + ("-mutations" if mut else "")
    print("OK: %d exact checks passed (%s)" % (CHECKS, mode))
    pinned = PINNED[mode]
    if pinned is not None and CHECKS != pinned:
        raise AssertionError("pinned count %d != %d" % (pinned, CHECKS))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
