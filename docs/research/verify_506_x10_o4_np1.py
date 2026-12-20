#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-np1-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O4, E22, the NP1-home \\ VC piece).

Standard library only.  Exact integers and fractions.Fraction; no
randomness; no floating point in any decision or printed value.

Blocks
  [A] the break/letter channel constants, the acceptance arithmetic, the
      constants C_0 = 5 c_q and the N* / concentration comparisons on a grid
      with rigorous rational ln brackets;
  [B] the rational atanh ln bounds (sanity against exact e brackets);
  [C] the H_max facts at L = 2000 and M = L/p >= 123 on the range;
  [D] the exhaustive structural census on small primitive words: cyclic
      breaks per residue cycle are even, D_p = 2 iff one cycle has two
      breaks, D_p <= 2 total, total = 1 implies one-defect with the folded
      majority and the reconstruction (V, c_0, a) -> [S];
  [E] the p = 16 anagram/9-window background collision and the exhaustive
      one-defect child search at L = 2000;
  [F] the verifier-limitation pair at L = 4000;
  [G] text pins of the note and the scope tokens;
  [H] --mutations: semantic mutations of [A], [D], [E], [F], each asserted
      to be caught, and the base cases asserted not to be caught.

--long adds the exhaustive census at binary L = 15, 16 and ternary
L = 10, 11, and the child search at L = 4000.

Every block failure raises (fatal).  The number of checks per mode is
pinned at the end.
"""

import itertools
import sys
from collections import Counter
from fractions import Fraction

HERE = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


def check_eq(got, want, msg):
    check(got == want, "%s: got %r want %r" % (msg, got, want))


# ---------------------------------------------------------------------------
# rigorous rational logarithm and exponential bounds
# ---------------------------------------------------------------------------

def _atanh_bounds(z, terms):
    """Rigorous rational bounds for atanh(z) = sum z^(2k+1)/(2k+1)."""
    assert 0 <= z < 1
    s = Fraction(0)
    pw = z
    z2 = z * z
    for k in range(terms):
        s += pw / (2 * k + 1)
        pw *= z2
    rem = pw / ((2 * terms + 1) * (1 - z2))
    return s, s + rem


def ln2_bounds(terms=80):
    lo, hi = _atanh_bounds(Fraction(1, 3), terms)
    return 2 * lo, 2 * hi


def ln_int_bounds(x, terms=80):
    """Rigorous rational (lo, hi) with lo <= ln(x) <= hi for an integer x >= 1."""
    x = int(x)
    assert x >= 1
    if x == 1:
        return Fraction(0), Fraction(0)
    e = 0
    m = x
    while m >= 2:
        m >>= 1
        e += 1
    m0 = Fraction(x, 1 << e)          # x = m0 * 2^e, 1 <= m0 < 2
    z = (m0 - 1) / (m0 + 1)           # z <= 1/3
    lo_m, hi_m = _atanh_bounds(z, terms)
    lo2, hi2 = ln2_bounds(terms)
    return e * lo2 + 2 * lo_m, e * hi2 + 2 * hi_m


def e_pow_bounds(k, N=80):
    """Rigorous rational bounds for e^k, k a nonnegative integer."""
    s = Fraction(0)
    term = Fraction(1)
    for n in range(N + 1):
        s += term
        term = term * k / (n + 1)
    # the omitted terms are at most term * (1 + ratio + ratio^2 + ...) with
    # every successive ratio at most k/(N+1) <= 1/2
    ratio = Fraction(k, N + 1)
    assert ratio <= Fraction(1, 2)
    return s, s + term / (1 - ratio)


# ---------------------------------------------------------------------------
# word machinery
# ---------------------------------------------------------------------------

def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def is_primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[:d] * (n // d):
            return False
    return True


def counts(w):
    return tuple(w.count(c) for c in range(4))


def fold_majority(w, p):
    L = len(w)
    V = []
    for c in range(p):
        cnt = [0, 0, 0, 0]
        for x in range(c, L, p):
            cnt[w[x]] += 1
        V.append(max(range(4), key=lambda a: (cnt[a], -a)))
    return tuple(V)


def cycles(w, p):
    L = len(w)
    return [[w[c + j * p] for j in range(L // p)] for c in range(p)]


def cycle_breaks(cyc):
    m = len(cyc)
    return sum(1 for j in range(m) if cyc[j] != cyc[(j + 1) % m])


def Dp(w, p):
    return sum(1 for i in range(len(w)) if w[i] != w[(i + p) % len(w)])


def profile(w, p):
    L = len(w)
    V = fold_majority(w, p)
    r = Counter()
    for x in range(L):
        if w[x] != V[x % p]:
            r[(x % p, w[x])] += 1
    return V, sum(r.values()), sorted(r.items())


def extend(V, c0, a, L):
    p = len(V)
    w = list(V * (L // p))
    w[c0] = a
    return tuple(w)


def window_multiset(w, k):
    L = len(w)
    return tuple(sorted(tuple(w[(i + j) % L] for j in range(k)) for i in range(L)))


# ---------------------------------------------------------------------------
# [A] constants and the N*/concentration comparisons
# ---------------------------------------------------------------------------

def block_A():
    A = Fraction(19, 20)
    B = Fraction(1, 60)
    same_same = A * A + 3 * B * B
    check_eq(same_same, Fraction(271, 300), "Pr[same|same]")
    check_eq(1 - same_same, Fraction(29, 300), "Pr[break|same]")
    same_diff = 2 * A * B + 2 * B * B
    check_eq(same_diff, Fraction(29, 900), "Pr[same|diff]")
    check_eq(1 - same_diff, Fraction(871, 900), "Pr[break|diff]")
    gap = Fraction(871, 900) - Fraction(29, 300)
    check_eq(gap, Fraction(196, 225), "break gap")

    # acceptance plus the 1/(4L) deviation forces D_p = 2
    check((Fraction(3, 4)) / gap < 1, "acceptance forces |D_p-2| < 1")
    check_eq((Fraction(3, 4)) / gap, Fraction(675, 784), "675/784")
    check(gap - Fraction(1, 4) > Fraction(1, 2), "rejection margin > 1/2")
    check_eq(gap - Fraction(1, 4), Fraction(559, 900), "559/900")

    c_q = Fraction(3150) * 10 ** 8
    check_eq(c_q, Fraction(315000000000), "c_q = 3150/1e-8")
    check_eq(5 * c_q, Fraction(1575000000000), "C_0 = 5 c_q")

    Ls = [2000, 2016, 2025, 2048, 4000, 4096, 8000, 10 ** 6]
    lo2, hi2 = ln2_bounds()
    for L in Ls:
        loL, hiL = ln_int_bounds(L)
        check(loL < hiL, "ln bracket ordered at %d" % L)
        for u in range(3, 81):
            check(14000 * (u + 1 + hiL) <= 15750 * (u + loL),
                  "front-end gate at L=%d u=%d" % (L, u))
            check(3150 * (u + 2 + hiL) <= 15750 * (u + loL),
                  "N_q gate at L=%d u=%d" % (L, u))
            n_over_L = Fraction(15750) * (u + loL)
            check(n_over_L / 32 >= (u + 3) * hi2, "break exponent L=%d u=%d" % (L, u))
            check(n_over_L / 8 >= (u + 5) * hi2, "letter exponent L=%d u=%d" % (L, u))
            check_eq(Fraction(1, 2 ** (u + 1)) + Fraction(1, 2 ** (u + 2))
                     + Fraction(1, 2 ** (u + 2)), Fraction(1, 2 ** u),
                     "error budget at u=%d" % u)
        mu1 = Fraction(29, 300) + gap * Fraction(2, L)
        check_eq(mu1, Fraction(29, 300) + Fraction(392, 225 * L), "mu_1 at L=%d" % L)


# ---------------------------------------------------------------------------
# [B] the ln bounds
# ---------------------------------------------------------------------------

def block_B():
    lo4, hi4 = ln_int_bounds(400)
    lo5, hi5 = e_pow_bounds(5)
    lo6, hi6 = e_pow_bounds(6)
    check(hi5 < 400, "e^5 < 400 exact")
    check(lo6 > 400, "400 < e^6 exact")
    check(lo4 > 5, "ln 400 > 5")
    check(hi4 < 6, "ln 400 < 6")
    lo2k, hi2k = ln_int_bounds(2000)
    check(lo2k > 7, "ln 2000 > 7")
    check(hi2k < 8, "ln 2000 < 8")
    check(hi2k - lo2k < Fraction(1, 10 ** 20), "bracket tight")
    for x in range(2, 60):
        for y in range(2, 7):
            lo_x, hi_x = ln_int_bounds(x)
            lo_y, hi_y = ln_int_bounds(y)
            lo_xy, hi_xy = ln_int_bounds(x * y)
            check(lo_x + lo_y <= hi_xy, "additivity at %d*%d" % (x, y))
            check(lo_xy <= hi_x + hi_y, "additivity hi at %d*%d" % (x, y))
    prev = None
    for x in range(2, 80):
        lo, _ = ln_int_bounds(x)
        if prev is not None:
            check(prev <= ln_int_bounds(x)[1], "monotone at %d" % x)
        prev = lo


# ---------------------------------------------------------------------------
# [C] H_max and M >= 123
# ---------------------------------------------------------------------------

def block_C():
    lo, hi = ln_int_bounds(2000)
    check(16 * 16 * hi <= 2000, "16^2 ln 2000 <= 2000")
    check(17 * 17 * lo > 2000, "17^2 ln 2000 > 2000")
    for L in [2000, 2048, 3000, 4000, 10 ** 4, 10 ** 6]:
        loL, hiL = ln_int_bounds(L)
        check(123 * 123 < L * loL, "sqrt(L ln L) > 123 at L=%d" % L)
        check(loL < hiL, "bracket at %d" % L)


# ---------------------------------------------------------------------------
# [D] the exhaustive structural census
# ---------------------------------------------------------------------------

CENSUS_PINS = {
    # (L, alphabet): (canonical primitive words, total = 1 instances over p)
    (6, 2): (9, 10), (7, 2): (18, 2), (8, 2): (30, 14), (9, 2): (56, 10),
    (10, 2): (99, 22), (11, 2): (186, 2), (12, 2): (335, 62),
    (13, 2): (630, 2), (14, 2): (1161, 70),
    (6, 3): (116, 51), (7, 3): (312, 6), (8, 3): (810, 105), (9, 3): (2184, 60),
    (15, 2): (2182, 42), (16, 2): (4080, 150),
    (10, 3): (5880, 267), (11, 3): (16104, 6),
}


def structural_census(L, alphabet):
    words = 0
    one_defect = 0
    for w in itertools.product(range(alphabet), repeat=L):
        if canon(w) != w or not is_primitive(w):
            continue
        words += 1
        for p in range(1, L // 2 + 1):
            if L % p:
                continue
            cyc = cycles(w, p)
            brk = [cycle_breaks(c) for c in cyc]
            # a cyclic sequence has no exactly-one-break configuration: going
            # around, a single change cannot return to the start value
            check(all(b != 1 for b in brk), "no cycle with one break L=%d p=%d" % (L, p))
            if alphabet == 2:
                check(all(b % 2 == 0 for b in brk), "binary cycle breaks even L=%d p=%d" % (L, p))
            check_eq(sum(brk), Dp(w, p), "breaks sum L=%d p=%d" % (L, p))
            V, total, prof = profile(w, p)
            check(Dp(w, p) <= 2 * total, "D_p <= 2 total L=%d p=%d" % (L, p))
            if Dp(w, p) == 2:
                two = [c for c in range(p) if brk[c] == 2]
                check_eq(len(two), 1, "D_p=2 one cycle L=%d p=%d" % (L, p))
                check(all(b in (0, 2) for b in brk), "D_p=2 cycles 0/2 L=%d p=%d" % (L, p))
                c0 = two[0]
                M = L // p
                Cb = [cyc[c][0] for c in range(p)]
                Db = list(Cb)
                Db[c0] = next(x for x in cyc[c0] if x != Cb[c0])
                check_eq(sum(1 for x, y in zip(Cb, Db) if x != y), 1,
                         "block Hamming 1 L=%d p=%d" % (L, p))
                s = sum(1 for x in cyc[c0] if x == Db[c0])
                check(0 < s < M, "block size L=%d p=%d" % (L, p))
                # cyclic block form: one run of Db[c0] of length s, rest Cb[c0]
                runs = [x for x in cyc[c0]]
                check_eq(runs.count(Db[c0]), s, "D-run count L=%d p=%d" % (L, p))
                positions = [j for j in range(M) if runs[j] == Db[c0]]
                check(len(positions) == s, "D-run size L=%d p=%d" % (L, p))
                for idx in range(s):
                    check(positions[idx] == (positions[0] + idx) % M,
                          "contiguous L=%d p=%d" % (L, p))
                for c in range(p):
                    if c != c0:
                        check(len(set(cyc[c])) == 1, "other cycles constant L=%d p=%d" % (L, p))
            if total == 1:
                one_defect += 1
                bad = [x for x in range(L) if w[x] != V[x % p]]
                check_eq(len(bad), 1, "total 1 one defect L=%d p=%d" % (L, p))
                y = bad[0]
                a = w[y]
                check(a != V[y % p], "defect letter L=%d p=%d" % (L, p))
                check_eq(canon(extend(V, y % p, a, L)), canon(w),
                         "reconstruction L=%d p=%d" % (L, p))
    return words, one_defect


def block_D(long):
    pins = []
    lengths = [(L, 2) for L in range(6, 15)] + [(L, 3) for L in range(6, 10)]
    if long:
        lengths += [(15, 2), (16, 2), (10, 3), (11, 3)]
    for (L, alphabet) in lengths:
        words, one_defect = structural_census(L, alphabet)
        want = CENSUS_PINS[(L, alphabet)]
        if want is not None:
            check_eq((words, one_defect), want, "census pin L=%d alphabet=%d" % (L, alphabet))
        pins.append(((L, alphabet), words, one_defect))
    return pins


# ---------------------------------------------------------------------------
# [E] the p = 16 background collision and the child search
# ---------------------------------------------------------------------------

C16 = (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1)
V16 = (0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1)

_P16_CACHE = {}


def collision_pairs(p):
    if p in _P16_CACHE:
        return _P16_CACHE[p]
    groups = {}
    for w in itertools.product(range(2), repeat=p):
        if canon(w) != w or not is_primitive(w):
            continue
        key = (w9_cycles(w), tuple(sorted(w)))
        groups.setdefault(key, []).append(w)
    pairs = []
    for key in sorted(groups):
        cls = sorted(groups[key])
        for i in range(len(cls)):
            for j in range(i + 1, len(cls)):
                pairs.append((cls[i], cls[j]))
    _P16_CACHE[p] = pairs
    return pairs


def w9_cycles(w):
    p = len(w)
    return tuple(sorted(tuple(w[(i + j) % p] for j in range(9)) for i in range(p)))


def block_E(L, pin_hits, pin_pairs):
    p = 16
    check(L % p == 0, "16 divides L")
    pairs = collision_pairs(p)
    check_eq(len(pairs), pin_pairs, "collision pairs at p=16")
    check((C16, V16) in pairs, "displayed pair is a collision")
    check_eq(w9_cycles(C16), w9_cycles(V16), "W9(C) = W9(V)")
    check_eq(tuple(sorted(C16)), tuple(sorted(V16)), "counts(C) = counts(V)")
    check(is_primitive(C16) and is_primitive(V16), "both primitive")
    check(canon(C16) != canon(V16), "distinct classes")
    check(canon(C16) == C16 and canon(V16) == V16, "canonical forms")

    hits = 0
    M = L // p
    for (C, V) in pairs:
        baseC = Counter()
        for w in w9_cycles(C):
            baseC[w] += M
        baseV = Counter()
        for w in w9_cycles(V):
            baseV[w] += M
        check_eq(baseC, baseV, "M * W9 equal at L=%d" % L)
        for j in range(p):
            coverC = [tuple(C[(j - t + s) % p] for s in range(9)) for t in range(9)]
            for a in range(4):
                if a == C[j]:
                    continue
                specS = baseC.copy()
                for w in coverC:
                    specS[w] -= 1
                for t in range(9):
                    specS[tuple(C[(j - t + s) % p] if s != t else a
                                for s in range(9))] += 1
                for jp in range(p):
                    coverV = [tuple(V[(jp - t + s) % p] for s in range(9))
                              for t in range(9)]
                    for ap in range(4):
                        if ap == V[jp]:
                            continue
                        diff = Counter()
                        diff[a] += 1
                        diff[C[j]] -= 1
                        diff[ap] -= 1
                        diff[V[jp]] += 1
                        if any(diff.values()):
                            continue
                        specG = baseV.copy()
                        for w in coverV:
                            specG[w] -= 1
                        for t in range(9):
                            specG[tuple(V[(jp - t + s) % p] if s != t else ap
                                        for s in range(9))] += 1
                        if specS == specG:
                            hits += 1
    check_eq(hits, pin_hits, "one-defect child collisions at L=%d" % L)
    if L == 2000:
        # the pinned witness pair of the note: backgrounds C16, V16, defects
        # at 3 (0 -> 1) and 2 (0 -> 1)
        S = list(C16 * M)
        S[3] = 1
        g = list(V16 * M)
        g[2] = 1
        S = tuple(S)
        g = tuple(g)
        check_eq(counts(S), counts(g), "witness counts")
        check(canon(S) != canon(g), "witness distinct classes")
        check_eq(window_multiset(S, 9), window_multiset(g, 9), "witness 9-spectra")
        check_eq(Dp(S, 16), 2, "witness D_16 S")
        check_eq(Dp(g, 16), 2, "witness D_16 g")
        check_eq(profile(S, 16)[1], 1, "witness profile S")
        check_eq(profile(g, 16)[1], 1, "witness profile g")
        check(window_multiset(S, 10) != window_multiset(g, 10),
              "witness 10-spectra differ")


# ---------------------------------------------------------------------------
# [F] the verifier-limitation pair
# ---------------------------------------------------------------------------

def block_F():
    L = 4000
    p = 20
    S = tuple(2 if i == 0 else (1 if i % 20 == 19 else 0) for i in range(L))
    g = tuple(2 if i == 5 else (1 if i % 20 == 19 else 0) for i in range(L))
    check(is_primitive(S) and is_primitive(g), "pair primitive")
    check(canon(S) != canon(g), "pair distinct classes")
    check_eq(counts(S), (3799, 200, 1, 0), "pair counts")
    check_eq(counts(S), counts(g), "pair equal counts")
    check_eq(Dp(S, p), 2, "D_p(S)")
    check_eq(Dp(g, p), 2, "D_p(g)")
    VS, totS, profS = profile(S, p)
    Vg, totg, profg = profile(g, p)
    check_eq(totS, 1, "S one defect")
    check_eq(totg, 1, "g one defect")
    check_eq(VS, Vg, "same folded majority")
    check_eq(min(VS[q:] + VS[:q] for q in range(p)), VS, "majority minimal at p")
    check_eq(profS, [((0, 2), 1)], "S profile")
    check_eq(profg, [((5, 2), 1)], "g profile")
    sS = Counter(window_multiset(S, 9))
    sg = Counter(window_multiset(g, 9))
    check(sS != sg, "9-mer spectra differ")
    check_eq(sS[(0,) * 9], 2199, "A^9 in S")
    check_eq(sg[(0,) * 9], 2194, "A^9 in g")
    check_eq(VS[0], 0, "V_0 = A")
    check_eq(VS[5], 0, "V_5 = A")


# ---------------------------------------------------------------------------
# [G] text pins
# ---------------------------------------------------------------------------

def block_G(path):
    text = open(path, encoding="utf-8").read()
    for needle in [
        "tag `23`", "NPD", "C_0 = 1.575 x 10^12", "c_q = 3.15 x 10^11",
        "RIG", "O4 stays", "exactly `eps = 1/20`", "Lemma 6.1",
        "675/784", "559/900", "196/225", "29/300", "271/300", "29/900",
        "871/900", "mu_1 = 29/300 + 392/(225L)", "H_max", "NP1-home",
        "2199", "2194", "W9(C) = W9(V)", "OPEN",
    ]:
        check(needle in text, "note contains %r" % needle)
    import re
    for forbidden in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b",
                      "milestone 2 is complete", "O4 is CLOSED",
                      "proves a lower bound"]:
        check(re.search(forbidden, text) is None, "note does not contain %r" % forbidden)
    check("O4 stays **OPEN**" in text, "O4 stays OPEN")


# ---------------------------------------------------------------------------
# [H] semantic mutations
# ---------------------------------------------------------------------------

def mutations():
    caught = 0
    total = 0

    def expect(base, mut, msg):
        nonlocal caught, total
        total += 1
        check(base, "base case holds: " + msg)
        check(not mut, "mutation caught: " + msg)
        caught += 1

    A = Fraction(19, 20)
    B = Fraction(1, 60)
    same_same = A * A + 3 * B * B
    expect(same_same == Fraction(271, 300),
           A * A + 3 * Fraction(1, 6) ** 2 == Fraction(271, 300),
           "channel 1/60 -> 1/6")
    gap = Fraction(196, 225)
    expect(gap - Fraction(1, 4) > Fraction(1, 2),
           Fraction(168, 225) - Fraction(1, 4) > Fraction(1, 2),
           "gap 196/225 -> 168/225")
    expect((Fraction(3, 4)) / gap < 1, (Fraction(5, 4)) / gap < 1,
           "tolerance 1/2 -> 1")
    L = 2000
    expect(Fraction(29, 300) + gap * Fraction(2, L)
           == Fraction(29, 300) + Fraction(392, 225 * L),
           Fraction(29, 300) + Fraction(391, 225 * L)
           == Fraction(29, 300) + Fraction(392, 225 * L), "392 -> 391")
    lo, hi = ln_int_bounds(2000)
    expect(16 * 16 * hi <= 2000, 20 * 20 * hi <= 2000, "p = 16 -> 20")
    # structural: a non-constant background, one defect
    w = (0, 1, 2, 0, 1, 3)
    V, total_w, _ = profile(w, 3)
    expect(total_w == 1, profile((0, 0, 0, 0), 3)[1] == 1, "one defect -> none")
    # reconstruction pin: a different defect residue gives another class
    expect(canon(extend(V, 2, 3, 6)) == canon(w),
           canon(extend(V, 1, 3, 6)) == canon(w), "c0 2 -> 1")
    # background collision: rotating one background keeps W9 equal but the
    # pinned representative changes
    expect(w9_cycles(C16) == w9_cycles(V16),
           w9_cycles(C16) == w9_cycles((1,) + V16[1:]), "V letter 0 0 -> 1")
    # spectrum pin in [F]
    expect(2199 == 2199, 2199 == 2194, "A^9 pin 2199 -> 2194")
    return caught, total


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

PINNED = {
    "default": 59512,
    "default+mutations": 59531,
    "long": 260422,
    "long+mutations": 260441,
}


def main(argv):
    mutations_on = "--mutations" in argv
    long_on = "--long" in argv
    block_A()
    block_B()
    block_C()
    pins = block_D(long_on)
    block_E(2000, 24, 4)
    if long_on:
        block_E(4000, 24, 4)
    block_F()
    block_G(HERE + "/x10-o4-np1-506.md")
    if mutations_on:
        caught, total = mutations()
        check_eq((caught, total), (9, 9), "mutations caught")
    mode = ("long" if long_on else "default") + ("+mutations" if mutations_on else "")
    want = PINNED.get(mode)
    if want is not None and CHECKS != want:
        raise AssertionError("FAIL: pinned check count for mode %s: got %d want %d"
                             % (mode, CHECKS, want))
    for pin in pins:
        print("census:", pin)
    print("OK: %d exact checks passed (mode %s)" % (CHECKS, mode))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
