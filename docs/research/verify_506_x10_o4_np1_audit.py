#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-np1-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O4, E22, the
NP1-home \\ VC piece; audit branch research/506-s50-o4np1audit-20261220).

Written from the definitions without reusing any code of the author's
verifier verify_506_x10_o4_np1.py.  Standard library only; exact integers
and fractions.Fraction; no randomness; no floating point in any decision.

Blocks
  [A] the channel break constants from a literal enumeration of the noisy
      letter law, the acceptance forcing, C_0 = 5 c_q, the N* gates and
      the concentration exponents on a grid with rigorous rational ln
      brackets;
  [B] the rational atanh ln bounds (sanity against exact e brackets);
  [C] H_max at L = 2000 and M = L/p >= 123;
  [D] the structural census on small primitive words, compared with the
      census pins the author's verifier claims (read from its source with
      ast, not by running its code);
  [E] the p = 16 background collision and the exhaustive one-defect child
      search at L = 2000 by direct 9-window multiset equality (not the
      author's local patch formula);
  [F] the verifier-limitation pair at L = 4000;
  [G] statement-level parsing of the note (and of the gap-map paragraph):
      every displayed constant is recomputed and compared exactly;
  [H] --mutations: statement-level mutations of the note and of the
      gap-map paragraph, each required to be caught by [G], plus constant
      mutations required to be caught by [A]/[C]/[E]/[F];
  [I] check_23 of Definition 2.2 reimplemented from the definition and
      exercised on its rejection paths and on its structural exactness;
  [J] the imports: the restated pe16/near-periodic constants and the
      NP1-home definition are parsed from the source notes and compared.

Modes: default is the fast audit (target well under 20 minutes and under
1.5 GB); --long adds the heavier exhaustive censuses and runs every mode of
the author's verifier; --mutations runs block [H].  Every block failure
raises (fatal).  The check count is pinned per mode at the end.
"""

import ast
import itertools
import re
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd

HERE = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
NOTE = HERE + "/x10-o4-np1-506.md"
GAPMAP = HERE + "/m2-gap-map-506.md"
AUTHOR_VERIFIER = HERE + "/verify_506_x10_o4_np1.py"

ALPHABET = "ACGT"

CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


def ck_eq(got, want, msg):
    ck(got == want, "%s: got %r want %r" % (msg, got, want))


def parse_scaled(text):
    """'1.575 x 10^12' -> Fraction(1575, 1000) * 10**12 exactly."""
    m = re.fullmatch(r"(\d+)\.(\d+)\s*x\s*10\^(\d+)", text.strip())
    if not m:
        raise ValueError("not a scaled decimal: %r" % text)
    whole, frac, exp = m.group(1), m.group(2), int(m.group(3))
    return Fraction(int(whole + frac), 10 ** len(frac)) * 10 ** exp


# ---------------------------------------------------------------------------
# rigorous rational logarithm and exponential bounds (own implementation)
# ---------------------------------------------------------------------------

def _atanh_partial(z, terms):
    total = Fraction(0)
    power = z
    z2 = z * z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z2
    tail = power / ((2 * terms + 1) * (1 - z2))
    return total, total + tail


def _ln2(terms=90):
    lo, hi = _atanh_partial(Fraction(1, 3), terms)
    return 2 * lo, 2 * hi


def ln_bracket(n, terms=90):
    """Rigorous (lo, hi) with lo <= ln(n) <= hi for integer n >= 1."""
    n = int(n)
    ck(n >= 1, "ln argument positive")
    if n == 1:
        return Fraction(0), Fraction(0)
    e = n.bit_length() - 1
    mant = Fraction(n, 1 << e)          # 1 <= mant < 2
    x = (mant - 1) / (mant + 1)         # 0 <= x <= 1/3
    lo_m, hi_m = _atanh_partial(x, terms)
    lo2, hi2 = _ln2(terms)
    return e * lo2 + 2 * lo_m, e * hi2 + 2 * hi_m


def exp_lower(k, terms=90):
    """Rigorous lower bound for e^k, k a positive integer."""
    total = Fraction(0)
    term = Fraction(1)
    for j in range(terms + 1):
        total += term
        term = term * k / (j + 1)
    return total


def exp_upper(k, terms=90):
    """Rigorous upper bound for e^k: partial sum plus a geometric tail."""
    total = Fraction(0)
    term = Fraction(1)
    for j in range(terms + 1):
        total += term
        term = term * k / (j + 1)
    ratio = Fraction(k, terms + 1)
    ck(ratio <= Fraction(1, 2), "exp tail ratio")
    return total + term / (1 - ratio)


# ---------------------------------------------------------------------------
# word machinery (strings over ACGT)
# ---------------------------------------------------------------------------

def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w):
    return min(rotations(w))


def primitive(w):
    n = len(w)
    return all(w != w[:d] * (n // d) for d in range(1, n) if n % d == 0)


def multiset(w):
    return tuple(w.count(a) for a in ALPHABET)


def dlag(w, p):
    n = len(w)
    return sum(1 for i in range(n) if w[i] != w[(i + p) % n])


def windows(w, k):
    n = len(w)
    return Counter("".join(w[(i + j) % n] for j in range(k)) for i in range(n))


def fold_majority(w, p):
    n = len(w)
    out = []
    for c in range(p):
        tally = Counter(w[x] for x in range(c, n, p))
        out.append(max(ALPHABET, key=lambda a: (tally[a], -ALPHABET.index(a))))
    return "".join(out)


def profile(w, p):
    V = fold_majority(w, p)
    defects = [(x, w[x]) for x in range(len(w)) if w[x] != V[x % p]]
    return V, defects


def extend_word(V, c0, a, L):
    p = len(V)
    w = list(V * (L // p))
    w[c0] = a
    return "".join(w)


def minimal_period(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w == w[:d] * (n // d):
            return d
    return n


# ---------------------------------------------------------------------------
# [A] channel constants, acceptance arithmetic and N* comparisons
# ---------------------------------------------------------------------------

def block_A():
    # literal noisy letter law: K(a,a) = 19/20, K(a,b) = 1/60 for a != b
    K = {a: {b: (Fraction(19, 20) if a == b else Fraction(1, 60))
             for b in ALPHABET} for a in ALPHABET}
    for a in ALPHABET:
        ck_eq(sum(K[a].values()), 1, "channel row sums to one at " + a)
    a, c = "A", "C"
    same = sum(K[a][b] * K[a][b] for b in ALPHABET)      # clean a,a
    diff = sum(K[a][b] * K[c][b] for b in ALPHABET)      # clean a,c
    ck_eq(same, Fraction(271, 300), "Pr[match|same]")
    ck_eq(1 - same, Fraction(29, 300), "Pr[break|same]")
    ck_eq(diff, Fraction(29, 900), "Pr[match|diff]")
    ck_eq(1 - diff, Fraction(871, 900), "Pr[break|diff]")
    gap = Fraction(871, 900) - Fraction(29, 300)
    ck_eq(gap, Fraction(196, 225), "break gap")

    # acceptance with a 1/(4L) deviation forces |D_p - 2| < 1
    ck(Fraction(3, 4) / gap < 1, "acceptance forces |D_p-2| < 1")
    ck_eq(Fraction(3, 4) / gap, Fraction(675, 784), "675/784")
    ck(gap - Fraction(1, 4) > Fraction(1, 2), "rejection margin")
    ck_eq(gap - Fraction(1, 4), Fraction(559, 900), "559/900")

    c_q = Fraction(3150) * 10 ** 8
    ck_eq(c_q, Fraction(315000000000), "c_q")
    ck_eq(5 * c_q, Fraction(1575000000000), "C_0 = 5 c_q")
    ck_eq(parse_scaled("1.575 x 10^12"), Fraction(1575000000000), "1.575e12")

    for L in [2000, 2001, 2016, 2025, 2048, 3000, 4000, 4096, 8000, 10 ** 6]:
        loL, hiL = ln_bracket(L)
        ck(loL < hiL, "ln bracket at %d" % L)
        for u in range(3, 81):
            # front end at exponent u+1 inside C_0 N*: 14000(u+1+lnL) <= 15750(u+lnL)
            ck(14000 * (u + 1 + hiL) <= 15750 * (u + loL),
               "front-end gate L=%d u=%d" % (L, u))
            # folding at exponent u+2: 3150(u+2+lnL) <= 15750(u+lnL)
            ck(3150 * (u + 2 + hiL) <= 15750 * (u + loL),
               "folding gate L=%d u=%d" % (L, u))
            n_over_L = Fraction(15750) * (u + loL)
            ck(n_over_L / 32 >= (u + 3) * ln_bracket(2)[1],
               "break exponent L=%d u=%d" % (L, u))
            ck(n_over_L / 8 >= (u + 5) * ln_bracket(2)[1],
               "letter exponent L=%d u=%d" % (L, u))
            # the sharper exponents used by the Corollary 4.3 budget
            ck(n_over_L / 32 >= (u + 4) * ln_bracket(2)[1],
               "break exponent sharp L=%d u=%d" % (L, u))
            ck(3 * n_over_L / 32 >= (u + 6) * ln_bracket(2)[1],
               "letter exponent sharp L=%d u=%d" % (L, u))
            ck_eq(Fraction(1, 2 ** (u + 2)) + Fraction(1, 2 ** (u + 1))
                  + Fraction(1, 2 ** (u + 3)) + Fraction(1, 2 ** (u + 3)),
                  Fraction(1, 2 ** u), "Corollary 4.3 budget u=%d" % u)
        mu1 = Fraction(29, 300) + gap * Fraction(2, L)
        ck_eq(mu1, Fraction(29, 300) + Fraction(392, 225 * L), "mu_1 at L=%d" % L)


# ---------------------------------------------------------------------------
# [B] the ln bounds
# ---------------------------------------------------------------------------

def block_B():
    lo4, hi4 = ln_bracket(400)
    ck(exp_upper(5) < 400, "e^5 < 400 exact")
    ck(exp_lower(6) > 400, "400 < e^6 exact")
    ck(lo4 > 5, "ln 400 > 5")
    ck(hi4 < 6, "ln 400 < 6")
    lo2k, hi2k = ln_bracket(2000)
    ck(lo2k > 7, "ln 2000 > 7")
    ck(hi2k < 8, "ln 2000 < 8")
    ck(hi2k - lo2k < Fraction(1, 10 ** 20), "bracket tight")
    for x in range(2, 40):
        for y in range(2, 6):
            lx, hx = ln_bracket(x)
            ly, hy = ln_bracket(y)
            lxy, hxy = ln_bracket(x * y)
            ck(lx + ly <= hxy, "additivity lo at %d*%d" % (x, y))
            ck(lxy <= hx + hy, "additivity hi at %d*%d" % (x, y))
    previous = None
    for x in range(2, 60):
        lo, hi = ln_bracket(x)
        if previous is not None:
            ck(previous <= hi, "monotone at %d" % x)
        previous = lo


# ---------------------------------------------------------------------------
# [C] H_max and M >= 123
# ---------------------------------------------------------------------------

def block_C():
    lo, hi = ln_bracket(2000)
    ck(16 * 16 * hi <= 2000, "16^2 ln 2000 <= 2000")
    ck(17 * 17 * lo > 2000, "17^2 ln 2000 > 2000")
    ck(123 * 123 < 2000 * lo, "sqrt(2000 ln 2000) > 123")
    for L in [2000, 2048, 3000, 4000, 10 ** 4, 10 ** 6]:
        loL, _ = ln_bracket(L)
        ck(123 * 123 < L * loL, "sqrt(L ln L) > 123 at L=%d" % L)


# ---------------------------------------------------------------------------
# [D] the structural census, against the author's claimed pins
# ---------------------------------------------------------------------------

def author_census_pins():
    text = open(AUTHOR_VERIFIER, encoding="utf-8").read()
    m = re.search(r"CENSUS_PINS = (\{.*?\n\})", text, re.S)
    ck(m is not None, "author census pins found")
    pins = ast.literal_eval(m.group(1))
    # JSON-free literal: keys are tuples already
    return pins


def structural_census(L, alphabet):
    words = 0
    one_defect = 0
    for w in itertools.product(range(alphabet), repeat=L):
        w = "".join(ALPHABET[x] for x in w)
        if canon(w) != w or not primitive(w):
            continue
        words += 1
        for p in range(1, L // 2 + 1):
            if L % p:
                continue
            cycles = [w[c::p] for c in range(p)]
            assert all(len(c) == L // p for c in cycles)
            # a cyclic word has no residue cycle with exactly one change
            for cyc in cycles:
                changes = sum(1 for j in range(len(cyc))
                              if cyc[j] != cyc[(j + 1) % len(cyc)])
                ck(changes != 1, "no cycle with one break L=%d p=%d" % (L, p))
                if alphabet == 2:
                    ck(changes % 2 == 0, "binary cycle even L=%d p=%d" % (L, p))
            ck_eq(sum(sum(1 for j in range(len(c)) if c[j] != c[(j + 1) % len(c)])
                      for c in cycles), dlag(w, p), "breaks sum L=%d p=%d" % (L, p))
            V, defects = profile(w, p)
            ck(dlag(w, p) <= 2 * len(defects), "D_p <= 2 total L=%d p=%d" % (L, p))
            if dlag(w, p) == 2:
                two = [c for c in range(p)
                       if sum(1 for j in range(len(cycles[c]))
                              if cycles[c][j] != cycles[c][(j + 1) % len(cycles[c])]) == 2]
                ck_eq(len(two), 1, "D_p=2 one cycle L=%d p=%d" % (L, p))
            if len(defects) == 1:
                one_defect += 1
                y, a = defects[0]
                ck_eq(canon(extend_word(V, y % p, a, L)), canon(w),
                      "reconstruction L=%d p=%d" % (L, p))
    return words, one_defect


def block_D(long):
    pins = author_census_pins()
    lengths = [(L, 2) for L in range(6, 13)] + [(L, 3) for L in range(6, 9)]
    if long:
        lengths += [(13, 2), (14, 2), (9, 3), (15, 2), (16, 2), (10, 3), (11, 3)]
    for (L, alphabet) in lengths:
        words, one_defect = structural_census(L, alphabet)
        ck((L, alphabet) in pins, "author pin exists L=%d alphabet=%d" % (L, alphabet))
        ck_eq((words, one_defect), tuple(pins[(L, alphabet)]),
              "census pin L=%d alphabet=%d" % (L, alphabet))
    # the examples quoted in the note
    ck_eq(structural_census(6, 2), (9, 10), "note example binary L=6")


# ---------------------------------------------------------------------------
# [E] the p = 16 background collision and the child search
# ---------------------------------------------------------------------------

C16 = "AAAAAACAAAAACAAC"
V16 = "AAAAAACAACAAAAAC"


def binary_background_groups(p):
    groups = defaultdict(list)
    for bits in itertools.product("AC", repeat=p):
        w = "".join(bits)
        if canon(w) != w or not primitive(w):
            continue
        groups[(tuple(sorted(windows(w, 9).items())), multiset(w))].append(w)
    return groups


def local_spectrum_difference(X, j, a, Y, jp, ap, M):
    """Exact 9-spectrum difference D(S) - D(g) for S = X^M with S_j = a and
    g = Y^M with g_jp = ap, assuming W9(X) = W9(Y).  Derived from
    D(S) = M W9(X) - cover(X, j) + defect(X, j, a), and the same for g."""
    coverX = Counter("".join(X[(j - t + s) % len(X)] for s in range(9))
                     for t in range(9))
    defectX = Counter("".join(X[(j - t + s) % len(X)] if s != t else a
                             for s in range(9)) for t in range(9))
    coverY = Counter("".join(Y[(jp - t + s) % len(Y)] for s in range(9))
                     for t in range(9))
    defectY = Counter("".join(Y[(jp - t + s) % len(Y)] if s != t else ap
                             for s in range(9)) for t in range(9))
    diff = Counter()
    diff.update(coverY)
    diff.subtract(coverX)
    diff.update(defectX)
    diff.subtract(defectY)
    return +diff


def child_search(L):
    p = 16
    M = L // p
    groups = binary_background_groups(p)
    pairs = []
    for key in sorted(groups):
        cls = sorted(groups[key])
        for i in range(len(cls)):
            for j in range(i + 1, len(cls)):
                pairs.append((cls[i], cls[j]))
    directed = 0
    hit_list = []
    for (C, V) in pairs:
        ck(windows(C, 9) == windows(V, 9), "pair W9 equal")
        ck(multiset(C) == multiset(V), "pair anagram")
        for (X, Y) in ((C, V), (V, C)):
            for j in range(p):
                for a in ALPHABET:
                    if a == X[j]:
                        continue
                    for jp in range(p):
                        for ap in ALPHABET:
                            if ap == Y[jp]:
                                continue
                            # necessary counts condition
                            left = Counter(X)
                            left[a] += 1
                            left[X[j]] -= 1
                            right = Counter(Y)
                            right[ap] += 1
                            right[Y[jp]] -= 1
                            if left != right:
                                continue
                            # exact local 9-spectrum difference (must vanish)
                            if local_spectrum_difference(X, j, a, Y, jp, ap, M):
                                continue
                            # direct check of the full multisets
                            Sx = list(X * M)
                            Sx[j] = a
                            Sx = "".join(Sx)
                            gy = list(Y * M)
                            gy[jp] = ap
                            gy = "".join(gy)
                            ck(windows(Sx, 9) == windows(gy, 9),
                               "direct 9-spectrum equality L=%d" % L)
                            ck(multiset(Sx) == multiset(gy), "child counts")
                            ck(canon(Sx) != canon(gy), "child classes differ")
                            ck(dlag(Sx, p) == 2 and dlag(gy, p) == 2, "child D_p = 2")
                            ck(profile(Sx, p)[1] and len(profile(Sx, p)[1]) == 1,
                               "child S one defect")
                            ck(len(profile(gy, p)[1]) == 1, "child g one defect")
                            ck(minimal_period(profile(Sx, p)[0]) == p,
                               "child S majority minimal")
                            ck(minimal_period(profile(gy, p)[0]) == p,
                               "child g majority minimal")
                            directed += 1
                            hit_list.append((X, Y, j, a, jp, ap))
    return pairs, directed, hit_list


def block_E(long):
    p = 16
    L = 2000
    pairs, directed, hits = child_search(L)
    ck_eq(len(pairs), 4, "four collision pairs at p=16")
    ck((C16, V16) in pairs or (V16, C16) in pairs, "displayed pair is a collision")
    ck_eq(windows(C16, 9), windows(V16, 9), "W9(C) = W9(V)")
    ck_eq(multiset(C16), multiset(V16), "counts(C) = counts(V)")
    ck(primitive(C16) and primitive(V16), "backgrounds primitive")
    ck(canon(C16) != canon(V16), "background classes differ")
    ck(canon(C16) == C16 and canon(V16) == V16, "backgrounds canonical")
    # one orientation per unordered pair is the note's convention: 24
    ck_eq(directed, 48, "directed child hits")
    ck_eq(directed // 2, 24, "child pairs up to swapping = 24")
    # every child pair has distinct 10-mer multisets (the note's sentence)
    for (X, Y, j, a, jp, ap) in hits:
        Sx = list(X * (L // p))
        Sx[j] = a
        Sx = "".join(Sx)
        gy = list(Y * (L // p))
        gy[jp] = ap
        gy = "".join(gy)
        ck(windows(Sx, 10) != windows(gy, 10), "10-mer separates every child")
    # the pinned pair of the note
    S = list(C16 * (L // p))
    S[3] = "C"
    S = "".join(S)
    g = list(V16 * (L // p))
    g[2] = "C"
    g = "".join(g)
    ck_eq(multiset(S), multiset(g), "pinned counts")
    ck(canon(S) != canon(g), "pinned classes")
    ck_eq(windows(S, 9), windows(g, 9), "pinned 9-spectra")
    ck_eq(dlag(S, p), 2, "pinned D_16 S")
    ck_eq(dlag(g, p), 2, "pinned D_16 g")
    ck_eq(len(profile(S, p)[1]), 1, "pinned S one defect")
    ck_eq(len(profile(g, p)[1]), 1, "pinned g one defect")
    ck(windows(S, 10) != windows(g, 10), "pinned 10-spectra differ")
    if long:
        pairs4, directed4, _ = child_search(4000)
        ck_eq(len(pairs4), 4, "four collision pairs at L=4000")
        ck_eq(directed4, 48, "directed child hits at L=4000")


# ---------------------------------------------------------------------------
# [F] the verifier-limitation pair at L = 4000
# ---------------------------------------------------------------------------

def block_F():
    L = 4000
    p = 20
    S = list("A" * L)
    g = list("A" * L)
    for i in range(L):
        if i % p == p - 1:
            S[i] = "C"
            g[i] = "C"
    S[0] = "G"
    g[5] = "G"
    S = "".join(S)
    g = "".join(g)
    ck(primitive(S) and primitive(g), "pair primitive")
    ck(canon(S) != canon(g), "pair distinct classes")
    ck_eq(multiset(S), (3799, 200, 1, 0), "pair counts")
    ck_eq(multiset(S), multiset(g), "pair equal counts")
    ck_eq(dlag(S, p), 2, "pair D_p S")
    ck_eq(dlag(g, p), 2, "pair D_p g")
    VS, defS = profile(S, p)
    Vg, defg = profile(g, p)
    ck_eq(len(defS), 1, "S one defect")
    ck_eq(len(defg), 1, "g one defect")
    ck_eq(VS, Vg, "same folded majority")
    ck_eq(minimal_period(VS), p, "majority minimal at p")
    ck_eq(defS[0][0] % p, 0, "S defect residue")
    ck_eq(defg[0][0] % p, 5, "g defect residue")
    sS = windows(S, 9)
    sg = windows(g, 9)
    ck(sS != sg, "9-mer spectra differ")
    ck_eq(sS["A" * 9], 2199, "A^9 in S")
    ck_eq(sg["A" * 9], 2194, "A^9 in g")


# ---------------------------------------------------------------------------
# [G] statement-level parsing of the note and the gap-map paragraph
# ---------------------------------------------------------------------------

def author_pinned_counts():
    text = open(AUTHOR_VERIFIER, encoding="utf-8").read()
    m = re.search(r"PINNED = (\{.*?\n\})", text, re.S)
    ck(m is not None, "author PINNED found")
    return ast.literal_eval(m.group(1))


def source_constant(name, pattern, group=1):
    text = open(HERE + "/" + name, encoding="utf-8").read()
    text = re.sub(r"\s+", " ", text)
    m = re.search(pattern, text)
    ck(m is not None, "source constant %r in %s" % (pattern, name))
    return m.group(group)


def boolean_identity_checks():
    # atoms: in H_10, H_V u H_ACAG, NP1-home, SUPERLIN, A_dag, H_R1
    def member(mask, bit):
        return bool(mask >> bit & 1)
    for mask in range(32):
        H = True                # every class below is a subset of H_10
        A = member(mask, 0)      # H_V u H_ACAG^bal
        P = member(mask, 1)      # NP1-home
        U = member(mask, 2)      # SUPERLIN
        D = member(mask, 3)      # A_dag
        R = member(mask, 4)      # H_R1
        cover = A or P
        vc = A or D or R
        res = H and not (cover or U or D)
        lhs = H and not vc
        rhs = ((res and not R)
               or ((U and not cover) and not (D or R))
               or (P and not vc))
        ck_eq(lhs, rhs, "H_10 \\ VC identity at mask %d" % mask)
        pieces = [(res and not R), ((U and not cover) and not (D or R)),
                  (P and not vc)]
        if sum(1 for x in pieces if x) > 1:
            ck(False, "pieces disjoint at mask %d" % mask)


def statement_checks(text, pinned, gap_text=None):
    """Every displayed statement of the note, recomputed exactly.  Raises on
    any mismatch; used both as [G] and, on mutated text, as [H]."""
    flat = re.sub(r"\s+", " ", text)
    # --- constants: every occurrence of C_0 = <scaled> and c_q = <scaled>
    occ = re.findall(r"C_0 = (\d+\.\d+ x 10\^\d+)", flat)
    ck(len(occ) >= 8, "many C_0 occurrences: %d" % len(occ))
    for s in occ:
        ck_eq(parse_scaled(s), Fraction(1575000000000), "C_0 occurrence")
    occ = re.findall(r"c_q = (\d+\.\d+ x 10\^\d+)", flat)
    ck(len(occ) >= 5, "many c_q occurrences: %d" % len(occ))
    for s in occ:
        ck_eq(parse_scaled(s), Fraction(315000000000), "c_q occurrence")
    occ = re.findall(r"5 x (\d+\.\d+ x 10\^\d+)", flat)
    ck(len(occ) >= 1, "5 x c_q occurrences")
    for s in occ:
        ck_eq(5 * parse_scaled(s), Fraction(1575000000000), "5 x c_q")
    occ = re.findall(r"C_0 = 5 \* (\d+\.\d+ x 10\^\d+)", flat)
    ck(len(occ) >= 1, "C_0 = 5 * c_q occurrence")
    for s in occ:
        ck_eq(5 * parse_scaled(s), Fraction(1575000000000), "C_0 = 5 * c_q")

    # --- mu_1
    ck_eq(len(re.findall(r"mu_1 = ", flat)),
          len(re.findall(r"mu_1 = 29/300 \+ 392/\(225L\)", flat)),
          "every mu_1 formula is the displayed one")
    ck(len(re.findall(r"mu_1 = 29/300 \+ 392/\(225L\)", flat)) >= 2,
       "mu_1 appears")

    # --- break fractions
    for m in re.finditer(r"(\d+/\d+) < 1", flat):
        ck(m.group(1) in ("675/784", "15/28"),
           "fraction < 1 is 675/784 or 15/28, got %s" % m.group(1))
    ck(len(re.findall(r"675/784 < 1", flat)) >= 2, "675/784 displayed twice")
    for m in re.finditer(r"(\d+/\d+) > 1/2", flat):
        ck_eq(m.group(1), "559/900", "fraction > 1/2 is 559/900")
    for m in re.finditer(r"gap (\d+/\d+)", flat):
        ck_eq(m.group(1), "196/225", "gap")
    for m in re.finditer(r"\(3/4\)/\((\d+/\d+)\)", flat):
        ck_eq(m.group(1), "196/225", "gap in (3/4)/gap")
    for m in re.finditer(r"the gap `(\d+/\d+)`", flat):
        ck_eq(m.group(1), "196/225", "quoted gap")
    for m in re.finditer(r"(\d+)/(300|900)\b", flat):
        value = Fraction(int(m.group(1)), int(m.group(2)))
        ck(value in (Fraction(29, 300), Fraction(271, 300),
                     Fraction(29, 900), Fraction(871, 900),
                     Fraction(559, 900)),
           "break constant %s" % m.group(0))

    # --- channel constants
    for m in re.finditer(r"K\(a,a\) = (\d+/\d+)", flat):
        ck_eq(m.group(1), "19/20", "K(a,a)")
    for m in re.finditer(r"K\(a,b\) = (\d+/\d+)", flat):
        ck_eq(m.group(1), "1/60", "K(a,b)")

    # --- the error budgets: each displayed chain sums to 2^-u
    budgets = [
        (r"`2\^\{-\(u\+2\)\}` \(folding\) \+ `2\^\{-\(u\+1\)\}` \(front end\) "
         r"\+ `2\^\{-\(u\+3\)\}` \(break\) \+ `2\^\{-\(u\+3\)\}` \(counts\) "
         r"`= 2\^-u`", 4, Fraction(1)),
        (r"2\^-\(u\+1\) \+ 2\^-\(u\+3\) \+ 2\^-\(u\+3\) = \(3/4\) 2\^-u", 3,
         Fraction(3, 4)),
    ]
    for pat, want_terms, factor in budgets:
        m = re.search(pat, flat)
        ck(m is not None, "budget chain displayed: %r" % pat[:40])
        exps = re.findall(r"2\^\{?-?\(u\+(\d)\)", m.group(0))
        ck_eq(len(exps), want_terms, "budget terms")
        ck(factor <= 1, "budget factor at most one")
        for u in range(3, 30):
            ck_eq(sum(Fraction(1, 2 ** (u + int(e))) for e in exps),
                  factor * Fraction(1, 2 ** u), "budget identity u=%d" % u)

    # --- the N* gates
    m = re.search(r"14000 L\(u\+1\+ln L\)", flat)
    ck(m is not None, "front-end expression")
    m = re.search(r"3150 L\(u\+ln L\)", flat)
    ck(m is not None, "folding expression")
    m = re.search(r"15750 L\(u\+ln L\)", flat)
    ck(m is not None, "C_0 expression")
    ck_eq(Fraction(1575000000000) * Fraction(1, 10 ** 8), 15750,
          "C_0 / 10^8 = 15750")
    ck_eq(Fraction(315000000000) * Fraction(1, 10 ** 8), 3150,
          "c_q / 10^8 = 3150")

    # --- H_max and M
    m = re.search(r"(\d+) \* ln 2000 < 2000", flat)
    ck(m is not None, "H_max product displayed")
    side = int(m.group(1))
    lo, hi = ln_bracket(2000)
    ck_eq(side, 16 * 16, "displayed product is 16^2")
    ck(side * hi <= 2000, "%d * ln 2000 <= 2000" % side)
    m = re.search(r"sqrt\(L ln L\) >= (\d+)", flat)
    ck(m is not None, "M >= value displayed")
    ck(123 * 123 < 2000 * lo, "M >= %d at L=2000" % int(m.group(1)))
    ck_eq(int(m.group(1)), 123, "M bound is 123")
    ck("16 <= H_max(2000)" in flat, "16 <= H_max displayed")

    # --- RIG witness statements
    m = re.search(r"`D_16\(S\) = D_16\(g\) = (\d+)`", flat)
    ck(m is not None, "D_16 witness displayed")
    ck_eq(int(m.group(1)), 2, "D_16 witness value")
    m = re.search(r"At `L = 2000`, `p = (\d+)`", flat)
    ck(m is not None, "L=2000 p displayed")
    ck_eq(int(m.group(1)), 16, "p = 16")
    m = re.search(r"`A\^9` occurs `(\d+)` vs `(\d+)` times", flat)
    ck(m is not None, "A^9 pair displayed")
    ck_eq((int(m.group(1)), int(m.group(2))), (2199, 2194), "A^9 pair")
    for m in re.finditer(r"`?A\^9`? multipl[^\n]*?`(\d+)`", flat):
        ck_eq(int(m.group(1)), 2199, "A^9 in S")
    m = re.search(r"`(\d+) -> 2194`", flat)
    if m:
        ck_eq(int(m.group(1)), 2199, "A^9 mutation pin")

    # --- child pair count and the collision census
    occ = re.findall(r"`?(\d+)`? such child pairs", flat)
    ck(len(occ) >= 2, "child pair count displayed")
    for s in occ:
        ck_eq(int(s), 24, "child pair count")
    for m in re.finditer(r"`(\d+)` one-defect child pairs", flat):
        ck_eq(int(m.group(1)), 24, "one-defect child pairs")
    m = re.search(r"`(\d+)` collision pairs", flat)
    ck(m is not None, "collision pair count displayed")
    ck_eq(int(m.group(1)), 4, "collision pair count")
    census = author_census_pins()
    for m in re.finditer(r"`(\d+)/(\d+)` at binary `L = (\d+)`", flat):
        Lx = int(m.group(3))
        ck_eq((int(m.group(1)), int(m.group(2))), tuple(census[(Lx, 2)]),
              "census example at binary L=%d" % Lx)

    # --- verifier counts
    occ = re.findall(r"`?(\d+)`? \(default\)", flat)
    ck(len(occ) == 1, "default count displayed")
    ck_eq(int(occ[0]), pinned["default"], "default pin")
    occ = re.findall(r"`?(\d+)`? \(`--mutations`\)", flat)
    ck(len(occ) == 1, "mutations count displayed")
    ck_eq(int(occ[0]), pinned["default+mutations"], "mutations pin")
    occ = re.findall(r"`?(\d+)`? \(`--long`\)", flat)
    ck(len(occ) == 1, "long count displayed")
    ck_eq(int(occ[0]), pinned["long"], "long pin")
    occ = re.findall(r"`?(\d+)`? \(`--long --mutations`\)", flat)
    ck(len(occ) == 1, "long mutations count displayed")
    ck_eq(int(occ[0]), pinned["long+mutations"], "long mutations pin")

    # --- scope words
    ck(len(re.findall(r"exactly `eps = 1/20`", flat)) >= 1, "exactly eps 1/20")
    for m in re.finditer(r"eps(?:ilon)? = ([0-9/]+)", flat):
        ck_eq(m.group(1), "1/20", "every eps is 1/20")
    ck("O4 stays **OPEN**" in flat, "O4 stays OPEN")
    ck("RIG` is **REFUTED** at `L = 2000`" in flat, "RIG refuted")
    for forbidden in ("O4 is CLOSED", "O4: CLOSED", "closes O4",
                      "milestone 2 is complete", "proves a lower bound"):
        ck(forbidden not in flat, "does not say %r" % forbidden)
    ck(re.search(r"\bsorry\b", flat) is None, "no sorry")
    ck(re.search(r"\badmit\b", flat) is None, "no admit")
    ck(re.search(r"\baxiom\b", flat) is None, "no axiom")

    # --- the piece identity, as a Boolean identity (independent of the words)
    boolean_identity_checks()

    # --- the gap-map paragraph
    if gap_text is not None:
        for m in re.finditer(r"C_0 = (\d+\.\d+ x 10\^\d+)", gap_text):
            ck_eq(parse_scaled(m.group(1)), Fraction(1575000000000), "gap C_0")
        for m in re.finditer(r"c_q = (\d+\.\d+ x 10\^\d+)", gap_text):
            ck_eq(parse_scaled(m.group(1)), Fraction(315000000000), "gap c_q")
        ck_eq(re.findall(r"`?(\d+)`? child pairs", gap_text), ["24"], "gap 24")
        ck("RIG` is **REFUTED**" in gap_text, "gap RIG refuted")
        ck("O4 stays **OPEN**" in gap_text, "gap O4 OPEN")
        ck("unaudited" in gap_text, "gap labelled unaudited")
        ck("tag `23`" in gap_text, "gap names tag 23")
        ck("OPTIONS" not in gap_text, "gap paragraph is a paragraph")


def gap_paragraph(text):
    m = re.search(r"\*\*Progress, not a closure \(2026-12-20, NP1-home tag "
                  r"packet; unaudited\)\.\*\*.*?(?=\n\n)", text, re.S)
    ck(m is not None, "gap-map paragraph found")
    return m.group(0)


def gap_entry_labels(text):
    m = re.search(r"ENTRY E22\n(.*?)(?=\nENTRY |\Z)", text, re.S)
    ck(m is not None, "E22 entry found")
    block = m.group(1)
    ck("LABEL: OPEN" in block, "E22 LABEL OPEN")
    ck(re.search(r"^STATUS:.*open", block, re.M | re.I) is not None,
       "E22 STATUS OPEN")
    for line in text.splitlines():
        if "(E22)" in line and line.strip().startswith("-"):
            ck("[OPEN]" in line, "E22 tree line OPEN")
    # the STATUS quote occurs verbatim in x10-decoder Section 7
    status = re.search(r"^STATUS:\s*(.*)$", block, re.M).group(1)
    status = status.strip()
    if status.startswith("<<") and status.endswith(">>"):
        status = status[2:-2]
    status = re.sub(r"\s+", " ", status).strip()
    decoder = re.sub(r"\s+", " ",
                     open(HERE + "/x10-decoder-506.md", encoding="utf-8").read())
    ck(status in decoder, "E22 STATUS verbatim in x10-decoder")


# ---------------------------------------------------------------------------
# [H] mutations
# ---------------------------------------------------------------------------

NOTE_MUTATIONS = [
    ("C_0 = 1.575 x 10^12", "C_0 = 1.576 x 10^12"),
    ("c_q = 3.15 x 10^11", "c_q = 3.16 x 10^11"),
    ("675/784 < 1", "676/784 < 1"),
    ("559/900 > 1/2", "558/900 > 1/2"),
    ("mu_1 = 29/300 + 392/(225L)", "mu_1 = 29/300 + 391/(225L)"),
    ("`24` such child pairs", "`25` such child pairs"),
    ("finds `24` such child pairs", "finds `25` such child pairs"),
    ("`A^9` occurs `2199` vs `2194` times", "`A^9` occurs `2198` vs `2194` times"),
    ("RIG` is **REFUTED** at `L = 2000`", "RIG` is **PROVED** at `L = 2000`"),
    ("O4 stays **OPEN**", "O4 is CLOSED"),
    ("exactly `eps = 1/20`", "exactly `eps = 1/10`"),
    ("`p = 16` (`16 <= H_max`", "`p = 18` (`16 <= H_max`"),
    ("`D_16(S) = D_16(g) = 2`", "`D_16(S) = D_16(g) = 4`"),
    ("256 * ln 2000 < 2000", "289 * ln 2000 < 2000"),
    ("sqrt(L ln L) >= 123", "sqrt(L ln L) >= 122"),
    ("K(a,b) = 1/60", "K(a,b) = 1/6"),
    ("59512", "59513"),
    ("14000 L(u+1+ln L)", "13000 L(u+1+ln L)"),
    ("5 x 3.15 x 10^11", "6 x 3.15 x 10^11"),
    ("A^9` multiplicities `2199`", "A^9` multiplicities `2198`"),
]

GAP_MUTATIONS = [
    ("C_0 = 1.575 x 10^12", "C_0 = 1.576 x 10^12"),
    ("c_q = 3.15 x 10^11", "c_q = 3.16 x 10^11"),
    ("`24` child pairs", "`25` child pairs"),
    ("RIG` is **REFUTED**", "RIG` is **PROVED**"),
    ("O4 stays **OPEN**", "O4 is CLOSED"),
    ("unaudited", "audited"),
]


def replace_all(text, old, new):
    ck(old in text, "mutation anchor present: %r" % old)
    return text.replace(old, new)


def caught_by_statements(text, pinned, gap_text):
    before = CHECKS
    try:
        statement_checks(text, pinned, gap_text)
    except AssertionError:
        return True
    finally:
        globals()["CHECKS"] = before
    return False


def block_H(pinned):
    text = re.sub(r"\s+", " ", open(NOTE, encoding="utf-8").read())
    gap = open(GAPMAP, encoding="utf-8").read()
    gap_para = re.sub(r"\s+", " ", gap_paragraph(gap))
    ck(caught_by_statements(text, pinned, gap_para) is False,
       "unmutated statements pass")
    for old, new in NOTE_MUTATIONS:
        ck(caught_by_statements(replace_all(text, old, new), pinned, gap_para),
           "note mutation caught: %r -> %r" % (old, new))
    for old, new in GAP_MUTATIONS:
        ck(caught_by_statements(text, pinned, replace_all(gap_para, old, new)),
           "gap mutation caught: %r -> %r" % (old, new))
    # constant-level mutations of the computed blocks
    ck(exp_upper(5) < 400, "e^5 < 400")
    ck(not (Fraction(19, 20) ** 2 + 3 * Fraction(1, 6) ** 2
            == Fraction(271, 300)), "channel 1/60 -> 1/6 caught")
    lo, hi = ln_bracket(2000)
    ck(not (20 * 20 * hi <= 2000), "p = 20 at L = 2000 caught")
    ck(windows(C16, 9) == windows(V16, 9), "background pair equal")
    broken = V16[:6] + "A" + V16[7:]
    ck(broken != V16, "background really changed")
    ck(windows(C16, 9) != windows(broken, 9), "changed background caught")
    S = list(C16 * 125)
    S[3] = "C"
    S = "".join(S)
    g = list(V16 * 125)
    g[2] = "C"
    g = "".join(g)
    ck(windows(S, 9) == windows(g, 9), "pinned pair equal")
    g2 = list(g)
    g2[3] = "C"
    g2 = "".join(g2)
    ck(windows(S, 9) != windows(g2, 9), "shifted defect caught")


# ---------------------------------------------------------------------------
# [I] check_23 of Definition 2.2, reimplemented from the definition
# ---------------------------------------------------------------------------

def break_rate_ok(br_count, n, L):
    mu1 = Fraction(29, 300) + Fraction(392, 225 * L)
    return abs(Fraction(br_count, n * L) - mu1) <= Fraction(1, 2 * L)


def counts_step(g, reads, Cb, L):
    n = len(reads)
    actual = [0] * 4
    for read in reads:
        for ch in read:
            actual[ALPHABET.index(ch)] += 1
    if tuple(actual) != tuple(Cb):
        return False
    for i, letter in enumerate(ALPHABET):
        centre = Fraction(14, 15) * g.count(letter) + Fraction(L, 60)
        if abs(Fraction(actual[i], n) - centre) > Fraction(1, 4):
            return False
    return True


def check_23(g, payload, reads, L, frontend, frontend_gate=True, u=3):
    """Definition 2.2; returns (accept?, reason)."""
    n = len(reads)
    if L < 2000:
        return False, "cap L >= 2000"
    if n < L:
        return False, "cap n >= L"
    if len(g) != L:
        return False, "cap |g| = L"
    p, V, c0, a, br, Cb = payload
    if not (1 <= p <= L // 2 and L % p == 0):
        return False, "cap p"
    if len(V) != p:
        return False, "cap |V|"
    if not (0 <= c0 < p):
        return False, "cap c_0"
    if a == V[c0]:
        return False, "cap a != V_c0"
    if not (0 <= br <= n * L):
        return False, "cap br"
    if len(Cb) != 4 or any(c < 0 for c in Cb) or sum(Cb) != n * L:
        return False, "cap counts"
    lo, hi = ln_bracket(L)
    if not (p * p * hi <= L):
        return False, "H_max"
    if minimal_period(V) != p:
        return False, "V minimal period"
    defects = [(x, g[x]) for x in range(L) if g[x] != V[x % p]]
    if len(defects) != 1:
        return False, "one defect"
    y, letter = defects[0]
    if letter != a or y % p != c0:
        return False, "defect pin"
    triples = [(V[r:] + V[:r], (c0 - r) % p, a) for r in range(p)]
    if min(triples) != (V, c0, a):
        return False, "canonical pin"
    if frontend_gate:
        if n < 14000 * L * (u + 1 + hi):
            return False, "front-end gate"
    Dhat = frontend(reads)
    if windows(g, 9) != Dhat:
        return False, "spectrum"
    br_p = sum(dlag(read, p) for read in reads)
    if br != br_p:
        return False, "break count"
    if not break_rate_ok(br_p, n, L):
        return False, "break rate"
    if not counts_step(g, reads, Cb, L):
        return False, "letter counts"
    return True, "accept"


def block_I():
    L = 2000
    p = 16
    M = L // p
    V = C16
    g = list(V * M)
    y = 3
    a = "C"
    g[y] = a
    g = "".join(g)
    Vp, defects = profile(g, p)
    ck_eq(Vp, V, "majority is the background")
    ck_eq(len(defects), 1, "one defect")
    c0 = defects[0][0] % p
    reads = [g] * L
    actual = [0] * 4
    for read in reads:
        for ch in read:
            actual[ALPHABET.index(ch)] += 1
    actual = tuple(actual)
    payload = (p, V, c0, a, 2 * L, actual)

    def exact(rs):
        return windows(rs[0], 9)

    ok, why = check_23(g, payload, reads, L, exact, frontend_gate=False)
    ck(not ok and why == "break rate", "break-rate rejection on clean reads")

    # caps and structural rejections (counts always sum to nL so that the
    # later steps are reached)
    full = (L * L, 0, 0, 0)
    ok, why = check_23(g, (p, V, c0, a, 0, full), reads, 1999, exact,
                       frontend_gate=False)
    ck(not ok and why.startswith("cap"), "L < 2000 rejected")
    ok, why = check_23(g, (p, V, c0, a, 0, full), reads[:L - 1], L, exact,
                       frontend_gate=False)
    ck(not ok and why.startswith("cap"), "n < L rejected")
    ok, why = check_23(g[:-1], (p, V, c0, a, 0, full), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why.startswith("cap"), "|g| != L rejected")
    ok, why = check_23(g, (p, V, c0, a, 0, (1, 0, 0, 0)), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why.startswith("cap"), "bad count sum rejected")
    ok, why = check_23(g, (p + 1, V + "A", c0, a, 0, full), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why.startswith("cap"), "p not dividing L rejected")
    ok, why = check_23(g, (p, V, c0, V[c0], 0, full), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why.startswith("cap"), "a == V_c0 rejected")
    ok, why = check_23(g, (25, "A" * 25, 0, "C", 0, full), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why == "H_max", "p = 25 rejected at H_max")
    ok, why = check_23(g, (p, "A" * p, c0, a, 0, full), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why == "V minimal period", "non-minimal V rejected")
    # a rotated representation with its own profile passes the defect pin but
    # is not the canonical triple
    rotated = g[1:] + g[0]
    Vr, dr = profile(rotated, p)
    cr = dr[0][0] % p
    ok, why = check_23(rotated, (p, Vr, cr, a, 0, full), [rotated] * L, L,
                       lambda rs: windows(rs[0], 9), frontend_gate=False)
    ck(not ok and why == "canonical pin", "non-canonical pin rejected")
    # wrong c_0 for g
    ok, why = check_23(g, (p, V, (c0 + 1) % p, a, 0, full), reads, L, exact,
                       frontend_gate=False)
    ck(not ok and why == "defect pin", "wrong c_0 rejected")
    # every one-defect word with p <= H_max passes the structural chain: the
    # next reason is the break rate
    for pp, VV in ((1, "A"), (4, "ACGT"), (16, "AAAAAACAAAAACAAC")):
        if L % pp:
            continue
        if minimal_period(VV) != pp:
            continue
        for yy in (0, L // 2):
            for aa in ALPHABET:
                if aa == VV[yy % pp]:
                    continue
                gg = extend_word(VV, yy, aa, L)
                _, bad = profile(gg, pp)
                ck_eq(len(bad), 1, "structural one defect")
                if bad[0][0] % pp != yy % pp:
                    continue
                cc = yy % pp
                ok, why = check_23(gg, (pp, VV, cc, aa, 2 * L, full),
                                   [gg] * L, L,
                                   lambda rs: windows(rs[0], 9),
                                   frontend_gate=False)
                ck(not ok and why == "break rate",
                   "structural chain accepts p=%d" % pp)
    # the front-end gate rejects at n = L
    ok, why = check_23(g, payload, reads, L, exact, frontend_gate=True)
    ck(not ok and why == "front-end gate", "front-end gate rejects at n = L")

    # spectrum rejection: the [F] pair's wrong candidate with reads of S
    LS = 4000
    S = list("A" * LS)
    for i in range(LS):
        if i % 20 == 19:
            S[i] = "C"
    S[0] = "G"
    S = "".join(S)
    wrong = list("A" * LS)
    for i in range(LS):
        if i % 20 == 19:
            wrong[i] = "C"
    wrong[5] = "G"
    wrong = "".join(wrong)
    Vw, dw = profile(wrong, 20)
    cw = dw[0][0] % 20
    payload_w = (20, Vw, cw, "G", 0, (LS * LS, 0, 0, 0))
    reads_S = [S] * LS
    ok, why = check_23(wrong, payload_w, reads_S, LS,
                       lambda rs: windows(rs[0], 9), frontend_gate=False)
    ck(not ok and why == "spectrum", "spectrum rejection of the [F] candidate")

    # counts step arithmetic in isolation
    n = L
    ck(not counts_step(g, reads, actual, L), "counts centre rejects clean reads")
    balanced = "ACGT" * (L // 4)
    balanced_reads = [balanced] * L
    balanced_counts = tuple(L * balanced.count(letter) for letter in ALPHABET)
    ck(counts_step(balanced, balanced_reads, balanced_counts, L),
       "counts centre accepts at the exact channel image")


# ---------------------------------------------------------------------------
# [J] the imports and the author's verifier
# ---------------------------------------------------------------------------

def run_author_verifier(args):
    proc = subprocess.run([sys.executable, AUTHOR_VERIFIER] + args,
                          capture_output=True, text=True)
    ck(proc.returncode == 0, "author verifier runs %r" % (args,))
    m = re.search(r"OK: (\d+) exact checks passed", proc.stdout)
    ck(m is not None, "author verifier prints its count %r" % (args,))
    return int(m.group(1))


def block_J(long, mutations, pinned, run_verifier=True):
    # the NP1-home definition (x10-np1 Section 2) and H_max
    t = re.sub(r"\s+", " ", open(HERE + "/x10-np1-506.md", encoding="utf-8").read())
    for needle in ["S_x = V_{x mod p}", "V` of minimal", "p | L", "2p <= L",
                   "H_max = sqrt(L / ln L)"]:
        ck(needle in t, "x10-np1 defines %r" % needle)
    # the pe16 constant
    t = re.sub(r"\s+", " ", open(HERE + "/x10-pe16-506.md", encoding="utf-8").read())
    m = re.search(r"C_0 = 5 \* 3\.15 x 10\^11 = 1\.575 x 10\^12", t)
    ck(m is not None, "pe16 Theorem A constant")
    ck("B = L >= 2000" in t, "pe16 Theorem A scope")
    ck("every `S in C_506` with `|S| <= L`" in t, "pe16 Theorem A truths")
    # the folding amplification constant
    t = re.sub(r"\s+", " ", open(HERE + "/near-periodic-align-506.md",
                                encoding="utf-8").read())
    ck("n\\ge N_q(u)=3150L(u+\\ln L)" in t, "folding N_q")
    ck("c_q=3.15\\times10^{11}" in t, "folding c_q")
    # the front-end constant
    t = re.sub(r"\s+", " ", open(HERE + "/linear-time-full-read-decoder-506.md",
                                encoding="utf-8").read())
    ck("14000L(t+\\ln L)" in t, "front-end 14000")
    # the yardstick constant
    t = re.sub(r"\s+", " ", open(HERE + "/composition3-promise-506.md",
                                encoding="utf-8").read())
    ck("10^{-8} L(t+ln L) <= N*(L,L,delta)" in t, "yardstick 10^-8")
    if not run_verifier:
        return
    ck_eq(run_author_verifier([]), pinned["default"], "author default count")
    if long:
        ck_eq(run_author_verifier(["--mutations"]), pinned["default+mutations"],
              "author mutations count")
        ck_eq(run_author_verifier(["--long"]), pinned["long"], "author long count")
        ck_eq(run_author_verifier(["--long", "--mutations"]),
              pinned["long+mutations"], "author long mutations count")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv):
    long_on = "--long" in argv
    mut_on = "--mutations" in argv
    block_A()
    block_B()
    block_C()
    block_D(long_on)
    block_E(long_on)
    block_F()
    pinned = author_pinned_counts()
    note_text = open(NOTE, encoding="utf-8").read()
    gap_text = open(GAPMAP, encoding="utf-8").read()
    statement_checks(note_text, pinned, re.sub(r"\s+", " ", gap_paragraph(gap_text)))
    gap_entry_labels(gap_text)
    block_I()
    block_J(long_on, mut_on, pinned)
    if mut_on:
        block_H(pinned)
    mode = ("long" if long_on else "default") + ("+mutations" if mut_on else "")
    PINNED = {
        "default": 42537,
        "default+mutations": 42601,
        "long": 432527,
        "long+mutations": 432591,
    }
    if mode in PINNED and CHECKS != PINNED[mode]:
        raise AssertionError("FAIL: pinned audit check count for mode %s: got %d want %d"
                             % (mode, CHECKS, PINNED[mode]))
    print("OK: %d exact checks passed (audit mode %s)" % (CHECKS, mode))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
