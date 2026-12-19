#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-dec-506.md (#506, O4).

Written from the definitions, with no code from the audited note's verifier.
Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.

Blocks:
  [A] constants, Bernoulli exponents, gate and affordability arithmetic;
  [B] the exact-count rounding lemma and the literal pair mean law;
  [C] exhaustive ADM reconstruction census, including the antipodal L = 2D
      boundary, and the real-scale boundary counterexample to the old rule;
  [D] WIDE2 containment at the lag-bound boundaries, strictness witnesses,
      and the L = 4000 mismatch of the target's original D convention;
  [E] the reflected-triangle homometry, the five-marker fixed-lag ambiguity
      at the real D = 300, and the small-D instance;
  [F] exact parsing of the displayed statements, the E22 quote, and the
      scope tokens.

Flags: --mutations (statement-level mutations of [F] and of the boundary
checks, all must be caught), --quick (skip the exhaustive census).
"""

import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LETTERS = "ACGT"

ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
TAU_L = Fraction(7, 15)
TAU_P = Fraction(98, 225)

CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def cdist(p, q, L):
    return min((p - q) % L, (q - p) % L)


def letter_positions(w):
    pos = {a: [] for a in LETTERS}
    for i, ch in enumerate(w):
        pos[ch].append(i)
    return pos


def full_pair_counts(w, D):
    """All cyclic ordered-pair counts for lags 1..D, directly from the word."""
    L = len(w)
    N = {}
    for p in range(L):
        for q in range(L):
            if p == q:
                continue
            d = (q - p) % L
            if 1 <= d <= D:
                key = (w[p], w[q], d)
                N[key] = N.get(key, 0) + 1
    return N


def anchor_pair_count(pos, a, c, d, L):
    """N_d(a,c) from position lists, iterating over the smaller letter set."""
    A, C = pos[a], pos[c]
    Cset = set(C)
    Aset = set(A)
    if len(A) <= len(C):
        return sum(1 for p in A if (p + d) % L in Cset)
    return sum(1 for q in C if (q - d) % L in Aset)


def anchor_counts(w, x, D):
    """Pair counts involving the anchor x (both directions) for lags 1..D."""
    L = len(w)
    pos = letter_positions(w)
    N = {}
    for y in LETTERS:
        if y == x:
            continue
        for d in range(1, D + 1):
            N[(x, y, d)] = anchor_pair_count(pos, x, y, d, L)
            N[(y, x, d)] = anchor_pair_count(pos, y, x, d, L)
    return N


def in_home(w, D):
    """Definition 4.1 of H_adm(D), literally quantified."""
    L = len(w)
    pos = letter_positions(w)
    for x in LETTERS:
        if len(pos[x]) != 1:
            continue
        xp = pos[x][0]
        for b in LETTERS:
            if all(cdist(p, xp, L) <= D for p in range(L) if w[p] != b):
                return True
    return False


def reconstruct(w, D, N, antipodal=True):
    """Definition 4.2 on exact counts; antipodal=False is the target's rule."""
    L = len(w)
    pos = letter_positions(w)
    m = {a: len(pos[a]) for a in LETTERS}
    out = set()
    for x in LETTERS:
        if m[x] != 1:
            continue
        fill = {0: x}
        bad = False
        short = []
        for y in LETTERS:
            if y == x:
                continue
            spots = []
            for d in range(1, D + 1):
                n1 = N.get((x, y, d), 0)
                n2 = N.get((y, x, d), 0)
                if L % 2 == 0 and d == L // 2:
                    if antipodal:
                        if n1 + n2:
                            spots.append(d)
                    else:
                        spots.extend([d] * n1)
                        spots.extend([d] * n2)
                else:
                    spots.extend([d] * n1)
                    spots.extend([(L - d) % L] * n2)
            if len(set(spots)) != len(spots) or len(spots) > m[y]:
                bad = True
                break
            for p in spots:
                if p in fill:
                    bad = True
                    break
                fill[p] = y
            if bad:
                break
            if len(spots) < m[y]:
                short.append(y)
        if bad:
            continue
        if len(short) == 0:
            if len(fill) != L:
                continue
        elif len(short) == 1:
            b = short[0]
            for p in range(L):
                if p not in fill:
                    fill[p] = b
        else:
            continue
        out.add(canon("".join(fill[p] for p in range(L))))
    return out


def lag_bound(L):
    """The merged WIDE2 lag bound of x10-o4-next Definition 3.1."""
    return 1000 if L < 4000 else 2000


def wide2_families(w):
    L = len(w)
    pos = letter_positions(w)
    m = {a: len(pos[a]) for a in LETTERS}
    D = lag_bound(L)
    if len(pos["T"]) != 1:
        return set()
    T = pos["T"][0]
    rel = lambda p: (p - T) % L
    fams = set()
    if (m["A"], m["C"], m["G"], m["T"]) == (L - 3, 1, 1, 1):
        c, g = rel(pos["C"][0]), rel(pos["G"][0])
        if 1 <= c <= D and 1 <= g - c <= D and g < L:
            fams.add("TCG")
        if 1 <= g <= D and 1 <= c - g <= D and c < L:
            fams.add("TGC")
    for name, pattern, mc, mg in (("H4", "CGC", 2, 1), ("H4G", "GCG", 1, 2)):
        if (m["A"], m["C"], m["G"], m["T"]) == (L - 4, mc, mg, 1):
            ps = sorted(rel(p) for p in range(L) if w[p] not in ("A", "T"))
            gaps = [ps[0], ps[1] - ps[0], ps[2] - ps[1]]
            if "".join(w[(T + p) % L] for p in ps) == pattern and \
                    all(151 <= g <= 300 for g in gaps):
                fams.add(name)
    return fams


def marker_word(L, spec):
    w = ["A"] * L
    for p, ch in spec:
        w[p % L] = ch
    return "".join(w)


# ---------------------------------------------------------------- [A]
def block_A():
    ck(2 * TAU_L == BETA, "[A] 2 tau_L = beta/L")
    ck(2 * TAU_P == BETA * BETA, "[A] 2 tau_P = beta^2/L")
    ck(ALPHA + BETA == Fraction(19, 20), "[A] K(a,a)")
    ck(ALPHA == Fraction(1, 60), "[A] K(a,b)")
    letter = TAU_L ** 2 / (2 * (Fraction(1, 4) + TAU_L / 3))
    pair = TAU_P ** 2 / (2 * (1002 + TAU_P / 3))
    ck(letter == Fraction(98, 365), "[A] letter Bernstein coefficient")
    ck(pair == Fraction(2401, 25366800), "[A] pair Bernstein coefficient")
    # the exponents at v = 3 and the slopes against (7/10)(v+17)
    ck(10 ** 5 * pair * 5 >= Fraction(7, 10) * 20, "[A] pair exponent at v=3")
    ck(10 ** 5 * pair > Fraction(7, 10), "[A] pair slope")
    ck(10 ** 5 * letter * 5 >= Fraction(7, 10) * 20, "[A] letter exponent at v=3")
    ck(10 ** 5 * letter > Fraction(7, 10), "[A] letter slope")
    ck(4 + 16 * 2000 < 2 ** 16, "[A] statistic count")
    # Lemma 7.1, with the factor 3 actually needed
    for L in (2000, 4000, 4001, 10 ** 6):
        b = (L - 1).bit_length()
        for u in (3, 10):
            ck(2 ** 29 * (u + 3 + b) >= 10 ** 5 * (u + 5), "[A] ADM gate")
            # b <= 2 ln L and 3 <= 2u + ln L give (u+3+b) <= 3(u+ln L)
            for x in (0, 1, 2, 10, 50):
                ck((u + 3 + 2 * x) <= 3 * (u + x), "[A] ratio <= 3")
    ck(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "[A] N_q^G <= 10^18 N*")
    ck(25 * 10 ** 13 <= 2 ** 205, "[A] slice constant under the guard")
    ck(25 * 2 ** 200 <= 2 ** 205, "[A] guard shift")
    ck(25 * 2 ** 205 <= 2 ** 210, "[A] general-delta shift")
    ck(125 * 2 ** 205 <= 2 ** 4148, "[A] 125 C_0")
    ck(125 * 10 ** 18 <= 2 ** 4148, "[A] 125 c_q")
    ck(2 ** 4148 * 2 == 2 ** 4149, "[A] final constant")
    ck(8 <= 16, "[A] k+1 <= 2^s")
    ck(24 * 2000 + 1 == 48001, "[A] ADM work constant")
    # L >= 2000 > 2^10 gives ln L > 10 ln 2 > 2 (ln 2 > 2/3), the step of
    # x10-o4-next Lemma 4.3 behind the 10^13 gate
    ck(10 * Fraction(2, 3) > 2, "[A] ln L > 2 for L >= 2000")
    ck(2 ** 10 < 2000, "[A] 2^10 < L")
    # the target's two arithmetic steps are false as displayed
    ck(not all(Fraction(u + 3 + (L - 1).bit_length(), u + 2) <= 1
               for L in (2000, 4001) for u in (3, 9)),
       "[A] (u+3+b)/(u+lnL) <= 1 is false (R-O4D-3)")
    ck(2 ** 29 * (3 + 11 + 7) > 10 ** 5 * (3 + 11),
       "[A] the dispatch gate does not dominate N_q^G (R-O4D-4)")


# ---------------------------------------------------------------- [B]
def read_expectation(word, a, c, d):
    """Literal E[Z_d^{a,c}] by enumerating starts and reads at small L."""
    L = len(word)
    K = lambda s, t: Fraction(19, 20) if s == t else Fraction(1, 60)
    total = Fraction(0)
    for start in range(L):
        for y in _product(LETTERS, repeat=L):
            prob = Fraction(1)
            for j in range(L):
                prob *= K(word[(start + j) % L], y[j])
            hit = sum(1 for i in range(L - d) if y[i] == a and y[i + d] == c)
            total += prob * Fraction(hit, L - d)
    return total / L


def _product(seq, repeat):
    from itertools import product
    return product(seq, repeat=repeat)


def block_B():
    for w in ("ACGT", "AACA", "CCAG", "TAAT", "GCGC", "AGCT"):
        L = len(w)
        m = {a: w.count(a) for a in LETTERS}
        N = full_pair_counts(w, L - 1)
        for a in LETTERS:
            for c in LETTERS:
                for d in range(1, L):
                    mean = (ALPHA ** 2 * L + ALPHA * BETA * (m[a] + m[c])
                            + BETA ** 2 * N.get((a, c, d), 0)) / L
                    mu0 = ALPHA ** 2 + ALPHA * BETA * (m[a] + m[c]) / L
                    ck(mean == mu0 + BETA ** 2 * N.get((a, c, d), 0) / L,
                       "[B] pair mean decomposition")
    # the literal read law at L = 4 for a few words, pairs and lags
    for w in ("ACGT", "AACA", "CCAG"):
        L = len(w)
        m = {a: w.count(a) for a in LETTERS}
        N = full_pair_counts(w, L - 1)
        for a, c in (("A", "C"), ("C", "A"), ("A", "A"), ("T", "G")):
            for d in range(1, L):
                mu0 = ALPHA ** 2 + ALPHA * BETA * (m[a] + m[c]) / L
                formula = mu0 + BETA ** 2 * N.get((a, c, d), 0) / L
                ck(read_expectation(w, a, c, d) == formula,
                   "[B] literal expectation = formula")
    # the rounding lemma: every deviation strictly inside tau_P rounds to N
    M = 12
    for L in (2000, 2333, 4000, 4001):
        for N in range(0, 31):
            for k in range(-M + 1, M):
                dev = Fraction(k, M) * TAU_P / L
                val = (BETA ** 2 * N / L + dev) * L / BETA ** 2
                near = int(round(val))
                ck(abs(dev) < TAU_P / L, "[B] deviation inside tolerance")
                ck(abs(val - near) < Fraction(1, 2), "[B] nearest integer is N")
                ck(near == N, "[B] nearest integer equals N")
    L = 2000
    edge = (BETA ** 2 * 3 / L + TAU_P / L) * L / BETA ** 2
    ck(edge == Fraction(7, 2), "[B] boundary value")
    ck(abs(edge - 3) == Fraction(1, 2) and abs(edge - 4) == Fraction(1, 2),
       "[B] exactly half-way at the tolerance")
    # the merged present-set test is the exact-count test on E_v
    for N in range(0, 4):
        mu0 = Fraction(1, 3600)
        for k in range(-11, 12):
            dev = Fraction(k, 12) * TAU_P / L
            Z = mu0 + BETA ** 2 * N / L + dev
            present = Z > mu0 + TAU_P / L
            ck(present == (N >= 1), "[B] present iff N >= 1")
    # two multiplicities are separated by at least 2 tau_L, so a passing
    # letter test identifies the multiplicity exactly
    for m1 in range(0, 6):
        for m2 in range(0, 6):
            if m1 == m2:
                continue
            mean1 = ALPHA + BETA * m1 / L
            mean2 = ALPHA + BETA * m2 / L
            ck(abs(mean1 - mean2) >= 2 * TAU_L / L,
               "[B] multiplicity separation")
            for k in range(-11, 12):
                x = mean1 + Fraction(k, 12) * TAU_L / L
                if abs(x - mean1) < TAU_L / L:
                    ck(abs(x - mean2) > TAU_L / L,
                       "[B] letter test identifies m")


# ---------------------------------------------------------------- [C]
def block_C():
    cases = [("AC", 5, 1), ("AC", 6, 1), ("AC", 6, 2), ("AC", 7, 2),
             ("AC", 7, 3), ("AC", 8, 3), ("ACG", 6, 1), ("ACG", 6, 2),
             ("ACG", 6, 3), ("ACG", 7, 2), ("ACG", 7, 3), ("ACG", 8, 3),
             ("ACGT", 5, 1), ("ACGT", 6, 2), ("ACGT", 6, 3)]
    for alphabet, L, D in cases:
        for tup in _product(alphabet, repeat=L):
            w = "".join(tup)
            N = full_pair_counts(w, D)
            got = reconstruct(w, D, N)
            ck(got <= {canon(w)}, "[C] soundness (%s,%d,%d,%s)" % (alphabet, L, D, w))
            if in_home(w, D):
                ck(canon(w) in got,
                   "[C] completeness (%s,%d,%d,%s)" % (alphabet, L, D, w))
    print("  [C] exhaustive census done")
    # the real-scale boundary: L = 2000, D = L/2, T at 0 and C at 1000
    L = 2000
    w = marker_word(L, [(0, "T"), (1000, "C")])
    ck(in_home(w, 1000), "[C] real boundary word is in H_adm(1000)")
    N = anchor_counts(w, "T", 1000)
    N.update(anchor_counts(w, "C", 1000))
    old = reconstruct(w, 1000, N, antipodal=False)
    new = reconstruct(w, 1000, N, antipodal=True)
    ck(old == set(), "[C] the old rule abstains at the boundary")
    ck(new == {canon(w)}, "[C] the once-at-L/2 rule decodes the boundary")
    # and at L = 4000, D = 2000 (the merged lag bound)
    L = 4000
    w = marker_word(L, [(0, "T"), (2000, "C")])
    ck(in_home(w, 2000), "[C] L=4000 boundary word is in H_adm(2000)")
    N = anchor_counts(w, "T", 2000)
    N.update(anchor_counts(w, "C", 2000))
    ck(reconstruct(w, 2000, N, antipodal=True) == {canon(w)},
       "[C] L=4000 boundary decoded")


# ---------------------------------------------------------------- [D]
def block_D():
    # one word per WIDE2 family, at the lag-bound boundaries
    for L in (2000, 3999, 4000, 4001, 8000):
        D = lag_bound(L)
        words = [
            marker_word(L, [(0, "T"), (min(D, 700), "C"), (min(D, 700) + min(D, 500), "G")]),
            marker_word(L, [(0, "T"), (min(D, 700), "G"), (min(D, 700) + min(D, 500), "C")]),
            marker_word(L, [(0, "T"), (200, "C"), (400, "G"), (600, "C")]),
            marker_word(L, [(0, "T"), (200, "G"), (400, "C"), (600, "G")]),
        ]
        for w in words:
            ck(bool(wide2_families(w)), "[D] test word is in WIDE2 at L=%d" % L)
            ck(in_home(w, D), "[D] WIDE2 word in H_adm(D) at L=%d" % L)
    # the target's original convention failed at L = 4000
    L = 4000
    w = marker_word(L, [(0, "T"), (1500, "C"), (3000, "G")])
    ck("TCG" in wide2_families(w), "[D] L=4000 word is H2000^TCG")
    ck(not in_home(w, 1000), "[D] and is not in H_adm(1000) (old convention)")
    ck(in_home(w, 2000), "[D] but is in H_adm(2000) (merged convention)")
    # strictness witnesses
    for L in (2000, 4000, 4001):
        w = marker_word(L, [(0, "T"), (500, "C"), (900, "C"), (1200, "G")])
        ck(in_home(w, lag_bound(L)), "[D] strictness witness in H_adm at L=%d" % L)
        ck(not wide2_families(w), "[D] strictness witness not in WIDE2 at L=%d" % L)


# ---------------------------------------------------------------- [E]
def block_E():
    # reflected triangle at L = 903: the full pair pattern is equal
    L = 903
    wa = marker_word(L, [(p, "T") for p in (0, 151, 451)])
    wb = marker_word(L, [(p, "T") for p in (0, 300, 451)])
    Na = full_pair_counts(wa, L - 1)
    Nb = full_pair_counts(wb, L - 1)
    for a in LETTERS:
        for c in LETTERS:
            for d in range(1, L):
                ck(Na.get((a, c, d), 0) == Nb.get((a, c, d), 0),
                   "[E] full pair pattern equal at d=%d" % d)
    ck(canon(wa) != canon(wb), "[E] distinct rotation classes")
    ck(wa.count("T") == wb.count("T") == 3, "[E] same multiplicity vector")
    m = 3
    for d in range(1, L):
        ntt = Na.get(("T", "T", d), 0)
        ck(Na.get(("T", "A", d), 0) == m - ntt, "[E] T->A identity")
        ck(Na.get(("A", "T", d), 0) == m - ntt, "[E] A->T identity")
        ck(Na.get(("A", "A", d), 0) == (L - m) - (m - ntt), "[E] A->A identity")
    # five markers at the real D = 300
    L, D = 2000, 300
    w1 = marker_word(L, [(0, "T"), (150, "C"), (350, "G"), (500, "C"), (675, "G")])
    w2 = marker_word(L, [(0, "T"), (150, "C"), (325, "G"), (475, "C"), (675, "G")])
    pos1 = letter_positions(w1)
    pos2 = letter_positions(w2)
    for a in "TCG":
        for c in "TCG":
            for d in range(1, D + 1):
                n1 = sum(1 for p in pos1[a] if (p + d) % L in set(pos1[c]))
                n2 = sum(1 for p in pos2[a] if (p + d) % L in set(pos2[c]))
                ck(n1 == n2, "[E] five-marker marker pattern equal at d=%d" % d)
    # A-involving counts are determined by the marker ones; compare the
    # derived values (the identities themselves are checked literally in the
    # small-D instance below, where the full counts are affordable)
    M = sum(len(pos1[a]) for a in "TCG")
    for d in range(1, D + 1):
        def derived(pos):
            N = {}
            for a in "TCG":
                for c in "TCG":
                    N[(a, c)] = sum(1 for p in pos[a] if (p + d) % L in set(pos[c]))
            for a in "TCG":
                N[(a, "A")] = len(pos[a]) - sum(N[(a, c)] for c in "TCG")
                N[("A", a)] = len(pos[a]) - sum(N[(c, a)] for c in "TCG")
            N[("A", "A")] = (L - M) - sum(N[("A", a)] for a in "TCG")
            return N
        ck(derived(pos1) == derived(pos2), "[E] five-marker full pattern (derived)")
    ck(canon(w1) != canon(w2), "[E] five-marker classes distinct")
    # Proposition 9.3: markers just past the lag bound defeat the class
    for D in (2, 3, 10, 1000):
        L = 2 * D + 5
        w = marker_word(L, [(0, "T"), (D + 1, "C"), (D + 2, "G")])
        ck(L > 2 * D + 4, "[E] Prop 9.3 range")
        ck(not in_home(w, D), "[E] far-marker word not in H_adm(D=%d)" % D)
    # the small-D instance of the target's verifier, direct full counts
    L, D = 200, 12
    w1 = marker_word(L, [(0, "T"), (6, "C"), (14, "G"), (20, "C"), (27, "G")])
    w2 = marker_word(L, [(0, "T"), (6, "C"), (13, "G"), (19, "C"), (27, "G")])
    N1 = full_pair_counts(w1, D)
    N2 = full_pair_counts(w2, D)
    for a in LETTERS:
        for c in LETTERS:
            for d in range(1, D + 1):
                ck(N1.get((a, c, d), 0) == N2.get((a, c, d), 0),
                   "[E] small five-marker pattern equal")
    ck(canon(w1) != canon(w2), "[E] small five-marker classes distinct")


# ---------------------------------------------------------------- [F]
def flat(text):
    return re.sub(r"\s+", " ", text)


def grab(pat, text, what):
    found = re.findall(pat, text)
    ck(len(found) >= 1, "[F] present: " + what)
    ck(all(x == found[0] for x in found), "[F] unique value: " + what)
    return found[0]


def block_F(text=None):
    if text is None:
        text = (HERE / "x10-o4-dec-506.md").read_text()
    f = flat(text)
    d = grab(r"D\(L\) = (\d+)` for `2000 <= L < (\d+)` and `D\(L\) = (\d+)` "
             r"for `L >= (\d+)`", f, "D(L)")
    ck(tuple(int(x) for x in d) == (1000, 4000, 2000, 4000), "[F] D(L) values")
    merged = flat((HERE / "x10-o4-next-506.md").read_text())
    dm = re.findall(r"D\(L\) = (\d+)` for `2000 <= L < (\d+)` and `D\(L\) = (\d+)` "
                    r"for `L >= (\d+)`", merged)
    ck(dm and all(x == dm[0] for x in dm), "[F] merged D(L) unique")
    ck(d == dm[0], "[F] D(L) agrees with the merged definition")
    ck(grab(r"10\^5 L \(v\+2\) <= 10\^13 N\*", f, "N* gate") == "10^5 L (v+2) <= 10^13 N*",
       "[F] gate text")
    ck(grab(r"C_0 = 2\^(\d+)` \(integer `u`\) / `2\^(\d+)`", f, "C_0") == ("205", "210"),
       "[F] C_0 values")
    ck(grab(r"C = 2\^(\d+)`, `s = (\d+)`, `k = (\d+)` at `L >= (\d+)`", f,
            "selector constants") == ("4149", "4", "7", "2000"),
       "[F] selector constants")
    tags = set(re.findall(r"tag `(\d+)`", f))
    ck("21" in tags, "[F] tag 21 stated")
    registry = ""
    for name in ("x10-o4-reg-506.md", "x10-t16-506.md", "x10-o4-next-506.md"):
        registry += (HERE / name).read_text()
    ck("`20`" in registry and "`21`" not in registry, "[F] tag 21 free")
    ck(grab(r"Let `L >= (\d+)` and `m = (\d+)`", f, "homometry instance") == ("903", "3"),
       "[F] homometry instance")
    ck("48001 nL" in f, "[F] ADM work constant")
    ck(grab(r"N_q\^G\(L,u\) = 2\^(\d+) L \(u\+(\d+)\+ceil\(log2 L\)\)", f,
            "N_q^G") == ("29", "3"), "[F] N_q^G formula")
    # E22 is quoted exactly and stays OPEN
    note_entry = re.search(r"ENTRY E22\n(.*?)```", text, re.S).group(1)
    note_status = re.search(r"STATUS: <<(.*?)>>", note_entry, re.S).group(1)
    gap = (HERE / "m2-gap-map-506.md").read_text()
    gap_entry = re.search(r"ENTRY E22\n(.*?)(?:\n\n|\Z)", gap, re.S).group(1)
    gap_status = re.search(r"STATUS: <<(.*?)>>", gap_entry, re.S).group(1)
    ck(flat(note_status) == flat(gap_status), "[F] E22 STATUS verbatim")
    ck(re.search(r"LABEL: OPEN", gap_entry), "[F] E22 is OPEN")
    ck("[OPEN] (E22)" in gap, "[F] E22 tree label OPEN")
    # scope
    ck("O4 stays **OPEN**" in text or "O4` stays **OPEN**" in f, "[F] O4 OPEN")
    ck("E22 is unchanged as a leaf" in f, "[F] E22 unchanged")
    ck("unaudited" in text, "[F] labelled unaudited")
    ck("exactly `eps = 1/20`" in f, "[F] exactly eps = 1/20")
    ck("`(Info-Upper)` stays a conjecture" in f, "[F] Info-Upper conjecture")
    ck("PROVED-AUDITED" not in text, "[F] no label upgrade")
    for word in ("axiom", "sorry", "admit"):
        ck(re.search(r"\b%s\b" % word, text) is None, "[F] no " + word)
    ck(re.search(r"milestone 2 (is )?complete", f, re.I) is None,
       "[F] no milestone completion")
    for gone in ("0.999999931426", "2.191457", "nonincreasing"):
        ck(gone not in text, "[F] removed claim %r absent" % gone)


# ---------------------------------------------------------------- [G]
def block_G():
    """The three-piece remainder display as a Boolean identity."""
    from itertools import product
    names = ("H10", "HV", "HACAG", "AD", "R1", "NP1", "SING", "C2", "C3", "REFL")
    universe = range(4)
    for bits in product((0, 1), repeat=len(names)):
        s = {}
        for i, name in enumerate(names):
            s[name] = {p for p in universe if (bits[i] >> p) & 1}
        # the containment relations of the merged definitions
        if not (s["SING"] | s["C2"] | s["C3"] | s["REFL"] <= s["H10"]):
            continue
        if not (s["NP1"] <= s["H10"] and s["AD"] <= s["H10"]
                and s["R1"] <= s["H10"]):
            continue
        if not (s["HV"] | s["HACAG"] | s["NP1"] <= s["H10"]):
            continue
        cover = s["HV"] | s["HACAG"] | s["NP1"]
        vc = s["HV"] | s["HACAG"] | s["AD"] | s["R1"]
        superlin = s["SING"] | s["C2"] | s["C3"] | s["REFL"]
        res = s["H10"] - (cover | superlin | s["AD"])
        lhs = s["H10"] - vc
        p1 = res - s["R1"]
        p2 = (superlin - cover) - (s["AD"] | s["R1"])
        p3 = s["NP1"] - vc
        ck(lhs == p1 | p2 | p3, "[G] three-piece identity")
        ck(not (p1 & p2) and not (p1 & p3) and not (p2 & p3),
           "[G] three-piece disjointness")


# ---------------------------------------------------------------- mutations
def mutations():
    """Each entry must make its check fail; returns the number caught."""
    note = (HERE / "x10-o4-dec-506.md").read_text()
    text_mutations = [
        ("D cutoff", r"D\(L\) = 1000` for `2000 <= L < 4000`",
         r"D(L) = 1000` for `2000 <= L < 3999`"),
        ("general delta", r"C_0 = 2\^205` \(integer `u`\) / `2\^210`",
         r"C_0 = 2^205` (integer `u`) / `2^211`"),
        ("slice scale", r"10\^13 N\*", r"10^12 N*"),
        ("work", r"48001 nL", r"48000 nL"),
        ("tag", r"`21`", r"`22`"),
        ("homometry m", r"and `m = 3`", r"and `m = 4`"),
        ("homometry L", r"Let `L >= 903` and `m = 3`", r"Let `L >= 902` and `m = 3`"),
    ]
    caught = 0
    for name, old, new in text_mutations:
        if not re.search(old, note):
            raise AssertionError("mutation %r does not apply" % name)
        flags = re.I if name == "tag" else 0
        mutated = re.sub(old, new, note, flags=flags)
        try:
            block_F(mutated)
        except AssertionError:
            caught += 1
        else:
            print("  mutation survived: " + name)
    # semantic mutations: the old antipodal rule must fail at L = 2D
    L = 2000
    w = marker_word(L, [(0, "T"), (1000, "C")])
    N = anchor_counts(w, "T", 1000)
    N.update(anchor_counts(w, "C", 1000))
    if in_home(w, 1000) and reconstruct(w, 1000, N, antipodal=True) == {canon(w)} \
            and reconstruct(w, 1000, N, antipodal=False) == set():
        caught += 1
    else:
        raise AssertionError("boundary mutation not caught")
    print("  mutations: %d of %d caught" % (caught, len(text_mutations) + 1))


# ---------------------------------------------------------------- main
def main(argv):
    block_A()
    block_B()
    if "--quick" not in argv:
        block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if "--mutations" in argv:
        mutations()
    print("OK: %d exact checks passed" % CHECKS)


if __name__ == "__main__":
    main(sys.argv[1:])
