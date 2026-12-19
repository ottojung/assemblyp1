#!/usr/bin/env python3
"""Independent audit verifier for docs/research/r2-pos-506.md (#506 milestone 2, O2).

This file was written by the auditor.  It imports nothing from the audited
verifier ``verify_506_r2_pos.py`` and shares no code with it: every
computation below is a separate implementation from the definitions in the
audited note (plus the standard library).  It uses exact integers and
``Fraction`` throughout; no floating point enters any decision, and there is
no randomness.

Blocks
  1  the pair at L = 400: shared profiles, non-rotation, primitivity,
     dmin = 2 by an independent collision method
  2  the signed mixture and TV = 49/22500, validated by brute force at
     small L, and the ceiling arithmetic of the 3 N* comparison
  3  the Eulerian circulation structure: an independent reconstruction of
     the bipartite graph, the forced matching, the six completions, their
     cycle species and the two single-cycle words
  4  the likelihood identity at small instances, by direct enumeration
  5  the exact frontier 190/333/485: certified rational logarithm brackets
  6  exact parsing of the values displayed in the audited note
  7  the audited verifier as a black box: rerun and real mutations,
     including statement-level ones, with a peak-rss bound

Usage: python3 verify_506_r2_pos_audit.py [--slow]

``--slow`` additionally runs the exhaustive dmin cross-check at L = 400 by
all-pairs comparison (default runtime is kept well below 20 minutes).
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TARGET_SCRIPT = HERE / "verify_506_r2_pos.py"
TARGET_NOTE = HERE / "r2-pos-506.md"

CHECKS = 0
BLOCKS = Counter()


def check(condition, name, block=0):
    global CHECKS
    if not condition:
        raise AssertionError("FAILED (block %d): %s" % (block, name))
    CHECKS += 1
    BLOCKS[block] += 1


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


# ---------------------------------------------------------------------------
# data: the explicit pair of r2-mass-506.md Theorem 4.2 (same instance, not
# code: the 398-mer is copied verbatim as the note's verifier carries it)
# ---------------------------------------------------------------------------

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)

L_MAIN = 400
S_MAIN, T_MAIN = (V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA",
                  V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA")


def circular(w, k):
    """The k-windows of a circular word w, in start order."""
    n = len(w)
    ww = w + w
    return [ww[i:i + k] for i in range(n)]


def is_rotation_of(w, x):
    """True iff w is a rotation of x (both circular words of equal length)."""
    if len(w) != len(x):
        return False
    if not w:
        return True
    # w is a rotation of x iff w occurs in x + x at a position in [0, len(x))
    xx = x + x
    start = xx.find(w)
    return 0 <= start < len(x)


# ---------------------------------------------------------------------------
# Block 1: the pair
# ---------------------------------------------------------------------------

def block_pair():
    block = 1
    v, L, h = V_BLOCK, L_MAIN, len(S_MAIN)
    check(len(v) == L - 2, "|v| = L-2", block)
    check(h == 3 * L and len(T_MAIN) == h, "h = 3L", block)

    prof_s = Counter(circular(S_MAIN, L - 1))
    prof_t = Counter(circular(T_MAIN, L - 1))
    check(prof_s == prof_t, "(L-1)-profiles equal", block)
    check(len(prof_s) == h and set(prof_s.values()) == {1},
          "every (L-1)-mer exactly once", block)

    # all k-mer profiles for k <= L-1 (direct, not via the tower)
    for k in range(1, L):
        check(Counter(circular(S_MAIN, k)) == Counter(circular(T_MAIN, k)),
              "k-mer profiles equal at k=%d" % k, block)

    spec_s = Counter(circular(S_MAIN, L))
    spec_t = Counter(circular(T_MAIN, L))
    diff = spec_s - spec_t
    neg = spec_t - spec_s
    check(sum(diff.values()) == 3 and sum(neg.values()) == 3,
          "L-spectra differ in exactly three positive and three negative windows",
          block)
    check(set(diff.values()) == {1} and set(neg.values()) == {1},
          "differing windows have multiplicity one", block)
    check(len(set(diff) | set(neg)) == 6, "six distinct differing windows", block)
    check(all(w[1:-1] == v for w in list(diff) + list(neg)),
          "every differing window is (letter) v (letter)", block)
    check(not is_rotation_of(S_MAIN, T_MAIN), "S is not a rotation of T", block)

    check(h * h * 3136 ** L < L * L * 3307 ** L, "h^2 < L^2 V^L", block)
    check(6 * L <= 5 * h, "6L <= 5h", block)
    for w in (S_MAIN, T_MAIN):
        check((w + w).find(w, 1) == len(w), "primitive", block)

    # exact dmin by an independent method: no pair of distinct windows can be
    # at Hamming distance 1, because such a pair shares a (L-1)-substring with
    # a different omitted letter.  For each omitted position, index the windows.
    def no_distance_one(word):
        wins = circular(word, L)
        assert len(set(wins)) == len(wins)
        for p in range(L):
            table = defaultdict(set)
            for w in wins:
                table[w[:p] + w[p + 1:]].add(w[p])
            if any(len(letters) > 1 for letters in table.values()):
                return False
        return True

    check(no_distance_one(S_MAIN), "no two windows at Hamming distance 1 (S)", block)
    check(no_distance_one(T_MAIN), "no two windows at Hamming distance 1 (T)", block)
    check(len(set(circular(S_MAIN, L))) == h, "all L-windows distinct", block)
    # a distance-2 witness: the windows i and i+L differ in exactly the two
    # connector letters, for every i
    wins = circular(S_MAIN, L)
    witness = all(sum(a != b for a, b in zip(wins[i], wins[i + L])) == 2
                  for i in range(L))
    check(witness, "windows i and i+L differ in exactly 2 letters", block)
    check(1 < 127, "dmin = 2 < 8L/25 - 1 (so S in R2_open's tier A)", block)

    # non-vacuity of the profile checks: a one-letter change must break them
    pos = 2 * (L - 2) + 2 + 7      # inside the third v copy
    c = "A" if S_MAIN[pos] != "A" else "C"
    s_mut = S_MAIN[:pos] + c + S_MAIN[pos + 1:]
    check(Counter(circular(s_mut, L - 1)) != prof_t,
          "control: a one-letter change breaks the (L-1)-profile equality", block)


# ---------------------------------------------------------------------------
# Block 2: the signed mixture, TV, and the 3 N* arithmetic
# ---------------------------------------------------------------------------

def signed_R(S, T, L):
    diff = Counter(circular(S, L)) - Counter(circular(T, L))
    neg = Counter(circular(T, L)) - Counter(circular(S, L))
    six = [(w, 1) for w in diff] + [(w, -1) for w in neg]
    letters = "ACGT"
    K = lambda a, b: Fraction(19, 20) if a == b else Fraction(1, 60)
    R = {x: {y: Fraction(0) for y in letters} for x in letters}
    for w, eps in six:
        for x in letters:
            for y in letters:
                R[x][y] += eps * K(w[0], x) * K(w[-1], y)
    return R, six


def q_direct(word, y):
    """One-read law q_word(y) = (1/h) sum_x prod_i K(word_{x+i}, y_i)."""
    h = len(word)
    total = Fraction(0)
    for x in range(h):
        term = Fraction(1)
        for i, ch in enumerate(y):
            a = word[(x + i) % h]
            term *= Fraction(19, 20) if a == ch else Fraction(1, 60)
        total += term
    return total / h


def q_integer(word, y):
    """h * 60^L * q_word(y) = sum_x 57^{#matches}: an exact integer form."""
    h = len(word)
    total = 0
    for x in range(h):
        m = sum(1 for i, ch in enumerate(y) if word[(x + i) % h] == ch)
        total += 57 ** m
    return total


def block_tv_and_arithmetic():
    block = 2
    L, h = L_MAIN, len(S_MAIN)
    R, six = signed_R(S_MAIN, T_MAIN, L_MAIN)
    letters = "ACGT"
    entries = [(x, y, R[x][y]) for x in letters for y in letters if R[x][y] != 0]
    check(len(entries) == 6, "R has six nonzero entries", block)
    check(all(abs(val) == Fraction(196, 225) for _, _, val in entries),
          "all R entries are +-196/225", block)
    norm1 = sum(abs(val) for _, _, val in entries)
    check(norm1 == Fraction(392, 75), "||R||_1 = 392/75", block)
    TV = norm1 / (2 * h)
    check(TV == Fraction(49, 22500), "TV = 49/22500", block)
    check(TV == Fraction(196, 225 * L), "TV = 196/(225L)", block)

    # brute-force validation of the mixture identity at small L, on two
    # different v (one with all distinct letters, one with a repeat)
    for L0, v0 in ((6, "ACGT"), (6, "AACC"), (5, "ACG")):
        S0 = v0 + "AC" + v0 + "GT" + v0 + "CA"
        T0 = v0 + "GT" + v0 + "AC" + v0 + "CA"
        h0 = len(S0)
        R0, _ = signed_R(S0, T0, L0)
        tv0 = Fraction(0)
        for y in map("".join, itertools.product("ACGT", repeat=L0)):
            qs, qt = q_direct(S0, y), q_direct(T0, y)
            tv0 += abs(qs - qt)
            # q_S - q_T = (1/h) R(y_0, y_{L-1}) P_v(y_1..y_{L-2})
            pv = Fraction(1)
            for i in range(1, L0 - 1):
                pv *= (Fraction(19, 20) if v0[i - 1] == y[i] else Fraction(1, 60))
            check(qs - qt == R0[y[0]][y[-1]] * pv / h0,
                  "mixture identity at L=%d, v=%s, y=%s" % (L0, v0, y), block)
        check(tv0 / 2 == sum(abs(R0[x][y]) for x in "ACGT" for y in "ACGT") / (2 * h0),
              "brute-force TV = ||R||_1/(2h) at L=%d, v=%s" % (L0, v0), block)

    # ceiling arithmetic of Theorem 3.1: n_u = ceil(2u ln2 / TV^2)
    ln2_hi = Fraction(7, 10)                    # elementary: ln 2 <= 7/10
    x_coeff = 2 * ln2_hi / TV ** 2              # upper bound on 2 ln2 / TV^2
    c_b = Fraction(1, 52500)
    c_coeff = 3 * c_b * h ** 4 / L              # 3 c_B h^4 / L
    check(c_coeff == Fraction(2073600, 7), "3 c_B h^4/L = 2073600/7", block)
    check(x_coeff == Fraction(3543750000, 12005),
          "2 (7/10) / TV^2 = 3543750000/12005", block)
    check(x_coeff < c_coeff, "3543750000/12005 < 2073600/7", block)
    # ceil(x u) <= x u + 1 < c u for every u >= 3 once 3 (c - x) > 1
    check(3 * (c_coeff - x_coeff) > 1,
          "margin: 3 (3 c_B h^4/L - x_coeff) > 1, so the ceiling is harmless", block)
    for u in range(3, 65):
        n_u = ceil_frac(x_coeff * u)
        check(Fraction(n_u) < c_coeff * u,
              "ceil(x u) < 3 N*_lower at u=%d" % u, block)


# ---------------------------------------------------------------------------
# Block 3: the Eulerian structure
# ---------------------------------------------------------------------------

def cycle_decomposition(succ):
    seen, cycles = set(), []
    for start in succ:
        if start in seen:
            continue
        cyc, x = [], start
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = succ[x]
        cycles.append(cyc)
    return cycles


def block_eulerian():
    block = 3
    L, h = L_MAIN, len(S_MAIN)
    verts_s = set(circular(S_MAIN, L - 1))
    verts_t = set(circular(T_MAIN, L - 1))
    check(len(verts_s) == h, "1200 distinct (L-1)-mers in S", block)
    check(verts_s == verts_t, "(L-1)-supports of S and T coincide", block)
    verts = verts_s

    prof2 = Counter(circular(S_MAIN, L - 2))
    check(prof2 == Counter(circular(T_MAIN, L - 2)), "(L-2)-profiles equal", block)
    check(len(prof2) == h - 2, "1198 distinct (L-2)-mers", block)
    check(prof2[V_BLOCK] == 3, "v has multiplicity 3", block)
    check(set(prof2.values()) == {1, 3}, "all other (L-2)-mers once", block)

    # independent adjacency: group vertices by prefix and by suffix
    by_prefix, by_suffix = defaultdict(list), defaultdict(list)
    for y in verts:
        by_prefix[y[:-1]].append(y)
        by_suffix[y[1:]].append(y)
    out_deg = {x: len(by_prefix[x[1:]]) for x in verts}
    in_deg = {x: len(by_suffix[x[:-1]]) for x in verts}
    check(Counter(out_deg.values()) == {1: h - 3, 3: 3},
          "out-degrees: three vertices of degree 3", block)
    check(Counter(in_deg.values()) == {1: h - 3, 3: 3},
          "in-degrees: three vertices of degree 3", block)
    edges = sum(out_deg.values())
    check(edges == h + 6, "E = sum outdeg = 1206 = h + 6", block)
    check(sum(c * c for c in prof2.values()) == edges,
          "E = sum_z c_z^2 at this instance (distinct extensions)", block)
    check(Counter(prof2.values()) == {1: h - 3, 3: 1},
          "(L-2) multiplicities are one 3 and 1197 ones", block)

    special_left = sorted(x for x in verts if out_deg[x] == 3)
    special_right = sorted(y for y in verts if in_deg[y] == 3)
    check(len(special_left) == 3, "three special left vertices", block)
    check(len(special_right) == 3, "three special right vertices", block)
    check(all(x[1:] == V_BLOCK for x in special_left),
          "special left = the v-suffixes", block)
    check(all(y[:-1] == V_BLOCK for y in special_right),
          "special right = the v-prefixes", block)
    check(len({x for x in verts if x[1:] == V_BLOCK}) == 3
          and len({y for y in verts if y[:-1] == V_BLOCK}) == 3,
          "exactly three v-suffixes and three v-prefixes in V", block)

    forced = {}
    for x in verts:
        if out_deg[x] == 1:
            forced[x] = by_prefix[x[1:]][0]
    check(len(set(forced.values())) == len(forced),
          "forced images are distinct", block)
    check(not (set(forced.values()) & set(special_right)),
          "forced images avoid the special rights", block)
    check(set(forced.values()) | set(special_right) == verts,
          "forced images plus special rights cover V", block)
    check(all(set(by_prefix[x[1:]]) == set(special_right) for x in special_left),
          "the special block is the all-ones 3x3", block)

    matchings = []
    for perm in itertools.permutations(special_right):
        m = dict(forced)
        for x, y in zip(special_left, perm):
            m[x] = y
        check(sorted(m.values()) == sorted(verts),
              "each completion is a permutation", block)
        matchings.append(m)
    check(len(matchings) == 6, "exactly 6 unit circulations (3!)", block)

    species = Counter()
    single = []
    for m in matchings:
        cycles = cycle_decomposition(m)
        species[tuple(sorted(len(c) for c in cycles))] += 1
        if len(cycles) == 1:
            cyc = cycles[0]
            start = cyc.index(min(cyc))
            cyc = cyc[start:] + cyc[:start]
            word = cyc[0] + "".join(cyc[i + 1][-1] for i in range(len(cyc) - 1))
            # closing edge: succ(last) = first, which appends word[L-2]
            check(cyc[-1][1:] + word[L - 2] == cyc[0],
                  "the closing edge is consistent", block)
            single.append(word)
    check(species == {(400, 400, 400): 1, (400, 800): 3, (1200,): 2},
          "species [400,400,400]^1 [400,800]^3 [1200]^2", block)
    check(len(single) == 2, "exactly two single-cycle circulations", block)

    words = []
    for word in single:
        check(len(word) == h + L - 2,
              "single-cycle prefix has length h+L-2", block)
        base = word[:h]
        check(word == (base * 3)[:len(word)],
              "the prefix is periodic with period h", block)
        check(len(set(circular(base, L - 1))) == h,
              "single-cycle word has h distinct (L-1)-mers", block)
        check((base + base).find(base, 1) == h,
              "single-cycle word is primitive", block)
        words.append(base)
    check(sum(is_rotation_of(w, S_MAIN) for w in words) == 1
          and sum(is_rotation_of(w, T_MAIN) for w in words) == 1,
          "the two single-cycle words are S and T", block)

    # completeness of item 6: a word preimage of the (L-1)-profile gives one
    # of these matchings, and only a single cycle gives a word.  All six are
    # enumerated above, so the word preimages up to rotation are exactly the
    # two single-cycle ones.  Non-vacuity: a non-bijective assignment is not
    # a matching.
    bad = dict(forced)
    for x in special_left:
        bad[x] = special_right[0]
    check(sorted(bad.values()) != sorted(verts),
          "control: a non-bijective assignment is not a matching", block)


# ---------------------------------------------------------------------------
# Block 4: the likelihood identity at small instances
# ---------------------------------------------------------------------------

def block_likelihood():
    block = 4
    instances = [("AACA", 3), ("ACGT", 2), ("AACC", 4), ("ACGTA", 3),
                 ("AAAA", 4), ("ACGTAC", 5)]
    for g, l in instances:
        hg = len(g)
        for y in map("".join, itertools.product("ACGT", repeat=l)):
            direct = q_direct(g, y)
            agg = Fraction(0)
            for x in range(hg):
                d = sum(1 for i, ch in enumerate(y) if g[(x + i) % hg] != ch)
                agg += Fraction(1, 57) ** d
            agg *= Fraction(19, 20) ** l / hg
            check(direct == agg,
                  "q_g(y) = (19/20)^l (1/h) sum 57^-d for g=%s, l=%d, y=%s"
                  % (g, l, y), block)
    # the integer form used elsewhere: h 60^l q = sum 57^matches
    for g, l in (("AACA", 3), ("ACGT", 2)):
        for y in map("".join, itertools.product("ACGT", repeat=l)):
            check(q_integer(g, y) == len(g) * 60 ** l * q_direct(g, y),
                  "integer form at g=%s y=%s" % (g, y), block)


# ---------------------------------------------------------------------------
# Block 5: certified logarithm brackets and the frontier 190/333/485
# ---------------------------------------------------------------------------

def ln_bounds(x, terms=220):
    """Certified rational lo <= ln(x) <= hi via the atanh series."""
    if x <= 0:
        raise ValueError("ln of a nonpositive rational")
    z = (x - 1) / (x + 1)
    partial = Fraction(0)
    power = z
    for k in range(terms):
        partial += power / (2 * k + 1)
        power *= z * z
    partial *= 2
    remainder = (2 * abs(z) ** (2 * terms + 1)
                 / ((2 * terms + 1) * (1 - z * z)))
    return partial - remainder, partial + remainder


def block_frontier():
    block = 5
    lo1, hi1 = ln_bounds(Fraction(1))
    check(lo1 <= 0 <= hi1, "ln 1 = 0 lies in the certified bracket", block)

    tv = Fraction(49, 22500)
    lo, hi = ln_bounds(1 - tv)
    u_lo, u_hi = -hi, -lo          # U = -ln(1-TV)
    check(hi <= -tv and lo >= -tv / (1 - tv),
          "TV <= U <= TV/(1-TV) on the certified brackets", block)
    ln2_lo, ln2_hi = ln_bounds(Fraction(2))
    for u, floor_u in ((3, 190), (4, 333), (5, 485)):
        x = Fraction(2 ** u - 1)
        l_lo, l_hi = ln_bounds(x)
        lam_lo = ((2 * u - 2) * ln2_lo - l_hi) / 2
        lam_hi = ((2 * u - 2) * ln2_hi - l_lo) / 2
        # 2 sqrt(2^-u (1-2^-u)) = sqrt(2^u-1)/2^(u-1)
        check((floor_u - 1) * u_hi < lam_lo,
              "u=%d: (%d) U < Lambda_u" % (u, floor_u - 1), block)
        check(lam_hi < floor_u * u_lo, "u=%d: Lambda_u < %d U" % (u, floor_u), block)
        check(lam_lo < floor_u * u_hi and (floor_u - 1) * u_lo < lam_hi,
              "u=%d: floor(Lambda_u/U) = %d" % (u, floor_u - 1), block)


# ---------------------------------------------------------------------------
# Block 6: exact parsing of the audited note's displayed values
# ---------------------------------------------------------------------------

def block_note():
    block = 6
    text = TARGET_NOTE.read_text(encoding="utf-8")

    def pin(pattern, expected, name):
        found = {tuple(m.groups()) for m in re.finditer(pattern, text)}
        check(found == {expected}, name + " (found %r)" % (sorted(found),), block)

    pin(r"TV\(q_S,q_T\) = (\d+/\d+) = 196/\(225L\)", ("49/22500",), "TV = 49/22500")
    pin(r"`\|\|R\|\|_1 = (\d+/\d+)`", ("392/75",), "||R||_1 = 392/75")
    pin(r"exactly `(\d+) = h \+ 6` edges", ("1206",), "E = h + 6 = 1206")
    pin(r"exactly `(\d+) = 3!`", ("6",), "six circulations")
    pin(r"`3543750000/12005 < (\d+/\d+)`", ("2073600/7",), "the 3N* comparison")
    pin(r"`c_B h\^4/L = (\d+/\d+)`", ("691200/7",), "c_B h^4/L = 691200/7")
    pin(r"`(\d+)` exact checks", ("1787",), "1787 exact checks")
    pin(r"`n >= (\d+)/(\d+)/(\d+)` at `u = 3/4/5`",
        ("190", "333", "485"), "the frontier 190/333/485")
    pin(r"\*\*exactly (\w+)\*\* of them are single-cycle\s+words", ("two",),
        "exactly two single-cycle words")


# ---------------------------------------------------------------------------
# Block 7: the audited verifier as a black box, and real mutations
# ---------------------------------------------------------------------------

def run_target(directory):
    return subprocess.run([sys.executable, "verify_506_r2_pos.py"],
                          cwd=directory, capture_output=True, text=True,
                          timeout=600)


def with_mutation(name, script_edit=None, note_edit=None, expect_failure=True):
    tmp = Path(tempfile.mkdtemp(prefix="o2posaudit-", dir=TMP_ROOT))
    try:
        shutil.copy2(TARGET_SCRIPT, tmp / "verify_506_r2_pos.py")
        shutil.copy2(TARGET_NOTE, tmp / "r2-pos-506.md")
        if script_edit is not None:
            old, new = script_edit
            path = tmp / "verify_506_r2_pos.py"
            body = path.read_text()
            if body.count(old) < 1:
                raise AssertionError("mutation anchor missing: %r" % old)
            path.write_text(body.replace(old, new, 1))
        if note_edit is not None:
            old, new = note_edit
            path = tmp / "r2-pos-506.md"
            body = path.read_text()
            if body.count(old) < 1:
                raise AssertionError("mutation anchor missing: %r" % old)
            path.write_text(body.replace(old, new, 1))
        proc = run_target(tmp)
        if expect_failure:
            check(proc.returncode != 0, "mutation %r is caught" % name, 7)
        else:
            check(proc.returncode == 0, "mutation %r is not caught" % name, 7)
        return proc.returncode
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def block_verifier():
    block = 7
    check(TARGET_SCRIPT.is_file(), "the audited verifier exists", block)
    check(TARGET_NOTE.is_file(), "the audited note exists", block)

    tmp = Path(tempfile.mkdtemp(prefix="o2posaudit-", dir=TMP_ROOT))
    try:
        shutil.copy2(TARGET_SCRIPT, tmp / "verify_506_r2_pos.py")
        shutil.copy2(TARGET_NOTE, tmp / "r2-pos-506.md")
        proc = run_target(tmp)
        check(proc.returncode == 0, "the audited verifier runs clean", block)
        check("1787 exact checks passed" in proc.stdout,
              "it reports 1787 exact checks", block)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    # real mutations: values in the note
    with_mutation("note TV 49/22500 -> 49/22501",
                  note_edit=("TV(q_S,q_T) = 49/22500", "TV(q_S,q_T) = 49/22501"))
    with_mutation("note 1206 -> 1205",
                  note_edit=("exactly `1206 = h + 6` edges",
                             "exactly `1205 = h + 6` edges"))
    with_mutation("note 1787 -> 1786",
                  note_edit=("`1787` exact checks", "`1786` exact checks"))
    with_mutation("note 2073600/7 -> 2073601/7",
                  note_edit=("`3543750000/12005 < 2073600/7`",
                             "`3543750000/12005 < 2073601/7`"))
    with_mutation("note 691200/7 -> 691201/7",
                  note_edit=("`c_B h^4/L = 691200/7`", "`c_B h^4/L = 691201/7`"))
    # real mutations: code and data
    with_mutation("L 400 -> 401", script_edit=("L = 400\nV = V_BLOCK", "L = 401\nV = V_BLOCK"))
    with_mutation("v one letter in both truths (control)",
                  script_edit=("GCTTATTAGCAGGTACAGATTCG",
                               "GCTTATTAGCAGATACAGATTCG"),
                  expect_failure=False)
    with_mutation("S-only v change",
                  script_edit=('return v + "AC" + v + "GT" + v + "CA"',
                               'return v + "AC" + v[:-1] + ("A" if v[-1] != "A" else "C") + "GT" + v + "CA"'))
    with_mutation("K 19/20 -> 19/21",
                  script_edit=("return Fraction(19, 20) if a == x else Fraction(1, 60)",
                               "return Fraction(19, 21) if a == x else Fraction(1, 60)"))
    with_mutation("connector AC -> AG",
                  script_edit=('return v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"',
                               'return v + "AG" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"'))
    # statement-level mutation that Block F does not pin: recorded, not a defect
    # of the finite computation, but a limit of the note's verifier coverage.
    with_mutation("note 'exactly two' -> 'exactly three' (unpinned statement)",
                  note_edit=("**exactly two** of them are single-cycle",
                             "**exactly three** of them are single-cycle"),
                  expect_failure=False)

    peak_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    check(peak_kb < 1536 * 1024, "child peak rss < 1.5 GB (%.1f MB)"
          % (peak_kb / 1024.0), block)


# ---------------------------------------------------------------------------

TMP_ROOT = "/tmp/opencode"


def main(argv):
    slow = "--slow" in argv
    os.makedirs(TMP_ROOT, exist_ok=True)
    block_pair()
    block_tv_and_arithmetic()
    block_eulerian()
    block_likelihood()
    block_frontier()
    block_note()
    block_verifier()
    if slow:
        # exhaustive all-pairs dmin cross-check at L = 400 (slow, off by default)
        wins = circular(S_MAIN, L_MAIN)
        best = L_MAIN + 1
        for i in range(len(wins)):
            wi = wins[i]
            for j in range(i + 1, len(wins)):
                d = sum(a != b for a, b in zip(wi, wins[j]))
                if d < best:
                    best = d
        check(best == 2, "slow: exhaustive all-pairs dmin = 2", 8)
    peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    check(peak_kb < 1536 * 1024,
          "own peak rss < 1.5 GB (%.1f MB)" % (peak_kb / 1024.0), 8)
    print("OK: %d independent audit checks passed" % CHECKS)
    print("per block: " + ", ".join("%d:%d" % (b, BLOCKS[b]) for b in sorted(BLOCKS)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
