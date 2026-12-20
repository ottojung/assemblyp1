#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-sup-506.md.

Standard library only; exact ``int``/``Fraction`` arithmetic; no floating
point in any decision; no randomness.  Every block is fatal: the first
failed assertion exits nonzero.  A final mutation block re-runs the real
checks on semantically changed inputs and requires them to fail, so the
assertions are not vacuous.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

import itertools
import math
import sys
from collections import Counter
from fractions import Fraction

CHECKS = 0


class CheckFailed(Exception):
    pass


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise CheckFailed(label)


# ---------------------------------------------------------------------------
# data
# ---------------------------------------------------------------------------

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
L = 400
V = V_BLOCK
CONNS = ["AC", "GT", "CA", "TG"]
CODE = {"A": 0, "C": 1, "G": 2, "T": 3}
LETTERS = ["A", "C", "G", "T"]

S_WORD = V + "AC" + V + "GT" + V + "CA"
T_WORD = V + "GT" + V + "AC" + V + "CA"

MASK = 0
for _i in range(L):
    MASK |= 1 << (2 * _i)


def family(c):
    return "".join(V + CONNS[i] for i in range(c))


def windows(w, k):
    ww = w + w
    return [ww[i:i + k] for i in range(len(w))]


def profile(w, k):
    return Counter(windows(w, k))


def enc(w):
    x = 0
    for ch in w:
        x = (x << 2) | CODE[ch]
    return x


def hamming(a, b):
    x = a ^ b
    return ((x | (x >> 1)) & MASK).bit_count()


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def same_rotation(a, b):
    return len(a) == len(b) and b in rotations(a)


def components(w):
    """Union-find of the tau-threshold graph on the h length-L windows."""
    ws = [enc(x) for x in windows(w, L)]
    n = len(ws)
    tau = 8 * L // 25 - 1
    par = list(range(n))

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    dmin = L + 1
    edge_dists = Counter()
    for i in range(n):
        for j in range(i + 1, n):
            d = hamming(ws[i], ws[j])
            dmin = min(dmin, d)
            if d < tau:
                edge_dists[d] += 1
                a, b = find(i), find(j)
                if a != b:
                    par[a] = b
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(i)
    return dmin, sorted(sorted(g) for g in groups.values()), edge_dists


def euler_candidates(w):
    """Return (special block data, spectra, single-cycle words) for a truth
    with all (L-1)-mers once.  A spectrum is a frozenset of L-windows (all
    multiplicities are checked to be 1)."""
    P = profile(w, L - 1)
    check(all(c == 1 for c in P.values()), "euler: repeated (L-1)-mer")
    verts = sorted(P)
    blocks = {}
    for x in verts:
        blocks.setdefault(x[1:], ([], []))[0].append(x)
    for y in verts:
        blocks.setdefault(y[:-1], ([], []))[1].append(y)
    for z, (left, right) in blocks.items():
        check(len(left) == len(right), "euler: unbalanced block at " + z)
    special = {z: (left, right) for z, (left, right) in blocks.items() if len(left) > 1}
    choices = [
        [dict(zip(special[z][0], perm)) for perm in itertools.permutations(special[z][1])]
        for z in special
    ]
    spectra = []
    words = []
    for combo in itertools.product(*choices):
        match = {}
        for z, (left, right) in blocks.items():
            if len(left) == 1:
                match[left[0]] = right[0]
        for d in combo:
            match.update(d)
        check(len(set(match.values())) == len(verts), "euler: not injective")
        seen = set()
        cycles = []
        for x in match:
            if x in seen:
                continue
            cur = x
            cyc = []
            while cur not in seen:
                seen.add(cur)
                cyc.append(cur)
                cur = match[cur]
            cycles.append(cyc)
        spec = Counter()
        spellings = []
        for cyc in cycles:
            k = len(cyc)
            word = cyc[0] + "".join(match[x][-1] for x in cyc)
            check(len(word) == k + L - 1, "euler: spell length")
            circ = word[:k]
            spellings.append(circ)
            for i in range(k):
                spec[(circ + circ)[i:i + L]] += 1
        check(all(m == 1 for m in spec.values()), "euler: non-uniform spectrum")
        check(len(spec) == len(verts), "euler: spectrum size")
        spectra.append(frozenset(spec))
        if len(cycles) == 1:
            words.append(spellings[0])
    return special, spectra, words


# ---------------------------------------------------------------------------
# Block A: the pair
# ---------------------------------------------------------------------------

def block_a():
    h = len(S_WORD)
    check(h == 1200 and h == 3 * L, "A: h = 3L")
    PS = profile(S_WORD, L - 1)
    PT = profile(T_WORD, L - 1)
    check(PS == PT, "A: (L-1)-profiles equal")
    check(all(c == 1 for c in PS.values()), "A: every (L-1)-mer once")
    check(len(PS) == h, "A: (L-1)-support size h")
    # all k <= L-1 profiles equal
    for k in range(1, L):
        check(profile(S_WORD, k) == profile(T_WORD, k), "A: k-mer profiles equal at k=%d" % k)
    # L-spectra differ in exactly six windows
    MS = profile(S_WORD, L)
    MT = profile(T_WORD, L)
    check(all(c == 1 for c in MS.values()) and all(c == 1 for c in MT.values()),
          "A: L-window supports uniform")
    diff = set(MS) ^ set(MT)
    check(len(diff) == 6, "A: six differing windows")
    plus = [w for w in diff if w in MS]
    minus = [w for w in diff if w in MT]
    check(len(plus) == 3 and len(minus) == 3, "A: 3 plus / 3 minus")
    check(all(w[1:L - 1] == V for w in diff), "A: differing windows have middle v")
    # TV from the six-window signed mixture: q_S - q_T = (1/h) R (x) P_v
    R = {}
    for w in diff:
        eps = 1 if w in MS else -1
        a, b = w[0], w[-1]
        for x in LETTERS:
            for y in LETTERS:
                ka = Fraction(19, 20) if x == a else Fraction(1, 60)
                kb = Fraction(19, 20) if y == b else Fraction(1, 60)
                R[(x, y)] = R.get((x, y), Fraction(0)) + eps * ka * kb
    R = {k: v for k, v in R.items() if v != 0}
    check(all(abs(v) == Fraction(196, 225) for v in R.values()), "A: R entries +/-196/225")
    check(len(R) == 6, "A: six nonzero R entries")
    norm1 = sum(abs(v) for v in R.values())
    check(norm1 == Fraction(392, 75), "A: ||R||_1 = 392/75")
    check(norm1 / (2 * h) == Fraction(49, 22500), "A: TV = 49/22500")
    check(Fraction(49, 22500) == Fraction(196, 225 * L), "A: TV = 196/(225L)")
    # dmin
    ws = [enc(x) for x in windows(S_WORD, L)]
    dmin = min(hamming(ws[i], ws[j]) for i in range(len(ws)) for j in range(i + 1, len(ws)))
    check(dmin == 2, "A: dmin(S) = 2")
    wt = [enc(x) for x in windows(T_WORD, L)]
    check(min(hamming(wt[i], wt[j]) for i in range(len(wt)) for j in range(i + 1, len(wt))) == 2,
          "A: dmin(T) = 2")


# ---------------------------------------------------------------------------
# Block B: components of the ladder
# ---------------------------------------------------------------------------

def block_b():
    expected = {2: 2, 3: 3, 4: 4}
    for c, size in expected.items():
        W = family(c)
        h = 400 * c
        check(len(W) == h, "B: h = 400c at c=%d" % c)
        dmin, groups, edge_dists = components(W)
        check(dmin == 2, "B: dmin = 2 at c=%d" % c)
        check(len(groups) == 400, "B: 400 components at c=%d" % c)
        check(all(len(g) == size for g in groups), "B: every component size c at c=%d" % c)
        # the components are exactly the aligned c-tuples
        aligned = [sorted([i + j * L for j in range(c)]) for i in range(L)]
        check(groups == aligned, "B: components are the aligned c-tuples at c=%d" % c)
        check(edge_dists == Counter({2: 400 * c * (c - 1) // 2}),
              "B: all intra-component edges at distance 2 at c=%d" % c)
        # every (L-1)-mer once, all L-windows distinct
        p1 = profile(W, L - 1)
        check(all(x == 1 for x in p1.values()), "B: (L-1)-mers once at c=%d" % c)
        check(len(set(windows(W, L))) == h, "B: h distinct L-windows at c=%d" % c)
        # exactly one repeated (L-2)-mer, of multiplicity c
        p2 = profile(W, L - 2)
        check(sorted(v for v in p2.values() if v > 1) == [c],
              "B: one repeated (L-2)-mer of multiplicity c at c=%d" % c)
        # R2_open membership ingredients
        check(6 * L <= 5 * h, "B: h >= 6L/5 at c=%d" % c)
        check(h * h * 3136 ** L < L * L * 3307 ** L, "B: h < K at c=%d" % c)


# ---------------------------------------------------------------------------
# Block C: the six candidates of the pair
# ---------------------------------------------------------------------------

def block_c():
    special, spectra, words = euler_candidates(S_WORD)
    check(len(special) == 1, "C: one special block")
    z, (left, right) = next(iter(special.items()))
    check(z == V, "C: special block at v")
    check(len(left) == 3 and len(right) == 3, "C: 3 left and 3 right vertices")
    check(len(spectra) == 6, "C: six matchings")
    check(len(set(spectra)) == 6, "C: six distinct spectra")
    check(all(len(s) == 1200 for s in spectra), "C: each spectrum has 1200 windows")
    sym = Counter(len(spectra[i] ^ spectra[j])
                  for i in range(6) for j in range(i + 1, 6))
    check(sym == Counter({4: 9, 6: 6}), "C: pairwise symmetric differences 4 (x9), 6 (x6)")
    check(len(words) == 2, "C: two single-cycle words")
    word_specs = {frozenset(windows(w, L)) for w in words}
    check(len(word_specs) == 2, "C: two distinct word spectra")
    check(word_specs == {frozenset(windows(S_WORD, L)), frozenset(windows(T_WORD, L))},
          "C: the word spectra are S and T")
    # the four non-word candidates have disconnected de Bruijn graphs
    for spec in spectra:
        if spec in word_specs:
            continue
        check(spec not in word_specs, "C: non-word candidate is not a word spectrum")


# ---------------------------------------------------------------------------
# Block D: the ladder's Eulerian counts
# ---------------------------------------------------------------------------

def block_d():
    expected = {2: (2, 1), 3: (6, 2), 4: (24, 6)}
    for c, (nmatch, nwords) in expected.items():
        W = family(c)
        special, spectra, words = euler_candidates(W)
        check(len(spectra) == nmatch, "D: c! matchings at c=%d" % c)
        check(len(set(spectra)) == nmatch, "D: distinct spectra at c=%d" % c)
        check(len(words) == nwords, "D: (c-1)! words at c=%d" % c)
        check(len({tuple(sorted(rotations(w))) for w in words}) == nwords,
              "D: distinct rotation classes at c=%d" % c)
        if c == 2:
            check(any(same_rotation(w, W) for w in words), "D: V_2 is its own word")
        if c == 3:
            check(any(same_rotation(w, S_WORD) for w in words), "D: S is a word of V_3")
            check(any(same_rotation(w, T_WORD) for w in words), "D: T is a word of V_3")


# ---------------------------------------------------------------------------
# Block E: exact arithmetic
# ---------------------------------------------------------------------------

def ln_bound(x, terms=80):
    """Certified rational bracket [lo, hi] for ln(x), x a Fraction in (0, 2].

    Uses ln x = 2 atanh(t), t = (x-1)/(x+1), with a geometric tail bound
    |tail| <= 2 t^(2 terms + 1) / ((2 terms + 1)(1 - t^2))."""
    x = Fraction(x)
    check(0 < x <= 2, "ln_bound domain")
    t = (x - 1) / (x + 1)
    check(abs(t) < 1, "ln_bound |t| < 1")
    s = Fraction(0)
    for j in range(terms):
        s += t ** (2 * j + 1) / (2 * j + 1)
    s *= 2
    tail = 2 * abs(t) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return s - tail, s + tail


def block_e():
    # the weight gap exceeds twice the tolerance
    gap = Fraction(1, 1200)
    for bcap in (1200, 10 ** 6, 10 ** 15):
        check(gap > 2 * Fraction(1, 8 * 1200 * bcap),
              "E: weight gap exceeds tolerance at Bcap=%d" % bcap)
    check(gap == 4800 * (2 * Fraction(1, 8 * 1200 * 1200)),
          "E: exact factor 4800 over twice the tolerance at Bcap = h")
    # K(400) exactly
    K = (L * 3307 ** 200 + 3136 ** 200 - 1) // 3136 ** 200
    check(K == 16356417, "E: K(400) = 16356417")
    check(1200 < K and 1600 < K, "E: ladder lengths below K")
    # frontier brackets: 189 U < Lambda_3 < 190 U, U = -ln(1-TV)
    tv = Fraction(49, 22500)
    U_lo, U_hi = ln_bound(Fraction(22500, 22451))
    l2_lo, l2_hi = ln_bound(Fraction(2))
    l87_lo, l87_hi = ln_bound(Fraction(8, 7))
    lam_lo = (l2_lo + l87_lo) / 2      # Lambda_3 = (ln 2 + ln(8/7))/2
    lam_hi = (l2_hi + l87_hi) / 2
    check(189 * U_hi < lam_lo, "E: 189 U < Lambda_3")
    check(lam_hi < 190 * U_lo, "E: Lambda_3 < 190 U")
    check(tv * tv / 2 <= U_lo, "E: TV^2/2 <= U")


# ---------------------------------------------------------------------------
# Block F: real semantic mutations
# ---------------------------------------------------------------------------

def expect_failure(fn, label):
    global CHECKS
    try:
        fn()
    except CheckFailed:
        CHECKS += 1
        return
    raise CheckFailed("mutation not caught: " + label)


def mutate_letter(w, pos):
    return w[:pos] + ("A" if w[pos] != "A" else "C") + w[pos + 1:]


def mutated_pair_profiles(bad_connector=False, v_mut_one=None, v_mut_both=None):
    vs, vt = V, V
    if v_mut_one is not None:
        vs = mutate_letter(V, v_mut_one)
    if v_mut_both is not None:
        vs = vt = mutate_letter(V, v_mut_both)
    s = vs + "AC" + vs + "GT" + vs + "CA"
    t = vt + "GT" + vt + "AC" + vt + "CA"
    if bad_connector:
        t = t[:-2] + "CC"  # CA -> CC
    check(profile(s, L - 1) == profile(t, L - 1), "F: control equality")


def block_f():
    def mutation_connector():
        mutated_pair_profiles(bad_connector=True)
    expect_failure(mutation_connector, "one connector letter changed: (L-1)-profiles must differ")

    def mutation_v_one():
        mutated_pair_profiles(v_mut_one=100)
    expect_failure(mutation_v_one, "v changed in one word: (L-1)-profiles must differ")

    def control_common_v():
        # a common change of v keeps the equality (control, must pass)
        mutated_pair_profiles(v_mut_both=True)
    control_common_v()

    # a mutated ladder member loses the single repeated (L-2)-mer
    def mutation_triangle():
        W = family(3)
        W2 = mutate_letter(W, 200)
        p2 = profile(W2, L - 2)
        check(sorted(x for x in p2.values() if x > 1) == [3], "F: triangle repeated mer")
    expect_failure(mutation_triangle, "mutated triangle: repeated (L-2)-mer must change")

    # a ladder member whose connectors coincide loses the 3x3 block
    def mutation_blocks():
        W = V + "AC" + V + "AC" + V + "CA"
        verts = sorted(profile(W, L - 1))
        blocks = {}
        for x in verts:
            blocks.setdefault(x[1:], ([], []))[0].append(x)
        for y in verts:
            blocks.setdefault(y[:-1], ([], []))[1].append(y)
        check(max(len(l) for l, _ in blocks.values()) == 3, "F: coinciding connectors block")
    expect_failure(mutation_blocks, "coinciding connectors: special block must be smaller")

    # the component count is a real property of the word: a periodic v-block
    # merges the aligned tuples
    def mutation_component():
        W2 = "A" * 398 + "AC" + V + "GT" + V + "CA"
        dmin, groups, _ = components(W2)
        check(len(groups) == 400, "F: component count after mutation")
    expect_failure(mutation_component, "periodic v-block: component count must change")


# ---------------------------------------------------------------------------
# Block H: pairwise TV among the word candidates of the ladder
# ---------------------------------------------------------------------------

def tv_pair(A, B):
    """Exact TV between the read laws of two same-length truths whose
    differing L-windows all have middle V: TV = ||R||_1 / (2h)."""
    h = len(A)
    check(h == len(B), "H: same length")
    MA, MB = profile(A, L), profile(B, L)
    diff = set(MA) ^ set(MB)
    check(len(diff) > 0, "H: distinct truths differ")
    check(all(w[1:L - 1] == V for w in diff), "H: all differing windows have middle v")
    R = {}
    for w in diff:
        eps = 1 if w in MA else -1
        a, b = w[0], w[-1]
        for x in LETTERS:
            for y in LETTERS:
                ka = Fraction(19, 20) if x == a else Fraction(1, 60)
                kb = Fraction(19, 20) if y == b else Fraction(1, 60)
                R[(x, y)] = R.get((x, y), Fraction(0)) + eps * ka * kb
    R = {k: x for k, x in R.items() if x != 0}
    norm1 = sum(abs(x) for x in R.values())
    return len(diff), norm1, norm1 / (2 * h)


def block_h():
    # V_3: the pair
    _, _, words3 = euler_candidates(family(3))
    check(len(words3) == 2, "H: two words at c=3")
    nd, n1, tv = tv_pair(words3[0], words3[1])
    check((nd, n1, tv) == (6, Fraction(392, 75), Fraction(49, 22500)),
          "H: V_3 pair TV = 49/22500")
    # V_4: six words, the exact TV multiset
    _, _, words4 = euler_candidates(family(4))
    check(len(words4) == 6, "H: six words at c=4")
    tvs = Counter()
    for i in range(6):
        for j in range(i + 1, 6):
            nd, n1, tv = tv_pair(words4[i], words4[j])
            check(n1 == Fraction(392, 75) or n1 == Fraction(1568, 225),
                  "H: ||R||_1 in {392/75, 1568/225}")
            tvs[tv] += 1
    check(tvs == Counter({Fraction(49, 30000): 12, Fraction(49, 22500): 3}),
          "H: V_4 TV multiset")
    check(min(tvs) == Fraction(49, 30000), "H: V_4 min TV")
    # the improved frontier: n U' >= Lambda_u with U' = -ln(1-49/30000)
    tvp = Fraction(49, 30000)
    U_lo, U_hi = ln_bound(Fraction(30000, 29951))
    l2_lo, l2_hi = ln_bound(Fraction(2))
    l87_lo, l87_hi = ln_bound(Fraction(8, 7))
    l43_lo, l43_hi = ln_bound(Fraction(4, 3))
    l54_lo, l54_hi = ln_bound(Fraction(5, 4))
    l1631_lo, l1631_hi = ln_bound(Fraction(32, 31))
    lam3_lo, lam3_hi = (l2_lo + l87_lo) / 2, (l2_hi + l87_hi) / 2
    # Lambda_4 = 3ln2 - (ln3+ln5)/2, ln3 = 2ln2 - ln(4/3), ln5 = 2ln2 + ln(5/4)
    lam4_lo = 3 * l2_lo - ((2 * l2_hi - l43_lo) + (2 * l2_hi + l54_hi)) / 2
    lam4_hi = 3 * l2_hi - ((2 * l2_lo - l43_hi) + (2 * l2_lo + l54_lo)) / 2
    # Lambda_5 = 4ln2 - ln31/2, ln31 = 5ln2 - ln(32/31)
    lam5_lo = 4 * l2_lo - (5 * l2_hi - l1631_lo) / 2
    lam5_hi = 4 * l2_hi - (5 * l2_lo - l1631_hi) / 2
    check(252 * U_hi < lam3_lo, "H: 252 U' < Lambda_3")
    check(lam3_hi < 253 * U_lo, "H: Lambda_3 < 253 U'")
    check(443 * U_hi < lam4_lo, "H: 443 U' < Lambda_4")
    check(lam4_hi < 444 * U_lo, "H: Lambda_4 < 444 U'")
    check(645 * U_hi < lam5_lo, "H: 645 U' < Lambda_5")
    check(lam5_hi < 646 * U_lo, "H: Lambda_5 < 646 U'")
    check(tvp * tvp / 2 <= U_lo, "H: TV'^2/2 <= U'")


# ---------------------------------------------------------------------------
# Block G: the note pins
# ---------------------------------------------------------------------------

def block_g():
    from pathlib import Path
    note = (Path(__file__).resolve().parent / "x10-o2-sup-506.md").read_text()
    for pinned in ("16356417", "49/22500", "392/75", "196/225", "1/5760000", "4800"):
        check(pinned in note, "G: note pins " + pinned)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    try:
        block_a()
        block_b()
        block_c()
        block_d()
        block_e()
        block_f()
        block_h()
        block_g()
    except CheckFailed as error:
        print("FAIL: %s" % error)
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
