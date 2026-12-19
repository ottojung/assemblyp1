#!/usr/bin/env python3
"""Exact finite checks for docs/research/r2-pos-506.md (#506 milestone 2, O2).

Standard library only.  Exact integers and Fractions; no floating point in
any decision; no randomness; every check is a real assertion on a computed
object.  The single instance is the explicit pair S, T of r2-mass-506.md
Theorem 4.2 at L = 400, h = 1200.

Blocks
  A  the pair: shared (L-1)-profile, equal k-mer profiles for every
     k <= L-1, exact dmin = 2, primitivity, h < K (exact integers)
  B  the signed L-spectrum difference, the endpoint matrix R, its exact
     Gram matrix and singular values, TV = 49/22500 = 196/(225 L)
  C  the two-point sufficiency arithmetic: n_u < 3 N*_lower for u >= 3
  D  the Eulerian circulation structure at the pair: the bipartite de Bruijn
     graph, the exact number of unit circulations, the S_3 action, the cycle
     species, and the two single-cycle words S and T
  E  real mutations, in both directions (a change that must break a check
     and a change that must not)
  F  exact parsing of the values displayed in the companion note
  G  the likelihood identity of Lemma 5.2 at a small instance
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import sys

CHECKS = 0


def check(condition, name):
    global CHECKS
    if not condition:
        raise AssertionError("FAILED: " + name)
    CHECKS += 1


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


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
assert len(V) == L - 2


def circular(w, k):
    n = len(w)
    ww = w + w
    return [ww[i:i + k] for i in range(n)]


def make_pair(v=V):
    return v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


S, T = make_pair()
H = len(S)
check(H == 3 * L, "h = 3L")


# ---------------------------------------------------------------------------
# Block A: the pair
# ---------------------------------------------------------------------------

def exact_dmin(w):
    """Exact minimum Hamming distance between distinct cyclic L-windows."""
    wins = circular(w, L)
    assert len(set(wins)) == len(wins)
    pool = set(wins)
    for x in wins:
        for i in range(L):
            for c in "ACGT":
                if c == x[i]:
                    continue
                if x[:i] + c + x[i + 1:] in pool:
                    return 1
    return 2  # all distinct and no distance-1 pair: dmin >= 2


def block_A(S, T):
    h = len(S)
    profS = Counter(circular(S, L - 1))
    profT = Counter(circular(T, L - 1))
    check(profS == profT, "equal (L-1)-profiles")
    check(len(profS) == h and all(c == 1 for c in profS.values()),
          "every (L-1)-mer once")

    for k in range(1, L):
        check(Counter(circular(S, k)) == Counter(circular(T, k)),
              "equal k-mer profiles at k=%d" % k)

    wins = circular(S, L)
    hits = [sum(a != b for a, b in zip(wins[i], wins[i + L]))
            for i in range(L)]
    check(set(hits) == {2}, "windows i and i+L differ in exactly 2 letters")
    check(exact_dmin(S) == 2 and exact_dmin(T) == 2, "exact dmin(S) = dmin(T) = 2")
    check(S not in T + T and T not in S + S, "neither is a rotation of the other")
    check(H * H * 3136 ** L < L * L * 3307 ** L, "h^2 < L^2 V^L (h < K)")
    check(6 * L <= 5 * h, "6L <= 5h")


block_A(S, T)


# ---------------------------------------------------------------------------
# Block B: the signed difference and R
# ---------------------------------------------------------------------------

def block_B(S, T):
    h = len(S)
    diff = Counter(circular(S, L)) - Counter(circular(T, L))
    neg = Counter(circular(T, L)) - Counter(circular(S, L))
    check(len(diff) == 3 and len(neg) == 3, "3 positive and 3 negative windows")
    check(set(diff.values()) == {1} and set(neg.values()) == {1},
          "each with multiplicity one")
    six = [(w, 1) for w in diff] + [(w, -1) for w in neg]
    check(len({w for w, _ in six}) == 6, "six distinct windows")
    check(all(w[1:-1] == V for w, _ in six),
          "every differing window is (letter) v (letter)")

    def K(a, x):
        return Fraction(19, 20) if a == x else Fraction(1, 60)

    letters = "ACGT"
    R = {a: {b: Fraction(0) for b in letters} for a in letters}
    for w, eps in six:
        for x in letters:
            for y in letters:
                R[x][y] += eps * K(w[0], x) * K(w[-1], y)
    entries = [(x, y, R[x][y]) for x in letters for y in letters if R[x][y] != 0]
    s = Fraction(196, 225)
    check(len(entries) == 6, "R has exactly six nonzero entries")
    check(all(abs(val) == s for _, _, val in entries), "all entries +-196/225")
    check((R["A"]["A"], R["A"]["G"], R["T"]["A"], R["T"]["C"],
           R["C"]["C"], R["C"]["G"]) == (s, -s, -s, s, -s, s),
          "the six signed entries")
    check(all(R["G"][b] == 0 for b in letters), "row G is zero")
    check(all(R["T"][b] == -(R["A"][b] + R["C"][b]) for b in letters),
          "row T = -(row A + row C)")
    norm1 = sum(abs(val) for _, _, val in entries)
    check(norm1 == Fraction(392, 75), "||R||_1 = 392/75")
    TV = norm1 / (2 * h)
    check(TV == Fraction(49, 22500), "TV = 49/22500")
    check(TV == Fraction(196, 225 * L), "TV = 196/(225L)")

    rows = "ACT"
    gram = [[sum(R[a][y] * R[b][y] for y in letters) for b in rows]
            for a in rows]
    check(gram == [[s * s * (3 * int(a == b) - 1) for b in rows] for a in rows],
          "R R^T = s^2 (3I - J) on rows A,C,T")
    for vec in ((1, 0, -1), (1, -1, 0)):
        check(all(sum(gram[i][j] * vec[j] for j in range(3)) == 3 * s * s * vec[i]
                  for i in range(3)), "singular value sqrt3 s")
    check(all(sum(gram[i][j] for j in range(3)) == 0 for i in range(3)),
          "3I-J kills constants (third eigenvalue 0)")
    return TV


TV = block_B(S, T)


# ---------------------------------------------------------------------------
# Block C: n_u < 3 N*_lower
# ---------------------------------------------------------------------------

def block_C(TV):
    ln2_hi = Fraction(7, 10)      # elementary bound ln2 <= 7/10
    cB = Fraction(1, 52500)       # audited X5(2) constant
    h = 3 * L
    lower_coeff = cB * h ** 4 / L          # N* >= lower_coeff * u
    check(lower_coeff == Fraction(1200 ** 4, 52500 * 400),
          "N*_lower coefficient = 1200^4/(52500*400)")
    n_coeff_hi = 2 * ln2_hi / TV ** 2     # n_u <= ceil(n_coeff_hi * u)
    check(n_coeff_hi < 3 * lower_coeff, "2 ln2 / TV^2 < 3 c_B h^4 / L")
    for u in range(3, 65):
        n_u = ceil_fraction(n_coeff_hi * u)
        check(Fraction(n_u) < 3 * lower_coeff * u,
              "u=%d: ceil(2u ln2/TV^2) < 3 N*_lower" % u)
    # monotonicity of the ratio in u (both sides linear)
    check(n_coeff_hi * 100 < 3 * lower_coeff * 100, "u=100")
    return lower_coeff


LOWER = block_C(TV)


# ---------------------------------------------------------------------------
# Block D: Eulerian circulation structure
# ---------------------------------------------------------------------------

def block_D(S, T):
    h = len(S)
    verts = set(circular(S, L - 1))
    check(verts == set(circular(T, L - 1)), "supports of (L-1)-mers coincide")
    check(len(verts) == h, "1200 distinct (L-1)-mers")

    c = Counter(circular(S, L - 2))
    check(c == Counter(circular(T, L - 2)), "(L-2)-profiles equal")
    check(Counter(c.values()) == {1: h - 3, 3: 1},
          "one (L-2)-mer thrice, the rest once")
    check(c[V] == 3, "the repeated (L-2)-mer is v")

    by_prefix = defaultdict(list)
    for y in verts:
        by_prefix[y[:-1]].append(y)
    check(Counter(len(by_prefix[x[1:]]) for x in verts) == {1: h - 3, 3: 3},
          "out-degrees: three of degree 3")
    E = sum(len(by_prefix[x[1:]]) for x in verts)
    check(E == h + 6, "E = h + 6 = 1206")
    by_suffix = defaultdict(list)
    for y in verts:
        by_suffix[y[1:]].append(y)
    check(Counter(len(by_suffix[x[:-1]]) for x in verts) == {1: h - 3, 3: 3},
          "in-degrees: three of degree 3")

    forced = {}
    used = set()
    for x in verts:
        if len(by_prefix[x[1:]]) == 1:
            y = by_prefix[x[1:]][0]
            check(y not in used, "forced images are distinct")
            forced[x] = y
            used.add(y)
    special_left = [x for x in verts if len(by_prefix[x[1:]]) == 3]
    special_right = [y for y in verts if len(by_suffix[y[:-1]]) == 3]
    check(len(special_left) == 3 and len(special_right) == 3,
          "three special vertices on each side")
    check(all(x[1:] == V for x in special_left), "special left are the v-suffixes")
    check(all(y[:-1] == V for y in special_right), "special right are the v-prefixes")
    check(not (set(forced.values()) & set(special_right)),
          "forced images avoid the special rights")
    check(set(forced.values()) | set(special_right) == verts,
          "forced images plus special rights cover everything")

    matchings = []
    for perm in itertools.permutations(special_right):
        m = dict(forced)
        for x, y in zip(special_left, perm):
            m[x] = y
        check(sorted(m.values()) == sorted(verts), "completion is a permutation")
        matchings.append(m)
    check(len(matchings) == 6, "exactly 6 unit circulations")

    def cycles(m):
        seen, out = set(), []
        for x in m:
            if x in seen:
                continue
            cyc, y = [], x
            while y not in seen:
                seen.add(y)
                cyc.append(y)
                y = m[y]
            out.append(cyc)
        return out

    species = Counter()
    for m in matchings:
        species[tuple(sorted(len(x) for x in cycles(m)))] += 1
    check(species == {(400, 400, 400): 1, (400, 800): 3, (1200,): 2},
          "cycle species = the cycle types of S_3: [1^3], [2,1]^3, [3]^2")

    words = []
    for m in matchings:
        cs = cycles(m)
        if len(cs) != 1:
            continue
        x0 = cs[0][0]
        w, y = x0, m[x0]
        while y != x0:
            w += y[-1]
            y = m[y]
        check(len(w) == h + L - 2, "reconstructed prefix length h+L-2")
        words.append(w)
    check(len(words) == 2, "exactly two single-cycle circulations")

    def rotation_pref(w, X):
        base = w[:h]
        return base in X + X and w == (base * 3)[:len(w)]

    check((rotation_pref(words[0], S) and rotation_pref(words[1], T))
          or (rotation_pref(words[0], T) and rotation_pref(words[1], S)),
          "the two single-cycle words are S and T (in some order)")
    return matchings


MATCHINGS = block_D(S, T)


# ---------------------------------------------------------------------------
# Block E: real mutations
# ---------------------------------------------------------------------------

def block_E():
    # E1: change one letter of S only; the (L-1)-profile equality must break
    pos = (L - 2) + 2 + (L - 2) + 2 + 7      # inside the third v copy
    c = "A" if S[pos] != "A" else "C"
    Sm = S[:pos] + c + S[pos + 1:]
    check(Counter(circular(Sm, L - 1)) != Counter(circular(T, L - 1)),
          "one-letter change of S breaks the (L-1) profile equality")

    # E2: change one connector of S only; a differing window loses middle v
    S2 = V + "AG" + V + "GT" + V + "CA"
    T2 = T
    diff2 = Counter(circular(S2, L)) - Counter(circular(T2, L))
    check(len(diff2) > 0, "mutated pair still differs")
    check(any(w[1:-1] != V for w in diff2),
          "a mutated differing window no longer has middle v")

    # E3: control -- changing v in both words keeps the profile equality
    vm = V[:7] + ("A" if V[7] != "A" else "C") + V[8:]
    S3, T3 = make_pair(vm)
    check(Counter(circular(S3, L - 1)) == Counter(circular(T3, L - 1)),
          "control: a common v-change keeps the (L-1) profile equality")

    # E4: the mutated S no longer has a single 3-fold (L-2)-mer
    cm = Counter(circular(Sm, L - 2))
    check(sum(1 for x in cm.values() if x == 3) != 1,
          "the single 3-fold (L-2)-mer is destroyed by the mutation")


block_E()


# ---------------------------------------------------------------------------
# Block G: the likelihood identity at a small instance (Lemma 5.2)
# ---------------------------------------------------------------------------

def block_G():
    g = "AACA"          # circular, h_g = 4
    hg = len(g)
    l = 3
    for y in map("".join, itertools.product("ACGT", repeat=l)):
        direct = Fraction(0)
        for x in range(hg):
            term = Fraction(1)
            for i in range(l):
                a, b = g[(x + i) % hg], y[i]
                term *= Fraction(19, 20) if a == b else Fraction(1, 60)
            direct += term
        direct /= hg
        agg = Fraction(0)
        for x in range(hg):
            w = "".join(g[(x + i) % hg] for i in range(l))
            d = sum(1 for a, b in zip(w, y) if a != b)
            agg += Fraction(1, 57) ** d
        agg *= Fraction(19, 20) ** l / hg
        check(direct == agg, "q_g(y) = (19/20)^L (1/h) sum 57^{-d} at y=%s" % y)


block_G()


# ---------------------------------------------------------------------------
# Block F: pin the values displayed in the companion note by exact parsing
# ---------------------------------------------------------------------------

def block_F():
    import re
    from pathlib import Path
    note = Path(__file__).with_name("r2-pos-506.md")
    check(note.is_file(), "the companion note is present")
    text = note.read_text(encoding="utf-8")

    def pin(pattern, expected, name):
        found = {tuple(m.groups()) for m in re.finditer(pattern, text)}
        check(found == {expected}, name + " (found %r)" % (sorted(found),))

    pin(r"TV\(q_S,q_T\) = (\d+/\d+) = 196/\(225L\)", ("49/22500",),
        "TV identity in the note")
    pin(r"`\|\|R\|\|_1 = (\d+/\d+)`", ("392/75",), "||R||_1 in the note")
    pin(r"exactly `(\d+) = h \+ 6` edges", ("1206",), "edge count in the note")
    pin(r"exactly `(\d+) = 3!`", ("6",), "circulation count in the note")
    pin(r"`3543750000/12005 < (\d+/\d+)`", ("2073600/7",),
        "the exact 3N* comparison in the note")
    pin(r"`c_B h\^4/L = (\d+/\d+)`", ("691200/7",),
        "the N*_lower coefficient in the note")
    pin(r"`(\d+)` exact checks", ("1787",), "check count in the note")


block_F()

print("OK: %d exact checks passed" % CHECKS)
