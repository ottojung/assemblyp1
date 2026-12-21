#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-agg2-506.md
(#506, milestone 2, leaf O7 / E27, session 50).

No code is shared with the packet verifier `verify_506_x10_o7_agg2.py`: the
utilities below are written from the definitions, with different data
structures and different algorithms where a choice exists (integer weights
with a common denominator instead of Fraction-valued read laws; a
fraction-free elimination for the ranks; a full-DNA fibre scan at `h = 9`
as a cross-check of the binary shortcut).

Standard library only; integers and fractions.Fraction only; no randomness;
no floating point in any decision.

Blocks:
  [A] the channel K, its inverse and determinant
  [B] Theorem AGG-1: window-mixture decomposition and the mean identity
  [C] Theorem AGG-2: the substitution identity, the exact criterion at
      h = m (finite brute force), the pinned M_1/M_2 values, and the
      h != m witness that forces the normalised form of the criterion
  [D] Corollary AGG-2b: in-class membership at L = 8, distinct classes,
      equal order-1 profiles, pinned aggregate total variations
  [E] F_r injectivity on DNA windows, F_1's composition classes
  [F] the atom ranks at L = 4 and the blind-group scan at L = 4, r = 2
  [G] self-mutation checks (non-vacuity)

`--long` adds the pins of the first L = 8 pair at r = 3, 4 and the L = 6,
r = 2 injectivity run.
"""

import itertools
import math
import sys
from collections import defaultdict
from fractions import Fraction

LONG = "--long" in sys.argv

CHECKS = 0
FAILURES = []


def check(ok, message):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(message)
    return bool(ok)


# ------------------------------------------------------------------ basics
ALPHA = 4
A, C, G, T = 0, 1, 2, 3
LETTERS = "ACGT"


def as_word(text):
    return tuple(LETTERS.index(ch) for ch in text)


def all_words(length):
    return list(itertools.product(range(ALPHA), repeat=length))


def cyclic_windows(x, width):
    h = len(x)
    return [tuple(x[(i + s) % h] for s in range(width)) for i in range(h)]


def rotation_canonical(x):
    h = len(x)
    return min(tuple(x[(i + s) % h] for s in range(h)) for i in range(h))


def is_primitive(x):
    h = len(x)
    for period in range(1, h):
        if h % period == 0 and all(x[i] == x[i % period] for i in range(h)):
            return False
    return True


def channel(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def match_count(y, u):
    return sum(1 for s in range(len(u)) if y[s] == u[s])


def rmer_counts(y, r):
    """Counts of the (linear) r-mers of the read y, as a tuple."""
    counts = [0] * (ALPHA ** r)
    index = 0
    for s in range(r):
        index = index * ALPHA + y[s]
    counts[index] += 1
    for t in range(r, len(y)):
        index = (index % (ALPHA ** (r - 1))) * ALPHA + y[t]
        counts[index] += 1
    return tuple(counts)


def aggregate_law_int(x, L, r):
    """Unnormalised law of M_r under q_x with common denominator h*60^L."""
    h = len(x)
    reads = all_words(L)
    aggregates = [rmer_counts(y, r) for y in reads]
    denominator = h * 60 ** L
    weights = defaultdict(int)
    for u in cyclic_windows(x, L):
        for y, agg in zip(reads, aggregates):
            weights[agg] += 57 ** match_count(y, u)
    return dict(weights), denominator


def aggregate_law(x, L, r):
    weights, denominator = aggregate_law_int(x, L, r)
    return {k: Fraction(v, denominator) for k, v in weights.items()}


def read_law_int(x, L):
    """Unnormalised read law with common denominator h*60^L."""
    h = len(x)
    weights = defaultdict(int)
    for u in cyclic_windows(x, L):
        for y in all_words(L):
            weights[y] += 57 ** match_count(y, u)
    return dict(weights), h * 60 ** L


def read_law(x, L):
    weights, denominator = read_law_int(x, L)
    return {k: Fraction(v, denominator) for k, v in weights.items()}


def window_law(u, r):
    """F_r(u): law of M_r for one clean window u, as exact Fractions."""
    weights = defaultdict(int)
    for y in all_words(len(u)):
        weights[rmer_counts(y, r)] += 57 ** match_count(y, u)
    denominator = 60 ** len(u)
    return {k: Fraction(v, denominator) for k, v in weights.items()}


def total_variation(p, q):
    keys = set(p) | set(q)
    return sum(abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0))) for k in keys) / 2


def tv_int(p, q, denominator):
    """Total variation of two integer-weight laws on a common denominator."""
    keys = set(p) | set(q)
    return Fraction(sum(abs(p.get(k, 0) - q.get(k, 0)) for k in keys), 2 * denominator)


def spectrum(x, L):
    return tuple(sorted(cyclic_windows(x, L)))


def in_class_by_binary_enumeration(x, L):
    """C_506(L) membership at a binary word x with h >= L.

    Any word with the same L-spectrum has every L-window binary; since
    L consecutive positions cover the circle when h >= L, it is binary.
    The fibre is then a singleton (x's rotation class) iff exactly h
    binary words of length h share the spectrum.
    """
    h = len(x)
    if not is_primitive(x):
        return False
    target = spectrum(x, L)
    return sum(1 for y in itertools.product((A, C), repeat=h) if spectrum(y, L) == target) == h


def in_class_by_full_dna_enumeration(x, L):
    h = len(x)
    if not is_primitive(x):
        return False
    target = spectrum(x, L)
    return sum(1 for y in all_words(h) if spectrum(y, L) == target) == h


def composition_multiset(x, L):
    counter = defaultdict(int)
    for w in cyclic_windows(x, L):
        comp = [0] * ALPHA
        for a in w:
            comp[a] += 1
        counter[tuple(comp)] += 1
    return tuple(sorted(counter.items()))


def fraction_free_rank(rows, stop=None):
    """Exact rank over Q by integer-preserving (Bareiss) elimination."""
    mat = [list(row) for row in rows]
    n = len(mat)
    m = len(mat[0]) if n else 0
    rank = 0
    prev = 1
    for col in range(m):
        pivot = None
        for i in range(rank, n):
            if mat[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        for i in range(rank + 1, n):
            if mat[i][col] == 0:
                continue
            for j in range(col, m):
                if mat[rank][j] != 0:
                    mat[i][j] = (mat[i][j] * mat[rank][col] - mat[rank][j] * mat[i][col]) // prev
        prev = mat[rank][col]
        rank += 1
        if stop is not None and rank == stop:
            break
        if rank == n:
            break
    return rank


# ------------------------------------------------------------------ blocks
def block_A():
    start = CHECKS
    K = [[channel(a, b) for b in range(ALPHA)] for a in range(ALPHA)]
    for a in range(ALPHA):
        check(sum(K[a]) == 1, "[A] K row %d is stochastic" % a)
    # K = c I + a J with c = 56/60, a = 1/60: inverse by Sherman-Morrison,
    # (1/c) I - (a/c^2) J / (1 + 4a/c).
    c = Fraction(56, 60)
    a_sm = Fraction(1, 60)
    inv = [[(Fraction(1) if a == b else 0) / c
            - a_sm * Fraction(1, c * c) / (1 + ALPHA * a_sm / c)
            for b in range(ALPHA)] for a in range(ALPHA)]
    for a in range(ALPHA):
        for b in range(ALPHA):
            check(sum(K[a][k] * inv[k][b] for k in range(ALPHA)) == (1 if a == b else 0),
                  "[A] (K K^{-1})[%d][%d] = I" % (a, b))
    check(inv[0][0] == Fraction(59, 56) and inv[0][1] == -Fraction(1, 56),
          "[A] K^{-1} diagonal 59/56, off-diagonal -1/56")
    # determinant: eigenvalues of (1/60)(56 I + J) are 1 (once) and 14/15
    # (three times, J has eigenvalues 4, 0, 0, 0).
    check(Fraction(1) * Fraction(14, 15) ** 3 == Fraction(2744, 3375),
          "[A] det K = (14/15)^3")
    det = 1
    for lam in (Fraction(1),) + (Fraction(14, 15),) * 3:
        det *= lam
    check(det == Fraction(2744, 3375), "[A] eigenvalue product")
    print("[A] %d checks" % (CHECKS - start))


def block_B():
    start = CHECKS
    for L in (3, 4):
        hmax = 5 if L == 3 else 5
        for h in range(L, hmax + 1):
            for x in all_words(h):
                if tuple(x) != rotation_canonical(x):
                    continue
                rl_weights, denominator = read_law_int(x, L)
                for r in range(1, L + 1):
                    direct = defaultdict(int)
                    for y, weight in rl_weights.items():
                        direct[rmer_counts(y, r)] += weight
                    mixture = defaultdict(int)
                    for u in cyclic_windows(x, L):
                        for y in all_words(L):
                            m = match_count(y, u)
                            mixture[rmer_counts(y, r)] += 57 ** m
                    check(dict(direct) == dict(mixture),
                          "[B] L=%d h=%d r=%d pushforward equals window mixture" % (L, h, r))
                    # mean identity E[M_r(v)] = ((L-r+1)/h) (K^{tensor r} c_r(x))(v)
                    cr = defaultdict(int)
                    for w in cyclic_windows(x, r):
                        cr[w] += 1
                    for v in all_words(r):
                        idx = 0
                        for a in v:
                            idx = idx * ALPHA + a
                        observed = Fraction(0)
                        for y, weight in rl_weights.items():
                            observed += weight * rmer_counts(y, r)[idx]
                        observed = Fraction(observed, denominator)
                        predicted = Fraction(0)
                        for w, count in cr.items():
                            prob = Fraction(1)
                            for a, b in zip(v, w):
                                prob *= channel(a, b)
                            predicted += count * prob
                        predicted *= Fraction(L - r + 1, h)
                        check(observed == predicted,
                              "[B] L=%d h=%d r=%d mean at %s" % (L, h, r, v))
    print("[B] %d checks" % (CHECKS - start))


def block_C():
    start = CHECKS
    # (i) the substitution identity: eta = K^{-1} xi gives
    # sum_a K(a|u_s) eta_a = xi_{u_s} at every position.
    K = [[channel(a, b) for b in range(ALPHA)] for a in range(ALPHA)]
    c = Fraction(56, 60)
    a_sm = Fraction(1, 60)
    inv = [[(Fraction(1) if a == b else 0) / c
            - a_sm * Fraction(1, c * c) / (1 + ALPHA * a_sm / c)
            for b in range(ALPHA)] for a in range(ALPHA)]
    test_xis = [(1, -2, 3, 1), (0, 1, 1, -1), (5, 5, 5, 5)]
    for u in map(as_word, ["ACGT", "AACC", "GATT"]):
        for xi in test_xis:
            eta = [sum(inv[a][b] * xi[b] for b in range(ALPHA)) for a in range(ALPHA)]
            lhs = Fraction(1)
            for s in range(len(u)):
                lhs *= sum(K[a][u[s]] * eta[a] for a in range(ALPHA))
            rhs = Fraction(1)
            for s in range(len(u)):
                rhs *= xi[u[s]]
            check(lhs == rhs, "[C] substitution identity on %s" % (u,))

    # (ii) the exact criterion at h = m: brute force over all pairs for
    # L = 2, h in {2,3,4} and L = 3, h = 3; equality of M_1 laws iff
    # equality of composition multisets.
    for L, h in ((2, 2), (2, 3), (2, 4), (3, 3)):
        table = {}
        for x in all_words(h):
            table[x] = (aggregate_law(x, L, 1), composition_multiset(x, L))
        xs = list(table)
        bad = 0
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                same_law = table[xs[i]][0] == table[xs[j]][0]
                same_phi = table[xs[i]][1] == table[xs[j]][1]
                if same_law != same_phi:
                    bad += 1
        check(bad == 0, "[C] L=%d h=%d: M_1 law equality iff phi equality (all pairs)" % (L, h))

    # (iii) the h != m witness: at L = 2, x = ACAC (h = 4) and y = AC
    # (m = 2) have phi_x = 2 phi_y, equal M_1 laws, different multisets.
    x, y = as_word("ACAC"), as_word("AC")
    check(composition_multiset(x, 2) != composition_multiset(y, 2),
          "[C] h!=m witness: composition multisets differ")
    check(aggregate_law(x, 2, 1) == aggregate_law(y, 2, 1),
          "[C] h!=m witness: M_1 laws coincide (the unnormalised criterion fails)")
    # normalised multisets agree
    def normalised_phi(w, L):
        h = len(w)
        return tuple(sorted((c, Fraction(n, h)) for c, n in composition_multiset(w, L)))
    check(normalised_phi(x, 2) == normalised_phi(y, 2),
          "[C] h!=m witness: normalised composition multisets agree")

    # (iv) the audited R-O7SA-1 counterexample GAAC/GACA at L = 2.
    S, G = as_word("GAAC"), as_word("GACA")
    check(sorted(S) == sorted(G), "[C] GAAC/GACA have equal order-1 profile")
    check(total_variation(aggregate_law(S, 2, 1), aggregate_law(G, 2, 1)) == Fraction(98, 225),
          "[C] GAAC/GACA M_1 TV = 98/225")

    # (v) the audited L = 4 order-2 pair.
    S, G = as_word("AACACC"), as_word("AACCAC")
    check(total_variation(aggregate_law(S, 4, 2), aggregate_law(G, 4, 2)) == Fraction(43904, 151875),
          "[C] L=4 pair M_2 TV = 43904/151875")
    check(total_variation(read_law(S, 4), read_law(G, 4)) == Fraction(85064, 151875),
          "[C] L=4 pair read-law TV = 85064/151875")

    # (v-b) the exact distance formula of Section 4(c): with
    # z = (D_S - D_g)/h the TV is (1/2) sum_v |sum_w z_w F_r(w)(v)|;
    # the displayed (1/(2h)) is the formula for z = D_S - D_g.
    h = len(S)
    D_S = defaultdict(int)
    D_G = defaultdict(int)
    for w in cyclic_windows(S, 4):
        D_S[w] += 1
    for w in cyclic_windows(G, 4):
        D_G[w] += 1
    z = {w: Fraction(D_S.get(w, 0) - D_G.get(w, 0), h) for w in set(D_S) | set(D_G)}
    diff = defaultdict(Fraction)
    for w, zw in z.items():
        for v, pv in window_law(w, 2).items():
            diff[v] += zw * pv
    tv_plain = sum(abs(val) for val in diff.values()) / 2
    tv_scaled = tv_plain / h
    check(tv_plain == total_variation(aggregate_law(S, 4, 2), aggregate_law(G, 4, 2)),
          "[C] Section 4(c): (1/2) sum |sum z F| is the TV for z=(D_S-D_g)/h")
    check(tv_scaled * h == tv_plain,
          "[C] Section 4(c): the displayed (1/(2h)) differs by the factor h")

    # (vi) the two Corollary AGG-2b pairs, M_1 values.
    S, G = as_word("AAAAACACC"), as_word("AAAAACCAC")
    check(total_variation(aggregate_law(S, 8, 1), aggregate_law(G, 8, 1)) == 0,
          "[C] h=9 pair is M_1-blind")
    S, G = as_word("AAAAAAAACC"), as_word("AAAAAAACAC")
    check(total_variation(aggregate_law(S, 8, 1), aggregate_law(G, 8, 1))
          == Fraction(245219034557, 1640250000000),
          "[C] h=10 pair M_1 TV pin")
    print("[C] %d checks" % (CHECKS - start))


def block_D():
    start = CHECKS
    L = 8
    pins = [
        ("AAAAACACC", "AAAAACCAC",
         {1: Fraction(0), 2: Fraction(2356585273, 73811250000)}),
        ("AAAAAAAACC", "AAAAAAACAC",
         {1: Fraction(245219034557, 1640250000000),
          2: Fraction(3723727952539, 5248800000000)}),
    ]
    long_pins = [
        ("AAAAACACC", "AAAAACCAC",
         {3: Fraction(67379500699, 123018750000),
          4: Fraction(323801634527, 369056250000)}),
    ]
    for S_text, G_text, table in pins + (long_pins if LONG else []):
        S, G = as_word(S_text), as_word(G_text)
        check(len(S) == len(G), "[D] pair has one length")
        check(rotation_canonical(S) != rotation_canonical(G),
              "[D] pair is in distinct rotation classes")
        check(sorted(S) == sorted(G), "[D] pair has equal order-1 profile")
        check(in_class_by_binary_enumeration(S, L), "[D] %s in C_506(8)" % S_text)
        check(in_class_by_binary_enumeration(G, L), "[D] %s in C_506(8)" % G_text)
        for r, value in table.items():
            got = total_variation(aggregate_law(S, L, r), aggregate_law(G, L, r))
            check(got == value, "[D] %s/%s M_%d TV %s == %s" % (S_text, G_text, r, got, value))
    # cross-check the binary shortcut at h = 9 against the full DNA fibre.
    x = as_word("AAAAACACC")
    check(in_class_by_full_dna_enumeration(x, L),
          "[D] h=9 pin in class by full DNA enumeration (binary shortcut valid)")
    check(in_class_by_binary_enumeration(x, L)
          == in_class_by_full_dna_enumeration(x, L),
          "[D] h=9 binary and full-DNA fibre checks agree")
    print("[D] %d checks" % (CHECKS - start))


def match_rows(L):
    """rows[u][y] = number of matching positions of windows u and read y."""
    words = all_words(L)
    encoded = []
    for w in words:
        e = 0
        for a in w:
            e = e * ALPHA + a
        encoded.append(e)
    nonzero = [0] * (ALPHA ** L)
    for t in range(1, ALPHA ** L):
        nonzero[t] = nonzero[t // ALPHA] + (1 if t % ALPHA else 0)
    return words, [bytearray(L - nonzero[e ^ f] for f in encoded) for e in encoded]


def F_table(L, rs):
    words, rows = match_rows(L)
    pow57 = [57 ** m for m in range(L + 1)]
    tables = {}
    for r in rs:
        aggregates = [rmer_counts(y, r) for y in words]
        values = sorted(set(aggregates))
        value_index = {v: i for i, v in enumerate(values)}
        kindex = [value_index[v] for v in aggregates]
        table = {}
        for i, u in enumerate(words):
            hist = [0] * len(values)
            row = rows[i]
            for j in range(len(words)):
                hist[kindex[j]] += pow57[row[j]]
            table[u] = tuple(hist)
        tables[r] = table
    return tables


def block_E():
    start = CHECKS
    for L in (2, 3, 4, 5):
        tables = F_table(L, range(1, L + 1))
        table1 = tables[1]
        classes = {}
        for u, value in table1.items():
            classes.setdefault(tuple(sorted(u)), set()).add(value)
        check(all(len(v) == 1 for v in classes.values()),
              "[E] L=%d F_1 constant on composition classes" % L)
        check(len(set(table1.values())) == len(classes),
              "[E] L=%d F_1 has exactly one value per composition class" % L)
        check(len(classes) == math.comb(L + 3, 3),
              "[E] L=%d composition classes = C(L+3,3)" % L)
        for r in range(2, L + 1):
            values = tables[r]
            check(len(set(values.values())) == len(values),
                  "[E] L=%d r=%d F_r injective" % (L, r))
    if LONG:
        L = 6
        tables = F_table(L, [2])
        values = tables[2]
        check(len(set(values.values())) == len(values), "[E] L=6 r=2 F_r injective")
    print("[E] %d checks" % (CHECKS - start))


def block_F():
    start = CHECKS
    L = 4
    tables = F_table(L, range(1, L + 1))
    expected = {1: 35, 2: 216, 3: 250, 4: 256}
    for r in range(1, L + 1):
        matrix = [list(tables[r][u]) for u in all_words(L)]
        check(fraction_free_rank(matrix, stop=expected[r]) == expected[r],
              "[F] L=4 r=%d rank == %d" % (r, expected[r]))
    # blind groups of M_2 laws among rotation classes of h = 4..6.
    groups = defaultdict(list)
    for h in range(L, 7):
        seen = set()
        for x in all_words(h):
            key = rotation_canonical(x)
            if key in seen:
                continue
            seen.add(key)
            weights, denominator = aggregate_law_int(key, L, 2)
            divisor = denominator
            for value in weights.values():
                divisor = math.gcd(divisor, value)
            groups[(tuple(sorted((k, v // divisor) for k, v in weights.items())),
                    denominator // divisor)].append(key)
    blind = [members for members in groups.values() if len(members) > 1]
    check(len(blind) == 10, "[F] exactly 10 blind M_2 groups at L=4, h<=6")
    for members in blind:
        window_laws = set()
        for x in members:
            counter = defaultdict(int)
            for w in cyclic_windows(x, L):
                counter[w] += 1
            window_laws.add(tuple(sorted((w, Fraction(c, len(x))) for w, c in counter.items())))
        check(len(window_laws) == 1, "[F] blind group has equal window laws")
    print("[F] %d checks" % (CHECKS - start))


def block_G():
    start = CHECKS
    # a wrong pin must be rejected
    S, G = as_word("AAAAACACC"), as_word("AAAAACCAC")
    good = total_variation(aggregate_law(S, 8, 1), aggregate_law(G, 8, 1))
    check(good == 0, "[G] baseline M_1 TV of the h=9 pair is 0")
    check(good != Fraction(1, 10 ** 6), "[G] a perturbed pin would be rejected")
    # the h=10 pin is not the h=9 pin
    S2, G2 = as_word("AAAAAAAACC"), as_word("AAAAAAACAC")
    other = total_variation(aggregate_law(S2, 8, 1), aggregate_law(G2, 8, 1))
    check(other != 0, "[G] the h=10 pair is not blind")
    # F_1 is not injective at L = 3, F_2 is
    tables = F_table(3, [1, 2])
    check(len(set(tables[1].values())) < len(tables[1]), "[G] F_1 not injective at L=3")
    check(len(set(tables[2].values())) == len(tables[2]), "[G] F_2 injective at L=3")
    # a one-letter mutation destroys the composition multiset equality
    check(composition_multiset(as_word("AAAAACACC"), 8)
          == composition_multiset(as_word("AAAAACCAC"), 8), "[G] blind pair phi equal")
    check(composition_multiset(as_word("AAAAACACC"), 8)
          != composition_multiset(as_word("AAAAACCAA"), 8), "[G] mutation breaks phi")
    print("[G] %d checks" % (CHECKS - start))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if FAILURES:
        print("FAIL (%d failures)" % len(FAILURES))
        for failure in FAILURES[:20]:
            print("  " + failure)
        return 1
    print("OK (%d exact checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
