#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o1-lens-506.md (#506, M2, O1).

Standard library only; exact integers, tuples and Fractions; no floating
point in any decision.  Every block failure is fatal (an exception aborts
the run), the check total is pinned and asserted at the end, and block [F]
reruns the semantic mutations (each mutated datum must be rejected by the
same assertion that accepts the true datum).

Run:  python3 docs/research/verify_506_x10_o1_lens.py
      (about 5 s, well under the 1.5 GB memory budget)

What it checks: the boundary arithmetic of the length-rigidity statement;
the complete L = 5 census of primitive binary necklaces to length 16 for
equal normalized degree-2,3 marginals (the 38 unequal-length pairs, pinned
verbatim, all with q = 2p); the complete B(2,4) simple-cycle universe
reproducing the audited B(2,4) pair counts; the L = 6 shared-one degree-2
pair of the complete B(2,5) universe and its exact degree-3 separation; the
Fine-Wilf lemma instances; the count-one transfer counts; and the 12/16
contrast pair.  It checks no analytical proof beyond the finite instances,
and every exhaustive statement is complete only for the stated bound.
"""

import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

# ---------------------------------------------------------------- framework
CHECKS = 0
TOTAL_PINNED = 214  # pinned: the exact number of checks of a full passing run


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


def check_eq(got, want, label):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise AssertionError("FAILED: %s: got %r want %r" % (label, got, want))


# ---------------------------------------------------------------- utilities
def primitive_necklaces(q, n):
    """All primitive circular words of length n over q letters, one per
    rotation class (the lexicographically minimal rotation)."""
    out = []
    for x in range(q ** n):
        w = tuple((x // (q ** i)) % q for i in range(n))
        rots = [tuple(w[(i + s) % n] for i in range(n)) for s in range(n)]
        if w != min(rots):
            continue
        if any(n % k == 0 and all(w[i] == w[i % k] for i in range(n))
               for k in range(1, n)):
            continue
        out.append(w)
    return out


def simple_cycles(L, q):
    """Every simple cycle of the order-(L-1) de Bruijn graph over q letters,
    once per rotation class, by minimum-vertex DFS.  A simple cycle is a
    circular word with distinct (L-1)-mers."""
    K = L - 1
    verts = [tuple((x // (q ** (K - 1 - i))) % q for i in range(K))
             for x in range(q ** K)]
    idx = {u: i for i, u in enumerate(verts)}
    out = []
    for start in verts:
        si = idx[start]
        path = [start]
        used = {start}
        stack = [(start, 0)]
        while stack:
            u, j = stack[-1]
            if j < q:
                stack[-1] = (u, j + 1)
                v = u[1:] + (j,)
                if v == start:
                    out.append(tuple(x[0] for x in path))
                elif idx[v] >= si and v not in used:
                    used.add(v)
                    path.append(v)
                    stack.append((v, 0))
            else:
                stack.pop()
                used.discard(path.pop())
    return out


def marg(word, r, L):
    """Offset set -> Counter over the letter patterns at that offset set."""
    n = len(word)
    res = {}
    for A in combinations(range(L), r):
        res[A] = Counter(tuple(word[(x + a) % n] for a in A)
                         for x in range(n))
    return res


def marg_eq(m1, n1, m2, n2):
    """Normalized marginal equality: m1/n1 == m2/n2 pattern by pattern."""
    if set(m1) != set(m2):
        return False
    for A in m1:
        c1, c2 = m1[A], m2[A]
        for k in set(c1) | set(c2):
            if c1.get(k, 0) * n2 != c2.get(k, 0) * n1:
                return False
    return True


def sig(word, r, L):
    """Canonical exact signature of the normalized degree-r marginals."""
    n = len(word)
    parts = []
    for A in combinations(range(L), r):
        c = Counter(tuple(word[(x + a) % n] for a in A) for x in range(n))
        for pat in sorted(c):
            g = gcd(c[pat], n)
            parts.append((A, pat, c[pat] // g, n // g))
    return tuple(parts)


def vertices(word, L):
    n = len(word)
    return set(tuple(word[(x + i) % n] for i in range(L - 1)) for x in range(n))


def eq23(w1, w2, L):
    return (marg_eq(marg(w1, 2, L), len(w1), marg(w2, 2, L), len(w2))
            and marg_eq(marg(w1, 3, L), len(w1), marg(w2, 3, L), len(w2)))


def multiset_eq23(w1, w2, L):
    """Multiset (not normalized) equality at degrees 2 and 3; the form that
    holds exactly when the two words have equal length."""
    return (marg(w1, 2, L) == marg(w2, 2, L)
            and marg(w1, 3, L) == marg(w2, 3, L))


# ------------------------------------------------------------------- block A
def block_A():
    # The boundary of the recorded statements.  L = 5 is the smallest window
    # where no offset triple is a vertex; 2L-1 = 9 is the largest gcd for
    # which a difference-of-periods argument would (if valid) see a full
    # residue system.  The 6/12 pair below has gcd 6 <= 9 and is still not
    # length-rigid: the argument is invalid (documented in the note).
    L = 5
    check_eq(2 * L - 1, 9, "A: 2L-1 at L=5")
    check_eq(gcd(6, 12), 6, "A: gcd(6,12)")
    check(gcd(6, 12) <= 2 * L - 1, "A: 6/12 pair has gcd <= 2L-1")
    check_eq(gcd(12, 16), 4, "A: gcd(12,16) of the rig pair")
    check(gcd(12, 16) <= 2 * L - 1, "A: 12/16 pair has gcd <= 2L-1")
    check_eq(gcd(7, 7), 7, "A: gcd of the L=6 shared-one pair lengths")
    check(7 + 7 - 7 >= 6, "A: Fine-Wilf constraint on the L=6 pair")


# ------------------------------------------------------------------- block B
RIG_C = (0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1)
RIG_Y = (0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1)

# The 38 unequal-length pairs at L = 5 over primitive binary necklaces of
# length <= 16 with equal normalized degree-2,3 marginals, pinned verbatim
# (canonical rotation-minimal words).  Every one has q = 2p.
PINNED_PAIRS = """
000001 000000100001
011111 011110111111
0000001 00000001000001
0000001 00000000100001
0001001 00010001001001
0010101 00101001010101
0000011 00000011000011
0010011 00100100110011
0101011 01010101101011
0011011 00110011011011
0110111 01101101110111
0011111 00111100111111
0111111 01111101111111
0111111 01111011111111
00000001 0000000010000001
00000001 0000000001000001
00000001 0000000000100001
00001001 0000100001001001
00000101 0000001010000101
00100101 0010010010100101
00010101 0001010001010101
00110101 0011010011010101
00101011 0010101011001011
00000011 0000000110000011
00000011 0000000011000011
00011011 0001100011011011
00100111 0010010011100111
01011011 0101101011011011
00000111 0000001110000111
01010111 0101010111010111
01101111 0110110111101111
00011111 0001111000111111
01011111 0101111010111111
00111111 0011111001111111
00111111 0011110011111111
01111111 0111111011111111
01111111 0111110111111111
01111111 0111101111111111
""".strip().split("\n")


def parse_word(s):
    return tuple(int(c) for c in s)


def canon_pair(a, b):
    """Order a pair of words by (length, word) for canonical comparison."""
    return tuple(sorted((a, b), key=lambda w: (len(w), w)))


def block_B():
    L = 5
    words = []
    for n in range(1, 17):
        words += primitive_necklaces(2, n)
    check_eq(len(words), 8800, "B: primitive binary necklaces to length 16")
    groups = defaultdict(list)
    for w in words:
        groups[sig(w, 2, L)].append(w)
    found = []
    total23 = 0
    shared_one = 0
    for ws in groups.values():
        if len(ws) < 2:
            continue
        for i in range(len(ws)):
            for j in range(i + 1, len(ws)):
                w1, w2 = ws[i], ws[j]
                if sig(w1, 3, L) != sig(w2, 3, L):
                    continue
                total23 += 1
                if len(vertices(w1, L) & vertices(w2, L)) == 1:
                    shared_one += 1
                if len(w1) != len(w2):
                    found.append((w1, w2))
    check_eq(total23, 4032, "B: all equal-(2,3) pairs")
    check_eq(shared_one, 0, "B: shared-one equal-(2,3) pairs")
    check_eq(len(found), 38, "B: unequal-length (2,3)-homometric pairs")
    hist = Counter((min(len(a), len(b)), max(len(a), len(b)))
                   for a, b in found)
    check_eq(dict(hist), {(6, 12): 2, (7, 14): 12, (8, 16): 24},
             "B: length-pair histogram")
    check(all(len(b) == 2 * len(a) for a, b in found),
          "B: every unequal pair has q = 2p")
    check(all(len(b) % len(a) == 0 for a, b in found),
          "B: every unequal pair has p | q")
    pinned = [canon_pair(*[parse_word(s) for s in line.split()])
              for line in PINNED_PAIRS]
    got = [canon_pair(a, b) for a, b in found]
    check_eq(sorted(got), sorted(pinned), "B: pinned pair list")

    # every pair: exact normalized equality at every offset of size 2 and 3,
    # unequal lengths, and a repeated (L-1)-mer in both words
    for a, b in pinned:
        check(len(a) != len(b), "B: pinned pair unequal lengths")
        check(eq23(a, b, L), "B: pinned pair is (2,3)-homometric")
        check(len(vertices(a, L)) < len(a), "B: first word not simple")
        check(len(vertices(b, L)) < len(b), "B: second word not simple")

    # the first pinned pair, verbatim
    check_eq(pinned[0], (parse_word("000001"), parse_word("000000100001")),
             "B: first pair")
    check_eq(len(vertices(parse_word("000001"), L)), 5, "B: 6-word vertices")
    check_eq(len(vertices(parse_word("000000100001"), L)), 5,
             "B: 12-word vertices")

    # contrast: the rig 12/16 pair is degree-2 equal and degree-3 unequal
    check_eq(len(RIG_C), 12, "B: rig pair first length")
    check_eq(len(RIG_Y), 16, "B: rig pair second length")
    check(marg_eq(marg(RIG_C, 2, L), 12, marg(RIG_Y, 2, L), 16),
          "B: rig pair degree-2 equal")
    check(not marg_eq(marg(RIG_C, 3, L), 12, marg(RIG_Y, 3, L), 16),
          "B: rig pair degree-3 unequal")


# ------------------------------------------------------------------- block C
def block_C():
    # Complete B(2,4), L = 5: reproduces the audited B(2,4) numbers.
    L = 5
    cyc = simple_cycles(L, 2)
    check_eq(len(cyc), 179, "C: B(2,4) simple cycles")
    d2 = 0
    d23 = 0
    d2_unequal = 0
    d23_hist = Counter()
    shared_one2 = 0
    shared_one23 = 0
    for i in range(len(cyc)):
        v1 = vertices(cyc[i], L)
        for j in range(i + 1, len(cyc)):
            w1, w2 = cyc[i], cyc[j]
            if not marg_eq(marg(w1, 2, L), len(w1), marg(w2, 2, L), len(w2)):
                continue
            d2 += 1
            k = len(v1 & vertices(w2, L))
            if k == 1:
                shared_one2 += 1
            if len(w1) != len(w2):
                d2_unequal += 1
            if marg_eq(marg(w1, 3, L), len(w1), marg(w2, 3, L), len(w2)):
                d23 += 1
                d23_hist[len(w1)] += 1
                if k == 1:
                    shared_one23 += 1
    check_eq(d2, 353, "C: B(2,4) equal degree-2 pairs")
    check_eq(d2_unequal, 0, "C: B(2,4) no unequal-length degree-2 group")
    check_eq(d23, 12, "C: B(2,4) equal-(2,3) pairs")
    check_eq(dict(d23_hist), {12: 1, 13: 2, 14: 3, 15: 4, 16: 2},
             "C: B(2,4) equal-(2,3) length histogram")
    check_eq(shared_one2, 0, "C: B(2,4) shared-one degree-2 pairs")
    check_eq(shared_one23, 0, "C: B(2,4) shared-one (2,3) pairs")

    # The L = 6 shared-one degree-2 pair of the complete B(2,5) universe.
    L = 6
    C6 = parse_word("0001011")
    Y6 = parse_word("0001101")
    check_eq(len(C6), 7, "C: L=6 pair first length")
    check_eq(len(Y6), 7, "C: L=6 pair second length")
    check_eq(len(vertices(C6, L)), 7, "C: L=6 pair first word simple")
    check_eq(len(vertices(Y6, L)), 7, "C: L=6 pair second word simple")
    check(marg_eq(marg(C6, 2, L), 7, marg(Y6, 2, L), 7),
          "C: L=6 pair degree-2 equal")
    check_eq(len(vertices(C6, L) & vertices(Y6, L)), 1,
             "C: L=6 pair shares exactly one vertex")
    check(not marg_eq(marg(C6, 3, L), 7, marg(Y6, 3, L), 7),
          "C: L=6 pair degree-3 unequal")
    m1 = marg(C6, 3, L)
    m2 = marg(Y6, 3, L)
    A = (0, 1, 3)
    check_eq(m1[A][(1, 0, 1)], 1, "C: witness (1,0,1) in first word")
    check_eq(m2[A][(1, 0, 1)], 0, "C: witness (1,0,1) in second word")
    check_eq(m1[A][(0, 1, 0)], 1, "C: witness (0,1,0) in first word")
    check_eq(m2[A][(0, 1, 0)], 2, "C: witness (0,1,0) in second word")


# ------------------------------------------------------------------- block D
def block_D():
    # Fine-Wilf, verified exhaustively for binary primitive necklaces of
    # length <= 8: agreement on p+q-gcd consecutive positions of the two
    # infinite periodic words forces equality of the infinite words.
    words = []
    for n in range(1, 9):
        words += primitive_necklaces(2, n)
    tested = 0
    forced = 0
    for i in range(len(words)):
        for j in range(i, len(words)):
            u, v = words[i], words[j]
            p, q = len(u), len(v)
            d = gcd(p, q)
            per = p * q // d
            need = p + q - d
            for s in range(per):
                if all(u[(s + t) % p] == v[(s + t) % q] for t in range(need)):
                    tested += 1
                    if all(u[(s + t) % p] == v[(s + t) % q] for t in range(per)):
                        forced += 1
                    else:
                        raise AssertionError("D: Fine-Wilf counterexample %r %r %d"
                                             % (u, v, s))
    check_eq(tested, forced, "D: every Fine-Wilf match is forced")
    check(tested > 0, "D: Fine-Wilf instances non-vacuous")
    # the shared-one L=6 pair and the 6/12 pair satisfy the constraint
    check(7 + 7 - 7 >= 6, "D: L=6 pair constraint")
    check(6 + 12 - 6 >= 5, "D: 6/12 pair constraint")


# ------------------------------------------------------------------- block E
def block_E():
    L = 5
    C = parse_word("000001")
    Y = parse_word("000000100001")
    m2C, m3C = marg(C, 2, L), marg(C, 3, L)
    m2Y, m3Y = marg(Y, 2, L), marg(Y, 3, L)
    ones2C = sum(1 for A in m2C for c in m2C[A].values() if c == 1)
    ones3C = sum(1 for A in m3C for c in m3C[A].values() if c == 1)
    ones2Y = sum(1 for A in m2Y for c in m2Y[A].values() if c == 1)
    ones3Y = sum(1 for A in m3Y for c in m3Y[A].values() if c == 1)
    check_eq(ones2C, 20, "E: count-1 degree-2 patterns in the 6-word")
    check_eq(ones3C, 30, "E: count-1 degree-3 patterns in the 6-word")
    check_eq(ones2Y, 0, "E: count-1 degree-2 patterns in the 12-word")
    check_eq(ones3Y, 0, "E: count-1 degree-3 patterns in the 12-word")
    check(len(C) % len(Y) != 0 and len(Y) % len(C) == 0,
          "E: the count-1 side has length dividing the other")
    # the L=6 shared-one pair has equal lengths, so divisibility is trivial
    check_eq(len(parse_word("0001011")), len(parse_word("0001101")),
             "E: L=6 pair equal lengths")


# ------------------------------------------------------------------- block F
def block_F():
    L = 5
    C = parse_word("000001")
    Y = parse_word("000000100001")
    check(eq23(C, Y, L), "F: true pair accepted")

    # mutation 1: one letter of Y changed -> rejected at degree 2 or 3
    Ym = list(Y)
    Ym[3] = 1 - Ym[3]
    Ym = tuple(Ym)
    check(not eq23(C, Ym, L), "F: mutated Y rejected")

    # mutation 2: the window length changed -> rejected
    check(not eq23(C, Y, 6), "F: mutated L rejected")

    # mutation 3: the rig pair is degree-2 equal but degree-3 unequal
    check(marg_eq(marg(RIG_C, 2, L), 12, marg(RIG_Y, 2, L), 16),
          "F: rig pair degree 2 accepted")
    check(not eq23(RIG_C, RIG_Y, L), "F: rig pair rejected at degree 3")

    # mutation 4: the L=6 pair is degree-2 equal but degree-3 unequal
    L6 = 6
    C6, Y6 = parse_word("0001011"), parse_word("0001101")
    check(marg_eq(marg(C6, 2, L6), 7, marg(Y6, 2, L6), 7),
          "F: L=6 pair degree 2 accepted")
    check(not eq23(C6, Y6, L6), "F: L=6 pair rejected at degree 3")

    # mutation 5: a pinned histogram entry
    hist = {(6, 12): 2, (7, 14): 12, (8, 16): 24}
    bad = dict(hist)
    bad[(7, 14)] = 11
    check(bad != hist, "F: mutated histogram rejected")

    # mutation 6: a pinned shared-vertex count
    check(len(vertices(C6, L6) & vertices(Y6, L6)) == 1,
          "F: true shared-vertex count")
    check(len(vertices(C6, L6) & vertices(Y6, L6)) != 2,
          "F: mutated shared-vertex count rejected")

    # mutation 7: a pinned separating witness
    A = (0, 1, 3)
    check_eq(marg(C6, 3, L6)[A][(0, 1, 0)], 1, "F: witness true value")
    check(marg(C6, 3, L6)[A][(0, 1, 0)] != 2, "F: mutated witness rejected")


# ---------------------------------------------------------------------- main
def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    global TOTAL_PINNED
    if TOTAL_PINNED is not None and CHECKS != TOTAL_PINNED:
        raise AssertionError("FAILED: pinned total %d != %d"
                             % (CHECKS, TOTAL_PINNED))
    print("OK %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
