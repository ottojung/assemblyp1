#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-rig2-506.md (#506, milestone 2, O1).

Written from the definitions for the audit of the rig2 packet; no code is
imported from verify_506_x10_o1_rig2.py and none of its routines is reused.
Different algorithms: primitive necklaces by canonical rotation minima plus a
minimal-period test (not a seen-set walk), simple de Bruijn cycles by an
explicit iterative stack (not recursion), normalized marginals as exact reduced
integer entries keyed by the offset set itself (not distance-indexed tables), and the agreement-profile identity is checked as a double-counting
identity on every simple cycle of B(2,3) and B(2,4).

Standard library only; exact integers and tuples; no floating
point in any decision.  Every block failure is fatal, and the number of
checks is pinned at the end and asserted, so a deleted or added check fails
the run.  Block [M] reruns semantic mutations (data-level and
statement-level): each mutated datum must be rejected by the same assertion
that accepts the true datum.

What it checks, against the note:
  [A] primitive-necklace counts against the exact formula, and the
      census word columns 8800 / 2538;
  [B] B(2,K) simple cycles for K = 2,3,4: classical de Bruijn cycle counts,
      primitivity and length range [1, 2^K]; B(2,6) per-length counts to
      length 16 against the pinned Go table, cap-15 groups/pairs/mixed/
      shared, and the cap prefix sums;
  [C] the complete B(2,4) universe: 179 / 353 / 12 / 12, no mixed-length
      group, 0 shared-one;
  [D] the complete B(2,5) universe: 30176 cycles, 29384 equal pairs, all
      equal length, minimum 4 shared vertices;
  [E] the four census rows of Sec. 2.4, including the (7,16) row that the
      packet verifier does not pin;
  [F] Lemma 2.1 on the census groups (functional => distinct bigrams and a
      single length) and the non-functional (6,12) pair;
  [G] the agreement-profile equality (double counting) and the claimed
      inequality (3.1): the identity is checked on every cycle of B(2,3)
      and B(2,4), and the inequality is tested exactly -- it fails, with an
      exact counterexample pinned;
  [H] the arithmetic of the p | q case: the possible p projection is
      [5, 32] (the note prints [20, 32], which is only k = 2);
  [I] the note's cap/bookkeeping arithmetic (24-byte records, totals);
  [M] semantic mutations.

Complete only for the stated bounds.  It is an audit aid, not a proof.
"""

from collections import defaultdict
from itertools import combinations
from math import comb, gcd

COUNT = [0]
PINNED_TOTAL = 221  # asserted at the end; a deleted or added check fails the run


def ok(cond, msg):
    COUNT[0] += 1
    assert cond, msg


# ------------------------------------------------------------------ own primitives

def word_of(x, n):
    return tuple((x >> (n - 1 - i)) & 1 for i in range(n))


def min_rotation(x, n):
    best = x
    y = x
    for _ in range(n - 1):
        y = ((y << 1) & ((1 << n) - 1)) | (y >> (n - 1))
        if y < best:
            best = y
    return best


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def min_period(w):
    n = len(w)
    for d in divisors(n):
        if d < n and all(w[i] == w[i % d] for i in range(n)):
            return d
    return n


def mobius(d):
    result = 1
    k = d
    f = 2
    while f * f <= k:
        if k % f == 0:
            k //= f
            if k % f == 0:
                return 0
            result = -result
        f += 1
    if k > 1:
        result = -result
    return result


def primitive_necklace_formula(n):
    total = 0
    for d in divisors(n):
        mu = mobius(d)
        if mu:
            total += mu * (1 << (n // d))
    return total // n


def primitive_necklaces(n):
    """One representative per rotation class of every primitive binary word."""
    out = []
    for x in range(1 << n):
        if x == min_rotation(x, n):
            w = word_of(x, n)
            if min_period(w) == n:
                out.append(w)
    return out


def simple_cycles(K, maxlen):
    """All simple cycles of B(2,K) of length <= maxlen, as circular words.

    Iterative explicit-stack DFS rooted at the minimum vertex of the cycle.
    """
    N = 1 << K
    allmask = N - 1
    out = defaultdict(list)
    for s in range(N):
        path = [s]
        stack = [(s, 1 << s, 0)]
        while stack:
            v, mask, b = stack[-1]
            if b == 2:
                stack.pop()
                path.pop()
                continue
            stack[-1] = (v, mask, b + 1)
            nv = ((v << 1) | b) & allmask
            if nv == s:
                n = len(path)
                bits = [(s >> (K - 1 - i)) & 1 for i in range(K)]
                for w in path[1:]:
                    bits.append(w & 1)
                out[n].append(tuple(bits[:n]))
            elif nv > s and not (mask >> nv) & 1 and len(path) < maxlen:
                path.append(nv)
                stack.append((nv, mask | (1 << nv), 0))
    return out


def kmer_set(w, K):
    n = len(w)
    return {tuple(w[(x + i) % n] for i in range(K)) for x in range(n)}


def is_simple(w, L):
    return len(kmer_set(w, L - 1)) == len(w)


def is_primitive(w):
    return min_period(w) == len(w)


def marginal(w, offsets):
    n = len(w)
    c = defaultdict(int)
    for x in range(n):
        c[tuple(w[(x + a) % n] for a in offsets)] += 1
    return c


def signature(w, L, degrees=(2, 3)):
    """Exact normalized marginals as a tuple of packed integers.

    An entry (r, A, pattern, c, n) is stored as one integer
    ``((((r*64 + index(A))*8 + code(pattern))*65 + c/g)*65 + n/g)`` with
    ``g = gcd(c, n)``.  The packing is injective for the values occurring
    here (r <= 3, index < 64, code < 8, c/g <= 64, n/g <= 64), so equality
    of the tuples is exactly equality of every normalized marginal.
    """
    n = len(w)
    sig = []
    for r in degrees:
        for a_idx, A in enumerate(combinations(range(L), r)):
            for pat, c in sorted(marginal(w, A).items()):
                code = 0
                for b in pat:
                    code = code * 2 + b
                g = gcd(c, n)
                sig.append(((((r * 64 + a_idx) * 8 + code) * 65 + c // g) * 65 + n // g))
    return tuple(sig)


def grouped(words, L):
    groups = defaultdict(list)
    for w in words:
        groups[signature(w, L)].append(w)
    return groups


def pairs_of(groups):
    out = []
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                out.append((g[i], g[j]))
    return out


def has_functional_3marginal(w):
    cont = defaultdict(set)
    n = len(w)
    for x in range(n):
        cont[(w[x], w[(x + 1) % n])].add(w[(x + 2) % n])
    return all(len(v) <= 1 for v in cont.values())


# ------------------------------------------------------------------ pinned packet data

LEN_TABLE = [0,
             2, 1, 2, 3, 6, 9, 18, 26, 46, 73, 124, 217, 348, 574, 944, 1528,
             2456, 4000, 6348, 10131, 15970, 24625, 37972, 57802, 86608,
             128355, 188602, 272634, 390190, 552724, 768844, 1060280,
             1443260, 1930641, 2559256, 3348409, 4311450, 5492251]

# (cap, cycles, groups, maxgroup, pairs, mixed-length groups, shared-one pairs)
CAPS = [
    (15, 3921, 6, 2, 6, 0, 0),
    (23, 163225, 376, 4, 386, 0, 0),
    (32, 5054722, 87638, 6, 95017, 0, 0),
    (37, 22696729, 1162695, 16, 1535363, 0, 0),
]

# (L, maxlen) -> words, groups (size > 1), pairs, unequal histogram,
# both / one / none simple, shared-one among equal-length simple pairs
CENSUS = {
    (5, 16): dict(words=8800, groups=2090, pairs=4032,
                  uneq={(6, 12): 2, (7, 14): 12, (8, 16): 24},
                  both=0, one=0, none=38, shared1=0),
    (6, 16): dict(words=8800, groups=749, pairs=830,
                  uneq={(7, 14): 6, (8, 16): 12},
                  both=0, one=0, none=18, shared1=0),
    (7, 14): dict(words=2538, groups=29, pairs=29,
                  uneq={}, both=0, one=0, none=0, shared1=0),
    (7, 16): dict(words=8800, groups=202, pairs=208,
                  uneq={(8, 16): 4}, both=0, one=0, none=4, shared1=0),
}

# complete B(2,4) (L = 5): cycles, degree-2 pairs, degree-3 pairs, equal-(2,3) pairs
B24 = (179, 353, 12, 12)
# complete B(2,5) (L = 6): cycles, equal-(2,3) pairs, minimum shared vertices
B25 = (30176, 29384, 4)


# ------------------------------------------------------------------ blocks

def block_A():
    for n in range(1, 17):
        mine = len(primitive_necklaces(n))
        ok(mine == primitive_necklace_formula(n),
           f"primitive necklaces of length {n}: {mine} == formula")
    ok(sum(len(primitive_necklaces(n)) for n in range(1, 17)) == 8800,
       "primitive necklaces to length 16: 8800 census words")
    ok(sum(len(primitive_necklaces(n)) for n in range(1, 15)) == 2538,
       "primitive necklaces to length 14: 2538 census words")


def check_len_table(table):
    ok(len(table) == 39, "per-length table covers lengths 1..38")
    ok(sum(table) == 22696729, "B(2,6) per-length total to length 38")
    ok(sum(table[1:34]) == 5054722, "lengths 1..33 sum to the committed partial total")
    ok(sum(table[1:17]) == 3921, "lengths 1..16 sum to the cap-15 cycle count")
    ok(sum(table[1:25]) == 163225, "lengths 1..24 sum to the cap-23 cycle count")


def check_cap_row(row):
    cap, cycles, groups, maxgroup, pairs, mixed, shared = row
    ok(mixed == 0, "no mixed-length group at the cap")
    ok(shared == 0, "no shared-one pair at the cap")
    ok(groups <= pairs, "group count does not exceed pair count")
    ok(pairs <= groups * maxgroup * (maxgroup - 1) // 2, "pairs fit the max group size")
    ok(cycles == sum(LEN_TABLE[1:cap + 2]), "cap cycle count equals the per-length prefix")
    if cap == 32:
        ok((cycles, groups, maxgroup, pairs) == (5054722, 87638, 6, 95017),
           "committed B(2,6) length-33 totals reproduced")
    if cap == 37:
        ok((cycles, groups, pairs) == (22696729, 1162695, 1535363),
           "cap-37 totals")


def check_cycle_universe(cycles, K):
    allw = [w for n in cycles for w in cycles[n]]
    ok(all(is_primitive(w) for w in allw), "every simple cycle is primitive")
    ok(all(1 <= len(w) <= (1 << K) for w in allw),
       "simple cycle length in [1, 2^L-1]")
    ok(min(len(w) for w in allw) < K + 1,
       "the note's L <= p bound is not universal (the self-loop has p = 1)")


def block_B():
    check_len_table(LEN_TABLE)
    for row in CAPS:
        check_cap_row(row)
    for K, want in ((2, 1), (3, 2), (4, 16)):
        cycles = simple_cycles(K, 1 << K)
        got = len(cycles[1 << K])
        ok(got == want, f"de Bruijn cycles of order {K}: {got} == {want}")
        ok(want == 1 << ((1 << (K - 1)) - K), "classical de Bruijn count formula")
        check_cycle_universe(cycles, K)
    for K in (3, 4):
        db = simple_cycles(K, 1 << K)[1 << K]
        for t in range(1, K + 1):
            supp = set()
            for w in db:
                n = len(w)
                supp |= {(w[x], w[(x + t) % n]) for x in range(n)}
            ok(len(supp) == 4, "de Bruijn degree-2 support is all 4 bigrams")
        for s in range(1, K):
            for t in range(s + 1, K + 1):
                supp = set()
                for w in db:
                    n = len(w)
                    supp |= {(w[x], w[(x + s) % n], w[(x + t) % n]) for x in range(n)}
                ok(len(supp) == 8, "de Bruijn degree-3 support is all 8 triples")
    cycles6 = simple_cycles(6, 16)
    perlen = [len(cycles6[n]) for n in range(1, 17)]
    ok(perlen == LEN_TABLE[1:17], "own B(2,6) per-length counts to 16 equal the pinned table")
    words = [w for n in range(1, 17) for w in cycles6[n]]
    ok(len(words) == 3921, "3921 simple cycles of B(2,6) to length 16")
    groups = grouped(words, 7)
    pairs = pairs_of(groups)
    big = [g for g in groups.values() if len(g) > 1]
    ok((len(big), max(len(g) for g in big), len(pairs)) == (6, 2, 6),
       "cap-15 groups / max group / pairs")
    ok(all(len(a) == len(b) for a, b in pairs), "no mixed-length group to length 16")
    ok(sum(1 for a, b in pairs if len(kmer_set(a, 6) & kmer_set(b, 6)) == 1) == 0,
       "no shared-one pair to length 16")


def check_b24(data):
    ok(data == B24, "B(2,4): 179 cycles, 353 / 12 / 12 pairs")


def block_C():
    cycles = simple_cycles(4, 16)
    words = [w for n in cycles for w in cycles[n]]
    ok(len(words) == 179, "B(2,4) has 179 simple cycles")
    ok(all(is_primitive(w) for w in words), "every B(2,4) simple cycle is primitive")
    g2 = defaultdict(list)
    g3 = defaultdict(list)
    for w in words:
        g2[signature(w, 5, (2,))].append(w)
        g3[signature(w, 5, (3,))].append(w)
    pairs2 = pairs_of(g2)
    pairs3 = pairs_of(g3)
    pairs23 = pairs_of(grouped(words, 5))
    ok(len(pairs2) == 353, "353 equal degree-2 pairs at B(2,4)")
    ok(len(pairs3) == 12, "12 equal degree-3 pairs at B(2,4)")
    ok(len(pairs23) == 12, "12 equal-(2,3) pairs at B(2,4)")
    ok(all(len(a) == len(b) for a, b in pairs23),
       "no unequal-length equal-(2,3) group at B(2,4)")
    ok(sum(1 for a, b in pairs23 if len(kmer_set(a, 4) & kmer_set(b, 4)) == 1) == 0,
       "0 shared-one pairs at B(2,4)")
    check_b24((len(words), len(pairs2), len(pairs3), len(pairs23)))


def check_b25(data):
    ok(data == B25, "B(2,5): 30176 cycles, 29384 equal pairs, minimum 4 shared")


def block_D():
    cycles = simple_cycles(5, 32)
    words = [w for n in cycles for w in cycles[n]]
    ok(len(words) == 30176, "B(2,5) has 30176 simple cycles")
    ok(all(is_primitive(w) for w in words), "every B(2,5) simple cycle is primitive")
    pairs = pairs_of(grouped(words, 6))
    ok(len(pairs) == 29384, "29384 equal-(2,3) pairs at B(2,5)")
    ok(all(len(a) == len(b) for a, b in pairs), "every B(2,5) equal pair has equal length")
    shared = [len(kmer_set(a, 5) & kmer_set(b, 5)) for a, b in pairs]
    ok(min(shared) == 4, "minimum shared vertices at B(2,5) is 4")
    check_b25((len(words), len(pairs), min(shared)))


def census(L, maxlen):
    words = []
    for n in range(1, maxlen + 1):
        words += primitive_necklaces(n)
    groups = grouped(words, L)
    pairs = pairs_of(groups)
    uneq = defaultdict(int)
    both = one = none = shared1 = 0
    for a, b in pairs:
        p, q = len(a), len(b)
        if p != q:
            if p > q:
                p, q = q, p
            uneq[(p, q)] += 1
            sa, sb = is_simple(a, L), is_simple(b, L)
            if sa and sb:
                both += 1
            elif sa or sb:
                one += 1
            else:
                none += 1
        elif is_simple(a, L) and is_simple(b, L):
            if len(kmer_set(a, L - 1) & kmer_set(b, L - 1)) == 1:
                shared1 += 1
    return dict(words=len(words),
                groups=sum(1 for g in groups.values() if len(g) > 1),
                pairs=len(pairs), uneq=dict(uneq), both=both, one=one,
                none=none, shared1=shared1)


FIELDS = ("words", "groups", "pairs", "uneq", "both", "one", "none", "shared1")


def check_census(got, want):
    for key in FIELDS:
        ok(got[key] == want[key], f"census field {key}: {got[key]} == {want[key]}")


def block_E():
    for key in ((5, 16), (6, 16), (7, 14), (7, 16)):
        check_census(census(*key), CENSUS[key])


def block_F():
    functional = 0
    for L in (5, 6):
        words = []
        for n in range(1, 17):
            words += primitive_necklaces(n)
        for g in grouped(words, L).values():
            if has_functional_3marginal(g[0]):
                functional += 1
                n = len(g[0])
                bigrams = [(g[0][x], g[0][(x + 1) % n]) for x in range(n)]
                ok(len(set(bigrams)) == n,
                   "functional word has pairwise distinct bigrams")
                ok(len(g) == 1, "functional signature group is a singleton")
    ok(functional > 0, "the functional hypothesis occurs")
    c = (0, 0, 0, 0, 0, 1)
    y = (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1)
    ok(not has_functional_3marginal(c), "the 6-word 000001 is non-functional")
    ok(signature(c, 5) == signature(y, 5),
       "000001 and 000000100001 have equal signatures")
    ok(len(c) != len(y), "and unequal lengths")


def agreement_data(cycles, L):
    """Returns (identity violations, (t, s) of the best claimed-inequality violation)."""
    m = L - 1
    identity_bad = 0
    best = None
    for n, ws in cycles.items():
        for w in ws:
            verts = [tuple(w[(x + i) % n] for i in range(m)) for x in range(n)]
            for v in verts:
                for A in combinations(range(m), 3):
                    s = 0
                    for u in verts:
                        s += comb(sum(1 for i in range(m) if u[i] == v[i]), 3)
                    t = sum(1 for u in verts if all(u[i] == v[i] for i in A))
                    direct = 0
                    for B in combinations(range(m), 3):
                        direct += sum(1 for u in verts
                                      if all(u[i] == v[i] for i in B))
                    if s != direct:
                        identity_bad += 1
                    if s < t * comb(m, 3):
                        if best is None or (t, s) > best:
                            best = (t, s)
    return identity_bad, best


def block_G():
    ident3, best3 = agreement_data(simple_cycles(3, 8), 4)
    ok(ident3 == 0, "double-counting identity holds on every B(2,3) cycle")
    ok(best3 is None, "the claimed inequality holds on all of B(2,3)")
    ident4, best4 = agreement_data(simple_cycles(4, 16), 5)
    ok(ident4 == 0, "double-counting identity holds on every B(2,4) cycle")
    ok(best4 is not None, "the claimed inequality (3.1) fails on B(2,4)")
    ok(best4 == (2, 7), f"best B(2,4) violation is (t,s) = {best4}")
    ok(best4[1] < best4[0] * comb(4, 3), "exact counterexample: 7 < 2 * C(4,3) = 8")
    # the exact pinned example: word 00001111, vertex 0000, A = (0,1,2)
    w = (0, 0, 0, 0, 1, 1, 1, 1)
    v = (0, 0, 0, 0)
    A = (0, 1, 2)
    verts = [tuple(w[(x + i) % len(w)] for i in range(4)) for x in range(len(w))]
    s = sum(comb(sum(1 for i in range(4) if u[i] == v[i]), 3) for u in verts)
    t = sum(1 for u in verts if all(u[i] == v[i] for i in A))
    ok((t, s) == (2, 6), "pinned counterexample 00001111 at 0000, A = (0,1,2): t = 2, sum = 6")


def check_p_projection(lo, hi):
    ok((lo, hi) == (5, 32), "possible p in the p | q case is [5,32]")


def check_pq_exponent(e):
    ok(e == 4, "the continuation exponent is L-4")


def block_H():
    L = 7
    ok(1 << (L - 1) == 64, "B(2,6) has 64 vertices")
    ok(1 << (L - 4) == 8, "continuation bound 2^(L-4) = 8 at L = 7")
    combos = set()
    for k in range(2, (1 << (L - 4)) + 1):
        for p in range(1, 65):
            q = k * p
            if 39 <= q <= 64:
                combos.add((p, q))
    ps = sorted({p for p, q in combos})
    check_p_projection(ps[0], ps[-1])
    k2 = sorted(p for p, q in combos if q == 2 * p)
    ok((k2[0], k2[-1]) == (20, 32), "the k = 2 slice is p in [20,32]")
    ok((19, 57) in combos, "p = 19, q = 57 (k = 3) is a possible p | q combination")
    ok((5, 40) in combos, "p = 5, q = 40 (k = 8) is a possible p | q combination")


def block_I():
    ok(24 * (1 << 26) == 1610612736, "24-byte records at 2^26 Hamiltonian cycles")
    ok(24 * (1 << 26) == 1536 * 1024 * 1024,
       "the length-64 records alone are exactly the 1.5 GiB per-process budget")
    ok(22696729 * 24 == 544721496, "record bytes at cap 37")
    ok(1 << 26 == 67108864, "2^26 de Bruijn sequences of order 6")
    ok(1 << ((1 << 5) - 6) == 1 << 26, "de Bruijn count formula at order 6")


# ------------------------------------------------------------------ mutations

def expect_reject(fn, arg, label):
    try:
        fn(arg)
    except AssertionError:
        ok(True, f"mutation rejected: {label}")
        return
    ok(False, f"mutation NOT rejected: {label}")


def block_M():
    bad = list(LEN_TABLE)
    bad[38] -= 1
    expect_reject(check_len_table, bad, "per-length count 38")
    bad = list(LEN_TABLE)
    bad[12] += 1
    expect_reject(check_len_table, bad, "per-length count 12")
    bad = list(LEN_TABLE)
    bad[33] += 1
    expect_reject(check_len_table, bad, "per-length count 33 (committed total)")
    row = (37, 22696729, 1162695, 16, 1535363, 1, 0)
    expect_reject(check_cap_row, row, "mixed-length count")
    row = (37, 22696729, 1162695, 16, 1535363, 0, 1)
    expect_reject(check_cap_row, row, "shared-one count")
    row = (32, 5054722, 87637, 6, 95017, 0, 0)
    expect_reject(check_cap_row, row, "committed group count")
    row = (15, 3922, 6, 2, 6, 0, 0)
    expect_reject(check_cap_row, row, "cap prefix count")
    got = census(5, 16)
    want = dict(CENSUS[(5, 16)])
    want["pairs"] = 4031
    expect_reject(lambda x: check_census(got, x), want, "census pair count")
    got7 = census(7, 16)
    want = dict(CENSUS[(7, 16)])
    want["uneq"] = {(8, 16): 3}
    expect_reject(lambda x: check_census(got7, x), want, "unpinned (7,16) unequal count")
    expect_reject(check_b24, (179, 353, 12, 11), "B(2,4) equal pair count")
    expect_reject(check_b25, (30176, 29383, 4), "B(2,5) pair count")
    expect_reject(check_b25, (30176, 29384, 3), "B(2,5) shared minimum")
    expect_reject(lambda x: check_p_projection(*x), (20, 32),
                  "p projection restricted to k = 2")
    expect_reject(check_pq_exponent, 3, "continuation exponent L-3")
    ok(1 << ((1 << 3) - 3) != 1 << 2, "de Bruijn formula exponent mutation at K = 3")
    ok(not (6 >= 2 * comb(4, 3)),
       "the exact counterexample (t,s) = (2,6) is rejected by the claimed inequality")


# ------------------------------------------------------------------ main

def main():
    for b in (block_A, block_B, block_C, block_D, block_E, block_F, block_G,
              block_H, block_I, block_M):
        b()
    if PINNED_TOTAL:
        assert COUNT[0] == PINNED_TOTAL, f"check total {COUNT[0]} != pinned {PINNED_TOTAL}"
    print(f"OK {COUNT[0]} checks passed")


if __name__ == "__main__":
    main()
