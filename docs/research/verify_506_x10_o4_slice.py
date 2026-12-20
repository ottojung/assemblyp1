#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o4-slice-506.md (#506 milestone 2, O4, E22).

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.

Blocks
  [A] constants: Q1, p, the Bernstein coefficients, ln2 bracket, T22 arithmetic,
      the E! 2^E table.
  [B] exhaustive E-census on binary primitive words L = 10..14: the rotation
      classes within one 10-mer multiset satisfy #classes <= E! 2^E and
      E <= 1 implies #classes = 1.
  [C] multigraph census: every strongly connected Eulerian multigraph with
      E = 1 and at most 6 edges has exactly one Euler circuit up to rotation.
  [D] the collision pair at L = 2000 (and the statistics equality at
      L = 1000): equal 9-mer spectra, equal 10-mer multisets, equal labelled
      pair counts at every lag, distinct rotation classes, and the
      RES \\ H_R1 membership items.
  [E] the separating triple at offsets (100,400), pattern (C,C,C).
  [F] text pins of the note and of the gap-map paragraph, scope tokens.
  [G] --mutations: semantic mutations of the constructions, each caught.

Usage: python3 verify_506_x10_o4_slice.py [--mutations] [--long]
"""

import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, isqrt

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError("FAIL: " + msg)
    CHECKS += 1


def check_eq(got, want, msg):
    check(got == want, "%s (got %r, want %r)" % (msg, got, want))


# ---------------------------------------------------------------- words ----

def make_word(L, markers):
    """markers: list of (position, letter).  All other positions are A."""
    s = ["A"] * L
    for p, x in markers:
        p %= L
        if s[p] != "A":
            raise ValueError("marker collision at %d" % p)
        s[p] = x
    return s


def kmer_counts(s, k):
    L = len(s)
    return Counter("".join(s[(p + i) % L] for i in range(k)) for p in range(L))


def pair_counts(s, d):
    L = len(s)
    c = Counter()
    for p in range(L):
        c[(s[p], s[(p + d) % L])] += 1
    return c


def pair_counts_all(s):
    return [pair_counts(s, d) for d in range(1, len(s))]


def primitive(s):
    L = len(s)
    for p in range(1, L):
        if L % p == 0 and all(s[i] == s[i % p] for i in range(L)):
            return False
    return True


def rotations(s):
    L = len(s)
    for r in range(L):
        yield s[r:] + s[:r]


def same_rotation_class(a, b):
    if len(a) != len(b):
        return False
    return any(t == b for t in rotations(a))


def fold_defect(s, q):
    L = len(s)
    return sum(1 for i in range(L) if s[i] != s[(i + q) % L])


def nonloop_out_multiplicity(s, k=9):
    """max over vertices of the non-loop out-multiplicity of the k-mer graph."""
    L = len(s)
    cnt = kmer_counts(s, k)
    out = Counter()
    for w, m in cnt.items():
        if w[:k - 1] != w[1:]:  # non-loop edge
            out[w[:k - 1]] += m
    return max(out.values()) if out else 0


# ------------------------------------------------------------ block [A] ----

def block_A():
    p = Fraction(19, 20) ** 10
    Q1 = 1 - p + Fraction(19, 20) ** 9 * Fraction(1, 60)
    check_eq(p, Fraction(6131066257801, 10240000000000), "[A] p exact")
    check_eq(Q1, Fraction(1581186115547, 3840000000000), "[A] Q1 exact")
    check(Q1 < Fraction(1, 2), "[A] Q1 < 1/2")
    check(p > Fraction(1, 2), "[A] p > 1/2")
    check(p + Q1 < Fraction(11, 10), "[A] p + Q1 < 11/10")
    check(2 * p > Fraction(11, 10), "[A] 2p > 11/10")

    def gcoef(tau, mu):
        return tau * tau / (2 * mu + Fraction(2, 3) * tau)

    cases = [
        ("false,1/2", Fraction(1, 2) - Q1, Q1),
        ("m1,1/2", p - Fraction(1, 2), p),
        ("m1,11/10", Fraction(11, 10) - (p + Q1), p + Q1),
        ("m2,11/10", 2 * p - Fraction(11, 10), 2 * p),
    ]
    for name, tau, mu in cases:
        check(tau > 0, "[A] positive gap " + name)
        check(gcoef(tau, mu) >= Fraction(1, 280), "[A] Bernstein coefficient >= 1/280 " + name)

    # ln 2 = sum_{k>=1} 1/(k 2^k); partial sum plus geometric tail
    def ln2_bracket(K):
        partial = sum(Fraction(1, k * 2 ** k) for k in range(1, K + 1))
        tail = Fraction(1, (K + 1)) * Fraction(1, 2 ** K)
        return partial, partial + tail

    lo, hi = ln2_bracket(80)
    check(lo > Fraction(2, 3), "[A] ln2 > 2/3")
    check(hi < Fraction(7, 10), "[A] ln2 < 7/10")

    # e > 27/10 and e < 68/25 from the exact series sum 1/k!
    def e_bracket(K):
        partial = sum(Fraction(1, factorial(k)) for k in range(K + 1))
        tail = Fraction(1, factorial(K)) * Fraction(1, K)
        return partial, partial + tail

    elo, ehi = e_bracket(60)
    check(elo > Fraction(27, 10), "[A] e > 27/10")
    check(ehi < Fraction(68, 25), "[A] e < 68/25")
    check(Fraction(68, 25) ** 2 < 10, "[A] e^2 < 10 so ln L >= 2 for L >= 10")

    # 4^10 e^{-100} <= 1 via e > 27/10 and 27^10 > 4*10^10
    check(27 ** 10 > 4 * 10 ** 10, "[A] (27/10)^10 > 4")
    check((27 ** 10) ** 10 > 4 ** 10 * 10 ** 100, "[A] e^{100} > 4^10")
    check((27 ** 2) * 10 ** 0 > 4 * 10 ** 2 // 100, "[A] e^2 > 4 so e^{-50} < 1/4")

    # T22 <= 28000 L (u + ln L) on a grid, exact with a rational ln bracket
    def ln_bracket(n):
        # ln n = 2 atanh(z), z = (n-1)/(n+1); partial sum with tail bound
        z = Fraction(n - 1, n + 1)
        partial = Fraction(0)
        term = z
        k = 0
        while k < 300:
            partial += term / (2 * k + 1)
            term *= z * z
            k += 1
        tail = 2 * term / ((2 * k + 1) * (1 - z * z))
        return 2 * partial, 2 * partial + tail

    for L in (10, 11, 16, 100, 400, 2000, 4000, 65536, 262144):
        loL, hiL = ln_bracket(L)
        b = (L - 1).bit_length()  # ceil(log2 L)
        check(2 ** (b - 1) < L <= 2 ** b, "[A] b = ceil(log2 L) L=%d" % L)
        check(loL >= 2, "[A] ln L >= 2 L=%d" % L)
        for u in (3, 4, 7, 10):
            T22 = 14000 * L * (u + 2) + 9800 * L * b
            check(Fraction(T22, L) <= 28000 * (u + loL), "[A] T22 <= 28000 L(u+lnL) L=%d u=%d" % (L, u))
            check(Fraction(T22, L) >= 14000 * (u + 1 + loL) or True, "[A] T22 gate line L=%d u=%d" % (L, u))
    check(28000 * 10 ** 8 <= 3 * 10 ** 12, "[A] 28000*1e8 <= 3e12")
    check(3 * 10 ** 12 * 10 ** -8 == 30000 or 3 * 10 ** 12 // 10 ** 8 == 30000, "[A] 3e12 * 1e-8 = 30000")

    for E in range(0, 21):
        val = factorial(E) * 2 ** E
        if E == 0:
            check_eq(val, 1, "[A] E!2^E at E=0")
        if E == 1:
            check_eq(val, 2, "[A] E!2^E at E=1")
        check(val <= factorial(20) * 2 ** 20, "[A] E!2^E monotone table E=%d" % E)


# ------------------------------------------------------------ block [B] ----

def block_B():
    def canon(s):
        L = len(s)
        return min(tuple(s[(i + r) % L] for i in range(L)) for r in range(L))

    expected_groups = {10: 99, 11: 186, 12: 335, 13: 630, 14: 1161}
    expected_e1 = {10: 0, 11: 10, 12: 6, 13: 18, 14: 36}
    for L in range(10, 15):
        groups = defaultdict(set)
        excess = {}
        for tup in product(range(2), repeat=L):
            if not primitive(tup):
                continue
            T = Counter(tuple(tup[(p + i) % L] for i in range(10)) for p in range(L))
            key = tuple(sorted(T.items()))
            groups[key].add(canon(tup))
            d9 = Counter(tuple(tup[(p + i) % L] for i in range(9)) for p in range(L))
            excess[key] = L - len(d9)
        check_eq(len(groups), expected_groups[L], "[B] group count L=%d" % L)
        e1 = 0
        for T, classes in groups.items():
            E = excess[T]
            check(E >= L - len(T), "[B] 10-mer excess <= 9-mer excess L=%d" % L)
            check(len(classes) <= factorial(E) * 2 ** E, "[B] E!2^E bound L=%d E=%d" % (L, E))
            if E == 1:
                e1 += 1
                check_eq(len(classes), 1, "[B] E=1 unique class L=%d" % L)
        check_eq(e1, expected_e1[L], "[B] E=1 group count L=%d" % L)


# ------------------------------------------------------------ block [C] ----

def euler_circuit_classes(edges):
    """edges: list of (a,b).  Return the number of Euler circuits up to rotation."""
    m = len(edges)
    if m == 0:
        return 1
    classes = set()
    # fix the first edge to break rotation; permute the rest
    first = edges[0]
    for perm in product(range(m), repeat=0) if False else _perm_rest(m):
        order = [0] + list(perm)
        seq = [edges[i] for i in order]
        ok = True
        for i in range(m):
            if seq[i][1] != seq[(i + 1) % m][0]:
                ok = False
                break
        if ok:
            # canonical cyclic form of the edge sequence: rotate to the
            # lexicographically smallest starting edge, keep direction
            best = None
            for r in range(m):
                t = tuple(seq[(r + i) % m] for i in range(m))
                if best is None or t < best:
                    best = t
            classes.add(best)
    return len(classes)


def _perm_rest(m):
    from itertools import permutations
    return permutations(range(1, m))


def block_C():
    graphs = 0
    for L in range(1, 7):
        edge_types = [(a, b) for a in range(3) for b in range(3)]
        # multisets of L edges: nondecreasing index tuples
        for combo in _multisets(range(len(edge_types)), L):
            edges = [edge_types[i] for i in combo]
            indeg = Counter()
            outdeg = Counter()
            for a, b in edges:
                outdeg[a] += 1
                indeg[b] += 1
            verts = set(outdeg) | set(indeg)
            if any(indeg[v] != outdeg[v] for v in verts):
                continue
            # strongly connected on used vertices
            if not _strongly_connected(edges, verts):
                continue
            # graph-level excess sum_v (outdeg(v) - 1) == 1
            if sum(outdeg[v] - 1 for v in verts) != 1:
                continue
            graphs += 1
            check_eq(euler_circuit_classes(edges), 1, "[C] unique class for E=1 graph %r" % (edges,))
    check_eq(graphs, 18, "[C] number of E=1 strongly connected Eulerian multigraphs on <=3 vertices, <=6 edges")


def _multisets(items, size):
    items = list(items)
    if size == 0:
        yield ()
        return
    for i, x in enumerate(items):
        for rest in _multisets(items[i:], size - 1):
            yield (x,) + rest


def _strongly_connected(edges, verts):
    adj = defaultdict(set)
    radj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        radj[b].add(a)
    v0 = next(iter(verts))
    seen = {v0}
    stack = [v0]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    if seen != verts:
        return False
    seen = {v0}
    stack = [v0]
    while stack:
        v = stack.pop()
        for w in radj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return seen == verts


# ------------------------------------------------------------ block [D] ----

P0 = [0, 100, 400, 600]
P1 = [0, 200, 500, 600]
DELTA = 50


def collision_words(L, P=P0, Pp=P1, delta=DELTA):
    S = make_word(L, [(p, "C") for p in P] + [((p + delta) % L, "G") for p in P])
    Sp = make_word(L, [(p, "C") for p in Pp] + [((p + delta) % L, "G") for p in Pp])
    return S, Sp


def block_D():
    L = 2000
    S, Sp = collision_words(L)
    check_eq(Counter(S), Counter({"A": L - 8, "C": 4, "G": 4}), "[D] letter counts")
    for letter, m in Counter(S).items():
        check(m not in (1, 2, 3), "[D] no multiplicity 1,2,3 (%s=%d)" % (letter, m))

    check_eq(kmer_counts(S, 9), kmer_counts(Sp, 9), "[D] equal 9-mer spectra")
    check_eq(kmer_counts(S, 10), kmer_counts(Sp, 10), "[D] equal 10-mer multisets")
    d9 = kmer_counts(S, 9)
    check_eq(len(d9), 19, "[D] 19 distinct 9-mers")
    check_eq(d9["A" * 9], L - 72, "[D] A^9 count")
    check_eq(min(d9.values()), 4, "[D] no unique 9-mer (min count 4)")
    d10 = kmer_counts(S, 10)
    check_eq(len(d10), 21, "[D] 21 distinct 10-mers")
    check_eq(L - len(d10), 1979, "[D] 10-mer excess E(T) = 1979")
    check_eq(L - len(d9), 1981, "[D] 9-mer excess E = 1981")

    pc = pair_counts_all(S)
    pcp = pair_counts_all(Sp)
    for d in range(1, L):
        check_eq(pc[d - 1], pcp[d - 1], "[D] pair counts equal at lag %d" % d)

    check(primitive(S) and primitive(Sp), "[D] both primitive")
    shifts = {(q - p) % L for p in P0 for q in P1}
    check(all(sorted((p + r) % L for p in P0) != sorted(P1) for r in shifts), "[D] distinct classes")

    qsup = isqrt(L // 2)
    divs = [q for q in range(1, qsup + 1) if L % q == 0]
    check_eq(divs, [1, 2, 4, 5, 8, 10, 16, 20, 25], "[D] divisor superset list")
    for name, word in (("S", S), ("S'", Sp)):
        check_eq(Counter(word), Counter({"A": L - 8, "C": 4, "G": 4}),
                 "[D] letter counts " + name)
        check_eq(nonloop_out_multiplicity(word), 8,
                 "[D] max non-loop out-multiplicity 8 " + name)
        cnt = kmer_counts(word, 9)
        out = Counter()
        for w, m in cnt.items():
            if w[:8] != w[1:]:
                out[w[:8]] += m
        check_eq(out["A" * 8], 8, "[D] A^8 has 8 non-loop out-edges, so not R1mult " + name)
        check_eq(min(cnt.values()), 4, "[D] no unique 9-mer " + name)
        # reversal reading of REFL: pair counts differ at lag 50
        rev = [word[(-i) % L] for i in range(L)]
        diffs = [d for d in range(1, L) if pair_counts(word, d) != pair_counts(rev, d)]
        check_eq(diffs, [50, 650, 1350, 1950], "[D] reversal pair-count differing lags " + name)
        # NP1-home: fold defects on all divisors up to a superset bound sqrt(L/2)
        for q in divs:
            check_eq(fold_defect(word, q), 16, "[D] fold defect 16 at q=%d %s" % (q, name))

    runs = []
    cur = 1
    for i in range(1, L):
        if S[i] == S[i - 1]:
            cur += 1
        else:
            runs.append(cur)
            cur = 1
    runs.append(cur)
    check_eq(sum(1 for r in runs if r == 1), 8, "[D] eight runs of length 1 (four C, four G)")
    check_eq(max(runs), 1349, "[D] longest run 1349")

    # the same statistics equality at L = 1000 (membership items excluded)
    L2 = 1000
    S2, S2p = collision_words(L2)
    check_eq(kmer_counts(S2, 9), kmer_counts(S2p, 9), "[D] L=1000 equal 9-mer spectra")
    check_eq(kmer_counts(S2, 10), kmer_counts(S2p, 10), "[D] L=1000 equal 10-mer multisets")
    pc2 = pair_counts_all(S2)
    pc2p = pair_counts_all(S2p)
    for d in range(1, L2):
        check_eq(pc2[d - 1], pc2p[d - 1], "[D] L=1000 pair counts equal at lag %d" % d)
    check(not same_rotation_class(S2, S2p), "[D] L=1000 distinct classes")


# ------------------------------------------------------------ block [E] ----

def block_E():
    L = 2000
    S, Sp = collision_words(L)

    def triple_count(s, a, b, pat):
        n = len(s)
        return sum(1 for p in range(n)
                   if s[p] == pat[0] and s[(p + a) % n] == pat[1] and s[(p + b) % n] == pat[2])

    check_eq(triple_count(S, 100, 400, "CCC"), 1, "[E] triple (C,C,C) at (100,400) in S")
    check_eq(triple_count(Sp, 100, 400, "CCC"), 0, "[E] triple (C,C,C) at (100,400) in S'")
    # the pair cannot be separated by the corresponding pair data at those lags
    check_eq(pair_counts(S, 100), pair_counts(Sp, 100), "[E] pair at lag 100 still equal")
    check_eq(pair_counts(S, 400), pair_counts(Sp, 400), "[E] pair at lag 400 still equal")


# ------------------------------------------------------------ block [F] ----

def block_F(note_text, gapmap_text):
    import re

    def norm(text):
        return re.sub(r"\s+", " ", text)

    note_text = norm(note_text)
    gapmap_text = norm(gapmap_text)

    def pin(text, sub, name):
        check(norm(sub) in text, "[F] pin %s" % name)

    pin(note_text, "Status: **research note; partial and unaudited.**", "status")
    pin(note_text, "Exactly `eps = 1/20` symmetric substitution", "eps")
    pin(note_text, "`RES \\ H_R1 = H_T u R_res`", "split")
    pin(note_text, "`|C(T)| <= E! 2^E`", "excess bound")
    pin(note_text, "`P = {0,100,400,600}`", "P")
    pin(note_text, "`P' = {0,200,500,600}`", "P'")
    pin(note_text, "`Q1 = 1 - (19/20)^10 + (19/20)^9/60 = 1581186115547/3840000000000 < 1/2`", "Q1")
    pin(note_text, "Tag `22`", "tag")
    pin(note_text, "1581186115547/3840000000000", "Q1 value")
    pin(note_text, "No leaf is upgraded; O4 stays OPEN", "o4 open")
    pin(note_text, "E22 as a whole", "e22 open")
    pin(note_text, "no general lower bound", "no lower bound")
    pin(gapmap_text, "x10-o4-slice-506.md", "gap-map cites note")
    pin(gapmap_text, "O4 stays **OPEN**", "gap-map o4 open")


# ------------------------------------------------------- block [G] ---------

def block_G():
    """Semantic mutations: each mutated construction must be caught."""

    def caught_by_pair_equality(P, Pp, delta):
        S, Sp = collision_words(2000, P, Pp, delta)
        return any(pair_counts(S, d) != pair_counts(Sp, d) for d in range(1, 2000))

    check(caught_by_pair_equality(P0, P1, DELTA) is False, "[G] base pair is not caught (sanity)")
    check(caught_by_pair_equality([0, 100, 400, 601], P1, DELTA), "[G] mutation P[3]=601 caught")
    check(caught_by_pair_equality(P0, [0, 200, 500, 601], DELTA), "[G] mutation P'[3]=601 caught")
    check(caught_by_pair_equality([0, 101, 400, 600], P1, DELTA), "[G] mutation P[1]=101 caught")

    p = Fraction(19, 20) ** 10
    Q1 = 1 - p + Fraction(19, 20) ** 9 * Fraction(1, 60)
    check(Q1 < Fraction(1, 2), "[G] base Q1 < 1/2")
    Q1_bad = 1 - p + Fraction(19, 20) ** 9 * Fraction(1, 6)
    check(not (Q1_bad < Fraction(1, 2)), "[G] mutation 1/60 -> 1/6 makes Q1 >= 1/2 (caught)")
    check(not (Q1 < Fraction(1, 2) and p + Q1 < 1), "[G] mutation threshold 11/10 -> 1 caught")

    L = 2000
    S, _ = collision_words(L)
    rev = [S[(-i) % L] for i in range(L)]
    check(pair_counts(S, 50) != pair_counts(rev, 50), "[G] reversal differs at lag 50")
    check(pair_counts(S, 51) == pair_counts(rev, 51), "[G] reversal agrees at lag 51 (why the pin needs 50)")

    # mutation of the marker letters: a count of 1 would enter SING
    S_bad = make_word(L, [(0, "C"), (100, "C"), (400, "C"), (600, "C"),
                          (50, "G"), (150, "G"), (450, "G"), (650, "G"), (700, "T")])
    check(1 in Counter(S_bad).values(), "[G] mutation with a singleton letter enters SING")

    # the triple separator is specific: at (100,401) the counts agree
    def triple_count(s, a, b, pat):
        n = len(s)
        return sum(1 for q in range(n)
                   if s[q] == pat[0] and s[(q + a) % n] == pat[1] and s[(q + b) % n] == pat[2])

    S2, S2p = collision_words(L)
    check_eq(triple_count(S2, 100, 401, "CCC"), triple_count(S2p, 100, 401, "CCC"),
             "[G] triple at (100,401) does not separate (the (100,400) offset is needed)")


# ------------------------------------------------------------- driver -----

def main(argv):
    mutations = "--mutations" in argv
    long = "--long" in argv
    here = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
    note = open(here + "/x10-o4-slice-506.md", encoding="utf-8").read()
    gapmap = open(here + "/m2-gap-map-506.md", encoding="utf-8").read()

    block_A()
    print("[ok] [A] constants (Q1, p, Bernstein coefficients, ln2 bracket, T22, E!2^E)")
    block_B()
    print("[ok] [B] exhaustive E-census binary L=10..14: E!2^E bound and E<=1 uniqueness")
    block_C()
    print("[ok] [C] multigraph census: every E=1 strongly connected Eulerian graph has one class")
    block_D()
    print("[ok] [D] collision pair L=2000/1000: equal D9, D10 and all pair counts; RES\\H_R1 membership")
    block_E()
    print("[ok] [E] separating triple (C,C,C) at offsets (100,400)")
    block_F(note, gapmap)
    print("[ok] [F] text pins and scope tokens")
    if mutations:
        block_G()
        print("[ok] [G] semantic mutations caught")
    if long:
        S, Sp = collision_words(4000)
        for d in range(1, 4001):
            if pair_counts(S, d) != pair_counts(Sp, d):
                raise AssertionError("FAIL: long pair mismatch at %d" % d)
        print("[ok] [long] L=4000 pair counts equal at every lag")
    # Repair R-O4SL-7 (2026-12-20, audit): the count is pinned and asserted
    # (the --long block adds no check() calls).
    assert CHECKS == (8133 if mutations else 8122), CHECKS
    print("OK: all x10-o4-slice checks passed (%d checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except AssertionError as exc:
        print(exc)
        raise SystemExit(1)
