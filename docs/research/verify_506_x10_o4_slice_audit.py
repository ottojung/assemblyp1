#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-slice-506.md.

Written from the definitions by the auditor; it shares no code with
docs/research/verify_506_x10_o4_slice.py.  Exact arithmetic only: integers
and fractions.Fraction; no randomness; no floating point in any decision.

Blocks
  [A] the exact constants of the E <= 1 front end (Q1, p, the Bernstein
      coefficients at their worst admissible means) and the sample gate
      T22 <= 3 x 10^12 N*.
  [B] exhaustive 10-mer-multiset census on binary primitive words
      L = 10..14: the BEST bound E! 2^E, the 9-/10-mer excess order and the
      E <= 1 uniqueness; the group counts are pinned.
  [C] BEST census on small Eulerian multigraphs: class counts against
      E! 2^E for E <= 2 and the E = 1 uniqueness; the E = 1 graph count is
      pinned.
  [D] the collision pair at L = 2000: equal 9-mer spectra, equal 10-mer
      multisets, every labelled pair count at every lag, distinct rotation
      classes, primitivity, and RES \\ H_R1 membership from the recorded
      definitions; the pair-count formulas in the proof; the L = 1000
      statistics.
  [E] the separating triple at offsets (100,400) and the non-separating
      neighbour (100,401).
  [F] exact parsing of the note's displayed statements and scope tokens and
      of the O4 gap-map entry.
  [G] statement-level mutations of the note, each caught by [F].
  [H] --long: the collision at L = 4000.

Usage: python3 verify_506_x10_o4_slice_audit.py [--mutations] [--long]
"""

import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import product, permutations
from math import factorial, isqrt

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError("FAIL: " + msg)
    CHECKS += 1


def eq(got, want, msg):
    ok(got == want, "%s (got %r, want %r)" % (msg, got, want))


def need(flag, msg):
    ok(flag, msg)


# --------------------------------------------------------------- words ----

CODE = {"A": 0, "C": 1, "G": 2, "T": 3}
NAME = "ACGT"


def build(L, marks):
    """marks: iterable of (position, letter); every other position is A."""
    w = [0] * L
    used = set()
    for p, a in marks:
        p %= L
        if p in used:
            raise ValueError("two markers at %d" % p)
        used.add(p)
        w[p] = CODE[a] if isinstance(a, str) else a
    return tuple(w)


def shift(w, r):
    return w[r:] + w[:r]


def canonical(w):
    return min(shift(w, r) for r in range(len(w)))


def stabilizer(w):
    return sum(1 for r in range(len(w)) if shift(w, r) == w)


def primitive(w):
    return stabilizer(w) == 1


def kspectrum(w, k):
    L = len(w)
    out = {}
    for i in range(L):
        t = tuple(w[(i + j) % L] for j in range(k))
        out[t] = out.get(t, 0) + 1
    return out


def pair_table(w, d):
    L = len(w)
    out = {}
    for i in range(L):
        key = (w[i], w[(i + d) % L])
        out[key] = out.get(key, 0) + 1
    return out


def all_pair_tables(w):
    return [pair_table(w, d) for d in range(1, len(w))]


def nonloop_out_mult(w, k=9):
    """max over k-mer-graph vertices of the non-loop out-edge multiplicity."""
    per = {}
    for t, m in kspectrum(w, k).items():
        if t[:k - 1] != t[1:]:  # prefix != suffix: a non-loop edge
            per[t[:k - 1]] = per.get(t[:k - 1], 0) + m
    return max(per.values()) if per else 0


def runs(w):
    L = len(w)
    start = 0
    while w[start] == w[(start - 1) % L]:
        start += 1
    out = []
    cur, ln = w[start], 0
    for j in range(L):
        x = w[(start + j) % L]
        if x == cur:
            ln += 1
        else:
            out.append((cur, ln))
            cur, ln = x, 1
    out.append((cur, ln))
    return out


def four_block(w):
    """True iff w is A^s C^m2 A^t G^m4 with every block >= ceil(L/8)."""
    L = len(w)
    need_len = -(-L // 8)
    rs = runs(w)
    if len(rs) != 4:
        return False
    letters = [x for x, _ in rs]
    for r in range(4):
        if [letters[(r + i) % 4] for i in range(4)] == [0, 1, 0, 2]:
            if all(rs[(r + i) % 4][1] >= need_len for i in range(4)):
                return True
    return False


def np1_lower_defects(w):
    """The mismatch counts D_q at every divisor q of L below sqrt(L/2).

    ln L > 2 for L >= 10, so sqrt(L/ln L) < sqrt(L/2): this is a superset of
    the divisor range of NP1-home.  D_q <= 2 is necessary for a representation
    with a one-position defect set.
    """
    L = len(w)
    if L < 2000:  # NP1-home is empty below 2000
        return []
    out = []
    for q in range(1, isqrt(L // 2) + 2):
        if L % q:
            continue
        out.append((q, sum(1 for i in range(L) if w[i] != w[(i + q) % L])))
    return out


def piece_membership(w):
    """Items of RES \\ H_R1 under the recorded definitions and readings."""
    L = len(w)
    counts = Counter(w)
    d9 = kspectrum(w, 9)
    items = {}
    items["in H_10 (primitive)"] = primitive(w)
    items["in H_R1 (R1mult)"] = nonloop_out_mult(w) <= 1
    items["in A_dag (necessary: a unique 9-mer)"] = min(d9.values()) == 1
    items["in SING"] = any(m == 1 for m in counts.values())
    items["in C2odd/C3neq (recorded reading: m = 2 or 3)"] = any(
        m in (2, 3) for m in counts.values())
    rev = tuple(w[(-i) % L] for i in range(L))
    items["in REFL (recorded reading: [rev] in P(S))"] = all(
        pair_table(w, d) == pair_table(rev, d) for d in range(1, L))
    items["in H_ACAG^bal"] = four_block(w)
    items["not in NP1-home (one-defect test)"] = not any(
        D <= 2 for _, D in np1_lower_defects(w))
    items["in H_V (needs R1 at L >= 100)"] = (
        L <= 9 or (nonloop_out_mult(w) <= 1))
    return items


def in_res_minus_hr1(items):
    return (items["in H_10 (primitive)"]
            and not items["in H_R1 (R1mult)"]
            and not items["in A_dag (necessary: a unique 9-mer)"]
            and not items["in SING"]
            and not items["in C2odd/C3neq (recorded reading: m = 2 or 3)"]
            and not items["in REFL (recorded reading: [rev] in P(S))"]
            and not items["in H_ACAG^bal"]
            and items["not in NP1-home (one-defect test)"]
            and not items["in H_V (needs R1 at L >= 100)"])


# ------------------------------------------------- block [A] constants ----

def g(tau, mu):
    return tau * tau / (2 * mu + Fraction(2, 3) * tau)


def block_A():
    p = Fraction(19, 20) ** 10
    Q1 = 1 - p + Fraction(19, 20) ** 9 * Fraction(1, 60)
    eq(p, Fraction(6131066257801, 10240000000000), "[A] p exact")
    eq(Q1, Fraction(1581186115547, 3840000000000), "[A] Q1 exact")
    ok(Q1 < Fraction(1, 2), "[A] Q1 < 1/2")
    ok(p > Fraction(1, 2), "[A] p > 1/2")
    ok(p + Q1 < Fraction(11, 10), "[A] p + Q1 < 11/10")
    ok(2 * p > Fraction(11, 10), "[A] 2p > 11/10")

    # Admissible mean intervals, exact:
    #   false window, threshold 1/2:      0 <= mu <= Q1
    #   true window m=1, threshold 1/2:   p <= mu <= p + Q1
    #   true window m=1, threshold 11/10: p <= mu <= p + Q1
    #   true window m=2, threshold 11/10: 2p <= mu <= 1 + p
    # (a window mean is at most m*p + (1-p) + (19/20)^9/60 for m copies,
    #  because the other windows sum to at most 1 - p over distinct 10-mers
    #  and the one repeat adds at most (19/20)^9/60)
    def worst(lo, hi, theta, points=401):
        vals = []
        for i in range(points + 1):
            mu = lo + (hi - lo) * Fraction(i, points)
            tau = abs(mu - theta)
            if tau == 0:
                continue
            vals.append(g(tau, mu))
        return min(vals)

    cases = [
        ("false,1/2", Fraction(0), Q1, Fraction(1, 2)),
        ("m1,1/2", p, p + Q1, Fraction(1, 2)),
        ("m1,11/10", p, p + Q1, Fraction(11, 10)),
        ("m2,11/10", 2 * p, 1 + p, Fraction(11, 10)),
    ]
    for name, lo, hi, theta in cases:
        val = worst(lo, hi, theta)
        ok(val >= Fraction(1, 280),
           "[A] worst Bernstein coefficient >= 1/280 for " + name)

    # ln 2 = sum 1/(k 2^k)
    def ln2_bracket(K):
        part = sum(Fraction(1, k * 2 ** k) for k in range(1, K + 1))
        return part, part + Fraction(1, (K + 1) * 2 ** K)

    lo, hi = ln2_bracket(90)
    ok(lo > Fraction(2, 3) and hi < Fraction(7, 10), "[A] 2/3 < ln 2 < 7/10")

    # e > 27/10 from the series
    e_part = sum(Fraction(1, factorial(k)) for k in range(80))
    ok(e_part > Fraction(27, 10), "[A] e > 27/10")

    # 4^10 e^{-100} <= 1  <=  (27/10)^100 >= 4^10  <=  27^10 >= 4*10^10
    ok(27 ** 10 > 4 * 10 ** 10, "[A] 27^10 > 4*10^10")
    ok((27 ** 10) ** 10 > 4 ** 10 * 10 ** 100, "[A] 4^10 e^{-100} <= 1")
    ok(27 ** 50 > 4 * 10 ** 50, "[A] e^{-50} <= 1/4")

    # ln n exact bracket with range reduction: ln n = b ln 2 + ln(n/2^b),
    # ln m = 2 atanh((m-1)/(m+1)) for m in [1,2) (fast), and the ln 2 bracket
    ln2_lo, ln2_hi = ln2_bracket(90)

    def ln_bracket(n):
        b = n.bit_length() - 1
        m = Fraction(n, 2 ** b)
        z = (m - 1) / (m + 1)
        part, term, k = Fraction(0), z, 0
        while k < 160:
            part += term / (2 * k + 1)
            term *= z * z
            k += 1
        tail = 2 * term / ((2 * k + 1) * (1 - z * z))
        return b * ln2_lo + 2 * part, b * ln2_hi + 2 * part + tail

    for L in (10, 11, 12, 16, 100, 400, 1000, 2000, 4000, 65536, 262144):
        loL, hiL = ln_bracket(L)
        ok(loL > 2, "[A] ln L > 2 at L=%d" % L)
        b = (L - 1).bit_length()
        ok(2 ** (b - 1) < L <= 2 ** b, "[A] b = ceil(log2 L) at L=%d" % L)
        ok(b <= 2 * loL, "[A] b <= 2 ln L at L=%d" % L)
        for u in (3, 4, 7, 10):
            T22 = 14000 * L * (u + 2) + 9800 * L * b
            ok(Fraction(T22, L) <= 28000 * (u + loL),
               "[A] T22 <= 28000 L (u + ln L), L=%d u=%d" % (L, u))
            # T22 <= 3*10^12 N*  <=  28000 <= 3*10^12*10^-8
            ok(Fraction(T22, L) <= 30000 * (u + loL),
               "[A] T22 <= 3e12 N*, L=%d u=%d" % (L, u))
            # check_22 runs the front end at exponent u+1, so the gate
            # must also cover T22(u+1) <= 3e12 N*(u)
            T22up = 14000 * L * (u + 3) + 9800 * L * b
            ok(Fraction(T22up, L) <= 30000 * (u + loL),
               "[A] T22(u+1) <= 3e12 N*(u), L=%d u=%d" % (L, u))
    ok(28000 * 10 ** 8 <= 3 * 10 ** 12, "[A] 28000 * 1e8 <= 3e12")

    for E in range(0, 21):
        val = factorial(E) * 2 ** E
        ok(val <= factorial(E + 1) * 2 ** (E + 1), "[A] E!2^E monotone at E=%d" % E)
        if E == 0:
            eq(val, 1, "[A] E!2^E at 0")
        if E == 1:
            eq(val, 2, "[A] E!2^E at 1")


# ------------------------------------------- block [B] word E-census ----

PIN_GROUPS = {10: 99, 11: 186, 12: 335, 13: 630, 14: 1161}
PIN_E1 = {10: 0, 11: 10, 12: 6, 13: 18, 14: 36}


def block_B():
    for L in range(10, 15):
        groups = {}
        for tup in product((0, 1), repeat=L):
            if not primitive(tup):
                continue
            T = kspectrum(tup, 10)
            key = tuple(sorted(T.items()))
            groups.setdefault(key, set()).add(canonical(tup))
        eq(len(groups), PIN_GROUPS[L], "[B] group count L=%d" % L)
        e1 = 0
        for key, classes in groups.items():
            T = dict(key)
            # out-degrees of G10(T): prefix sums of the 10-mer multiplicities
            outdeg = {}
            for U, m in T.items():
                outdeg[U[:9]] = outdeg.get(U[:9], 0) + m
            E9 = L - len(outdeg)
            ET = L - len(T)
            ok(ET <= E9, "[B] 10-mer excess <= 9-mer excess L=%d" % L)
            ok(len(classes) <= factorial(E9) * 2 ** E9,
               "[B] E!2^E bound L=%d E=%d" % (L, E9))
            if E9 <= 1:
                eq(len(classes), 1, "[B] E<=1 unique class L=%d" % L)
            if E9 == 1:
                e1 += 1
        eq(e1, PIN_E1[L], "[B] E=1 group count L=%d" % L)


# --------------------------------------- block [C] multigraph census ----

def euler_classes(edges):
    """Rotation classes of Euler circuits, as cyclic sequences of edge types."""
    m = len(edges)
    if m == 0:
        return 1
    classes = set()
    for perm in permutations(range(m)):
        seq = [edges[i] for i in perm]
        if seq[0] != edges[0]:
            continue
        if any(seq[i][1] != seq[(i + 1) % m][0] for i in range(m)):
            continue
        best = min(tuple(seq[(r + i) % m] for i in range(m)) for r in range(m))
        classes.add(best)
    return len(classes)


def eulerian_graphs(verts, m):
    types = [(a, b) for a in range(verts) for b in range(verts)]

    def multisets(items, size, start=0):
        if size == 0:
            yield ()
            return
        for i in range(start, len(items)):
            for rest in multisets(items, size - 1, i):
                yield (items[i],) + rest

    for combo in multisets(types, m):
        edges = list(combo)
        indeg, outdeg = Counter(), Counter()
        for a, b in edges:
            outdeg[a] += 1
            indeg[b] += 1
        vs = set(outdeg) | set(indeg)
        if not vs:
            yield edges, outdeg
            continue
        if any(indeg[v] != outdeg[v] for v in vs):
            continue
        # strong connectivity
        reach = {next(iter(vs))}
        frontier = list(reach)
        while frontier:
            v = frontier.pop()
            for a, b in edges:
                if a == v and b not in reach:
                    reach.add(b)
                    frontier.append(b)
        if reach != vs:
            continue
        back = {next(iter(vs))}
        frontier = list(back)
        while frontier:
            v = frontier.pop()
            for a, b in edges:
                if b == v and a not in back:
                    back.add(a)
                    frontier.append(a)
        if back != vs:
            continue
        yield edges, outdeg


def block_C():
    graph_count_e1 = 0
    for m in range(0, 7):
        for edges, outdeg in eulerian_graphs(3, m):
            E = sum(outdeg[v] - 1 for v in outdeg)
            if E > 2:
                continue
            # the two ingredients of Lemma 4.1
            prod_fact = 1
            for v in outdeg:
                prod_fact *= factorial(outdeg[v] - 1)
            ok(prod_fact <= factorial(E), "[C] prod (d-1)! <= E! %r" % (edges,))
            prod_deg = 1
            for v in outdeg:
                prod_deg *= outdeg[v]
            ok(prod_deg <= 2 ** E, "[C] prod d <= 2^E %r" % (edges,))
            cls = euler_classes(edges)
            ok(cls <= factorial(E) * 2 ** E, "[C] classes <= E!2^E %r" % (edges,))
            if E == 1:
                graph_count_e1 += 1
                eq(cls, 1, "[C] E=1 unique class %r" % (edges,))
    eq(graph_count_e1, 18, "[C] E=1 graphs on <=3 vertices, <=6 edges")


# -------------------------------------------- block [D] collision ----

SET_P = (0, 100, 400, 600)
SET_Pp = (0, 200, 500, 600)
GAP = 50


def collision_pair(L, P=SET_P, Pp=SET_Pp, gap=GAP):
    S = build(L, [(q, "C") for q in P] + [((q + gap) % L, "G") for q in P])
    Sp = build(L, [(q, "C") for q in Pp] + [((q + gap) % L, "G") for q in Pp])
    return S, Sp


def dir_diff(P, d, L):
    return sum(1 for a in P for b in P if (b - a) % L == d)


def block_D(L=2000):
    S, Sp = collision_pair(L)
    eq(Counter(S), Counter({0: L - 8, 1: 4, 2: 4}), "[D] letter counts %d" % L)
    ok(all(m not in (1, 2, 3) for m in Counter(S).values()),
       "[D] no multiplicity 1,2,3 %d" % L)

    d9, d9p = kspectrum(S, 9), kspectrum(Sp, 9)
    d10, d10p = kspectrum(S, 10), kspectrum(Sp, 10)
    eq(d9, d9p, "[D] equal 9-mer spectra %d" % L)
    eq(d10, d10p, "[D] equal 10-mer multisets %d" % L)
    eq(len(d9), 19, "[D] 19 distinct 9-mers %d" % L)
    eq(d9[(0,) * 9], L - 72, "[D] A^9 count %d" % L)
    eq(min(d9.values()), 4, "[D] no unique 9-mer %d" % L)
    eq(len(d10), 21, "[D] 21 distinct 10-mers %d" % L)
    eq(L - len(d9), L - 19, "[D] 9-mer excess %d" % L)
    eq(L - len(d10), L - 21, "[D] 10-mer excess %d" % L)

    pc, pcp = all_pair_tables(S), all_pair_tables(Sp)
    bad = [d for d in range(1, L) if pc[d - 1] != pcp[d - 1]]
    eq(bad, [], "[D] every labelled pair count equal at every lag %d" % L)

    ok(primitive(S) and primitive(Sp), "[D] both primitive %d" % L)
    ok(canonical(S) != canonical(Sp), "[D] distinct rotation classes %d" % L)

    # the proof's formulas for N_d(C,G), N_d(G,C), ... against D_P
    for d in range(1, L):
        D = lambda x: dir_diff(SET_P, x % L, L)
        tab = pc[d - 1]
        eq(tab.get((1, 1), 0), D(d), "[D] N_d(C,C) = D_P(d) d=%d" % d)
        eq(tab.get((2, 2), 0), D(d), "[D] N_d(G,G) = D_P(d) d=%d" % d)
        eq(tab.get((1, 2), 0), D(d - GAP), "[D] N_d(C,G) = D_P(d-delta) d=%d" % d)
        eq(tab.get((2, 1), 0), D(d + GAP), "[D] N_d(G,C) = D_P(d+delta) d=%d" % d)
        eq(tab.get((1, 0), 0), 4 - D(d) - D(d - GAP),
           "[D] N_d(C,A) d=%d" % d)
        eq(tab.get((0, 1), 0), 4 - D(d) - D(d + GAP),
           "[D] N_d(A,C) d=%d" % d)
        eq(tab.get((2, 0), 0), 4 - D(d) - D(d + GAP),
           "[D] N_d(G,A) d=%d" % d)
        eq(tab.get((0, 2), 0), 4 - D(d) - D(d - GAP),
           "[D] N_d(A,G) d=%d" % d)
    # D_P has the unordered difference multiset {100,...,600} once each:
    # D_P(d) = D_P(L-d) = 1 on it and 0 elsewhere
    diffs = sorted(b - a for a in SET_P for b in SET_P if b > a)
    eq(diffs, [100, 200, 300, 400, 500, 600], "[D] unordered differences of P")
    for d in range(1, L):
        want = 1 if (d in diffs or L - d in diffs) else 0
        eq(dir_diff(SET_P, d, L), want, "[D] D_P at d=%d" % d)
    for d in range(1, L):
        eq(dir_diff(SET_P, d, L), dir_diff(SET_Pp, d, L),
           "[D] D_P = D_P' at d=%d" % d)

    items = piece_membership(S)
    items_p = piece_membership(Sp)
    for name in items:
        ok(items[name] == items_p[name], "[D] membership item agrees for S and S'")
    ok(in_res_minus_hr1(items), "[D] S in RES \\ H_R1 at L=%d" % L)
    ok(in_res_minus_hr1(items_p), "[D] S' in RES \\ H_R1 at L=%d" % L)
    ok(not items["in H_R1 (R1mult)"], "[D] not H_R1")
    ok(not items["in A_dag (necessary: a unique 9-mer)"], "[D] not A_dag")
    ok(items["not in NP1-home (one-defect test)"],
       "[D] not NP1-home")
    ok(not items["in H_ACAG^bal"], "[D] not H_ACAG^bal")

    rs = runs(S)
    eq(sum(1 for _, ln in rs if ln == 1), 8, "[D] eight runs of length 1")
    eq(max(ln for _, ln in rs), L - 651, "[D] longest A-run")

def block_D_small():
    # L = 1000: statistics equality and the same exclusions (H_ACAG and
    # NP1-home are empty there, H_V needs R1)
    S2, S2p = collision_pair(1000)
    eq(kspectrum(S2, 9), kspectrum(S2p, 9), "[D] L=1000 equal 9-mer spectra")
    eq(kspectrum(S2, 10), kspectrum(S2p, 10), "[D] L=1000 equal 10-mer multisets")
    pc2, pc2p = all_pair_tables(S2), all_pair_tables(S2p)
    eq([d for d in range(1, 1000) if pc2[d - 1] != pc2p[d - 1]], [],
       "[D] L=1000 every pair count equal")
    ok(canonical(S2) != canonical(S2p), "[D] L=1000 distinct classes")
    items2 = piece_membership(S2)
    ok(in_res_minus_hr1(items2), "[D] L=1000 S in RES \\ H_R1 as well")


# --------------------------------------------- block [E] triple ----

def triple(w, a, b, pat):
    L = len(w)
    return sum(1 for i in range(L)
               if w[i] == pat[0] and w[(i + a) % L] == pat[1]
               and w[(i + b) % L] == pat[2])


def block_E():
    S, Sp = collision_pair(2000)
    eq(triple(S, 100, 400, (1, 1, 1)), 1, "[E] (C,C,C) at (100,400) in S")
    eq(triple(Sp, 100, 400, (1, 1, 1)), 0, "[E] (C,C,C) at (100,400) in S'")
    eq(pair_table(S, 100), pair_table(Sp, 100), "[E] pair at 100 equal")
    eq(pair_table(S, 400), pair_table(Sp, 400), "[E] pair at 400 equal")
    eq(triple(S, 100, 401, (1, 1, 1)), triple(Sp, 100, 401, (1, 1, 1)),
       "[E] (100,401) does not separate")


# ----------------------------------------- block [F] exact parsing ----

def parse_note(text):
    flat = re.sub(r"\s+", " ", text)
    out = {}

    def grab(pattern, name, cast=str):
        m = re.search(pattern, flat)
        if not m:
            raise AssertionError("FAIL: missing statement %s" % name)
        out[name] = cast(m.group(1))
        return m

    grab(r"K\(a,a\) = (\d+)/(\d+)", "Kaa")  # not cast to a pair; handled below
    del out["Kaa"]
    m = re.search(r"K\(a,a\) = (\d+)/(\d+)", flat)
    out["Kaa"] = (int(m.group(1)), int(m.group(2)))
    m = re.search(r"K\(a,b\) = (\d+)/(\d+)", flat)
    out["Kab"] = (int(m.group(1)), int(m.group(2)))

    grab(r"Q1 = 1 - \(19/20\)\^10 \+ \(19/20\)\^9/60 = (\d+)/(\d+) < 1/2",
         "Q1", lambda s: int(s))
    # the pair of Q1 integers needs both groups
    m = re.search(r"Q1 = 1 - \(19/20\)\^10 \+ \(19/20\)\^9/60 = (\d+)/(\d+) < 1/2", flat)
    out["Q1"] = (int(m.group(1)), int(m.group(2)))
    m = re.search(r"p = \(19/20\)\^10 = (\d+)/(\d+)", flat)
    out["p"] = (int(m.group(1)), int(m.group(2)))
    grab(r"T22\(u,L\) := (\d+) L \(u\+2\) \+ (\d+) L b", "T22a", int)
    m = re.search(r"T22\(u,L\) := (\d+) L \(u\+2\) \+ (\d+) L b", flat)
    out["T22"] = (int(m.group(1)), int(m.group(2)))
    del out["T22a"]
    m = re.search(r"P = \{([0-9,]+)\}", flat)
    out["P"] = tuple(int(x) for x in m.group(1).split(","))
    m = re.search(r"P' = \{([0-9,]+)\}", flat)
    out["Pp"] = tuple(int(x) for x in m.group(1).split(","))
    m = re.search(r"`delta = (\d+)`, `S` with `C` at `P`", flat)
    out["gap"] = int(m.group(1))
    m = re.search(r"W_max = (\d+) nL", flat)
    out["Wmax"] = int(m.group(1))
    m = re.search(r"tau_P = (\d+)/\((\d+) L\)", flat)
    out["tauP"] = (int(m.group(1)), int(m.group(2)))
    m = re.search(r"Tag `(\d+)`", flat)
    out["tag"] = int(m.group(1))
    m = re.search(r"E := L - \|supp D_9\(S\)\|", flat)
    out["Eexcess"] = bool(m)
    m = re.search(r"\|C\(T\)\| <= E! 2\^E", flat)
    out["best"] = bool(m)
    m = re.search(r"N_d\(C,G\) = D_P\(d - delta\)", flat)
    out["NCG"] = bool(m)
    m = re.search(r"N_d\(G,C\) = D_P\(d \+ delta\)", flat)
    out["NGC"] = bool(m)
    m = re.search(r"\{ U : N\(U\) >= \((\d+)/(\d+)\) n \}", flat)
    out["thr"] = (int(m.group(1)), int(m.group(2)))
    m = re.search(r"supp T\s+= \{ U : 2 N\(U\) [<>=]+ n \}", flat)
    out["suppthr"] = m.group(0)
    m = re.search(r"`alpha = (\d+)/(\d+)`, `beta = (\d+)/(\d+)`", flat)
    out["ab"] = tuple(int(m.group(i)) for i in range(1, 5))
    m = re.search(r"N_q <= (\d+)x10\^12 N\*", flat)
    out["Nq"] = int(m.group(1))
    for token, name in (("O4", "o4"), ("E22", "e22"), ("unaudited", "unaudited"),
                        ("eps = 1/20", "eps")):
        out["tok_" + name] = token in flat
    return out


def parse_gapmap(text):
    flat = re.sub(r"\s+", " ", text)
    i = flat.find("O4 slice-remainder packet")
    if i < 0:
        raise AssertionError("FAIL: O4 slice paragraph missing")
    seg = flat[i:i + 3000]
    out = {
        "cites": "x10-o4-slice-506.md" in seg,
        "unaudited": "unaudited" in seg,
        "o4open": "O4 stays **OPEN**" in seg,
    }
    j = flat.find("AUDIT-STATUS", i)
    out["audit"] = j >= 0 and j < i + 4000
    return out


def block_F(note, gapmap):
    v = parse_note(note)
    eq(Fraction(*v["Kaa"]), Fraction(19, 20), "[F] K(a,a)")
    eq(Fraction(*v["Kab"]), Fraction(1, 60), "[F] K(a,b)")
    p = Fraction(19, 20) ** 10
    Q1 = 1 - p + Fraction(19, 20) ** 9 * Fraction(1, 60)
    eq(Fraction(*v["Q1"]), Q1, "[F] Q1 value")
    ok(Fraction(*v["Q1"]) < Fraction(1, 2), "[F] Q1 < 1/2")
    eq(Fraction(*v["p"]), p, "[F] p value")
    eq(v["T22"], (14000, 9800), "[F] T22 constants")
    eq(v["P"], SET_P, "[F] P")
    eq(v["Pp"], SET_Pp, "[F] P'")
    eq(v["gap"], GAP, "[F] delta")
    eq(v["Wmax"], 48001, "[F] W_max")
    eq(v["tauP"], (98, 225), "[F] tau_P")
    eq(v["tag"], 22, "[F] tag")
    ok(v["Eexcess"], "[F] the 9-mer excess is the one used")
    ok(v["best"], "[F] BEST bound displayed")
    ok(v["NCG"] and v["NGC"], "[F] pair-count formulas displayed correctly")
    eq(v["thr"], (11, 10), "[F] doubled-window threshold 11/10")
    eq(v["suppthr"], "supp T = { U : 2 N(U) >= n }", "[F] support threshold")
    eq(v["ab"], (1, 60, 14, 15), "[F] alpha, beta")
    eq(v["Nq"], 3, "[F] N_q gate")
    ok(v["tok_o4"] and v["tok_e22"] and v["tok_unaudited"] and v["tok_eps"],
       "[F] scope tokens")
    g = parse_gapmap(gapmap)
    ok(g["cites"], "[F] gap map cites the note")
    ok(g["unaudited"], "[F] gap-map paragraph labelled unaudited")
    ok(g["o4open"], "[F] gap map keeps O4 OPEN")
    ok(g["audit"], "[F] gap map has the AUDIT-STATUS quote")


# --------------------------------------- block [G] statement mutations --

MUTATIONS = [
    ("Q1 numerator", "1581186115547/3840000000000", "1581186115548/3840000000000"),
    ("T22 14000", "14000 L (u+2)", "14100 L (u+2)"),
    ("T22 9800", "9800 L b", "9700 L b"),
    ("P last", "`P = {0,100,400,600}`", "`P = {0,100,400,601}`"),
    ("P' last", "`P' = {0,200,500,600}`", "`P' = {0,200,500,601}`"),
    ("delta", "`delta = 50`", "`delta = 51`"),
    ("W_max", "`W_max = 48001 nL`", "`W_max = 48002 nL`"),
    ("tag", "Tag `22`", "Tag `23`"),
    ("BEST", "`|C(T)| <= E! 2^E`", "`|C(T)| <= E! 2^{E+1}`"),
    ("N_d(C,G)", "`N_d(C,G) = D_P(d - delta)`", "`N_d(C,G) = D_P(d + delta)`"),
    ("N_d(G,C)", "`N_d(G,C) = D_P(d + delta)`", "`N_d(G,C) = D_P(d - delta)`"),
    ("tau_P", "`tau_P = 98/(225 L)`", "`tau_P = 98/(224 L)`"),
    ("threshold", "{ U : N(U) >= (11/10) n }", "{ U : N(U) >= (11/9) n }"),
    ("N_q gate", "N_q <= 3x10^12 N*", "N_q <= 2x10^12 N*"),
    ("beta", "`alpha = 1/60`, `beta = 14/15`", "`alpha = 1/60`, `beta = 13/15`"),
    ("support threshold", "supp T  = { U : 2 N(U) >= n }", "supp T  = { U : 2 N(U) > n }"),
    ("K(a,a)", "`K(a,a) = 19/20`", "`K(a,a) = 18/20`"),
    ("K(a,b)", "`K(a,b) = 1/60`", "`K(a,b) = 1/61`"),
    ("excess", "`E := L - |supp D_9(S)|`", "`E := L - |supp D_10(S)|`"),
]


def block_G(note):
    base = parse_note(note)
    for name, old, new in MUTATIONS:
        if old not in note:
            raise AssertionError("FAIL: mutation anchor missing: " + name)
        mutated = note.replace(old, new)  # every occurrence: a statement change
        try:
            got = parse_note(mutated)
        except (AssertionError, AttributeError):
            continue  # parse failure is a catch
        ok(got != base, "[G] mutation caught by the parser: " + name)


# ------------------------------------------------------------- driver ----

def main(argv):
    mutations = "--mutations" in argv
    long = "--long" in argv
    here = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
    note = open(here + "/x10-o4-slice-506.md", encoding="utf-8").read()
    gapmap = open(here + "/m2-gap-map-506.md", encoding="utf-8").read()

    block_A()
    print("[ok] [A] exact front-end constants and the T22 sample gate")
    block_B()
    print("[ok] [B] binary 10-mer-multiset census L=10..14")
    block_C()
    print("[ok] [C] BEST census on small Eulerian multigraphs")
    block_D(2000)
    block_D_small()
    print("[ok] [D] collision at L=2000/1000: spectra, all pair counts, membership")
    block_E()
    print("[ok] [E] separating triple (100,400)")
    if long:
        block_D(4000)
        print("[ok] [long] the collision at L=4000")
    block_F(note, gapmap)
    print("[ok] [F] exact statement parsing and scope tokens")
    if mutations:
        block_G(note)
        print("[ok] [G] statement-level mutations caught")
    pinned = {(False, False): 27660, (True, False): 27679,
              (False, True): 67681, (True, True): 67700}
    assert CHECKS == pinned[(mutations, long)], CHECKS
    print("OK: %d audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except AssertionError as exc:
        print(exc)
        raise SystemExit(1)
