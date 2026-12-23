#!/usr/bin/env python3
"""Exact finite checks for x10-o2-wspanobstr-506.md (#506 milestone 2, O2/X8'/E13).

Standard library only.  Integer/Fraction arithmetic; no floating point in any
assertion; no randomness beyond the fixed-seed word of the pair construction
(``random.Random(506)``, the same deterministic word as r2-full / x10-o2-llrsuper).

The script checks the concrete finite claims of the note:

  * Block A: the pair S,T at L = 400 and L = 1000: h = 3L, h-3 common
    L-windows, three S-only and three T-only windows, all six of the form
    (letter) v (letter); full k-profile sweep at L = 400 and a pinned set at
    L = 1000; the L-spectra differ; the 4x4 connector matrix R (six entries
    +-196/225, rank 2, zero row/column sums, ||R||_1 = 392/75) and the total
    variation 49/22500 (L = 400), 49/56250 (L = 1000).
  * Block B: the endpoint profile p_S, p_T exactly (p_S - p_T = R/h, total
    variation equal to the full-read one).
  * Block C: the exact window-factor identity
    q_S(Y) - q_T(Y) = R(Y_0,Y_{L-1}) P_v(Y_{1..L-2}) / h on the integer scale,
    for all 16 endpoint pairs at L = 400 and a pinned set at L = 1000; the
    witness read A v A separates and the null read G v G is exactly zero.
  * Block D: the pair normal form of a WSpan member: for symmetric
    aggregators the score depends on the six special windows only through
    their value multisets; a span-L factor separates where the multisets
    differ; arrangement (position) aggregators separate even with equal
    multisets.
  * Block E: exhaustive small instance L = 6, h = 18 (all 4096 reads): pair
    structure, profile equality and the normal form for several factor
    tables and aggregators.
  * Block F: threshold arithmetic at the pair (N_ub, Lambda brackets,
    Pinsker escape factors, reproduced exact-window obstruction) with exact
    rationals only.
  * Block G: the window-oracle adversary for the evaluation obstruction
    (h = 6, every query subset of size < h is defeated by two factor tables
    agreeing on the queries and differing at an unqueried window).
  * Block H: semantic mutations (a changed letter breaks the profile
    equality; a changed connector changes R; swapping S and T flips the
    sign of the read-law difference; the null witness is non-vacuous).
"""

import itertools
import random
from collections import Counter
from fractions import Fraction

CHECKS = []


def check(condition, message):
    if not condition:
        raise AssertionError(message)
    CHECKS.append(message)


# --------------------------------------------------------------------------
# Exact kernel: K(a,a) = 57/60, K(a,b) = 1/60 (i.e. 19/20 and 1/60).
# --------------------------------------------------------------------------


def k_int(a, b):
    """Numerator of K(a,b) over the common denominator 60."""
    return 57 if a == b else 1


K_FRAC = {(a, b): Fraction(k_int(a, b), 60) for a in "ACGT" for b in "ACGT"}


# The 398-mer V_BLOCK of r2-mass-506.md Theorem 4.2 (carried verbatim).
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)


def v_word(L):
    if L == 400:
        return V_BLOCK
    if L == 1000:
        return "".join(random.Random(506).choices("ACGT", k=L - 2))
    raise ValueError(L)


def pair(L):
    v = v_word(L)
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    return v, S, T


def windows(g, k):
    h = len(g)
    return [g[x:x + k] if x + k <= h else g[x:] + g[:x + k - h] for x in range(h)]


def window_at(g, x, L):
    h = len(g)
    x %= h
    return g[x:x + L] if x + L <= h else g[x:] + g[:x + L - h]


def six_sets(S, T, L):
    WS = Counter(windows(S, L))
    WT = Counter(windows(T, L))
    return WS - WT, WT - WS


def connector_matrix(S, T, L):
    plus, minus = six_sets(S, T, L)
    R = {(a, b): Fraction(0) for a in "ACGT" for b in "ACGT"}
    for w in plus:
        for a in "ACGT":
            for b in "ACGT":
                R[(a, b)] += K_FRAC[(w[0], a)] * K_FRAC[(w[-1], b)]
    for w in minus:
        for a in "ACGT":
            for b in "ACGT":
                R[(a, b)] -= K_FRAC[(w[0], a)] * K_FRAC[(w[-1], b)]
    return R


# --------------------------------------------------------------------------
# Block A: pair structure and the connector matrix R.
# --------------------------------------------------------------------------


def block_A():
    for L in (400, 1000):
        v, S, T = pair(L)
        h = len(S)
        check(h == 3 * L and len(v) == L - 2, f"A L={L}: h = 3L, |v| = L-2")
        WS = Counter(windows(S, L))
        WT = Counter(windows(T, L))
        plus = WS - WT
        minus = WT - WS
        check(sum((WS & WT).values()) == h - 3, f"A L={L}: h-3 common L-windows")
        check(sorted(plus.values()) == [1, 1, 1] and sorted(minus.values()) == [1, 1, 1],
              f"A L={L}: three S-only and three T-only windows, multiplicity one")
        check(all(w[1:-1] == v for w in list(plus) + list(minus)),
              f"A L={L}: all six differing windows are (letter) v (letter)")
        check(set(plus).isdisjoint(minus), f"A L={L}: the six windows are distinct")
        check(WS != WT, f"A L={L}: L-spectra differ")

        if L == 400:
            ks = range(1, L)
        else:
            ks = (1, 2, 3, 5, 10, 50, 100, 200, 499, 500, 999)
        for k in ks:
            check(Counter(windows(S, k)) == Counter(windows(T, k)),
                  f"A L={L} k={k}: k-mer profiles equal")
        check(Counter(windows(S, L)) != Counter(windows(T, L)),
              f"A L={L} k=L: L-mer profiles differ")

        R = connector_matrix(S, T, L)
        nz = {key: val for key, val in R.items() if val != 0}
        check(len(nz) == 6, f"A L={L}: R has exactly six nonzero entries")
        check(all(abs(val) == Fraction(196, 225) for val in nz.values()),
              f"A L={L}: every nonzero R entry is +-196/225")
        check(sum(abs(val) for val in R.values()) == Fraction(392, 75),
              f"A L={L}: ||R||_1 = 392/75")
        for a in "ACGT":
            check(sum(R[(a, b)] for b in "ACGT") == 0, f"A L={L}: row {a} of R sums to 0")
            check(sum(R[(b, a)] for b in "ACGT") == 0, f"A L={L}: column {a} of R sums to 0")
        rows = [[R[(a, b)] for b in "ACGT"] for a in "ACGT"]
        rank = 0
        for col in range(4):
            pivot = None
            for rr in range(rank, 4):
                if rows[rr][col] != 0:
                    pivot = rr
                    break
            if pivot is None:
                continue
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            pv = rows[rank][col]
            rows[rank] = [x / pv for x in rows[rank]]
            for rr in range(4):
                if rr != rank and rows[rr][col] != 0:
                    f = rows[rr][col]
                    rows[rr] = [x - f * y for x, y in zip(rows[rr], rows[rank])]
            rank += 1
        check(rank == 2, f"A L={L}: rank R = 2")
        tv = Fraction(392, 75) / (2 * h)
        expected = Fraction(49, 22500) if L == 400 else Fraction(49, 56250)
        check(tv == expected, f"A L={L}: TV = ||R||_1/(2h)")


# --------------------------------------------------------------------------
# Block B: endpoint profile.
# --------------------------------------------------------------------------


def endpoint_profile(g, L):
    h = len(g)
    p = {(a, b): Fraction(0) for a in "ACGT" for b in "ACGT"}
    for i in range(h):
        for a in "ACGT":
            for b in "ACGT":
                p[(a, b)] += K_FRAC[(g[i], a)] * K_FRAC[(g[(i + L - 1) % h], b)]
    return {key: val / h for key, val in p.items()}


def block_B():
    for L in (400, 1000):
        v, S, T = pair(L)
        h = len(S)
        pS = endpoint_profile(S, L)
        pT = endpoint_profile(T, L)
        check(sum(pS.values()) == 1 and sum(pT.values()) == 1,
              f"B L={L}: endpoint profiles are probability vectors")
        R = connector_matrix(S, T, L)
        check(all(pS[key] - pT[key] == R[key] / h for key in pS),
              f"B L={L}: p_S - p_T = R/h entrywise")
        tv = sum(abs(pS[key] - pT[key]) for key in pS) / 2
        expected = Fraction(49, 22500) if L == 400 else Fraction(49, 56250)
        check(tv == expected, f"B L={L}: endpoint TV equals full-read TV")


# --------------------------------------------------------------------------
# Block C: exact read-law identity and witness/null reads.
# --------------------------------------------------------------------------


def q_int(g, Y, L):
    """h * 60^L * q_g(Y) as an integer."""
    h = len(g)
    total = 0
    for x in range(h):
        p = 1
        for i in range(L):
            p *= k_int(g[(x + i) % h], Y[i])
        total += p
    return total


def r_int(S, T, L, y0, yL):
    plus, minus = six_sets(S, T, L)
    r = 0
    for w in plus:
        r += k_int(w[0], y0) * k_int(w[-1], yL)
    for w in minus:
        r -= k_int(w[0], y0) * k_int(w[-1], yL)
    return r


def p_v_int(v, Y):
    """60^(L-2) * P_v(Y[1..L-2]) as an integer."""
    p = 1
    for i in range(len(v)):
        p *= k_int(v[i], Y[i + 1])
    return p


def prod_window(w, Y):
    p = 1
    for a, b in zip(w, Y):
        p *= k_int(a, b)
    return p


def block_C():
    for L in (400, 1000):
        v, S, T = pair(L)
        reads = [("witness", "A" + v + "A"), ("null", "G" + v + "G")]
        if L == 400:
            reads += [("Rzero", "G" + v + "T"), ("Rnonzero", "C" + v + "G")]
        for name, Y in reads:
            diff = q_int(S, Y, L) - q_int(T, Y, L)
            rhs = r_int(S, T, L, Y[0], Y[-1]) * p_v_int(v, Y)
            check(diff == rhs,
                  f"C L={L} {name}: q_S-q_T = R(y0,yL-1) P_v(mid) on the integer scale")
            if name == "witness":
                check(diff > 0, f"C L={L} witness: q_S > q_T")
            if name == "null":
                check(diff == 0, f"C L={L} null: q_S = q_T exactly")
        if L == 400:
            for a in "ACGT":
                for b in "ACGT":
                    Y = a + v + b
                    diff = q_int(S, Y, L) - q_int(T, Y, L)
                    check((diff == 0) == (r_int(S, T, L, a, b) == 0),
                          f"C L={L} endpoints {a}{b}: q equal iff R entry zero")

        for name, Y in [("witness", "A" + v + "A"), ("null", "G" + v + "G")]:
            plus, minus = six_sets(S, T, L)
            valS = sorted(prod_window(w, Y) for w in plus)
            valT = sorted(prod_window(w, Y) for w in minus)
            if name == "witness":
                check(valS != valT, f"C L={L} witness: the six-window value multisets differ")
                check([x // valS[0] for x in valS] == [1, 1, 3249],
                      f"C L={L} witness: S values are {{1, 1, 57^2}} up to scale")
                check([x // valT[0] for x in valT] == [1, 57, 57],
                      f"C L={L} witness: T values are {{1, 57, 57}} up to scale")
            else:
                check(valS == valT, f"C L={L} null: the six-window value multisets agree")
                check([x // valS[0] for x in valS] == [1, 1, 57],
                      f"C L={L} null: both values are {{1, 1, 57}} up to scale")


# --------------------------------------------------------------------------
# Block D: the pair normal form at both lengths.
# --------------------------------------------------------------------------


def factor_tables(S, L):
    fixed = windows(S, L)[7]

    def f_indicator(w, Y):
        return 1 if w == fixed else 0

    def f_kernel(w, Y):
        return prod_window(w, Y)

    def f_hash(w, Y):
        return (sum(ord(c) for c in w) + sum(ord(c) for c in Y)) % 7

    return [("indicator", f_indicator), ("kernel", f_kernel), ("hash", f_hash)]


SYMMETRIC_AGGS = [
    ("sum", lambda vals: sum(vals)),
    ("max", lambda vals: max(vals)),
    ("min", lambda vals: min(vals)),
    ("sorted", lambda vals: tuple(sorted(vals))),
]


def score_sequence(F, g, Y, L):
    return [F(window_at(g, x, L), Y) for x in range(len(g))]


def reduced_multisets(F, S, T, Y, L):
    plus, minus = six_sets(S, T, L)
    common = Counter(windows(S, L)) & Counter(windows(T, L))
    C = [F(w, Y) for w in common.elements()]
    A = [F(w, Y) for w in plus]
    B = [F(w, Y) for w in minus]
    return C, A, B


def block_D():
    for L in (400, 1000):
        v, S, T = pair(L)
        h = len(S)
        reads = ["A" + v + "A", "G" + v + "G", v + "AC", "T" + v + "C"]
        separated = 0
        for fname, F in factor_tables(S, L):
            for Y in reads:
                seqS = score_sequence(F, S, Y, L)
                seqT = score_sequence(F, T, Y, L)
                C, A, B = reduced_multisets(F, S, T, Y, L)
                for aname, Agg in SYMMETRIC_AGGS:
                    check(Agg(sorted(C + A)) == Agg(seqS),
                          f"D L={L} F={fname} Agg={aname}: S score = Agg(common + S-only multisets)")
                    check(Agg(sorted(C + B)) == Agg(seqT),
                          f"D L={L} F={fname} Agg={aname}: T score = Agg(common + T-only multisets)")
                if sorted(A) == sorted(B):
                    for aname, Agg in SYMMETRIC_AGGS:
                        check(Agg(seqS) == Agg(seqT),
                              f"D L={L} F={fname}: equal six-multisets imply equal symmetric score")
                if sorted(A) != sorted(B):
                    separated += 1
        check(separated > 0, f"D L={L}: some read has differing six-window multisets")

        # Arrangement escape with equal value multisets.
        plus, minus = six_sets(S, T, L)
        p1 = sorted(plus)[0]
        q2 = sorted(minus)[1]
        pos_p1 = [x for x in range(h) if window_at(S, x, L) == p1][0]
        pos_q2 = [x for x in range(h) if window_at(T, x, L) == q2][0]

        def Fmark(w, Y, p1=p1, q2=q2):
            return 1 if w in (p1, q2) else 0

        weights = list(range(h))
        Y = "A" + v + "A"
        seqS = score_sequence(Fmark, S, Y, L)
        seqT = score_sequence(Fmark, T, Y, L)
        check(sorted(x for x in seqS if x) == sorted(x for x in seqT if x),
              f"D L={L}: marked factor has equal nonzero value multisets")
        check(sum(w * s for w, s in zip(weights, seqS)) != sum(w * s for w, s in zip(weights, seqT)),
              f"D L={L}: position aggregator separates with equal value multisets")
        check(pos_p1 != pos_q2, f"D L={L}: the two marked windows sit at different positions")


# --------------------------------------------------------------------------
# Block E: exhaustive small instance L = 6, h = 18.
# --------------------------------------------------------------------------


def block_E():
    L = 6
    v = "GCTA"
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    h = len(S)
    check(h == 18, "E: h = 18 = 3L")
    WS = Counter(windows(S, L))
    WT = Counter(windows(T, L))
    plus = WS - WT
    minus = WT - WS
    check(sum((WS & WT).values()) == h - 3, "E: h-3 common windows")
    check(len(plus) == 3 and len(minus) == 3, "E: 3/3 differing windows")
    check(all(w[1:-1] == v for w in list(plus) + list(minus)),
          "E: differing windows are (letter) v (letter)")
    for k in range(1, L):
        check(Counter(windows(S, k)) == Counter(windows(T, k)), f"E k={k}: profiles equal")
    check(Counter(windows(S, L)) != Counter(windows(T, L)), "E k=L: L-spectra differ")

    rng = random.Random(506)

    def random_table():
        table = {}

        def F(w, Y):
            key = (w, Y)
            if key not in table:
                table[key] = rng.randrange(3)
            return table[key]

        return F

    tables = [random_table() for _ in range(3)]
    agg_list = SYMMETRIC_AGGS + [("weighted", lambda vals: sum(i * x for i, x in enumerate(vals)))]
    count = 0
    for tup in itertools.product("ACGT", repeat=L):
        Y = "".join(tup)
        count += 1
        for F in tables:
            C, A, B = reduced_multisets(F, S, T, Y, L)
            seqS = score_sequence(F, S, Y, L)
            seqT = score_sequence(F, T, Y, L)
            for aname, Agg in agg_list:
                if aname in ("sum", "max", "sorted"):
                    check(Agg(sorted(C + A)) == Agg(seqS), "E: normal form S")
                    check(Agg(sorted(C + B)) == Agg(seqT), "E: normal form T")
                if aname == "sorted":
                    check((tuple(sorted(C + A)) == tuple(sorted(C + B)))
                          == (Agg(seqS) == Agg(seqT)),
                          "E: injective symmetric criterion")
    check(count == 4096, "E: all 4096 reads enumerated")


# --------------------------------------------------------------------------
# Block F: threshold arithmetic (exact rationals only).
# --------------------------------------------------------------------------


def block_F():
    lam_lo = Fraction(4133, 10 ** 4)
    lam_hi = Fraction(4134, 10 ** 4)
    nub400 = 4 * 1200 ** 4 * 1203
    nub1000 = 4 * 3000 ** 4 * 3003
    check(nub400 == 9978163200000000, "F: N_ub(1200,3) = 9978163200000000")
    check(nub1000 == 972972000000000000, "F: N_ub(3000,3) = 972972000000000000")
    kl400 = 2 * Fraction(49, 22500) ** 2
    kl1000 = 2 * Fraction(49, 56250) ** 2
    check(kl400 == Fraction(4802, 506250000), "F: 2 TV^2 = 4802/506250000 at L=400")
    check(kl400 * nub400 / (2 * lam_hi) > 11 * 10 ** 10,
          "F: LLR escape factor > 1.1e11 at L=400")
    check(kl1000 * nub1000 / (2 * lam_hi) > 17 * 10 ** 11,
          "F: LLR escape factor > 1.7e12 at L=1000")
    check(2 * lam_hi / (kl400 * nub400) < Fraction(1, 10 ** 10),
          "F: forced constant below 1e-10 at L=400")
    check(2 * lam_hi / (kl1000 * nub1000) < Fraction(1, 10 ** 10),
          "F: forced constant below 1e-10 at L=1000")
    kl_win_hi = Fraction(12588, 10 ** 29)
    forced = 2 * lam_lo / (kl_win_hi * nub1000)
    check(forced > Fraction(67, 10) * 10 ** 5,
          "F: reproduced exact-window obstruction > 6.7e6 at L=1000")
    check(lam_lo < lam_hi, "F: Lambda_3 bracket ordered")


# --------------------------------------------------------------------------
# Block G: window-oracle adversary for the evaluation obstruction.
# --------------------------------------------------------------------------


def block_G():
    h = 6
    defeated = 0
    for mask in range(2 ** h):
        queried = [x for x in range(h) if (mask >> x) & 1]
        if len(queried) >= h:
            continue
        unqueried = [x for x in range(h) if x not in queried]
        x0 = unqueried[0]
        F = [0] * h
        Fp = [0] * h
        Fp[x0] = 1
        check(all(F[x] == Fp[x] for x in queried), "G: the two factors agree on the queries")
        check(sum(F) != sum(Fp), "G: the sum aggregator differs on the two factors")
        defeated += 1
    check(defeated == 2 ** h - 1, "G: every query subset of size < h is defeated")


# --------------------------------------------------------------------------
# Block H: semantic mutations.
# --------------------------------------------------------------------------


def block_H():
    L = 400
    v, S, T = pair(L)
    v2 = "A" + v[1:] if v[0] != "A" else "C" + v[1:]
    S2 = v2 + "AC" + v2 + "GT" + v2 + "CA"
    check(Counter(windows(S2, L - 1)) != Counter(windows(T, L - 1)),
          "H: a one-letter mutation breaks the (L-1)-profile equality")
    S3 = v + "AC" + v + "GA" + v + "CA"
    R0 = connector_matrix(S, T, L)
    R3 = connector_matrix(S3, T, L)
    check(R0 != R3, "H: a connector mutation changes R")
    row_broken = any(sum(R3[(a, b)] for b in "ACGT") != 0 for a in "ACGT")
    col_broken = any(sum(R3[(a, b)] for a in "ACGT") != 0 for b in "ACGT")
    check(row_broken or col_broken,
          "H: a connector mutation breaks a row or column sum of R")
    Y = "A" + v + "A"
    d1 = q_int(S, Y, L) - q_int(T, Y, L)
    d2 = q_int(T, Y, L) - q_int(S, Y, L)
    check(d1 == -d2 and d1 > 0, "H: swapping S and T flips the difference; witness nonzero")
    check(q_int(S, "G" + v + "G", L) == q_int(T, "G" + v + "G", L),
          "H: null witness exactly zero")
    check(d1 != 0, "H: witness nonzero (the null/witness tests are not vacuous)")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    print(f"verify_506_x10_o2_wspanobstr: ALL CHECKS PASSED ({len(CHECKS)} checks)")


if __name__ == "__main__":
    main()
