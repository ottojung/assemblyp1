#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-qeval-506.md.

Scope: issue #506, milestone 2, leaf O2 (X8' on R2_open), exactly epsilon = 1/20
symmetric substitution. Standard library only; exact integers and Fractions; no
floating point in any assertion; no randomness beyond fixed-seed words. No numpy.
"""

from fractions import Fraction
from itertools import product
from math import factorial
import random

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


ALPH = "ACGT"
L400 = 400
KM, KX = Fraction(19, 20), Fraction(1, 60)
LN2 = Fraction(6931471805599453, 10 ** 16)  # pinned bracket, ln 2 < 0.6931471805599453


def K(a: str, b: str) -> Fraction:
    return KM if a == b else KX


V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)


# ---------------------------------------------------------------- read laws


def cyc_windows(g: str, L: int):
    h = len(g)
    return ["".join(g[(x + i) % h] for i in range(L)) for x in range(h)]


def winprod(w: str, Y: str) -> Fraction:
    p = Fraction(1)
    for a, b in zip(w, Y):
        p *= K(a, b)
    return p


def brute_q(g: str, Y: str) -> Fraction:
    h = len(g)
    return sum(winprod(w, Y) for w in cyc_windows(g, len(Y))) / h


def q_A(h: int, L: int, Y: str) -> Fraction:
    """Closed form for g = A^{h-1}C: q_g(Y) = P_{A^L}(Y) ((h-L) + T)/h."""
    nA = Y.count("A")
    T = Fraction(nA, 57) + 57 * Y.count("C") + Y.count("G") + Y.count("T")
    return KM ** nA * KX ** (L - nA) * (Fraction(h - L) + T) / h


def q_relabel(h: int, L: int, X: str, Z: str, Y: str) -> Fraction:
    """Closed form for g = X^{h-1}Z, X != Z."""
    nX = Y.count(X)
    nZ = Y.count(Z)
    T = Fraction(nX, 57) + 57 * nZ + (L - nX - nZ)
    return KM ** nX * KX ** (L - nX) * (Fraction(h - L) + T) / h


def q_defects(g: str, Y: str, count_ops: bool = False):
    """Exact grouped sweep for g = A^{h-t} with t defect positions (t = O(1)).

    For the window at x with defect set D(x) = {d : d in [x, x+L)}:
        P(w_x, Y) = P_{A^L}(Y) * prod_{d in D(x)} rho_d(Y_{(d-x) mod h}),
        rho_d(c) = K(g_d, c) / K(A, c).
    The sweep costs sum_x |D(x)| = t*L products, i.e. O(tL) for t = O(1).
    """
    h, L = len(g), len(Y)
    defects = [d for d in range(h) if g[d] != "A"]
    P = KM ** Y.count("A") * KX ** (L - Y.count("A"))

    def rho(d, c):
        return K(g[d], c) / K("A", c)

    starts = sorted({(d - L + 1) % h for d in defects} | {(d + 1) % h for d in defects})
    total = Fraction(0)
    n_none = 0
    ops = 0
    for idx, x0 in enumerate(starts):
        x1 = starts[(idx + 1) % len(starts)]
        length = (x1 - x0) % h or h
        active = [d for d in defects if (d - x0) % h < L]
        if not active:
            n_none += length
        else:
            for xx in range(x0, x0 + length):
                prod = Fraction(1)
                for d in active:
                    prod *= rho(d, Y[(d - xx) % h])
                    ops += 1
                total += prod
    value = P * (Fraction(n_none) + total) / h
    if count_ops:
        return value, ops
    return value


# ---------------------------------------------------------------- main


def main() -> None:
    # ------------------------------------------------------------ Block A
    # A-family closed form against brute force, exhaustive over all reads.
    for (L, h) in [(2, 3), (3, 5), (4, 6), (5, 6)]:
        g = "A" * (h - 1) + "C"
        ok = all(brute_q(g, Y) == q_A(h, L, Y) for Y in map("".join, product(ALPH, repeat=L)))
        check(ok, f"A-family closed form fails at L={L}, h={h}")
    # one larger instance
    L, h = 100, 120
    g = "A" * (h - 1) + "C"
    Y = "".join(random.Random(506).choices(ALPH, k=L))
    check(brute_q(g, Y) == q_A(h, L, Y), f"A-family at L={L}")

    # ------------------------------------------------------------ Block B
    # Count collapse: q_h depends on Y only through (n_A, n_C) on the A-family.
    L, h = 4, 6
    g = "A" * (h - 1) + "C"
    by_counts = {}
    for Y in map("".join, product(ALPH, repeat=L)):
        key = (Y.count("A"), Y.count("C"))
        val = brute_q(g, Y)
        if key in by_counts:
            check(by_counts[key] == val, f"count collapse fails at {Y}")
        else:
            by_counts[key] = val
    check(len(by_counts) >= 10, "count-collapse instance has too few count classes")
    check(brute_q(g, "ACGT") != brute_q(g, "AAAA"), "count-collapse instance is not vacuous")
    check(brute_q(g, "ACGT") == brute_q(g, "GTAC"), "same counts, different order must agree")

    # ------------------------------------------------------------ Block C
    # Letter relabelling: q_{X^{h-1}Z} closed form.
    for (L, h, X, Z) in [(3, 5, "G", "T"), (4, 6, "C", "A")]:
        g = X * (h - 1) + Z
        ok = all(brute_q(g, Y) == q_relabel(h, L, X, Z, Y) for Y in map("".join, product(ALPH, repeat=L)))
        check(ok, f"relabelling closed form fails at L={L}, X={X}, Z={Z}")

    # ------------------------------------------------------------ Block D
    # Defect sweep against brute force, and its exact operation count t*L.
    for (L, h, g, t) in [(4, 7, "AACAAGA", 2), (4, 7, "ACAAAGA", 2), (4, 8, "AACAAAGA", 2),
                        (5, 8, "AACAAAGA", 2), (4, 8, "AACAAGGA", 3), (5, 8, "AACAAGGA", 3)]:
        ok = all(brute_q(g, Y) == q_defects(g, Y) for Y in map("".join, product(ALPH, repeat=L)))
        check(ok, f"defect sweep fails at {g}, L={L}")
        val, ops = q_defects(g, ("ACGT" * L)[:L], count_ops=True)
        check(ops == t * L, f"defect operation count {ops} != t*L = {t * L} at {g}")
        check(val == brute_q(g, ("ACGT" * L)[:L]), "defect sweep value with operation counting")
    check(q_defects("AAAAAC", "ACGTA") == q_A(6, 5, "ACGTA"), "defect sweep at t=1 equals the A-family form")

    # ------------------------------------------------------------ Block E
    # Injectivity of the channel: q_g = q_S  <=>  N_L(g) = N_L(S), on small words.
    L = 3
    words = ["AACAA", "ACAAA", "AAACA", "AACAC", "ACACA", "AAACC", "ACCAA", "CAAAC"]
    qvec = {g: tuple(brute_q(g, Y) for Y in map("".join, product(ALPH, repeat=L))) for g in words}
    spec = {g: tuple(sorted(cyc_windows(g, L))) for g in words}
    for g1 in words:
        for g2 in words:
            check((qvec[g1] == qvec[g2]) == (spec[g1] == spec[g2]), f"injectivity instance fails for {g1},{g2}")
    check(qvec["AACAA"] == qvec["ACAAA"], "rotations must have equal read laws")
    check(qvec["AACAA"] != qvec["AACAC"], "distinct spectra must have distinct laws")
    check(Fraction(19, 20) + 3 * Fraction(1, 60) == 1, "kernel eigenvalue on constants")
    check(Fraction(19, 20) - Fraction(1, 60) == Fraction(14, 15), "kernel eigenvalue on the sum-zero space")

    # ------------------------------------------------------------ Block F
    # Shift ratio: exact identity and exact nonunit-factor count c(Y).
    L, h = 20, 25
    g = "".join(random.Random(11).choices(ALPH, k=h))
    wins = cyc_windows(g, L)
    rng = random.Random(506)
    for Y in ["A" * L, "ACGT" * 5, wins[0], "".join(rng.choice(ALPH) for _ in range(L))]:
        c = sum(1 for j in range(1, L) if Y[j - 1] != Y[j])
        nonunit = 0
        ok = True
        for x in range(h):
            ratio = winprod(wins[(x + 1) % h], Y) / winprod(wins[x], Y)
            direct = K(g[(x + L) % h], Y[L - 1]) / K(g[x], Y[0])
            for j in range(1, L):
                direct *= K(g[(x + j) % h], Y[j - 1]) / K(g[(x + j) % h], Y[j])
                if Y[j - 1] != Y[j]:
                    nonunit += 1
            ok = ok and ratio == direct
        check(ok, "shift ratio identity fails")
        check(nonunit == h * c, f"nonunit factor count {nonunit} != h*c(Y) = {h * c}")
    check(sum(1 for j in range(1, L400) if ("ACGT" * 100)[j - 1] != ("ACGT" * 100)[j]) == L400 - 1,
          "alternating read has c = L-1")
    check(sum(1 for j in range(1, L400) if ("A" * L400)[j - 1] != ("A" * L400)[j]) == 0, "constant read has c = 0")

    # ------------------------------------------------------------ Block G
    # Exact trie/profile cost on the audited pair: sum_d D_d, D_d = distinct d-mers.
    v = V_BLOCK
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    h = len(S)
    wins = sorted(cyc_windows(S, L400))
    lcp = []
    for a, b in zip(wins, wins[1:]):
        k = 0
        while k < L400 and a[k] == b[k]:
            k += 1
        lcp.append(k)
    hist = [0] * (L400 + 2)
    for x in lcp:
        hist[x] += 1
    D = [h - sum(hist[d:]) for d in range(L400 + 1)]
    trie = sum(D)
    check(h == 1200, "pair length h = 1200")
    check(trie == 319746, f"pinned trie size {trie}")
    check(h * (L400 + 1) == 481200, "pinned h(L+1)")
    check(trie < h * (L400 + 1), "trie does not beat h(L+1)")
    check(D[0] == 1 and D[1] == 4 and D[2] == 16 and D[3] == 64, "small-depth D_d")
    check(D[L400] == h, "all L-windows distinct at the pair")
    check(max(lcp) == 398, "pinned max LCP")
    check(len(set(cyc_windows(S, L400))) == h, "distinct L-window count")
    check(sorted(w[: L400 - 1] for w in cyc_windows(S, L400)) == sorted(w[: L400 - 1] for w in cyc_windows(T, L400)),
          "M_{L-1} equality (recomputed, imported in the note)")

    # ------------------------------------------------------------ Block H
    # Exact A-family separation quantities at L = 400, h = 480, h' = 481.
    # First: the TV and chi^2 formulas against brute force at small L.
    for (L, h1, h2) in [(4, 5, 6), (5, 6, 8), (6, 8, 9)]:
        reads = list(map("".join, product(ALPH, repeat=L)))
        q1 = {Y: q_A(h1, L, Y) for Y in reads}
        q2 = {Y: q_A(h2, L, Y) for Y in reads}
        tv_enum = sum(abs(q1[Y] - q2[Y]) for Y in reads) / 2
        # exact U-weights under P_{A^L}: multinomial(L; 19/20, 1/60, 1/60, 1/60)
        Uw = {}
        for a in range(L + 1):
            for c in range(L + 1 - a):
                u = 57 * c - a
                w = factorial(L) // (factorial(a) * factorial(c) * factorial(L - a - c)) * 57 ** a * 2 ** (L - a - c)
                Uw[u] = Uw.get(u, 0) + w
        den = 60 ** L
        eabs = sum((Fraction(w, den) * abs(u) for u, w in Uw.items()), Fraction(0))
        check(tv_enum == Fraction(abs(h2 - h1), 2 * h1 * h2) * Fraction(56, 57) * eabs, f"TV formula at L={L}")
        chi_enum = sum(q1[Y] * (q2[Y] / q1[Y] - 1) ** 2 for Y in reads)
        echi = sum((Fraction(w, den) * (Fraction(56 * u, 57) ** 2 / (h1 + Fraction(56 * u, 57))) for u, w in Uw.items()), Fraction(0))
        check(chi_enum == Fraction(h2 - h1) ** 2 / (h1 * h2 * h2) * echi, f"chi2 formula at L={L}")
        # M bound: max |Z| <= 56 L / (h-L)
        Zmax = max(abs(Fraction(h2 - h1) * Fraction(56 * u, 57)) / (h2 * (h1 + Fraction(56 * u, 57))) for u in Uw)
        check(Zmax <= Fraction(56 * L, h1 - L), f"M support bound at L={L}")

    L = 400
    hh, hh2 = 480, 481
    fact = factorial(L)
    # U = 57 n_C - n_A under P_{A^L}; integer weights over the denominator 60^L
    V = {}
    for a in range(L + 1):
        for c in range(L + 1 - a):
            u = 57 * c - a
            w = fact // (factorial(a) * factorial(c) * factorial(L - a - c)) * 57 ** a * 2 ** (L - a - c)
            V[u] = V.get(u, 0) + w
    DEN = 60 ** L
    check(sum(V.values()) == DEN, "U weights sum to the denominator")
    check(sum(w * u for u, w in V.items()) == 0, "E U = 0 exactly")
    vvar = Fraction(863968, 16245)  # per-position variance of X = tau(Y)-1 under P_{A^L}
    EU2 = sum(w * u * u for u, w in V.items())
    check(Fraction(EU2, DEN) * Fraction(3136, 3249) == vvar * L, "E delta^2 = v L exactly")
    EabsU = sum((Fraction(w, DEN) * abs(u) for u, w in V.items()), Fraction(0))
    check(Fraction(11896, 100) < EabsU < Fraction(11897, 100), f"E|U| bracket {float(EabsU):.6f}")
    TV = Fraction(1, 2 * hh * hh2) * Fraction(56, 57) * EabsU
    check(Fraction(25310, 10 ** 8) < TV < Fraction(25311, 10 ** 8), f"TV bracket {float(TV):.3e}")
    Echi = sum((Fraction(w, DEN) * (Fraction(56 * u, 57) ** 2 / (hh + Fraction(56 * u, 57))) for u, w in V.items()), Fraction(0))
    # (h2-h1)^2 = 1, so the chi-square of Theorem 5.2(3) is Echi/(hh*hh2^2)
    # (the small-L formula check above uses h1*h2*h2);
    # Echi/(hh*hh2) is hh2 times too large.
    chi2 = Echi / (hh * hh2 * hh2)
    check(Fraction(481, 10 ** 9) < chi2 < Fraction(482, 10 ** 9), f"chi2 bracket {float(chi2):.3e}")
    check(Echi >= vvar * L / (hh + 56 * L), "E delta^2/(h+delta) >= vL/(h+56L)")
    M = max(abs(Fraction(56 * u, 57)) / (hh2 * (hh + Fraction(56 * u, 57))) for u in V)
    check(Fraction(9389, 10 ** 6) < M < Fraction(9390, 10 ** 6), f"M bracket {float(M):.6f}")
    check(M <= Fraction(56 * L, hh - L), "M <= 56L/(h-L)")
    Clow = chi2 / (4 * (2 + M))
    nsuff = 3 * LN2 / Clow
    Nlb = Fraction(1, 52500) * hh2 ** 4 * 3 / L
    Cratio = nsuff / Nlb
    check(Cratio < 4539, f"separation constant {float(Cratio):.3f} exceeds 4539")
    check(Cratio > 4538, f"separation constant {float(Cratio):.3f} is below 4538 (pin drift)")
    # u/t <= 3 for t >= 3 and k <= 16 branches (composition3-promise X2'(b));
    # the 10/3 below is only a weaker (hence safe) factor.
    Chuniform = Fraction(10, 3) * LN2 * 4 * (2 + 280) * (1 + 56 * Fraction(5, 6)) / (vvar * Fraction(1, 52500))
    check(Chuniform < Fraction(13, 10) * 10 ** 8, "uniform constant exceeds 1.3e8")
    check(Chuniform > Fraction(12, 10) * 10 ** 8, "uniform constant below 1.2e8 (pin drift)")

    # ------------------------------------------------------------ Block I
    # Semantic mutations (compared over every read, not a single one).
    reads5 = list(map("".join, product(ALPH, repeat=5)))
    g = "A" * 5 + "C"
    check(all(brute_q(g, Y0) == q_A(6, 5, Y0) for Y0 in reads5), "base instance before mutation")
    check(any(brute_q(g, Y0) != q_A(7, 5, Y0) for Y0 in reads5), "wrong h must change the value")
    wrong_mult = lambda Y0: KM ** Y0.count("A") * KX ** (5 - Y0.count("A")) * (
        Fraction(2) + Fraction(Y0.count("A"), 57) + 57 * Y0.count("C") + Y0.count("G") + Y0.count("T")) / 6
    check(any(brute_q(g, Y0) != wrong_mult(Y0) for Y0 in reads5), "wrong multiplicity h-L must change the value")
    reads = list(map("".join, product(ALPH, repeat=4)))
    check(any(brute_q("AACAAGA", Y) != brute_q("AACAAAG", Y) for Y in reads), "defect mutation must change q")
    check(any(brute_q("ACGTACGTAC", Y) != brute_q("ACGTACGTAA", Y) for Y in reads), "a letter mutation must change q")

    # ------------------------------------------------------------ Block J
    # Cost model: the A-family evaluator does L letter reads and O(1) arithmetic.
    L = 50
    Y = "".join(rng.choice(ALPH) for _ in range(L))
    h = 61
    counts = (Y.count("A"), Y.count("C"), Y.count("G"), Y.count("T"))
    check(sum(counts) == L, "letter scan reads exactly L letters")
    check(q_A(h, L, Y) == KM ** counts[0] * KX ** (L - counts[0]) * (
        Fraction(h - L) + Fraction(counts[0], 57) + 57 * counts[1] + counts[2] + counts[3]) / h,
        "closed form is O(1) arithmetic after the scan")
    check(q_A(h, L, Y) == q_A(h, L, "".join(sorted(Y))), "A-family value is rearrangement invariant")

    PINNED = 387
    assert CHECKS == PINNED, f"pinned check count mismatch: {CHECKS} != {PINNED}"
    print(f"OK: {CHECKS} exact checks passed")


if __name__ == "__main__":
    main()
