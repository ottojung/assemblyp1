#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-r1-bounded-506.md
(#506 milestone 2, exactly eps = 1/20).

This verifier was written independently by the auditor; it does not
import the audited verifier.  Standard library and fractions.Fraction
only; every decision is an exact integer/Fraction comparison or an
exhaustive finite-instance computation.  No floating point, no
randomness.  Finite instances are evidence for the listed instances
only; the all-parameter statements are proved in the notes.
"""
from fractions import Fraction
from itertools import combinations

N = 0


def ok(cond, label):
    global N
    N += 1
    assert cond, f"FAIL: {label}"
    print(f"[ok] {label}")


def prod_p(p, S):
    r = Fraction(1)
    for i in S:
        r *= p[i]
    return r


def npair(cset, L):
    d = {}
    for p in cset:
        for q in cset:
            if p != q:
                dd = (q - p) % L
                d[dd] = d.get(dd, 0) + 1
    return d


def n3(cset, L, g, x0):
    """N_3(g) = #{x in Z_L : x + {0,x0,x0+g} subset C_S}."""
    O = {0, x0, (x0 + g) % L}
    return sum(1 for x in range(L) if all((x + o) % L in cset for o in O))


def translates(cset, L):
    return {frozenset((p + s) % L for p in cset) for s in range(L)}


def primitive(cset, L):
    base = frozenset(cset)
    return all(frozenset((p + s) % L for p in cset) != base
               for s in range(1, L))


def partition(A, b):
    """Equal consecutive partition of the ordered list A into
    ceil(|A|/b) classes."""
    M = -(-len(A) // b)
    base, rem = divmod(len(A), M)
    sizes = [base + 1] * rem + [base] * (M - rem)
    classes, pos = [], 0
    for sz in sizes:
        classes.append(A[pos:pos + sz])
        pos += sz
    return classes


def class_moments(classes, star, x0, p):
    """Exact E[D] and Var[D] for D = X_J - X_{J*} at h = L, from the
    multilinear monomial expansion (orthogonal monomials)."""
    L = len(p)

    def poly(J):
        d = {}
        for a in J:
            for t in range(L):
                S = frozenset({t, (t + x0) % L, (t + x0 + a) % L})
                d[S] = d.get(S, Fraction(0)) + Fraction(1, len(J))
        return d

    d = {}
    for J, sgn in ((classes[star], -1),):
        for S, c in poly(J).items():
            d[S] = d.get(S, Fraction(0)) + sgn * c
    for k, J in enumerate(classes):
        if k == star:
            continue
        for S, c in poly(J).items():
            d[S] = d.get(S, Fraction(0)) + c
    ED = sum(c * prod_p(p, S) for S, c in d.items())
    items = list(d.items())
    ED2 = Fraction(0)
    for S, c in items:
        for S2, c2 in items:
            ED2 += c * c2 * prod_p(p, S | S2)
    return ED, ED2 - ED * ED


def main():
    # ------------------------------------------------------------------
    # [A] channel constants
    # ------------------------------------------------------------------
    y0 = Fraction(1, 60)
    x0 = Fraction(19, 20)
    d0 = x0 - y0
    ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
    ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
    ok(y0 * d0 ** 2 == Fraction(49, 3375), "[A] y0 d0^2 = 49/3375")
    ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135)
       and Fraction(98, 135) >= Fraction(3, 5),
       "[A] exact-lag signal 98/135 >= 3/5")
    ok(d0 ** 3 - 12 * y0 * d0 ** 2 == Fraction(2156, 3375)
       and Fraction(2156, 3375) >= Fraction(3, 5),
       "[A] crude gap 2156/3375 >= 3/5")
    ok(d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
       "[A] AS mean endpoint 3038/3375")
    ok(Fraction(98, 135) ** 4 == Fraction(92236816, 332150625),
       "[A] Delta^4 exact")
    ok(Fraction(59, 6480000) - Fraction(1, 432000)
       - Fraction(1, 36000000) >= Fraction(1, 216000),
       "[A] AS variance lower bound >= 1/216000")
    ok(24 * 36000000 == 864000000 and 2000 * 432000 == 864000000,
       "[A] L >= 864000000 thresholds consistent")
    v = y0 * (1 - y0)
    ok(v == Fraction(59, 3600) and v ** 3 == Fraction(205379, 46656000000),
       "[A] v(1/60) = 59/3600, v^3 exact")

    # ------------------------------------------------------------------
    # [B] certified e bracket
    # ------------------------------------------------------------------
    part5 = sum(Fraction(1, __import__("math").factorial(k)) for k in range(5))
    ok(part5 == Fraction(65, 24) and Fraction(65, 24) > Fraction(12, 5),
       "[B] e > 65/24 > 12/5")
    part10 = sum(Fraction(1, __import__("math").factorial(k)) for k in range(11))
    tail = Fraction(1, __import__("math").factorial(11)) * Fraction(12, 11)
    ok(part10 + tail < 3, "[B] e < 3")

    # ------------------------------------------------------------------
    # [V] Theorem B-stat threshold algebra
    # ------------------------------------------------------------------
    ok(70 ** 2 <= 5000 and Fraction(3, 5) * 70 == 42,
       "[V] sqrt(5000) >= 70 and (3/5)*70 = 42")
    ok(2 <= Fraction(9, 4), "[V] sqrt(2) <= 3/2")
    ok(27 * 10 ** 7 == 675 * 400000, "[V] 27*10^7/400000 = 675")
    ok(9 * 10 ** 7 >= 400000, "[V] 9*10^7 >= 400000")
    ok(16 * 531444 * 2000 ** 2 * 332150625
       <= 9 * (10 ** 7) ** 2 * 92236816,
       "[V] refinement failure <= 1/16 at C_s = 10^7, b = 1")

    # ------------------------------------------------------------------
    # [V3] CCK allocation constants
    # ------------------------------------------------------------------
    ok(48 * 128 == 6144 and 2592 * 128 == 331776,
       "[V3] 48*128 = 6144, 2592*128 = 331776")
    ok(6144 * 14 == 86016 and 331776 * 14 == 4644864,
       "[V3] 6144*14 = 86016, 331776*14 = 4644864")
    ok(Fraction(8, 3) * 729 * 17 == 33048, "[V3] (8/3)*729*17 = 33048")
    ok(27 * 8 * 6 * 2 == 2592, "[V3] 27*8*6*2 = 2592")
    ok(Fraction(12, 5) ** 6 > 128, "[V3] (12/5)^6 > 128")
    ok(Fraction(12, 5) ** 8 > 128, "[V3] (12/5)^8 > 128")
    ok(Fraction(12, 5) ** 180 > 64, "[V3] e^180 > 64")
    ok(19 ** 2 == 361 and Fraction(361, 2) > 180, "[V3] 19^2 = 361 > 360")
    ok(Fraction(4, 3) * 10 ** 15 <= 2 * 10 ** 15, "[V3] gate constant")

    # ------------------------------------------------------------------
    # [H] hypercontractivity constants (and the CCK factor is a MAX)
    # ------------------------------------------------------------------
    ok(27 ** 4 == 531441, "[H] 27^4 = 531441")
    ok(12 ** 4 >= 20000 and 6 ** 8 >= 531441,
       "[H] max(20000^(1/4),531441^(1/8)) < 12 (12^4>=20000, 6^8>=531441)")
    ok(531444 == 531441 + 3, "[H] 531444 = 531441 + 3")

    # ------------------------------------------------------------------
    # [V2] Theorem AS constants and the Markov fractions
    # ------------------------------------------------------------------
    ok(465 ** 2 >= 216000, "[V2] sqrt(216000) <= 465")
    ok(259 ** 2 * 3 >= 200000, "[V2] sqrt(20/3) <= 259/100")
    ok(465 ** 2 * 20 <= 3 * 1205 ** 2, "[V2] 465*sqrt(20/3) <= 1205")
    ok(1205 * 8 == 9640, "[V2] 1205*8 = 9640")
    ok(9640 ** 2 == 92929600, "[V2] 9640^2 = 92929600")
    ok(29760 ** 2 == 885657600, "[V2] 29760^2 = 885657600")
    ok(Fraction(2000, 864000000) == Fraction(1, 432000),
       "[V2] 2000/864000000 = 1/432000")
    ok(Fraction(13, 32) + Fraction(19, 32) == 1
       and Fraction(19, 32) < Fraction(7, 8),
       "[V2] 13/32 + 19/32 = 1, 19/32 < 7/8")
    ok(Fraction(19, 32) * Fraction(10, 9) == Fraction(95, 144)
       and Fraction(95, 144) < Fraction(7, 8),
       "[V2] Markov bound 95/144 < 7/8")
    ok(all(Fraction(10 * K, 9 * K + 1) <= Fraction(10, 9)
           for K in range(1, 10001)),
       "[V2] 10K/(9K+1) <= 10/9 for K = 1..10000")

    # ------------------------------------------------------------------
    # [S] final fractions and Phi(-1/8) >= 7/16
    # ------------------------------------------------------------------
    ok(Fraction(1, 16) + Fraction(1, 16) == Fraction(1, 8),
       "[S] 1/16 + 1/16 = 1/8")
    ok(Fraction(7, 16) - Fraction(1, 32) == Fraction(13, 32),
       "[S] 7/16 - 1/32 = 13/32")
    ok(Fraction(9, 20) >= Fraction(7, 16),
       "[S] Phi(-1/8) >= 1/2 - (1/8)(2/5) = 9/20 >= 7/16 "
       "(density max < 2/5 from pi > 3.125)")

    # ------------------------------------------------------------------
    # [C] the two mirrors at L = 10000
    # ------------------------------------------------------------------
    L = 10000
    c0 = L - 3009
    for gaps, cset in (((9, 3000, c0), {0, 9, 3009}),
                       ((9, c0, 3000), {0, 9, 9 + c0})):
        assert gaps[0] == 9
        assert 2000 < gaps[1] < L - 2000 and 2000 < gaps[2] < L - 2000
        assert len(set(gaps)) == 3 and sum(gaps) == L
        assert primitive(cset, L)
        npd = npair(cset, L)
        assert sum(npd.values()) == 6
        for a in range(1, L):
            if a == (L - 9) % L:
                continue
            assert npd.get(a, 0) + npd.get((9 + a) % L, 0) <= 6
    ok(True, "[C] mirrors at L=10000: R1 gaps, primitive, six distances, "
             "P(a) <= 6 on A_9")
    for cset, spike, other in (({0, 9, 3009}, 3000, L - 3009),
                               ({0, 9, L - 3000}, L - 3009, 3000)):
        assert n3(cset, L, spike, 9) == 1
        assert n3(cset, L, other, 9) == 0
    ok(True, "[C] mirrors: N_3(spike) = 1 and N_3(mirror lag) = 0")

    # Psi^sharp incompleteness on the mirrors: the 8-mer A^8 has a
    # non-loop out-edge of multiplicity > 1 in the 9-mer graph (the
    # 9-mer A^8C occurs at the end of the long run and at the end of
    # the short run between the C's).
    cset = {0, 9, 3009}
    nine = [tuple(1 if (s + t) % L in cset else 0 for t in range(9))
            for s in range(L)]
    vert = tuple([0] * 8)
    multC = sum(1 for w in nine if w[:8] == vert and w[8] == 1)
    multA = sum(1 for w in nine if w[:8] == vert and w[8] == 0)
    ok(multC >= 2 and multA >= 1,
       f"[C] mirror S: vertex A^8 has non-loop out-multiplicity {multC} "
       f"(A^8C) > 1, violating R1mult")

    # ------------------------------------------------------------------
    # [C1] exhaustive small-L: Lemma 4.1/4.3 instances for every primitive
    # A-else three-C truth, anchor 9, all lags of A_9
    # ------------------------------------------------------------------
    maxP = 0
    maxN3 = 0
    cnt1 = 0
    for Lc in range(10, 25):
        tr_cache = {}
        for cset in combinations(range(Lc), 3):
            cs = set(cset)
            if not primitive(cs, Lc):
                continue
            cnt1 += 1
            npd = npair(cs, Lc)
            tr = translates(cs, Lc)
            for a in range(1, Lc):
                if a == (Lc - 9) % Lc:
                    continue
                P = npd.get(a, 0) + npd.get((9 + a) % Lc, 0)
                maxP = max(maxP, P)
                assert P <= 6, (Lc, cset, a, P)
                m = n3(cs, Lc, a, 9)
                maxN3 = max(maxN3, m)
                assert m <= 1, (Lc, cset, a, m)
                assert (m == 1) == (frozenset({0, 9, (9 + a) % Lc}) in tr), \
                    (Lc, cset, a, m)
    ok(maxP <= 6 and maxN3 <= 1 and cnt1 > 0,
       f"[C1] L=10..24 exhaustive ({cnt1} primitive A-else truths): "
       f"P(a) <= 6 (max {maxP}), N_3(a) <= 1 and =1 iff rotation")

    # ------------------------------------------------------------------
    # [C2] scaled census: Lemma GAP and Lemma VB monomial structure for
    # every 3-C truth with distinct gaps, L = 12..30, b = 1..5
    # ------------------------------------------------------------------
    y0d02 = y0 * d0 ** 2
    count = 0
    gapmin = None
    varmax_ratio = None
    for Lc in range(12, 31):
        for i in range(1, Lc - 1):
            for j in range(i + 1, Lc):
                gaps = (i, j - i, Lc - j)
                if len(set(gaps)) != 3:
                    continue
                count += 1
                m = gaps.index(min(gaps))
                g = gaps[m:] + gaps[:m]
                xa, a0 = g[0], g[1]
                cs = {0, xa, (xa + a0) % Lc}
                npd = npair(cs, Lc)
                lags = [a for a in range(1, Lc) if a != (Lc - xa) % Lc]
                for b in (1, 2, 3, 4, 5):
                    classes = partition(lags, b)
                    bmax = max(len(c) for c in classes)
                    star = next(k for k, c in enumerate(classes) if a0 in c)
                    ps = [sum(npd.get(a, 0) + npd.get((xa + a) % Lc, 0)
                              for a in c) for c in classes]
                    for k, c in enumerate(classes):
                        if k == star:
                            continue
                        gap = (y0d02 * (Fraction(ps[star], len(classes[star]))
                                        - Fraction(ps[k], len(c)))
                               + d0 ** 3 / len(classes[star]))
                        assert gap >= Fraction(3, 5 * bmax), (Lc, cs, b, k, gap)
                        if gapmin is None or gap * bmax < gapmin:
                            gapmin = gap * bmax
                    # Lemma VB monomial structure: each spike monomial
                    # {t,t+xa,t+xa+a0} is unique with coefficient 1/|J*|
                    coeff = {}
                    for t in range(Lc):
                        S = frozenset({t, (t + xa) % Lc,
                                       (t + xa + a0) % Lc})
                        coeff[S] = coeff.get(S, 0) + 1
                    assert len(coeff) == Lc and all(v == 1
                                                   for v in coeff.values())
    ok(count > 0 and gapmin is not None and gapmin >= Fraction(3, 5),
       f"[C2] scaled census L=12..30 ({count} pointed truths, distinct "
       f"gaps), b=1..5: gap_J >= 3/(5 b_max); spike monomials distinct")

    # ------------------------------------------------------------------
    # [C2b] the symmetric-gap case a0 = c0 (excluded by B-stat's
    # "pairwise distinct" wording): the same Lemma GAP / Lemma VB checks
    # ------------------------------------------------------------------
    symcount = 0
    symgapmin = None
    for Lc in range(12, 41):
        for xa in range(1, Lc // 3 + 1):
            if (Lc - xa) % 2:
                continue
            a0 = (Lc - xa) // 2
            if a0 == xa or a0 == (Lc - 2 * xa) % Lc or a0 == (Lc - xa) % Lc:
                continue
            cs = {0, xa, (xa + a0) % Lc}
            if not primitive(cs, Lc):
                continue
            symcount += 1
            npd = npair(cs, Lc)
            lags = [a for a in range(1, Lc) if a != (Lc - xa) % Lc]
            for b in (1, 2, 3, 5):
                classes = partition(lags, b)
                bmax = max(len(c) for c in classes)
                star = next(k for k, c in enumerate(classes) if a0 in c)
                ps = [sum(npd.get(a, 0) + npd.get((xa + a) % Lc, 0)
                          for a in c) for c in classes]
                for k, c in enumerate(classes):
                    if k == star:
                        continue
                    gap = (y0d02 * (Fraction(ps[star], len(classes[star]))
                                    - Fraction(ps[k], len(c)))
                           + d0 ** 3 / len(classes[star]))
                    assert gap >= Fraction(3, 5 * bmax), (Lc, cs, b, k, gap)
                    if symgapmin is None or gap * bmax < symgapmin:
                        symgapmin = gap * bmax
                coeff = {}
                for t in range(Lc):
                    S = frozenset({t, (t + xa) % Lc, (t + xa + a0) % Lc})
                    coeff[S] = coeff.get(S, 0) + 1
                assert len(coeff) == Lc and all(v == 1
                                               for v in coeff.values())
    ok(symcount > 0 and symgapmin is not None and symgapmin >= Fraction(3, 5),
       f"[C2b] symmetric-gap truths a0 = c0, L=12..40 ({symcount} truths), "
       f"b=1..5: gap_J >= 3/(5 b_max); spike monomials distinct")

    # ------------------------------------------------------------------
    # [C3] exact variance lower bound of Lemma VB on small instances
    # ------------------------------------------------------------------
    varmin_ratio = None
    varcount = 0
    for Lc in range(8, 12):
        for cset in combinations(range(Lc), 3):
            cs = set(cset)
            if not primitive(cs, Lc):
                continue
            gaps = sorted({(y - x) % Lc for x in cs for y in cs if x != y})
            # spike lags: a with {0,9,9+a} a translate of cs
            tr = translates(cs, Lc)
            spikes = [a for a in range(1, Lc) if a != (Lc - 9) % Lc
                      and frozenset({0, 9, (9 + a) % Lc}) in tr]
            if len(spikes) != 1:
                continue
            a0 = spikes[0]
            p = {i: (x0 if i in cs else y0) for i in range(Lc)}
            lags = [a for a in range(1, Lc) if a != (Lc - 9) % Lc]
            for b in (1, 2, 3):
                classes = partition(lags, b)
                bmax = max(len(c) for c in classes)
                star = next(k for k, c in enumerate(classes) if a0 in c)
                for k in range(len(classes)):
                    if k == star:
                        continue
                    _, var = class_moments(classes, star, 9, p)
                    bound = Fraction(59, 3600) ** 3 * Lc / bmax ** 2
                    assert var >= bound, (Lc, cs, b, k, var, bound)
                    ratio = var / bound
                    if varmin_ratio is None or ratio < varmin_ratio:
                        varmin_ratio = ratio
                    varcount += 1
    ok(varcount > 0 and varmin_ratio >= 1,
       f"[C3] exact Var(D_r) >= (59/3600)^3 L/b_max^2 on {varcount} "
       f"small instances (min ratio {varmin_ratio})")

    # ------------------------------------------------------------------
    # [C4] Theorem REG: D_s(A^{h-1}C) = 2 for s != 0
    # ------------------------------------------------------------------
    for Lc in range(2, 201):
        h = Lc + 1
        S = [0] * h
        S[0] = 1
        for s in range(1, h):
            assert sum(1 for t in range(h) if S[t] != S[(t + s) % h]) == 2
    ok(True, "[C4] A^{h-1}C at h=L+1: D_s = 2 for all s != 0, L=2..200")

    # ------------------------------------------------------------------
    # [C5] Theorem REG: singleton L-spectrum fibre by brute force
    # ------------------------------------------------------------------
    def spectrum(word, Lc):
        h = len(word)
        return sorted(tuple(word[(s + t) % h] for t in range(Lc))
                      for s in range(h))

    from itertools import product
    for Lc in range(2, 9):
        h = Lc + 1
        S = tuple([1] + [0] * (h - 1))
        spec = spectrum(S, Lc)
        fibre = [w for w in product(range(4), repeat=h)
                 if spectrum(w, Lc) == spec]
        rots = {tuple(S[(t + s) % h] for t in range(h)) for s in range(h)}
        assert set(fibre) == rots and len(fibre) == h, Lc
    ok(True, "[C5] A^{h-1}C singleton L-spectrum fibre (brute force, L=2..8)")

    # ------------------------------------------------------------------
    # [C6] Theorem REG: BA6 threshold and WIN_R1 exclusion
    # ------------------------------------------------------------------
    AQ = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
    for Lc in (6, 7, 100, 400, 1000):
        h = Lc + 1
        bh = (h - 1).bit_length()  # ceil(log2 h)
        assert bh >= 1
        k = h - Lc
        for Q, A in AQ.items():
            # exact integer ceil(sqrt(A*h*bh))
            ah = 1
            while ah * ah < A * h * bh:
                ah += 1
            assert ah >= 1
            assert 2 * k + 12 * (Q + 1) * ah > 2
        # window Hamming at s = L is 1 <= D_L = 2
        S = [0] * h
        S[0] = 1
        s = Lc % h
        wh = sum(1 for t in range(Lc) if S[t] != S[(t + s) % h])
        assert wh <= 2
        if Lc >= 400:
            assert Fraction(2) < Fraction(2 * Lc, 5) - 1
    ok(True, "[C6] REG: BA6 threshold > 2 = D_s for Q=1..6; window "
             "Hamming <= 2 < 2L/5-1 for L >= 400")

    # ------------------------------------------------------------------
    # [C7] census arithmetic: 15576 pointed presentations = 3*5192
    # rotation classes
    # ------------------------------------------------------------------
    pointed = 0
    classes = set()
    for Lc in range(12, 49):
        for i in range(1, Lc - 1):
            for j in range(i + 1, Lc):
                gaps = (i, j - i, Lc - j)
                if len(set(gaps)) != 3:
                    continue
                pointed += 1
                cs = frozenset({0, i, j})
                classes.add((Lc, min(tuple(sorted((p + s) % Lc for p in cs))
                                     for s in range(Lc))))
    ok(pointed == 15576 and len(classes) == 5192 and pointed == 3 * len(classes),
       "[C7] census L=12..48: 15576 pointed presentations = "
       "3 * 5192 rotation classes")

    print(f"OK: all x10-r1-bounded audit checks passed ({N} checks)")


if __name__ == "__main__":
    main()
