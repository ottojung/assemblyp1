#!/usr/bin/env python3
"""Finite verifier for x10-r1-bounded-506.md (#506 milestone 2, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every
check is an exact rational inequality, an exhaustive finite-instance
computation, or an exact census over the listed finite instances;
labelled evidence for the listed instances only.  The all-parameter
statements are proved in the note.
"""
from fractions import Fraction
from math import factorial

N = 0


def ok(cond, label):
    global N
    N += 1
    assert cond, f"FAIL: {label}"
    print(f"[ok] {label}")


def main():
    y0 = Fraction(1, 60)
    x0 = Fraction(19, 20)
    d0 = x0 - y0

    # [A] channel constants and the crude gap bound (note Sections 2-3).
    ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
    ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
    ok(y0 * d0 ** 2 == Fraction(49, 3375), "[A] y0 d0^2 = 49/3375")
    # With P(a) <= 6 per lag (imported Corollary 4.2) and b_min >= b_max/2:
    # gap >= (d0^3 - 12 y0 d0^2)/b_max = (2156/3375)/b_max >= (3/5)/b_max.
    ok(d0 ** 3 - 12 * y0 * d0 ** 2 == Fraction(2156, 3375)
       and Fraction(2156, 3375) >= Fraction(3, 5),
       "[A] d0^3 - 12 y0 d0^2 = 2156/3375 >= 3/5 (crude gap constant)")
    # b_max = 1 case: gap >= d0^3 - 6 y0 d0^2 = 98/135 >= 3/5.
    ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135)
       and Fraction(98, 135) >= Fraction(3, 5),
       "[A] exact-lag signal d0^3 - 6 y0 d0^2 = 98/135 >= 3/5")
    ok(Fraction(98, 135) ** 4 == Fraction(92236816, 332150625),
       "[A] Delta^4 = (98/135)^4 = 92236816/332150625")
    # POS-SUB mean interval (note Section 4): d0^3 + 6 y0 d0^2 = 3038/3375.
    ok(d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
       "[A] d0^3 + 6 y0 d0^2 = 3038/3375")
    # POS-SUB variance lower bound (note Section 4):
    # 59/6480000 - 1/432000 - 1/36000000 >= 1/216000 (exact fractions).
    ok(Fraction(59, 6480000) - Fraction(1, 432000) - Fraction(1, 36000000)
       >= Fraction(1, 216000),
       "[A] 59/6480000 - 1/432000 - 1/36000000 >= 1/216000")
    ok(24 * 36000000 == 864000000 and 2000 * 432000 == 864000000,
       "[A] 24*36000000 = 2000*432000 = 864000000")
    v_lo = y0 * (1 - y0)
    ok(v_lo == Fraction(59, 3600) and v_lo ** 3 == Fraction(205379, 46656000000),
       "[A] v(1/60) = 59/3600, v^3 = 205379/46656000000")

    # [B] certified e bracket (partial series, rational tail).
    # e > 65/24 (first five series terms, all terms positive) > 12/5;
    # e < 3: partial sum to k=10 plus geometric tail bound.
    part5 = sum(Fraction(1, factorial(k)) for k in range(5))
    ok(part5 == Fraction(65, 24) and Fraction(65, 24) > Fraction(12, 5),
       "[B] e > 65/24 > 12/5 (series lower bound)")
    ok(Fraction(12, 5) ** 4 > 32, "[B] (12/5)^4 > 32, hence e^4 > 32")
    part10 = sum(Fraction(1, factorial(k)) for k in range(11))
    tail = Fraction(1, factorial(11)) * Fraction(12, 11)
    ok(part10 + tail < 3, "[B] e < 3 (partial sum + geometric tail)")

    # [V] threshold inequalities for Theorem B-stat (note Section 3).
    # E sup of the scaled Gaussian process <= sqrt(2 ln L); the standardized
    # gap tau_- >= (3/5) sqrt(C_s (3+ln L)/(2000 b^2)) >= 42 sqrt(ln L)
    # at C_s >= 10^7 b^2, since sqrt(5000) >= 70 and (3/5)*70 = 42.
    ok(70 ** 2 <= 5000 and Fraction(3, 5) * 70 == 42,
       "[V] sqrt(5000) >= 70 and (3/5)*70 = 42")
    # E sup scaled <= sqrt(2 ln L) <= (3/2) sqrt(ln L), since 2 <= 9/4.
    ok(2 <= Fraction(9, 4), "[V] sqrt(2) <= 3/2 (2 <= 9/4)")
    # Gaussian tail exponent gamma^2/(8 sigma_+^2) >= 27 C_s/(400000 b^2)
    # >= 675 at C_s >= 10^7 b^2 (note Section 3.3).
    ok(27 * 10 ** 7 == 675 * 400000, "[V] 27*10^7/400000 = 675")
    # E sup (unscaled) condition: sqrt(4000/C_s) <= (3/10)/b at
    # C_s >= 10^7 b^2 is implied by 400000 b^2 <= 9 C_s (note Section 3.3).
    ok(9 * 10 ** 7 >= 400000, "[V] 9*10^7 >= 400000 (E sup <= gamma/2 at b=1)")
    # Refinement (Lemma R form, imported): with Delta = 98/135 and
    # C_s >= 10^7 b^2 the failure is <= 1/16 already at b = 1:
    # 16 * 531444 * 2000^2 <= 9 * (10^7)^2 * Delta^4 (cross-multiplied).
    ok(16 * 531444 * 2000 ** 2 * 332150625
       <= 9 * (10 ** 7) ** 2 * 92236816,
       "[V] refinement failure <= 1/16 at C_s = 10^7, b = 1 (exact)")

    # [H] hypercontractivity constants used (imported Lemma HC corollary).
    ok(27 ** 4 == 531441, "[H] 27^4 = 531441")
    ok(12 ** 4 >= 20000 and 6 ** 8 >= 531441,
       "[H] 20000^(1/4) < 12 and 531441^(1/8) < 6")
    ok(531444 == 531441 + 3, "[H] 531444 = 531441 + 3 (average 4th moment)")

    # [V2] threshold inequalities for Theorem AS / POS-SUB (note Section 4).
    ok(465 ** 2 >= 216000, "[V2] sqrt(216000) <= 465")
    ok(259 ** 2 * 3 >= 200000, "[V2] sqrt(20/3) <= 259/100")
    ok(465 ** 2 * 20 <= 3 * 1205 ** 2,
       "[V2] 465*sqrt(20/3) <= 1205 (squared, exact)")
    # SNR <= 1205 sqrt(tau C_s)/L^(1/4) <= 1/8 iff L^(1/4) >= 9640 sqrt(tau C_s).
    ok(1205 * 8 == 9640, "[V2] 1205*8 = 9640")
    ok(9640 ** 2 == 92929600, "[V2] 9640^2 = 92929600")
    # Berry-Esseen error <= 1/32 iff L >= 29760^2 * tau (note Section 4).
    ok(29760 ** 2 == 885657600, "[V2] 29760^2 = 885657600")
    # Variance lower bound input: 2000/864000000 = 1/432000.
    ok(Fraction(2000, 864000000) == Fraction(1, 432000),
       "[V2] 2000/864000000 = 1/432000")
    ok(Fraction(13, 32) + Fraction(19, 32) == 1 and Fraction(19, 32) < Fraction(7, 8),
       "[V2] 13/32 + 19/32 = 1, 19/32 < 7/8")
    # Markov step: 10K/(9K+1) <= 10/9 for all K >= 1, hence
    # success <= (19/32)*(10/9) = 95/144 < 7/8.
    ok(Fraction(19, 32) * Fraction(10, 9) == Fraction(95, 144)
       and Fraction(95, 144) < Fraction(7, 8),
       "[V2] Markov bound 95/144 < 7/8")
    for K in (1, 2, 3, 10, 100, 10000):
        assert Fraction(10 * K, 9 * K + 1) <= Fraction(10, 9), K
    ok(True, "[V2] 10K/(9K+1) <= 10/9 at K = 1,2,3,10,100,10000")

    # [V3] CCK error allocation and L0 constants (note Section 3.3):
    # Term1 <= 48 C_CCK (ln L)^{7/8}/L^{1/8} <= 1/128 iff
    # L^{1/8} >= 6144 C_CCK (ln L)^{7/8}; Term2 <= 2592 C_CCK ln L/L^{1/4}
    # <= 1/128 iff L^{1/4} >= 331776 C_CCK ln L.  Sufficient integer-power
    # conditions via ln L <= 14 L^{1/14}: (86016 C_CCK)^{16} and
    # (4644864 C_CCK)^8.  (LB2) via (8/3)*729*17 = 33048.
    ok(48 * 128 == 6144 and 2592 * 128 == 331776,
       "[V3] 48*128 = 6144, 2592*128 = 331776")
    ok(6144 * 14 == 86016 and 331776 * 14 == 4644864,
       "[V3] 6144*14 = 86016, 331776*14 = 4644864")
    ok(Fraction(8, 3) * 729 * 17 == 33048, "[V3] (8/3)*729*17 = 33048")
    ok(27 * 8 * 6 * 2 == 2592, "[V3] 27*8*6*2 = 2592 (CCK Term2 constant)")
    ok(Fraction(12, 5) ** 6 > 128, "[V3] (12/5)^6 > 128, hence e^6 > 128")
    ok(Fraction(12, 5) ** 8 > 128, "[V3] (12/5)^8 > 128, hence e^8 > 128")
    # Gaussian tail at threshold tau_-/2: difference >= 19 sqrt(ln L),
    # exponent >= (19^2/2) ln L >= 180 ln L >= 180, and e^180 >= 64.
    ok(19 ** 2 == 361 and Fraction(361, 2) > 180, "[V3] 19^2 = 361, 361/2 > 180")
    # Gate constant: n0 <= (4/3) C_s 10^8 N*(L,L,1/8), so at
    # C_s = 10^7 b^2 the constant (4/3)*10^15 b^2 <= 2*10^15 b^2.
    ok(Fraction(4, 3) * 10 ** 15 <= 2 * 10 ** 15,
       "[V3] (4/3)*10^15 <= 2*10^15 (gate constant at minimal C_s)")

    # [S] final fractions.
    ok(Fraction(1, 16) + Fraction(1, 16) == Fraction(1, 8),
       "[S] 1/16 + 1/16 = 1/8 (success >= 7/8 at u = 3)")
    ok(Fraction(7, 16) - Fraction(1, 32) == Fraction(13, 32),
       "[S] Phi(-1/8) >= 7/16 minus BE error 1/32 is 13/32")

    # [C] finite instances: the two mirrors at L = 10000.
    L = 10000
    c0 = L - 3009
    for gaps, cset in (((9, 3000, c0), {0, 9, 3009}),
                       ((9, c0, 3000), {0, 9, 9 + c0})):
        assert gaps[0] == 9 and 2000 < gaps[1] < L - 2000 and 2000 < gaps[2] < L - 2000
        assert len(set(gaps)) == 3
        # stabilizer trivial (hence primitive for this A-else word):
        # no nonzero rotation preserves the C-set.
        for s in range(1, L):
            assert {(p + s) % L for p in cset} != cset
    ok(True, "[C] mirrors at L=10000: R1 gap inequalities, distinct gaps, "
             "trivial C-set stabilizer (all 9999 rotations checked)")

    # [C2] mirrors: directed distance multiset and per-lag P(a) <= 6.
    for cset in ({0, 9, 3009}, {0, 9, 7000}):
        npair = {}
        for p in cset:
            for q in cset:
                if p != q:
                    d = (q - p) % L
                    npair[d] = npair.get(d, 0) + 1
        assert sum(npair.values()) == 6
        for a in range(1, L):
            if a == L - 9:
                continue
            assert npair.get(a, 0) + npair.get((9 + a) % L, 0) <= 6
    ok(True, "[C2] mirrors: six directed C-distances, P(a) <= 6 on A_9")

    # [C3] scaled census (finite evidence for the listed instances only):
    # L = 12..48, rotation-normalized three-C sets with 0 in the set and
    # pairwise distinct gaps; anchor x0 = minimum gap; spike lag a0 = the
    # gap following x0 cyclically.  For b in {1,2,3,4,5} and the equal
    # consecutive partition of A_{x0} into classes of size <= b (sizes
    # differing by at most one), check P(a) <= 6 for every lag and
    # gap_J >= 3/(5 b_max) for every competitor class J, where gap_J is
    # the exact Lemma 4.1 mean difference
    #   y0 d0^2 (pairsum_*/b_* - pairsum_J/b_J) + d0^3/b_*.
    # Primitivity in the census follows from distinct gaps by the imported
    # orbit argument (a period of an A-else word preserves its C-set).
    y0d02 = y0 * d0 ** 2
    count = 0
    classes_seen = set()
    for Lc in range(12, 49):
        for i in range(1, Lc - 1):
            for j in range(i + 1, Lc):
                gaps = (i, j - i, Lc - j)
                if len(set(gaps)) != 3:
                    continue
                count += 1
                cs0 = frozenset({0, i, j})
                classes_seen.add((Lc, min(tuple(sorted((q + s) % Lc for q in cs0))
                                          for s in range(Lc))))
                # rotate so the minimum gap is first
                m = gaps.index(min(gaps))
                g = gaps[m:] + gaps[:m]
                x0a, a0 = g[0], g[1]
                cset = {0, x0a, (x0a + a0) % Lc}
                npair = {}
                for p in cset:
                    for q in cset:
                        if p != q:
                            d = (q - p) % Lc
                            npair[d] = npair.get(d, 0) + 1
                lags = [a for a in range(1, Lc) if a != Lc - x0a]
                for a in lags:
                    assert npair.get(a, 0) + npair.get((x0a + a) % Lc, 0) <= 6, \
                        (Lc, cset, a)
                for b in (1, 2, 3, 4, 5):
                    M = -(-(Lc - 2) // b)  # ceil((L-2)/b)
                    # equal consecutive partition, sizes differ by <= 1
                    base, rem = divmod(Lc - 2, M)
                    sizes = [base + 1] * rem + [base] * (M - rem)
                    assert max(sizes) <= b and min(sizes) >= 1
                    classes = []
                    pos = 0
                    for sz in sizes:
                        classes.append(lags[pos:pos + sz])
                        pos += sz
                    assert pos == Lc - 2
                    ps = []
                    for cls in classes:
                        ps.append(sum(npair.get(a, 0)
                                      + npair.get((x0a + a) % Lc, 0)
                                      for a in cls))
                    star = next(k for k, cls in enumerate(classes) if a0 in cls)
                    bstar = len(classes[star])
                    bmax = max(sizes)
                    for k, cls in enumerate(classes):
                        if k == star:
                            continue
                        gap = (y0d02 * (Fraction(ps[star], bstar)
                                        - Fraction(ps[k], len(cls)))
                               + d0 ** 3 / bstar)
                        assert gap >= Fraction(3, 5 * bmax), (Lc, cset, b, k, gap)
    ok(count == 15576 and len(classes_seen) == 5192
       and count == 3 * len(classes_seen),
       f"[C3] scaled census L=12..48 ({count} pointed presentations = "
       f"3 x {len(classes_seen)} rotation classes): "
       "P(a) <= 6 and gap_J >= 3/(5 b_max) for b = 1..5")

    # [C4] regime family A^{h-1}C at h = L+1: D_s = 2 for every s != 0
    # (finite instances L = 2..60; the general proof is in the note).
    for Lc in range(2, 61):
        h = Lc + 1
        S = [0] * h
        S[0] = 1  # the single C (encoding: 1 = C, 0 = A)
        for s in range(1, h):
            dist = sum(1 for t in range(h) if S[t] != S[(t + s) % h])
            assert dist == 2, (Lc, s)
    ok(True, "[C4] A^{h-1}C at h=L+1: D_s = 2 for all s != 0, L = 2..60")

    # [C5] singleton own-length L-spectrum fibre of A^{h-1}C, brute force
    # for L = 2..7 (h <= 8): the fibre (linear words of length h with the
    # same cyclic L-window multiset) is exactly the h rotations.
    def spectrum(word, Lc):
        h = len(word)
        return sorted(tuple(word[(s + t) % h] for t in range(Lc))
                      for s in range(h))

    from itertools import product as iproduct
    for Lc in range(2, 8):
        h = Lc + 1
        S = tuple([1] + [0] * (h - 1))
        spec = spectrum(S, Lc)
        fibre = [w for w in iproduct(range(4), repeat=h) if spectrum(w, Lc) == spec]
        rots = {tuple(S[(t + s) % h] for t in range(h)) for s in range(h)}
        assert set(fibre) == rots and len(fibre) == h, Lc
    ok(True, "[C5] A^{h-1}C singleton L-spectrum fibre (brute force, L=2..7)")

    print(f"OK: all x10-r1-bounded checks passed ({N} checks)")


if __name__ == "__main__":
    main()
