#!/usr/bin/env python3
"""Finite verifier for x10-r1-fast-506.md (#506 milestone 2, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every
check is an exact rational inequality, an exhaustive finite-instance
computation, or an exact census over the listed finite instances;
labelled evidence for the listed instances only.  The all-parameter
statements are proved in the note.
"""
from fractions import Fraction
from itertools import combinations, product as iproduct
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

    # [A] Channel likelihood-ratio moments under P0 = K_A (note Section 2).
    # R(y) = K_C(y)/K_A(y): y=C -> 57, y=A -> 1/57, y=G,T -> 1; Z = R-1.
    zA, zC, z0 = Fraction(1, 57) - 1, Fraction(57) - 1, Fraction(0)
    ok(zA == Fraction(-56, 57) and zC == 56, "[A] Z(A) = -56/57, Z(C) = 56, Z(G)=Z(T)=0")
    ez = Fraction(19, 20) * zA + Fraction(1, 60) * zC
    ok(ez == 0, "[A] E_0[Z] = 0")
    v = Fraction(19, 20) * zA ** 2 + Fraction(1, 60) * zC ** 2
    ok(v == Fraction(45472, 855), "[A] v = E_0[Z^2] = 45472/855")
    # Lemma KLREF constant: Var_0(B_S) <= (27v + 54v^2 + 9v^3)/L <= 2^21/L.
    ckl = 27 * v + 54 * v ** 2 + 9 * v ** 3
    ok(ckl <= 2 ** 21, f"[A] 27v+54v^2+9v^3 = {ckl} <= 2^21 (KLREF constant)")

    # [A2] Anchored-triple margins (note Section 3): imported Lemma 4.1 form
    # E[F_a] = L y0^3 + 9 y0^2 d0 + y0 d0^2 P(a) + d0^3 N_3(a), P(a) <= 6.
    ok(d0 ** 3 == Fraction(2744, 3375) and 6 * y0 * d0 ** 2 == Fraction(98, 1125),
       "[A2] d0^3 = 2744/3375, 6 y0 d0^2 = 98/1125")
    ok(d0 ** 3 - 6 * y0 * d0 ** 2 - Fraction(3, 10) == Fraction(23, 54)
       and Fraction(23, 54) > Fraction(3, 10),
       "[A2] margin d0^3 - 6y0d0^2 - 3/10 = 23/54 > 3/10")
    ok(9 * y0 ** 2 * d0 + 6 * y0 * d0 ** 2 + Fraction(3, 10) == Fraction(701, 1800),
       "[A2] threshold constant 9y0^2d0 + 6y0d0^2 + 3/10 = 701/1800")
    ok(216000 * Fraction(701, 1800) == 84120,
       "[A2] integer threshold: 216000*701/1800 = 84120")
    # Bernstein exponent (remainder Lemma 2.3 pattern, Var <= 500L, |phi| <= L):
    # (9/100)/(2*(500 + 1/10)) = 9/100020 >= 1/44500.
    ok(9 * 44500 >= 100020 and Fraction(9, 100020) >= Fraction(1, 44500),
       "[A2] Bernstein: 9/100020 >= 1/44500")

    # [B] Certified ln 2 bracket via atanh(1/3) series, and e brackets.
    # ln 2 = 2 * sum_{k>=0} (1/3)^(2k+1)/(2k+1); partial sum k=0..9 plus
    # geometric tail bound with ratio 1/9.
    part = sum(Fraction(2, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(10))
    tail = 2 * Fraction(1, 21 * 3 ** 21) * Fraction(9, 8)
    ok(Fraction(69, 100) < part and part + tail < Fraction(7, 10),
       "[B] 69/100 < ln 2 < 7/10 (atanh(1/3) series, k=0..9 + tail)")
    part5 = sum(Fraction(1, factorial(k)) for k in range(5))
    ok(part5 == Fraction(65, 24) and Fraction(65, 24) > Fraction(5, 2),
       "[B] e > 65/24 > 5/2 (series lower bound)")
    ok(Fraction(5, 2) ** 20 > 1024000,
       "[B] (5/2)^20 > 1024000, hence ln(1024000) < 20")
    part10 = sum(Fraction(1, factorial(k)) for k in range(11))
    tail_e = Fraction(1, factorial(11)) * Fraction(12, 11)
    ok(part10 + tail_e < 3, "[B] e < 3 (partial sum + geometric tail), so ln L >= 3 for L >= 27")
    ok(part10 + tail_e < Fraction(11, 4), "[B] e < 11/4 (same bound), so ln 5000 > 8")
    ok(11 ** 8 < 5000 * 4 ** 8, "[B] (11/4)^8 < 5000, hence e^8 < 5000 and ln 5000 > 8")
    ok(Fraction(65, 24) > Fraction(8, 3) and 8 ** 8 > 2000 * 3 ** 8,
       "[B] e > 8/3 and (8/3)^8 > 2000, so ln 2000 < 8")

    # [V] LOC theorem thresholds (note Section 2): Fano success bound.
    ok(Fraction(1, 32) + Fraction(7, 15) == Fraction(239, 480)
       and Fraction(239, 480) < Fraction(7, 8),
       "[V] LOC success <= 1/32 + 7/15 = 239/480 < 7/8")
    ok(64 * 2 ** 21 == 2 ** 27, "[V] 64 * 2^21 = 2^27 (n1 threshold 2^-27 L ln L)")
    # Representatives: R >= (L-4010)/b at L = 40000 b^2 is >= 200b = sqrt(L):
    # 40000b^2 - 4010 >= 200 b^2 iff 39800 b^2 >= 4010 (true at b = 1,
    # and the left side grows with b).
    ok(39800 >= 4010, "[V] 39800 b^2 >= 4010 for b >= 1 (representative count)")

    # [CHI] Scale conversions at C0 = 2^203 (note Section 3).
    ok(5 * 2 ** 200 <= 2 ** 203, "[CHI] 5*2^200 <= 2^203 (Psi_long stability factor 5)")
    ok(2 ** 29 * 10 ** 8 * 5 <= 3 * 2 ** 57,
       "[CHI] 2^29 * 10^8 * (5/3) <= 2^57 (Psi_long completeness scale)")
    ok(28000 * 10 ** 8 <= 2 ** 203,
       "[CHI] 28000*10^8 <= 2^203 (spectrum scale 14000*(x+3)/x <= 28000, x >= 3)")
    ok(2 * 44500 * 10 ** 8 <= 2 ** 203,
       "[CHI] 2*44500*10^8 <= 2^203 (triple Bernstein scale coefficient >= 2)")
    ok(Fraction(13, 10) * 3 >= Fraction(21, 10),
       "[CHI] (13/10)u >= 21/10 for u >= 3 (union-over-lags exponent)")
    # Union over (x,a) pairs, x in [1,2000]: need (13/10)u + ln L >= 21/10 + ln 2000;
    # ln 2000 < 8 and ln L > ln 5000 > 8 (checked in [B]), u >= 3.
    ok(Fraction(13, 10) * 3 + 8 >= Fraction(21, 10) + 8,
       "[CHI] (13/10)u + ln L >= 21/10 + ln 2000 at u=3, L>5000 (union over anchors)")
    ok(Fraction(1, 8) + Fraction(1, 4) <= 1 and Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 4) <= 1,
       "[CHI] exponent allocations 1/8+1/4 <= 1 and 1/4+1/8+1/4 = 5/8 <= 1")

    # [ASM] Conditional assembly constants (note Section 3.4): C_s' = 4*10^7 b^2.
    ok(33048 * 4 == 132192, "[ASM] 33048*4 = 132192 (LB2 constant at C_s')")
    ok(Fraction(16, 3) * 10 ** 15 <= 8 * 10 ** 15,
       "[ASM] (16/3)*10^15 <= 8*10^15 (gate constant at C_s')")
    # Refinement failure <= 1/256 at C_s' = 4*10^7, b = 1 (worst case):
    # 531444*2000^2 / (9 C_s'^2 Delta^4) <= 1/256, Delta = 98/135 (cross-multiplied).
    ok(256 * 531444 * 2000 ** 2 * 332150625 <= 9 * (4 * 10 ** 7) ** 2 * 92236816,
       "[ASM] refinement failure <= 1/256 at C_s' = 4*10^7, b = 1 (exact)")
    # Peak event: 4000 exp(-(6/235) n/L) <= 1/256 at n >= n0' since
    # (6/235)*3*C_s' >= 20 > ln(1024000) (b >= 1).
    ok(6 * 3 * 4 * 10 ** 7 >= 20 * 235,
       "[ASM] (6/235)*3*C_s' >= 20 > ln(1024000) (peak failure <= 1/256)")
    ok(Fraction(1, 256) + Fraction(5, 128) + Fraction(1, 256) + Fraction(1, 32) == Fraction(5, 64)
       and Fraction(5, 64) <= Fraction(1, 8),
       "[ASM] total failure 1/256 + 5/128 + 1/256 + 1/32 = 5/64 <= 1/8")
    ok(Fraction(1, 64) + Fraction(3, 128) == Fraction(5, 128),
       "[ASM] argmax failure 1/64 + 3/128 = 5/128")

    # [C1] SPEC-FORCE finite census (evidence for listed instances only):
    # L = 27, g gaps (9,9,9); L = 30, g gaps (9,10,11).  Over all A-else
    # words with at most four C's, D_9(S) = D_9(g) iff S is a rotation of g
    # (in particular #C = 3 and all gaps >= 9).
    def d9(word):
        Lc = len(word)
        return sorted(tuple(word[(s + t) % Lc] for t in range(9)) for s in range(Lc))

    def rotations(word):
        Lc = len(word)
        return {tuple(word[(t + s) % Lc] for t in range(Lc)) for s in range(Lc)}

    for Lc, gaps in ((27, (9, 9, 9)), (30, (9, 10, 11))):
        g = [0] * Lc
        pos = 0
        for gp in gaps:
            g[pos] = 1
            pos += gp
        assert pos == Lc
        spec_g = d9(g)
        rots = rotations(g)
        # pattern counts of g: A^9 count L-27, each A^j C A^(8-j) count 3
        from collections import Counter
        cnt = Counter(spec_g)
        assert cnt[(0,) * 9] == Lc - 27
        for j in range(9):
            pat = tuple([0] * j + [1] + [0] * (8 - j))
            assert cnt[pat] == 3, (Lc, j)
        assert cnt[(0,) * 9] == Lc - 27 and len(cnt) == (10 if Lc > 27 else 9)
        matching = []
        for k in range(5):
            for cset in combinations(range(Lc), k):
                w = [0] * Lc
                for p in cset:
                    w[p] = 1
                if d9(w) == spec_g:
                    matching.append(tuple(w))
        # expected matching class: exactly the A-else words with #C = 3
        # and all cyclic gaps >= 9 (Lemma SPEC-FORCE conclusion)
        expected = set()
        for cset3 in combinations(range(Lc), 3):
            gs = [cset3[1] - cset3[0], cset3[2] - cset3[1], Lc - cset3[2] + cset3[0]]
            if min(gs) >= 9:
                w = [0] * Lc
                for p in cset3:
                    w[p] = 1
                expected.add(tuple(w))
        assert set(matching) == expected, (Lc, len(matching), len(expected))
        assert rots <= expected
    ok(True, "[C1] SPEC-FORCE census L=27,30: D9 patterns of g and "
             "D9(S)=D9(g) iff S A-else with #C=3, gaps>=9 (all A-else words, #C <= 4)")

    # [C2] Mirrors at L = 10000: P(a) <= 6, exactly one anchored spike lag.
    L = 10000
    c0 = L - 3009
    mirror_sets = [(9, 3000, c0, {0, 9, 3009}), (9, c0, 3000, {0, 9, 9 + c0})]
    for gx, ga, gc, cset in mirror_sets:
        assert gx == 9 and ga > 2000 and gc > 2000 and ga + gc == L - 9
        npair = {}
        for p in cset:
            for q in cset:
                if p != q:
                    d = (q - p) % L
                    npair[d] = npair.get(d, 0) + 1
        spikes = []
        for a in range(1, L):
            if a == L - 9:
                continue
            assert npair.get(a, 0) + npair.get((9 + a) % L, 0) <= 6
            # N_3(a) = 1 iff {0,9,9+a} is a translate of cset
            tgt = {s for s in cset}
            hit = any({(s) % L, (s + 9) % L, (s + 9 + a) % L} == tgt for s in cset)
            if hit:
                spikes.append(a)
        assert spikes == [ga], (cset, spikes)
    ok(True, "[C2] mirrors L=10000: P(a) <= 6 on A_9, unique anchored spike "
             "lag = second gap, mirror lag has N_3 = 0")

    # [C3] Equal-gap instance gaps (9,2000,2000) at L = 4009.
    Lc = 4009
    cset = {0, 9, 2009}
    npair = {}
    for p in cset:
        for q in cset:
            if p != q:
                d = (q - p) % Lc
                npair[d] = npair.get(d, 0) + 1
    assert npair.get(2000, 0) + npair.get(2009, 0) == 4
    for s in range(1, Lc):
        assert {(p + s) % Lc for p in cset} != cset
    ok(True, "[C3] equal-gap (9,2000,2000) at L=4009: P(2000) = 4, "
             "trivial C-set stabilizer (primitive)")

    # [C4] Orthogonality instances for Lemma KLREF (finite evidence):
    # enumerate Z assignments (values -56/57, 56, 0 with probs 19/20, 1/60,
    # 2/60) at small L and check E0[F_d^2] <= 2 L v^2, E0[G_a^2] <= 3 L v^3.
    probs = [(Fraction(19, 20), zA), (Fraction(1, 60), zC), (Fraction(2, 60), z0)]

    def moment2(Lc, terms):
        # terms: list of tuples of indices; statistic = sum of prod Z over term
        tot = Fraction(0)
        for assign in iproduct(range(3), repeat=Lc):
            pr = Fraction(1)
            zs = []
            for idx in assign:
                pr *= probs[idx][0]
                zs.append(probs[idx][1])
            val = sum(__import__('math').prod(zs[i] for i in term) for term in terms)
            tot += pr * val * val
        return tot

    Lc = 6
    for d in (1, 2, 3):
        terms = [tuple(sorted({t, (t + d) % Lc})) for t in range(Lc)]
        m2 = moment2(Lc, terms)
        assert m2 <= 2 * Lc * v ** 2, (d, m2)
    terms3 = [tuple(sorted({t, (t + 2) % Lc, (t + 4) % Lc})) for t in range(Lc)]
    m3 = moment2(Lc, terms3)
    assert m3 <= 3 * Lc * v ** 3, m3
    ok(True, "[C4] orthogonality instances L=6: E0[F_d^2] <= 2Lv^2 (d=1,2,3), "
             "E0[G_2^2] <= 3Lv^3 (exhaustive over Z assignments)")

    # [C5] LOC representatives finite instance: L = 40000, b = 1.
    Lc = 40000
    reps = [a for a in range(2001, Lc - 2009)]
    assert len(reps) == Lc - 4010 and len(reps) >= 200
    ok(True, "[C5] representatives at L=40000, b=1: count L-4010 >= sqrt(L) = 200")

    print(f"OK: all x10-r1-fast checks passed ({N} checks)")


if __name__ == "__main__":
    main()
