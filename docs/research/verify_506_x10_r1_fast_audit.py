#!/usr/bin/env python3
"""Independent audit verifier for x10-r1-fast-506.md (#506 milestone 2, eps=1/20).

Written independently of verify_506_x10_r1_fast.py. Standard library and
fractions.Fraction only; exact integer/Fraction arithmetic; no floating
point in any decision; no randomness. Exhaustive parts are finite
evidence for the listed instances only; the all-parameter statements
are checked in the audit note text.
"""
from fractions import Fraction
from itertools import combinations, product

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

    def pC_is_C(is_c):
        return x0 if is_c else y0

    # [K1] Channel likelihood ratios and KLREF constant, recomputed exactly.
    zA, zC, z0 = Fraction(1, 57) - 1, Fraction(57) - 1, Fraction(0)
    ez = Fraction(19, 20) * zA + Fraction(1, 60) * zC + Fraction(2, 60) * z0
    v = Fraction(19, 20) * zA ** 2 + Fraction(1, 60) * zC ** 2
    ok(ez == 0 and v == Fraction(45472, 855), "[K1] E0[Z]=0, v=45472/855")
    ckl = 27 * v + 54 * v ** 2 + 9 * v ** 3
    ok(ckl <= 2 ** 21, f"[K1] 27v+54v^2+9v^3 <= 2^21 (exact value numerator/denominator checked)")
    # dominant-term sanity: 9v^3 alone below 2^21, rest positive
    ok(9 * v ** 3 < 2 ** 21 and 27 * v + 54 * v ** 2 > 0, "[K1] KLREF constant: 9v^3 < 2^21")

    # [K2] Exact Var_0(B_S) at small L by full read enumeration (A/C/G/T).
    # B_S(y) = average over rotations of product of R over C positions.
    def B_S(read, CS):
        L = len(read)
        tot = Fraction(0)
        for r in range(L):
            pr = Fraction(1)
            for c in CS:
                ch = read[(c - r) % L]
                pr *= Fraction(57) if ch == 'C' else (Fraction(1, 57) if ch == 'A' else Fraction(1))
            tot += pr
        return tot / L

    for L in (4, 5):
        for CS in combinations(range(L), 3):
            CS = set(CS)
            E = Fraction(0)
            E2 = Fraction(0)
            for read in product('ACGT', repeat=L):
                p0 = Fraction(1)
                for ch in read:
                    p0 *= Fraction(19, 20) if ch == 'A' else Fraction(1, 60)
                bb = B_S(read, CS)
                E += p0 * bb
                E2 += p0 * bb * bb
            assert E == 1 and (E2 - 1) <= 2 ** 21 / L and (E2 - 1) <= ckl / L, (L, CS, E, E2 - 1)
    ok(True, "[K2] exact Var_0(B_S) <= (27v+54v^2+9v^3)/L at L=4,5, all 3-C sets (full enumeration)")

    # [K3] Orthogonality counts: E0[F_d^2] <= 2Lv^2, E0[G^2] <= 3Lv^3 by
    # enumeration over the three Z categories at L=6,7 (exact Fractions).
    probs = [(Fraction(19, 20), zA), (Fraction(1, 60), zC), (Fraction(2, 60), z0)]

    def moment2(Lc, terms):
        tot = Fraction(0)
        for assign in product(range(3), repeat=Lc):
            pr = Fraction(1)
            zs = []
            for idx in assign:
                pr *= probs[idx][0]
                zs.append(probs[idx][1])
            val = sum(__import__('math').prod(zs[i] for i in term) for term in terms)
            tot += pr * val * val
        return tot

    for Lc in (6, 7):
        for d in range(1, Lc):
            terms = [tuple(sorted({t, (t + d) % Lc})) for t in range(Lc)]
            assert moment2(Lc, terms) <= 2 * Lc * v ** 2, (Lc, d)
        for (xx, aa) in ((1, 2), (2, 1), (1, 3)):
            if xx + aa >= Lc:
                continue
            terms3 = [tuple(sorted({t, (t + xx) % Lc, (t + xx + aa) % Lc})) for t in range(Lc)]
            if any(len(tm) < 3 for tm in terms3):
                continue
            assert moment2(Lc, terms3) <= 3 * Lc * v ** 3, (Lc, xx, aa)
    ok(True, "[K3] E0[F_d^2]<=2Lv^2 and E0[G^2]<=3Lv^3 at L=6,7 (exhaustive Z assignments)")

    # [K4] Mean formula (Lemma 4.1) exact, all 3-C truths (C/not-C pattern)
    # and all offset triples, L=6..11. E[F] by rotation sum.
    def mean_exact(CS, O, L):
        tot = Fraction(0)
        for x in range(L):
            pr = Fraction(1)
            for o in O:
                pr *= pC_is_C((x + o) % L in CS)
            tot += pr
        return tot

    def mean_formula(CS, O, L):
        def npair(d):
            return sum(1 for c in CS if (c + d) % L in CS)
        o1, o2, o3 = sorted(O)
        P = npair(o2 - o1) + npair(o3 - o1) + npair(o3 - o2)
        N3 = sum(1 for x in range(L) if all((x + o) % L in CS for o in O))
        return L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d0 ** 2 * P + d0 ** 3 * N3

    for L in range(6, 12):
        for CS in combinations(range(L), 3):
            CS = set(CS)
            for O in combinations(range(L), 3):
                assert mean_exact(CS, O, L) == mean_formula(CS, O, L), (L, CS, O)
    ok(True, "[K4] Lemma 4.1 mean formula exact for all 3-C patterns, L=6..11, all offset triples")

    # [K5] N_3 <= 1, P <= 6, triple separation for primitive A-else truths.
    def primitive_cset(CS, L):
        for s in range(1, L):
            if {(c + s) % L for c in CS} == CS:
                return False
        return True

    def T_of(L):
        return Fraction(L, 216000) + Fraction(701, 1800)

    for L in range(9, 19):
        for CS in combinations(range(L), 3):
            CS = set(CS)
            if not primitive_cset(CS, L):
                continue
            def npair(d):
                return sum(1 for c in CS if (c + d) % L in CS)
            for O in combinations(range(L), 3):
                o1, o2, o3 = O
                P = npair(o2 - o1) + npair(o3 - o1) + npair(o3 - o2)
                assert P <= 6, (L, CS, O, P)
                N3 = sum(1 for x in range(L) if all((x + o) % L in CS for o in O))
                assert N3 <= 1
                rot = any({(c + x) % L for c in CS} == set(O) for x in range(L))
                assert (N3 == 1) == rot
                E = mean_exact(CS, O, L)
                if rot:
                    assert E >= T_of(L) + Fraction(23, 54), (L, CS, O, E)
                else:
                    assert E <= T_of(L) - Fraction(3, 10), (L, CS, O, E)
    ok(True, "[K5] primitive A-else L=9..18: P<=6, N3<=1 iff rotation, triple separation "
             "E>=T+23/54 (rotation) / E<=T-3/10 (wrong), exhaustive")

    # [K6] SPEC-FORCE counting: D9 equality forces #C=3 (small L exhaustive
    # over A-else words with <=4 C's against several gate candidates).
    def d9(word):
        Lc = len(word)
        return sorted(tuple(word[(s + t) % Lc] for t in range(9)) for s in range(Lc))

    for L in (9, 10, 11, 12):
        gates = []
        for CG in combinations(range(L), 3):
            g = [0] * L
            for c in CG:
                g[c] = 1
            gates.append((CG, d9(g)))
        for k in range(0, 5):
            for CS in combinations(range(L), k):
                w = [0] * L
                for c in CS:
                    w[c] = 1
                dw = d9(w)
                for CG, dg in gates:
                    if dw == dg:
                        assert k == 3, (L, CS, CG)
    ok(True, "[K6] SPEC-FORCE counting: D9(S)=D9(g) => |C_S|=3, exhaustive A-else <=4 C's at L=9..12")

    # [K7] Mirrors / spike uniqueness at L=10000 by C-set arithmetic.
    L = 10000
    for gaps in ((9, 3000, L - 3009), (9, L - 3009, 3000)):
        x, a0, c0 = gaps
        CS = {0, x, x + a0}
        def npair(d):
            return sum(1 for c in CS if (c + d) % L in CS)
        spikes = []
        for a in range(1, L):
            if a == L - x:
                continue
            assert npair(a) + npair(x + a) <= 6
            if any({s, (s + x) % L, (s + x + a) % L} == CS for s in CS):
                spikes.append(a)
        assert spikes == [a0], (gaps, spikes)
        # mirror lag (swap a0,c0) is not a spike when a0 != c0
        assert {0, x, x + c0} != CS or a0 == c0 or not any(
            {s, (s + x) % L, (s + x + c0) % L} == CS for s in CS)
    ok(True, "[K7] mirrors L=10000: P(a)<=6 on A_9, unique spike = second gap, mirror not spike")

    # [K8] Equal-gap primitivity instance (9,2000,2000) at L=4009.
    Lc = 4009
    CS = {0, 9, 2009}
    assert all({(p + s) % Lc for p in CS} != CS for s in range(1, Lc))
    def npair9(d):
        return sum(1 for c in CS if (c + d) % Lc in CS)
    assert npair9(2000) + npair9(2009) == 4
    ok(True, "[K8] equal-gap (9,2000,2000) L=4009: primitive, P(2000)=4")

    # [K9] Fano / representative arithmetic (exact integers).
    ok(Fraction(1, 32) + Fraction(7, 15) == Fraction(239, 480) < Fraction(7, 8),
       "[K9] 1/32+7/15=239/480<7/8; 64*2^21=2^27")
    assert 64 * 2 ** 21 == 2 ** 27
    for b in range(1, 6):
        for L in (40000 * b * b, 40000 * b * b + 1, 100000 * b * b):
            assert (L - 4010) ** 2 >= b * b * L, (L, b)  # R >= sqrt(L)
            assert L - 4010 >= 200 * b * b or L > 40000 * b * b
    ok(True, "[K9] representative count: (L-4010)^2 >= b^2 L at L>=40000b^2 (sampled exact)")

    # [K10] CHI scale algebra at C0=2^203 (exact integers).
    ok(5 * 2 ** 200 <= 2 ** 203, "[K10] 5*2^200<=2^203 (Psi_long shift-2 stability)")
    ok(28000 * 10 ** 8 <= 2 ** 203, "[K10] 28000*10^8<=2^203 (front-end scale)")
    ok(2 * 44500 * 10 ** 8 <= 2 ** 203, "[K10] triple Bernstein coefficient >=2 at 2^203")
    ok(2 ** 29 * 10 ** 8 * 5 <= 3 * 2 ** 57, "[K10] Psi_long completeness scale 2^29*(5/3) vs 2^57*10^-8")
    ok(Fraction(13, 10) * 3 + 8 >= Fraction(21, 10) + 8,
       "[K10] union exponent at u=3: (13/10)u+lnL >= 21/10+ln2000 (using ln2000<8<lnL)")
    ok(Fraction(1, 8) + Fraction(1, 4) <= 1 and Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 4) <= 1,
       "[K10] CHI failure allocations sound 3/8, complete 5/8 (times 2^-u)")
    ok(2 ** 203 * 5 <= 2 ** 206, "[K10] general-delta conversion factor 5: 2^203*5<=2^206")
    # threshold identity
    ok(9 * y0 ** 2 * d0 + 6 * y0 * d0 ** 2 + Fraction(3, 10) == Fraction(701, 1800)
       and 216000 * Fraction(701, 1800) == 84120
       and d0 ** 3 - 6 * y0 * d0 ** 2 - Fraction(3, 10) == Fraction(23, 54) > Fraction(3, 10),
       "[K10] triple threshold identity and margin 23/54>3/10")
    ok(Fraction(9, 100020) >= Fraction(1, 44500), "[K10] Bernstein exponent 9/100020>=1/44500")

    # [K11] ASM / BSTAT-X constants (exact).
    ok(33048 * 4 == 132192, "[K11] LB2 constant 33048*4=132192 at C_s'=4*10^7 b^2")
    ok(Fraction(16, 3) * (10 ** 15) <= 8 * (10 ** 15), "[K11] gate (16/3)*10^15<=8*10^15")
    ok(256 * 531444 * 2000 ** 2 * 332150625 <= 9 * (4 * 10 ** 7) ** 2 * 92236816,
       "[K11] refinement failure <=1/256 at C_s'=4*10^7,b=1 (Delta=98/135, exact)")
    ok(Fraction(9, 25) * Fraction(4 * 10 ** 7, 2000) >= 42 ** 2,
       "[K11] tau_- bound at C_s' dominates 42 sqrt(lnL) coefficient")
    ok(6 * 3 * 4 * 10 ** 7 >= 20 * 235, "[K11] peak exponent (6/235)*3*C_s'>=20")
    ok(Fraction(5, 2) ** 20 > 1024000, "[K11] (5/2)^20>1024000 so peak failure<=1/256")
    ok(Fraction(1, 256) + Fraction(5, 128) + Fraction(1, 256) + Fraction(1, 32) == Fraction(5, 64) <= Fraction(1, 8),
       "[K11] ASM total failure 20/256=5/64<=1/8")
    ok(Fraction(1, 64) + Fraction(3, 128) == Fraction(5, 128), "[K11] argmax failure 1/64+3/128=5/128")
    # C_s' gate dominates n0' via N*>=10^-8 L(3+lnL): 8e15*1e-8=8e7 >= (4/3)*4e7
    ok(8 * 10 ** 15 * Fraction(1, 10 ** 8) >= Fraction(4, 3) * 4 * 10 ** 7,
       "[K11] c_wrap first term implies n>=n0' scale")

    # [K12] ln2 bracket by atanh series (independent recomputation).
    part = sum(Fraction(2, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(10))
    tail = 2 * Fraction(1, 21 * 3 ** 21) * Fraction(9, 8)
    ok(Fraction(69, 100) < part and part + tail < Fraction(7, 10), "[K12] 69/100<ln2<7/10")
    ok(Fraction(65, 24) > Fraction(8, 3) and Fraction(5, 2) ** 20 > 1024000,
       "[K12] e>8/3 form and (5/2)^20 bound")

    print(f"OK: all x10-r1-fast audit checks passed ({N} checks)")


if __name__ == "__main__":
    main()
