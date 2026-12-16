#!/usr/bin/env python3
"""Exact verifier for lemmaw-span-506.md (O7 span-L packet, session 50).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Checks the finite constants, bounds and
instances used in the note's proofs:

 [A] channel inverse and per-position second moments V=3307/3136,
     U0=59/3136; variance bases Vd=(16549/15680), b=(31/28), comparisons.
 [B] elementary ln/exp rational bounds (e between 65/24 and 87/32,
     Chernoff divergence D(1/25||1/20) >= 1/1250, 149/1400 > 1/10).
 [C] two-run family spectra (L=10..20), primitivity, in-class finite
     fibres at L=10..12, same-length pair S_L vs A^(L+5)G.
 [D] obstruction thresholds at (C,c) instances: typical-event union
     bounds and studentised-threshold lower bounds via binomial
     lower bounds only (no exponentiation by the large L).
 [E] positive-theorem exponential-vs-polynomial inequalities
     (L=32..300 plus ratio monotonicity) and Bernstein constants.
 [F] finite same-length separation instance (threshold arithmetic).
 [G] runtime accounting instances (header => m^2 <= nL; subsample cap).
 [H] dispatch constant C1 = 10^15 dominates (4/3)G/c_B.

The all-parameter statements are proved in the note; this script checks
the finite constants and instances listed.
"""

import itertools
import math
from collections import Counter
from fractions import Fraction

F = Fraction

CHECKS = 0


def chk(cond, msg=""):
    global CHECKS
    CHECKS += 1
    assert cond, msg


def windows(w, L):
    n = len(w)
    ww = w + w
    return [ww[i:i + L] for i in range(n)]


def spectrum(w, L):
    return Counter(windows(w, L))


def rotations(w):
    n = len(w)
    ww = w + w
    return {ww[i:i + n] for i in range(n)}


def is_primitive(w):
    return len(rotations(w)) == len(w)


def words_with_counts(counts):
    # counts: dict letter -> count; yields all strings (small cases only)
    letters = []
    for ch, c in counts.items():
        letters.extend([ch] * c)
    return {"".join(p) for p in set(itertools.permutations(letters))}


# ---------------------------------------------------------------- [A]
def block_A():
    F = Fraction
    # K and M = K^{-1}: M = (15/14) I - (1/56) J (diagonal 59/56, off -1/56)
    chk(F(15, 14) - F(1, 56) == F(59, 56))
    # per-position second moments
    M = {(a, a): F(59, 56) for a in "ACGT"}
    for a in "ACGT":
        for b in "ACGT":
            if a != b:
                M[(a, b)] = F(-1, 56)

    def K(a, b):
        return F(19, 20) if a == b else F(1, 60)

    V = sum(M[("A", a)] ** 2 * K("A", a) for a in "ACGT")
    chk(V == F(3307, 3136), "V match")
    U0 = sum(M[("A", a)] ** 2 * K("C", a) for a in "ACGT")
    chk(U0 == F(59, 3136), "U0 mismatch")
    # Lemma F finite instance at L=3: E[T_w^2 | v] = V^match U0^(3-match)
    letters = "ACGT"
    ok = True
    for v3 in itertools.product(letters, repeat=3):
        for w3 in itertools.product(letters, repeat=3):
            match = sum(1 for i in range(3) if v3[i] == w3[i])
            expect = V ** match * U0 ** (3 - match)
            tot = F(0)
            for y3 in itertools.product(letters, repeat=3):
                p = F(1)
                t2 = F(1)
                for i in range(3):
                    p *= K(v3[i], y3[i])
                    t2 *= M[(w3[i], y3[i])] ** 2
                tot += p * t2
            if tot != expect:
                ok = False
    chk(ok, "Lemma F L=3 exhaustive")
    # variance bases
    Vd = F(19, 20) * ((F(59, 56)) ** 2 + 3 * F(1, 56) ** 2)
    chk(Vd == F(16549, 15680), "Vd")
    chk(F(16549, 15680) <= F(961, 784), "Vd <= b^2 base")
    chk(F(3307, 3136) >= F(21, 20), "V >= 21/20")
    chk(F(961, 784) < F(5, 4), "b^2base < 5/4")
    chk(F(16549, 15680) <= F(441, 400), "Vd <= (21/20)^2")
    # (31/28)^L range base b_L in Lemma W1: b_L^2 base 961/784 above.


# ---------------------------------------------------------------- [B]
def block_B():
    F = Fraction
    # e > 65/24 (partial sum 1+1+1/2+1/6+1/24) and e < 87/32:
    # tail bound 65/24 + (1/120)/(1-1/6) = 1631/600 <= 87/32
    tail = F(65, 24) + F(1, 120) / (1 - F(1, 6))
    chk(tail == F(1631, 600))
    chk(F(1631, 600) <= F(87, 32), "e upper")
    chk(F(65, 24) <= F(1631, 600), "e lower consistent")
    # e^4 < 59 and e^4 < 64 via e < 87/32 (integer forms)
    chk(87 ** 4 < 59 * 32 ** 4, "e^4 < 59")
    chk(87 ** 4 < 64 * 32 ** 4, "e^4 < 64 (ln64>4)")
    # ln(5/4) <= 23/100 via (5/4)^100 <= (65/24)^23 < e^23
    chk(5 ** 100 * 24 ** 23 <= 4 ** 100 * 65 ** 23, "ln(5/4)<=23/100")
    # D(1/25||1/20) >= (24/25)(1/96) - (1/25)(23/100) = 1/1250
    D = F(24, 25) * F(1, 96) - F(1, 25) * F(23, 100)
    chk(D == F(1, 1250), "Chernoff D bound")
    chk(D > 0)
    # 149/1400 > 1/10  (ln|T| <= -149L/1400 <= -L/10)
    chk(F(149, 1400) > F(1, 10))
    # ln(59/56) <= 3/56 is ln(1+x)<=x; ln59>=4 const: 3/56-4/25=-149/1400
    chk(F(3, 56) - F(4, 25) == F(-149, 1400))
    # sqrt(2) >= 7/5
    chk(F(49, 25) < 2)
    # (20/19)^14 >= 2  (q_g <= 1/2 at L>=14 for noisy class)
    chk(F(20, 19) ** 14 >= 2, "(20/19)^14>=2")
    # 2^k >= k^2 for k>=4 spot range used with k=3L-6 (monotone step)
    for k in range(4, 60):
        chk(2 ** k >= k * k)


# ---------------------------------------------------------------- [C]
def block_C():
    F = Fraction
    for L in range(10, 21):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        chk(len(S) == L + 6 and len(g) == 2 * L + 12)
        chk(is_primitive(S) and is_primitive(g), f"primitive L={L}")
        DS, Dg = spectrum(S, L), spectrum(g, L)
        chk(DS["A" * L] == 6 and Dg["A" * L] == 13, f"A^L counts L={L}")
        chk(DS["C" + "A" * (L - 1)] == 1 and Dg["C" + "A" * (L - 1)] == 1)
        chk(DS["A" * (L - 1) + "C"] == 1 and Dg["A" * (L - 1) + "C"] == 1)
        chk(DS["C" + "A" * (L - 2) + "C"] == 0)
        chk(Dg["C" + "A" * (L - 2) + "C"] == 1)
        # normalised gap at A^L exactly 1/m
        chk(F(13, 2 * L + 12) - F(6, L + 6) == F(1, 2 * L + 12))
        # width-9 scaled equality D_9(g) = 2 D_9(S) (finite L range)
        if L <= 20:
            d9S, d9g = spectrum(S, 9), spectrum(g, 9)
            keys = set(d9S) | set(d9g)
            chk(all(d9g[k] == 2 * d9S[k] for k in keys), f"D9 L={L}")
        # same-length partner S' = A^(L+5) G, length L+6, in class (finite)
        Sp = "A" * (L + 5) + "G"
        chk(len(Sp) == L + 6 and is_primitive(Sp))
        DSp = spectrum(Sp, L)
        diffs = [w for w in set(DS) | set(DSp)
                 if DS.get(w, 0) != DSp.get(w, 0)]
        chk(len(diffs) >= 1)
        # some separating w in supp(Sp) with normalised gap >= 1/(L+6)
        chk(any(Sp.count("A") and DSp.get(w, 0) > 0 and
                abs(F(DS.get(w, 0), L + 6) - F(DSp.get(w, 0), L + 6))
                >= F(1, L + 6) for w in diffs))
    # finite singleton fibres at L=10,11,12 (Parikh enumeration)
    for L in (10, 11, 12):
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        m = len(g)
        Dg = spectrum(g, L)
        rots = rotations(g)
        # all words with Parikh (m-2 A, 2 C): choose C positions
        cnt_match = 0
        for cpos in itertools.combinations(range(m), 2):
            w = ["A"] * m
            for p in cpos:
                w[p] = "C"
            w = "".join(w)
            if spectrum(w, L) == Dg:
                cnt_match += 1
                chk(w in rots, "fibre member is rotation")
        chk(cnt_match == m, f"g fibre size L={L}")
        S = "A" * (L + 5) + "C"
        DS = spectrum(S, L)
        cntS = 0
        for cpos in range(len(S)):
            w = ["A"] * len(S)
            w[cpos] = "C"
            w = "".join(w)
            if spectrum(w, L) == DS:
                cntS += 1
                chk(w in rotations(S))
        chk(cntS == len(S), f"S fibre size L={L}")


# ---------------------------------------------------------------- [D]
def binom_lb(L, k):
    # binom(L,k) >= (L/2)^k / k! for L >= 2k-2 (each factor >= L/2)
    return Fraction(L, 2) ** k / math.factorial(k)


def find_L(pred, lo, hi=1 << 220):
    # smallest L>=lo with pred(L) (pred monotone-assumed; doubling+bisect)
    assert pred(lo) or True
    a, b = lo, lo
    while not pred(b):
        b *= 2
        assert b < hi
    a = b // 2 if b > lo else lo
    while a + 1 < b:
        mid = (a + b) // 2
        if pred(mid):
            b = mid
        else:
            a = mid
    return b


def block_D():
    F = Fraction
    for C, c in [(1, F(1)), (10 ** 6, F(1)), (1, F(1, 10)), (1, F(10))]:
        Mc = max(C, 1)

        def nbound(L):
            return 5121 * Mc * L ** 5

        # T1: deconv typical-event union bound <= 1/8
        # prob <= 20484*Mc*L^6 * 5040*1250^7 / L^7 <= 1/8
        L_t1 = 163872 * 5040 * 1250 ** 7 * Mc
        chk(F(20484 * Mc * 5040 * 1250 ** 7, L_t1) <= F(1, 8), "T1")
        # T2: noisy events via binom(L,9) lower bound for (20/19)^L
        def t2(L):
            return (binom_lb(L, 9) / 19 ** 9
                    >= 163872 * Mc * L ** 6)

        L_t2 = find_L(t2, 32)
        chk(t2(L_t2))
        # A1 (SD padding): 12*b_L/n >= 2 via binom bound for b_L
        def a1(L):
            return (binom_lb(L, 9) * F(3, 28) ** 9
                    >= F(nbound(L), 6))

        L_a1 = find_L(a1, 32)
        chk(a1(L_a1))
        # A2 (PD): c^2 V^L/(mn) >= 2 via V>=21/20 binom(L,10)
        def a2(L):
            return (c * c * binom_lb(L, 10) * F(1, 20) ** 10
                    >= 2 * (4 * L) * nbound(L))

        L_a2 = find_L(a2, 32)
        chk(a2(L_a2))
        # V^L >= 2m via binom(L,4)
        def vv(L):
            return binom_lb(L, 4) * F(1, 20) ** 4 >= 8 * L

        L_vv = find_L(vv, 32)
        chk(vv(L_vv))
        # B1 (SN): (20/19)^L >= n/12 via binom(L,8)
        def b1(L):
            return binom_lb(L, 8) / 19 ** 8 >= F(nbound(L), 12)

        L_b1 = find_L(b1, 32)
        chk(b1(L_b1))
        # B2 (PN): (20/19)^L >= mn/(2c^2) via binom(L,9)
        def b2(L):
            return binom_lb(L, 9) / 19 ** 9 >= F(4 * L * nbound(L), 2) / (c * c)

        L_b2 = find_L(b2, 32)
        chk(b2(L_b2))
        # header: 3*2^23 <= 4*C*L*(2L+15)
        def hd(L):
            return 4 * C * L * (2 * L + 15) >= 3 * 2 ** 23

        L_hd = find_L(hd, 16)
        chk(hd(L_hd))
        Lstar = max(L_t1, L_t2, L_a1, L_a2, L_vv, L_b1, L_b2, L_hd, 32)
        # verify every condition at Lstar with exact binomials
        chk(F(20484 * Mc * 5040 * 1250 ** 7, Lstar) <= F(1, 8))
        chk(math.comb(Lstar, 9) * F(1, 19) ** 9 >= 163872 * Mc * Lstar ** 6)
        chk(math.comb(Lstar, 9) * F(3, 28) ** 9 >= F(nbound(Lstar), 6))
        chk(c * c * math.comb(Lstar, 10) * F(1, 20) ** 10
            >= 2 * (4 * Lstar) * nbound(Lstar))
        chk(math.comb(Lstar, 4) * F(1, 20) ** 4 >= 8 * Lstar)
        chk(math.comb(Lstar, 8) * F(1, 19) ** 8 >= F(nbound(Lstar), 12))
        chk(math.comb(Lstar, 9) * F(1, 19) ** 9
            >= F(4 * Lstar * nbound(Lstar), 2) / (c * c))
        chk(4 * C * Lstar * (2 * Lstar + 15) >= 3 * 2 ** 23)
        chk(Lstar >= 32)
        # n_L upper-bound ingredients at grid L>=10
        for L in range(10, 60):
            B = 2 * L + 12
            chk(B <= 4 * L and B + 3 <= 5 * L)


# ---------------------------------------------------------------- [E]
def block_E():
    F = Fraction
    G = 10 ** 9
    for L in range(32, 301):
        # (16/5)^L >= 2560 L/G   [positive (a)]
        chk(F(16, 5) ** L >= F(2560 * L, G), f"(a) L={L}")
        # (16/5)^L >= 5120 L^2/(3G)  [positive (b1)]
        chk(F(16, 5) ** L >= F(5120 * L * L, 3 * G), f"(b1) L={L}")
        # (1/2)(28/25)^L >= 1280 L/(3G)  [positive (b2), sqrt2>=7/5]
        chk(F(1, 2) * F(28, 25) ** L >= F(1280 * L, 3 * G), f"(b2) L={L}")
        # n/(2U) >= 3 ingredient: G*2^(3L-6) >= 2L
        chk(G * 2 ** (3 * L - 6) >= 2 * L, f"n2U L={L}")
        # B threshold exceeds L: 2^(L-2) > L
        chk(2 ** (L - 2) > L)
    # ratio monotonicity steps (exact integer forms)
    for L in range(32, 300):
        chk(16 * L >= 5 * (L + 1), "ratio 16/5")
        chk(28 * L >= 25 * (L + 1), "ratio 28/25")
    # Bernstein scaled exponent identity: 3/(10) * tau^2/b^2, tau=1/(4U)
    #   = 3 / (160 U^2 b_L^2)  with b_L^2 = (961/784)^L
    chk(F(3, 10) * F(1, 16) == F(3, 160))
    # tau/b_L <= 1 instance: U>=2, b_L>=1
    chk(F(1, 4 * 2) <= 1)
    # binom lower-bound ingredients used in proof at L=32
    chk(math.comb(32, 3) * F(11, 5) ** 3 >= F(5120 * 32 * 32, 3 * G))
    chk(F(1, 2) * math.comb(32, 2) * F(3, 25) ** 2
        >= F(1280 * 32, 3 * G))


# ---------------------------------------------------------------- [F]
def block_F():
    F = Fraction
    L = 10
    S = "A" * 15 + "C"
    Sp = "A" * 15 + "G"
    DS, DSp = spectrum(S, L), spectrum(Sp, L)
    # separating w in supp(Sp): A^9 G, gap 1/16
    w = "A" * 9 + "G"
    chk(DSp[w] == 1 and DS.get(w, 0) == 0)
    chk(F(DSp[w]) - F(DS.get(w, 0)) == 1)
    chk(abs(F(DS.get(w, 0), 16) - F(DSp[w], 16)) == F(1, 16))
    # threshold arithmetic: gap - 1/(4U) > 1/(4U) iff U > 8 (gap=1/16, m=16)
    for U in (9, 100, 1000):
        chk(F(1, 16) - F(1, 4 * U) > F(1, 4 * U))
    # U instance: integer fourth root by binary search
    def U_of(n, L, u):
        lo, hi = 0, n + L + 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if 10 ** 9 * mid ** 4 * u <= n * L:
                lo = mid
            else:
                hi = mid - 1
        return lo

    U = U_of(10 ** 18, 10, 3)
    chk(U > 8)
    chk(10 ** 9 * U ** 4 * 3 <= 10 ** 18 * 10)
    chk(10 ** 9 * (U + 1) ** 4 * 3 > 10 ** 18 * 10)


# ---------------------------------------------------------------- [G]
def block_G():
    # header-passing tuples: m<=U, m>=L  =>  m^2 <= nL; n1*m*L <= nL/2
    def U_of(n, L, u):
        lo, hi = 0, n + L + 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if 10 ** 9 * mid ** 4 * u <= n * L:
                lo = mid
            else:
                hi = mid - 1
        return lo

    tuples = [(10 ** 18, 10, 3), (10 ** 24, 32, 3), (10 ** 30, 100, 5),
              (10 ** 20, 50, 4), (10 ** 28, 7, 12)]
    for (n, L, u) in tuples:
        U = U_of(n, L, u)
        if U >= L:
            m = U
            chk(m >= L)
            chk(m * m <= n * L, "m^2<=nL")
            n1 = n // (2 * m)
            chk(n1 * m * L <= n * L // 2 if n % 2 == 0 else
                2 * n1 * m * L <= n * L, "subsample cap")
            chk(m * L <= m * m, "windows O(mL)<=O(m^2)")


# ---------------------------------------------------------------- [H]
def block_H():
    # C1 = 10^15 >= (4/3) G / c_B using c_B > 1/60000
    chk(F(4, 3) * 10 ** 9 * 60000 <= 10 ** 15)
    chk(8 * 10 ** 13 <= 10 ** 15)


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
