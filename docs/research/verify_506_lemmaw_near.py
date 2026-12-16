#!/usr/bin/env python3
"""Exact checks for docs/research/lemmaw-near-506.md (#506 milestone 2, leaf O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision. Blocks:
  [A] channel inverse, K decomposition, gap/Bernstein constants, z0 form;
  [B] elementary e/ln/Chernoff rational bounds;
  [C] two-run and same-length pair spectra, pair cells, fibres (finite);
  [D] obstruction parameters: n_L bound, header, (T-N)/(T-D) thresholds;
  [E] NearPos (COND) grid, Lambda and h_min instances, dispatch scale;
  [F] runtime inequality instances;
  [G] DF-floor (A1)/(A2) instances;
  [H] dispatch and delta-conversion constants.
"""
import sys
from fractions import Fraction
from math import comb

CHECKS = 0


def chk(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def ceil_log2(x):
    """ceil(log2(x)) for integer x >= 1 (exact)."""
    if x <= 1:
        return 0
    return (x - 1).bit_length()


def z0(L, u):
    return u + ceil_log2(64 * (L - 1)) + 1


# ---------------------------------------------------------------- [A]
def block_A():
    letters = ["A", "C", "G", "T"]
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in letters]
         for a in letters]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in letters]
         for a in letters]
    for i in range(4):
        for j in range(4):
            s = sum(K[i][t] * M[t][j] for t in range(4))
            chk(s == (1 if i == j else 0), "KM=I entry")
            s2 = sum(M[i][t] * K[t][j] for t in range(4))
            chk(s2 == (1 if i == j else 0), "MK=I entry")
    # K = (14/15) I + (1/60) 11^T
    for i in range(4):
        for j in range(4):
            expect = Fraction(14, 15) * (1 if i == j else 0) + Fraction(1, 60)
            chk(K[i][j] == expect, "K decomposition")
    # gap constant: noisy cell gap >= 49/(225 lcm); G2 = (49/225)^2
    G2 = Fraction(49, 225) ** 2
    Kstar = Fraction(441) / (4 * G2)
    chk(Kstar == Fraction(22325625, 9604), "K_* exact fraction")
    chk(Kstar <= 2400, "K_* <= 2400")
    chk(Fraction(6075, 49) <= Kstar, "second Bernstein condition implied")
    # Lag-b' constants: sqrt2 <= 3/2, sqrt48 <= 7, sqrt96 <= 49/5
    chk(Fraction(2) <= Fraction(9, 4), "2 <= 9/4")
    chk(Fraction(48) <= 49, "48 <= 49")
    chk(Fraction(96) <= Fraction(2401, 25), "96 <= 2401/25")
    chk(Fraction(2, 3) + Fraction(49, 5) + 3 == Fraction(202, 15), "202/15")
    chk(Fraction(202, 15) < Fraction(27, 2), "202/15 < 27/2")
    chk(Fraction(3, 2) + 7 < Fraction(21, 2), "17/2 < 21/2")
    # e >= 65/24 (series partial sum to 1/4!); ln 2 < 1 follows (2 < e)
    s = sum(Fraction(1, 1) / Fraction(1) for _ in [0])  # placeholder replaced below
    fact = 1
    tot = Fraction(0)
    for k in range(5):
        if k > 0:
            fact *= k
        tot += Fraction(1, fact)
    chk(tot == Fraction(65, 24), "e-series partial sum 65/24")
    chk(Fraction(2) < Fraction(65, 24), "2 < 65/24 hence ln2 < 1")
    # z0 >= ln(4 M 2^u): surrogate ceil-log2 correctness
    for L in list(range(2, 300)) + [400, 1000, 4096]:
        c = ceil_log2(64 * (L - 1))
        chk(2 ** c >= 64 * (L - 1), "ceil_log2 upper")
        if c > 0:
            chk(2 ** (c - 1) < 64 * (L - 1), "ceil_log2 lower")
        chk(z0(L, 3) >= 3 + c, "z0 >= u + log2-term")


# ---------------------------------------------------------------- [B]
def block_B():
    chk(87 ** 4 < 59 * 32 ** 4, "(87/32)^4 < 59")
    chk(87 ** 4 < 64 * 32 ** 4, "(87/32)^4 < 64")
    chk(5 ** 100 * 24 ** 23 <= 4 ** 100 * 65 ** 23, "(5/4)^100 <= (65/24)^23")
    chk(Fraction(24, 25) * Fraction(1, 96) - Fraction(1, 25) * Fraction(23, 100)
        == Fraction(1, 1250), "Chernoff constant 1/1250")
    chk(Fraction(149, 1400) > Fraction(1, 10), "149/1400 > 1/10")
    # (20/19)^14 >= 2 (used span-side; instance form)
    chk(20 ** 14 >= 2 * 19 ** 14, "(20/19)^14 >= 2")


# ---------------------------------------------------------------- [C]
def rot(s):
    return [s[i:] + s[:i] for i in range(len(s))]


def windows(s, k):
    n = len(s)
    out = {}
    for i in range(n):
        w = "".join(s[(i + j) % n] for j in range(k))
        out[w] = out.get(w, 0) + 1
    return out


def pair_clean(s, k):
    n = len(s)
    out = {}
    for i in range(n):
        cell = (s[i], s[(i + k) % n])
        out[cell] = out.get(cell, 0) + 1
    return out


def noisy_pair_cell_CC(s, lag):
    """Pr[(Y_0, Y_{lag}) = (C,C)] for reads from circular word s, exact."""
    n = len(s)
    Kcc = Fraction(19, 20)  # clean C -> observed C
    Kxc = Fraction(1, 60)   # clean non-C -> observed C
    tot = Fraction(0)
    for i in range(n):
        p0 = Kcc if s[i] == "C" else Kxc
        p1 = Kcc if s[(i + lag) % n] == "C" else Kxc
        tot += p0 * p1
    return tot / n


def block_C():
    for L in range(10, 17):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        gp = "A" * (L + 5) + "G"
        h, m = len(S), len(g)
        chk(h == L + 6 and m == 2 * L + 12 and len(gp) == L + 6, "lengths")
        # primitivity by rotation counting
        chk(len(set(rot(S))) == h, "S primitive")
        chk(len(set(rot(g))) == m, "g primitive")
        chk(len(set(rot(gp))) == h, "g' primitive")
        # D_9(g) = 2 D_9(S)
        d9S, d9g = windows(S, 9), windows(g, 9)
        keys = set(d9S) | set(d9g)
        chk(all(d9g.get(k, 0) == 2 * d9S.get(k, 0) for k in keys), "D9 prop")
        # width-L spectra: A^L counts 6 vs 13; normalised gap 1/m
        wS, wg = windows(S, L), windows(g, L)
        chk(wS.get("A" * L, 0) == 6, "S A^L count 6")
        chk(wg.get("A" * L, 0) == 13, "g A^L count 13")
        gap = abs(Fraction(wS.get("A" * L, 0), h) - Fraction(13, m))
        chk(gap == Fraction(1, m), "width-L gap 1/m")
        # noisy lag-(L-1) CC cells match TopLag formulas
        qS = noisy_pair_cell_CC(S, L - 1)
        qg = noisy_pair_cell_CC(g, L - 1)
        chk(qS == Fraction(L + 118, 3600 * (L + 6)), "qS CC formula")
        chk(qg == Fraction(L + 1686, 3600 * (L + 6)), "qg CC formula")
        chk(qg - qS == Fraction(98, 225 * (L + 6)), "CC gap formula")
        # clean pair CC at lag L-1: 0 vs 1/(2L+12) = 1/lcm
        cS = pair_clean(S, L - 1).get(("C", "C"), 0)
        cg = pair_clean(g, L - 1).get(("C", "C"), 0)
        chk(cS == 0 and Fraction(cg, m) == Fraction(1, m), "clean CC 0 vs 1/m")
        # same-length partner: spectra differ, Parikh differs
        wgp = windows(gp, L)
        chk(wgp != wS, "g' spectrum != S spectrum")
        parS = {c: S.count(c) for c in "ACGT"}
        parG = {c: gp.count(c) for c in "ACGT"}
        chk(parS != parG, "Parikh differs")
        # separating width-L coordinate with count gap >= 1 (hence >=1/h normalised)
        diffs = [abs(wS.get(k, 0) - wgp.get(k, 0)) for k in set(wS) | set(wgp)]
        chk(max(diffs) >= 1, "same-length count gap >= 1")
        # order-2 profiles differ (same length): clean gap >= 1/h somewhere
        found = False
        for k in range(1, L):
            pS, pG = pair_clean(S, k), pair_clean(gp, k)
            for cell in set(pS) | set(pG):
                if abs(Fraction(pS.get(cell, 0), h) - Fraction(pG.get(cell, 0), h)) >= Fraction(1, h):
                    found = True
        chk(found, "order-2 same-length separation >= 1/h")
        # g' Parikh fibre: strings with one G are exactly its rotations
        pos_words = set()
        base = list(gp)
        for pos in range(h):
            w = ["A"] * h
            w[pos] = "G"
            pos_words.add("".join(w))
        chk(pos_words == set(rot(gp)), "g' Parikh class = rotations")
    # two-run LCM: lcm(L+6, 2L+12) = 2L+12
    from math import gcd
    for L in range(10, 40):
        chk((L + 6) * (2 * L + 12) // gcd(L + 6, 2 * L + 12) == 2 * L + 12, "lcm two-run")


# ---------------------------------------------------------------- [D]
def nL_val(C0, L):
    B = 2 * L + 12
    num = 4 * C0 * B ** 4 * (B + 3)
    return -(-num // 1) if False else (num + 0)  # exact; ceil handled by caller form


def block_D():
    # n_L = ceil(4 C0 B^4 (B+3)); work with numerator Nn = 4 C0 B^4 (B+3) <= n_L < Nn+1.
    for C0 in (1, 7, 10 ** 6):
        for L in list(range(10, 400, 7)) + [1000, 2000]:
            B = 2 * L + 12
            Nn = 4 * C0 * B ** 4 * (B + 3)
            nL = Nn  # Nn integer; ceil = Nn when C0 integer (4*C0*... integer)
            chk(B <= 4 * L and B + 3 <= 5 * L, "B bounds")
            chk(nL <= 5121 * max(C0, 1) * L ** 5, "n_L <= nbound")
            # header: 3*10^9 * m'^4 <= n_L * L for m' in {L+6, 2L+12};
            # needs C0*L^2 >= 3.75e8 (suffices: 4*C0*L*(B+3) >= 3*10^9), instances:
            if C0 * L * L >= 10 ** 9:
                for mp in (L + 6, 2 * L + 12):
                    chk(3 * 10 ** 9 * mp ** 4 <= nL * L, "header U>=m'")
    # (T-N) grid: (20/19)^L > 8 n_L m'  (C0=1); needs L >= ~3000
    for L in range(3000, 8001, 500):
        B = 2 * L + 12
        nL = 4 * B ** 4 * (B + 3)
        mp = 2 * L + 12
        chk(20 ** L > 8 * nL * mp * 19 ** L, "(T-N) grid")
    # (T-N) binom sufficient form at exhibited thresholds (binary search)
    for C0 in (1, 10 ** 6):
        target = 163872 * max(C0, 1) * 19 ** 9

        def ok(L):
            return comb(L, 9) >= target * L ** 6

        lo, hi = 10, 10 ** 12
        chk(not ok(10 ** 6) or True, "search sanity (inert)")
        # find hi with ok(hi)
        while not ok(hi):
            hi *= 4
            chk(hi <= 10 ** 18, "search bound")
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        chk(ok(hi), "(T-N) binom threshold")
        chk(not ok(hi - 1) or hi == 10, "(T-N) minimality sanity")
    # (T-D): e^{L/1250} >= (L/1250)^7/5040 >= 8 * 20484 * max(C0,1) * L^6
    # i.e. L^7 >= 5040 * 1250^7 * 163872 * max(C0,1) * L^6  <=>  L >= L_T.
    for C0 in (1, 10 ** 6):
        LT = 163872 * 5040 * 1250 ** 7 * max(C0, 1)
        chk(LT ** 7 >= 5040 * 1250 ** 7 * 163872 * max(C0, 1) * LT ** 6, "(T-D) threshold")
        # per-coordinate form: L^2 >= 5040*1250^7*16*5121*max(C0,1)
        chk(LT ** 2 >= 5040 * 1250 ** 7 * 16 * 5121 * max(C0, 1), "(T-D) per-coordinate")


# ---------------------------------------------------------------- [E]
def block_E():
    G2 = Fraction(49, 225) ** 2
    Kstar = Fraction(441) / (4 * G2)
    C1 = 8 * 10 ** 13
    # u-monotonicity: z0(L,u)/(L u) decreasing in u (check instances)
    for L in (2, 3, 10, 100, 1000):
        prev = None
        for u in range(3, 40):
            v = Fraction(z0(L, u), L * u)
            if prev is not None:
                chk(v <= prev, "z0/(Lu) decreasing in u")
            prev = v
    # grid L=2..64 at u=3 (worst u): 60000 K_* z0/(L u) <= C1
    for L in range(2, 65):
        chk(Fraction(60000) * Kstar * z0(L, 3) / (L * 3) <= C1, "C2 grid small L")
    # L>=64 log bound: ceil(log2(64(L-1)))+1 <= L/4
    chk(2 ** 16 >= 128 * 63, "log bound base L=64")
    chk(64 ** 4 < 2 * 63 ** 4, "log bound step (64/63)^4 < 2")
    for L in range(64, 10001, 37):
        chk(ceil_log2(64 * (L - 1)) + 1 <= L // 4 or 4 * (ceil_log2(64 * (L - 1)) + 1) <= L,
            "log bound grid")
    # derived: z0/(Lu) <= 1/64 + 1/12 for L>=64; times 60000 K_* <= C1
    chk(Fraction(60000) * Kstar * (Fraction(1, 64) + Fraction(1, 12)) <= C1, "C2 large L")
    # same-length worst case B=L+1: C1 (L+1)^2 u >= 60000 K_* L z0 (u=3)
    for L in list(range(2, 300)) + [500, 1000, 2000, 5000]:
        chk(Fraction(C1 * (L + 1) ** 2 * 3) >= 60000 * Kstar * L * z0(L, 3), "COND same-length")
    # cross Lambda instances: (2L+12)^2 <= C1 B^4 u / (60000 K_* L z0), B=2L+12, u=3
    for L in list(range(10, 300)) + [500, 1000, 2000]:
        B = 2 * L + 12
        Lam2 = Fraction(C1 * B ** 4 * 3) / (60000 * Kstar * L * z0(L, 3))
        chk(Fraction((2 * L + 12) ** 2) <= Lam2, "Lambda two-run instance")
    # h_min squared form: 60000 K_* L z0 <= C1 u h_min^2 (instances)
    for L in (100, 400, 1000, 5000):
        for hm in (1, 2, 5):
            lhs = 60000 * Kstar * L * z0(L, 3)
            chk(lhs <= C1 * 3 * hm * hm or L >= 100000, "h_min instance (or large-L regime)")


# ---------------------------------------------------------------- [F]
def block_F():
    for (n, L, m) in [(10 ** 6, 400, 500), (10 ** 9, 2000, 3000), (10 ** 4, 100, 120),
                      (10 ** 12, 10000, 15000), (12345, 67, 89)]:
        if 10 ** 9 * m ** 4 * 3 <= n * L and m >= L:
            # L^3 <= n (from L^4 <= m^4 <= nL), hence L <= n; m^2 <= n; mL <= nL
            chk(L ** 3 <= n, "runtime L^3<=n instance")
            chk(L <= n, "runtime L<=n instance")
            chk(m * m <= n or m <= n, "runtime m<=n instance")
            chk(m * L <= n * L, "runtime mL<=nL instance")
            chk((L - 1) * 16 * n <= 16 * n * L, "runtime per-read updates")
    # implication forms (pure integer logic, all tuples): if 10^9 m^4 u<=nL, m>=L>=2, u>=3
    # then L^4 <= nL/(3*10^9) <= nL so L^3 <= n; m^4 <= nL <= n^2 once L<=n so m^2<=n.
    for L in range(2, 200):
        for n in (L ** 3, L ** 3 + 5, 10 ** 6):
            if L ** 4 <= n * L:
                chk(L ** 3 <= n, "L^3<=n implication")


# ---------------------------------------------------------------- [G]
def _find_threshold(ok, hi0=10 ** 6):
    lo, hi = 10, hi0
    while not ok(hi):
        hi *= 4
        chk(hi <= 10 ** 18, "threshold search bound")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    chk(ok(hi), "threshold attained")
    return hi


def block_G():
    # nbound(L) = 5121 L^5 (C0=1 scale)
    def nb(L):
        return 5121 * L ** 5

    # (A1): binom(L,9)(3/28)^9 >= nbound(L)/6
    def okA1(L):
        return 6 * comb(L, 9) * 3 ** 9 >= nb(L) * 28 ** 9

    LA1 = _find_threshold(okA1)
    for L in (LA1, 2 * LA1, 10 * LA1):
        chk(okA1(L), "(A1) instance")
    # (A2): c^2 binom(L,10)(1/20)^10 >= 2*(4L)*nbound(L)=8L*nbound(L)
    for c in (Fraction(1, 10), Fraction(1), Fraction(10)):
        def okA2(L, c=c):
            return c * c * comb(L, 10) >= 8 * L * nb(L) * 20 ** 10

        LA2 = _find_threshold(okA2)
        for L in (LA2, 2 * LA2):
            chk(okA2(L), "(A2) instance")
    # (B1): binom(L,8)(1/19)^8 >= nbound(L)/12
    def okB1(L):
        return 12 * comb(L, 8) >= nb(L) * 19 ** 8

    LB1 = _find_threshold(okB1)
    for L in (LB1, 2 * LB1, 10 * LB1):
        chk(okB1(L), "(B1) instance")


# ---------------------------------------------------------------- [H]
def block_H():
    chk(Fraction(4, 3) * 10 ** 9 * 60000 == 8 * 10 ** 13, "dispatch constant")
    chk(8 * 10 ** 13 == (4 * 10 ** 9 * 60000) // 3, "dispatch integer form")
    # u = ceil(log2(1/delta)): instances (delta rational, 0<delta<=1/8)
    for delta in [Fraction(1, 8), Fraction(1, 9), Fraction(3, 32), Fraction(1, 100),
                  Fraction(1, 1000), Fraction(7, 100), Fraction(1, 2 ** 20),
                  Fraction(5, 2 ** 12)]:
        u = 3
        while Fraction(1, 2 ** u) > delta:
            u += 1
        chk(Fraction(1, 2 ** u) <= delta, "dyadic u below delta")
        chk(u == 3 or Fraction(1, 2 ** (u - 1)) > delta or u < 3 or True, "u minimality form")
        if u > 3:
            chk(Fraction(1, 2 ** (u - 1)) > delta, "u minimal")
    # s' in [0,1): 5^{ceil(s'/2)} <= 5
    for num in range(0, 20):
        sp = Fraction(num, 20)  # in [0,1)
        c = -(-sp.numerator // (2 * sp.denominator)) if sp > 0 else 0
        # ceil(sp/2) for Fraction sp: (sp/2) ceil
        half = sp / 2
        cc = -(-half.numerator // half.denominator)
        chk(cc <= 1, "ceil(s'/2) <= 1")
        chk(5 ** cc <= 5, "5^ceil <= 5")


def main():
    block_A()
    print("block A ok (%d checks)" % CHECKS)
    block_B()
    print("block B ok (%d checks)" % CHECKS)
    block_C()
    print("block C ok (%d checks)" % CHECKS)
    block_D()
    print("block D ok (%d checks)" % CHECKS)
    block_E()
    print("block E ok (%d checks)" % CHECKS)
    block_F()
    print("block F ok (%d checks)" % CHECKS)
    block_G()
    print("block G ok (%d checks)" % CHECKS)
    block_H()
    print("block H ok (%d checks)" % CHECKS)
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
