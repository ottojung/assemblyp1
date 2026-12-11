#!/usr/bin/env python3
"""Finite verifier for full-read-pairwise-guard-506.md (#506, session 49).

Standard library only.  Exact integer/Fraction arithmetic everywhere except
lines labelled NUMERIC (floats for logarithms/square roots in KL and
Bhattacharyya values on explicitly enumerated small read laws; those are
corroboration only and are never the load-bearing step for an exact claim).

Independent re-implementation: imports nothing from any other research
verifier.  See the note's Section 8 for the block list.
"""
import itertools
import math
from collections import Counter
from fractions import Fraction

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def ln2_bracket(m=40):
    """Rigorous bracket for ln 2 via ln2 = 2*atanh(1/3), positive terms."""
    z = Fraction(1, 3)
    s = Fraction(0)
    for k in range(m + 1):
        s += z ** (2 * k + 1) / (2 * k + 1)
    lo = 2 * s
    # tail <= z^{2m+3} / ((2m+3)(1-z^2))
    tail = z ** (2 * m + 3) / ((2 * m + 3) * (1 - z * z))
    return lo, lo + 2 * tail


def floor_frac(x):
    return x.numerator // x.denominator


def round_half_up(x):
    """Nearest integer to a Fraction x that is not a half-integer."""
    assert (2 * x).denominator != 1 or (2 * x).numerator % 2 == 0
    return floor_frac(x + Fraction(1, 2))


def dist_to_half_int(x):
    f = floor_frac(x)
    return abs(x - (f + Fraction(1, 2)))


# ---------------------------------------------------------------- read laws
POW57 = {}


def pow57(k):
    if k not in POW57:
        POW57[k] = 57 ** k
    return POW57[k]


def q_weights(S, Lr):
    """Integer weights W(y) = sum_x 57^{matches(y, window_x)}; q = W/(h*60^Lr)."""
    h = len(S)
    wins = ["".join(S[(x + i) % h] for i in range(Lr)) for x in range(h)]
    out = {}
    for yt in itertools.product("ACGT", repeat=Lr):
        y = "".join(yt)
        tot = 0
        for w in wins:
            m = sum(1 for a, b in zip(w, y) if a == b)
            tot += pow57(m)
        out[y] = tot
    return out, wins


def q_frac(S, Lr):
    wts, wins = q_weights(S, Lr)
    den = len(S) * 60 ** Lr
    return {y: Fraction(w, den) for y, w in wts.items()}, wins, wts


def rotations(S):
    h = len(S)
    return {"".join(S[(x + i) % h] for i in range(h)) for x in range(h)}


def primitive(S):
    return len(rotations(S)) == len(S)


def singleton_fibre_binary(S, Lr, nC):
    """All binary (A/C) words with nC C's and the same L-window multiset.

    Enumerating only words with the forced C-count is exhaustive for rivals
    sharing the spectrum: the circular L-window multiset determines the
    total C-count (each position lies in exactly Lr windows).
    """
    h = len(S)
    target = Counter("".join(S[(x + i) % h] for i in range(Lr)) for x in range(h))
    found = set()
    for cpos in itertools.combinations(range(h), nC):
        w = ["A"] * h
        for p in cpos:
            w[p] = "C"
        w = "".join(w)
        cw = Counter("".join(w[(x + i) % h] for i in range(Lr)) for x in range(h))
        if cw == target:
            found.add(w)
    return found == rotations(S)


def float_stats(pS, pT):
    """NUMERIC divergence statistics from exact Fraction laws."""
    KL_ST = sum(float(v) * (math.log(float(v)) - math.log(float(pT[y])))
                for y, v in pS.items())
    KL_TS = sum(float(v) * (math.log(float(v)) - math.log(float(pS[y])))
                for y, v in pT.items())
    rho = sum(math.sqrt(float(pS[y] * pT[y])) for y in pS)
    D = -math.log(rho)
    HS = -sum(float(v) * math.log(float(v)) for v in pS.values())
    HT = -sum(float(v) * math.log(float(v)) for v in pT.values())
    tv = Fraction(1, 2) * sum(abs(pS[y] - pT[y]) for y in pS)
    return KL_ST, KL_TS, D, HS, HT, float(tv)


def e_of_dT(p, Lr):
    """Exact E[d_T] under law p, d_T by the closed formula (block C checks it)."""
    tot = Fraction(0)
    for y, v in p.items():
        n_nonA = sum(1 for c in y if c != "A")
        d = n_nonA - (1 if "C" in y else 0) + (1 if all(c == "A" for c in y) else 0)
        tot += v * d
    return tot


# --------------------------------------------------------------------- main
def main():
    ln2lo, ln2hi = ln2_bracket()
    ok(Fraction(693147, 1000000) < ln2lo < ln2hi < Fraction(693149, 1000000),
       "ln2 bracket inside (0.693147,0.693149) (exact)")

    # [A] pairwise constants (Thm 2.6 / Cor 2.7 of r2-composite-check)
    ok(all(3 * (u - 2) >= u for u in range(3, 1001)),
       "C0=6 condition 3(u-2)>=u for u=3..1000 (exact)")
    ok(all(Fraction(u - 2) >= Fraction(u, 3) for u in range(3, 1001)),
       "(u-2)>=u/3 for u>=3 (exact)")
    ok(all(1 - (1 - Fraction(2, 2 ** u)) ** 2 == Fraction(4, 2 ** u) * (1 - Fraction(1, 2 ** u))
           for u in range(3, 200)),
       "dyadic identity 1-(1-2^{1-u})^2 = 2^{2-u}(1-2^-u) (exact)")

    # [B] explicit Bhattacharyya lower bound (blsound Lemma 2.1 form):
    # D >= (98/225) * unit^2, unit = gcd(h,L)/(h*L) for candidate length L.
    def Dlb(h, Lr):
        import math as _m
        unit = Fraction(_m.gcd(h, Lr), h * Lr)
        return Fraction(98, 225) * unit * unit

    ok(Dlb(101, 100) == Fraction(98, 225 * 100 ** 2 * 101 ** 2),
       "S1 family: Dlb = 98/(225 L^2 (L+1)^2) (exact)")
    ok(Dlb(200, 100) == Fraction(49, 450 * 100 ** 2),
       "doubled family h=2L (gcd=L): Dlb = 49/(450 L^2) (exact)")
    ok(Dlb(1601, 1600) == Fraction(98, 225 * 1600 ** 2 * 1601 ** 2),
       "S_a family: Dlb at L=1600,h=1601 (exact)")
    cB = Fraction(1, 52500)
    # product of the X5(2) lower bound with the explicit Dlb at u=3, S1 family:
    # it is < ((u-2)ln2)/2 and decreasing, so the explicit bound alone does
    # not yield the relative pairwise statement (contrast [A]).
    def prod_s1(Lr):
        return cB * Fraction((Lr + 1) ** 4 * 3, Lr) * Dlb(Lr + 1, Lr)

    ok(prod_s1(100) < Fraction(1, 2) * ln2lo,
       "X5(2)*Dlb at L=100,u=3 is below ((u-2)ln2)/2 (exact bracket)")
    ok(prod_s1(1000) < prod_s1(100),
       "same product decreasing from L=100 to L=1000 (exact)")
    # polynomial N* upper-bound exponent arithmetic at u=3 (blsound Thm 2)
    ok(all(Fraction(36, 10) * Lr >= (2 * Lr + 6) * ln2hi for Lr in (2, 10, 100, 1000)),
       "N*(L+1)<=36L^5 exponent inequality at spots (exact bracket)")
    ok(all(Fraction(160, 37) * Lr >= (4 * Lr + 4) * ln2hi for Lr in (2, 10, 100, 1000)),
       "N*(2L)<=160L^5 exponent inequality at spots (exact bracket)")

    # [C] small read laws: exact q, primitivity, singleton fibre (binary
    # rivals with forced C-count), d_T formula, numeric divergences.
    for Lr in (4, 5, 6):
        T = "A" * (Lr - 1) + "C"
        winsT = ["".join(T[(x + i) % Lr] for i in range(Lr)) for x in range(Lr)]
        good = True
        for yt in itertools.product("ACGT", repeat=Lr):
            y = "".join(yt)
            dmin = min(sum(1 for a, b in zip(w, y) if a != b) for w in winsT)
            formula = (sum(1 for c in y if c != "A") - (1 if "C" in y else 0)
                       + (1 if all(c == "A" for c in y) else 0))
            good = good and (dmin == formula)
        ok(good, f"d_T closed formula by exhaustion, L={Lr} (exact finite)")

    for Lr in range(2, 8):
        T = "A" * (Lr - 1) + "C"
        S1 = "A" * Lr + "C"
        pT, _, _ = q_frac(T, Lr)
        pS, _, _ = q_frac(S1, Lr)
        ok(sum(pT.values()) == 1 and sum(pS.values()) == 1,
           f"S1 pair read laws normalise, L={Lr} (exact)")
        ok(primitive(T) and primitive(S1), f"S1 pair primitive, L={Lr} (exact finite)")
        ok(singleton_fibre_binary(T, Lr, 1) and singleton_fibre_binary(S1, Lr, 1),
           f"S1 pair singleton L-fibre among binary rivals, L={Lr} (exact finite)")
        # exact d-gap vs closed form (1)
        gap = e_of_dT(pS, Lr) - e_of_dT(pT, Lr)
        form = Fraction(14, 15) / (Lr + 1) * (Fraction(59, 60) ** (Lr - 1)
                                              + Fraction(19, 20) ** (Lr - 1) - 1)
        ok(gap == form, f"S1 d-gap formula (1), L={Lr} (exact)")
        KL_ST, KL_TS, D, HS, HT, tv = float_stats(pS, pT)
        ok(D > float(Dlb(Lr + 1, Lr)),
           f"NUMERIC S1: D={D:.4g} > explicit Dlb, L={Lr} (float, corroboration)")
        sgap = -KL_ST - (HS - HT)  # E_S s_T - E_T s_T (identity, NUMERIC)
        ok(KL_ST > 0 and KL_TS > 0 and tv > 0 and sgap < 0,
           f"NUMERIC S1: KLs,TV>0 and score gap E_S s_T-E_T s_T={sgap:.4g}<0, L={Lr}")

    for Lr in (5, 6, 7, 8):
        b = 2
        a = 2 * Lr - 2 - b
        S = "A" * a + "C" + "A" * b + "C"
        T = "A" * (Lr - 1) + "C"
        pS, _, _ = q_frac(S, Lr)
        pT, _, _ = q_frac(T, Lr)
        ok(primitive(S), f"doubled(b=2) primitive, L={Lr} (exact finite)")
        ok(singleton_fibre_binary(S, Lr, 2),
           f"doubled(b=2) singleton L-fibre among binary rivals, L={Lr} (exact finite)")
        gap = e_of_dT(pS, Lr) - e_of_dT(pT, Lr)
        form = (Fraction(Lr - b - 1, 2 * Lr) * Fraction(196, 225)
                * (Fraction(59, 60) ** (Lr - 2) + Fraction(19, 20) ** (Lr - 2)))
        ok(gap == form, f"doubled(b=2) d-gap formula (2), L={Lr} (exact)")
        KL_ST, KL_TS, D, HS, HT, tv = float_stats(pS, pT)
        ok(D > float(Dlb(2 * Lr, Lr)) and KL_ST > 0 and tv > 0,
           f"NUMERIC doubled(b=2): D={D:.4g}>Dlb, KL,TV>0, L={Lr}")

    # score-gap identity spot (NUMERIC): E_S s_g - E_g s_g = -KL(S||g)-(H(S)-H(g))
    Lr = 5
    T = "A" * (Lr - 1) + "C"
    S1 = "A" * Lr + "C"
    pT, _, _ = q_frac(T, Lr)
    pS, _, _ = q_frac(S1, Lr)
    KL_ST, KL_TS, D, HS, HT, tv = float_stats(pS, pT)
    direct = sum(float(pS[y]) * math.log(float(pT[y])) for y in pS) \
        - sum(float(pT[y]) * math.log(float(pT[y])) for y in pT)
    ok(abs(direct - (-KL_ST - (HS - HT))) < 1e-9,
       "NUMERIC score-gap identity -KL-(H(S)-H(g)) at L=5 (float)")

    # [D] exact gap thresholds and needed test-read count (doubled, b=8)
    def bracket1(Lr):
        return Fraction(59, 60) ** (Lr - 1) + Fraction(19, 20) ** (Lr - 1) - 1

    ok(bracket1(23) > 0 and bracket1(24) < 0 and bracket1(100) < 0,
       "S1 d-gap bracket: positive at 23, negative from 24 (exact)")
    ok(Fraction(59, 60) < 1 and Fraction(19, 20) < 1,
       "S1 bracket terms decrease in L (exact)")

    def gap2(Lr, b=8):
        return (Fraction(Lr - b - 1, 2 * Lr) * Fraction(196, 225)
                * (Fraction(59, 60) ** (Lr - 2) + Fraction(19, 20) ** (Lr - 2)))

    for Lr in (100, 200, 400):
        ub = Fraction(392, 225) * Fraction(59, 60) ** (Lr - 2)
        ok(gap2(Lr) <= ub and gap2(Lr) < Fraction(1, 8),
           f"doubled b=8: 0<gap2<=bound<1/8=L/(4h), L={Lr} (exact)")
    # needed m' >= 400L/gap2^2 (tau<=gap/4); with gap2<=ub, needed >= 400L/ub^2.
    Lr = 2000
    ub = Fraction(392, 225) * Fraction(59, 60) ** (Lr - 2)
    need_lb = Fraction(400 * Lr, 1) / (ub * ub)
    ok(need_lb > 160 * 10 ** 8 * Lr ** 5,
       "doubled b=8: needed-m' lower formula exceeds 160*C0*L^5 at C0=1e8, L=2000 (exact)")

    # [E] doubled-family marginal equalities (exact counts)
    def kmer_law(S, k):
        h = len(S)
        c = Counter("".join(S[(x + i) % h] for i in range(k)) for x in range(h))
        return {w: Fraction(v, h) for w, v in c.items()}

    def pairCC(S, d):
        h = len(S)
        return Fraction(sum(1 for x in range(h)
                            if S[x] == "C" and S[(x + d) % h] == "C"), h)

    for (Lr, b) in ((25, 8), (40, 12)):
        a = 2 * Lr - 2 - b
        S = "A" * a + "C" + "A" * b + "C"
        T = "A" * (Lr - 1) + "C"
        ok(all(kmer_law(S, k) == kmer_law(T, k) for k in range(1, b + 2)),
           f"doubled: k-mer laws equal for k<=b+1={b+1}, L={Lr} (exact counts)")
        diffs = [d for d in range(1, Lr) if pairCC(S, d) != pairCC(T, d)]
        ok(diffs == [b + 1],
           f"doubled: pair (C,C) lags differ only at d=b+1={b+1}, L={Lr} (exact counts)")
    # span<=8 patterns of size<=3 at L=25,b=8
    Lr, b = 25, 8
    S = "A" * (2 * Lr - 2 - b) + "C" + "A" * b + "C"
    T = "A" * (Lr - 1) + "C"

    def pat_freq(W, pat):
        h = len(W)
        return Fraction(sum(1 for x in range(h)
                            if all(W[(x + off) % h] == ch for off, ch in pat)), h)

    npat = 0
    alleq = True
    for r in (1, 2, 3):
        for offs in itertools.combinations(range(b + 1), r):
            for letters in itertools.product("ACGT", repeat=r):
                pat = tuple(zip(offs, letters))
                npat += 1
                alleq = alleq and (pat_freq(S, pat) == pat_freq(T, pat))
    ok(alleq and npat > 5000,
       f"doubled: all {npat} span<=8 size<=3 pattern laws equal (exact counts)")

    # [F] S_a family at L=1600 (population spectrum/pair equalities, exact)
    Lr, h = 1600, 1601
    lam = Fraction(Lr, h)

    def cyc_counts(W, k):
        hh = len(W)
        return Counter("".join(W[(x + i) % hh] for i in range(k)) for x in range(hh))

    def occ_once(W):
        # occurrences of W in W+W (overlapping, start<h): primitive iff only 0
        WW = W + W
        out, i = [], WW.find(W)
        while 0 <= i < h:
            out.append(i)
            i = WW.find(W, i + 1)
        return out

    margins_all = []
    for a in range(200, 224):
        S = "A" * a + "C" * 975 + "A" * (423 - a) + "G" * 203
        g = "A" * a + "C" * 974 + "A" * (423 - a) + "G" * 203
        cnt = cyc_counts(S, 9)
        assert cnt["A" * 9] == 407 and cnt["C" * 9] == 967 and cnt["G" * 9] == 195
        assert len(cnt) == 35 and sorted(cnt.values())[0] == 1
        assert sum(1 for v in cnt.values() if v == 1) == 32
        rounded = {w: round_half_up(lam * c) for w, c in cnt.items()}
        SA = rounded["A" * 9] + 16
        m2 = rounded["C" * 9] + 8
        m4 = rounded["G" * 9] + 8
        assert (SA, m2, m4) == (423, 974, 203)
        cntg = cyc_counts(g, 9)
        assert cntg == rounded
        # population pair vector at grid lags, e=1 mixture formula (2.4)
        def Q(W, d, aa, bb):
            hh = len(W)
            return sum(1 for x in range(hh) if W[x] == aa and W[(x + d) % hh] == bb)

        vecS, vecG = [], []
        for j in range(1, 14):
            xj = 100 * j
            d = m4 + xj
            val = Fraction((Lr - d) * Q(S, d, "G", "C") + d * Q(S, d + 1, "G", "C"), h)
            vecS.append(round_half_up(val))
            vecG.append(Q(g, d, "G", "C"))
        assert vecS == vecG
        matches = []
        for s in range(200, 224):
            V = [max(0, min(xj + m4, s + m2) - max(xj, s)) for xj in
                 (100 * j for j in range(1, 14))]
            if V == vecS:
                matches.append(s)
        assert matches == [a], (a, matches)
        if a == 221:
            margins_all = [dist_to_half_int(lam * c) for c in cnt.values()]
            pairvals = []
            for j in range(1, 14):
                d = m4 + 100 * j
                pairvals.append(Fraction((Lr - d) * Q(S, d, "G", "C")
                                         + d * Q(S, d + 1, "G", "C"), h))
            pairmargins = [dist_to_half_int(v) for v in pairvals]
            ok(len(S) == 1601 and occ_once(S) == [0],
               "S_221: length 1601 and primitive (exact finite)")
            ok(min(margins_all) > Fraction(1, 10),
               f"S_221 spectrum margin min={min(margins_all)} > 1/10 (exact)")
            ok(min(pairmargins) > Fraction(1, 4),
               f"S_221 pair margin min={float(min(pairmargins)):.4f} > 1/4 (exact)")
            ok(vecS == [82, 182, 203, 203, 203, 203, 203, 203, 203, 195, 95, 0, 0],
               "S_221 rounded pair vector as in note (exact)")
    ok(True, "S_a family a=200..223: spectrum parse (423,974,203), "
             "candidate spectrum and grid pair vector match, unique split s=a (exact)")

    for a in (200, 221, 223):
        S = "A" * a + "C" * 975 + "A" * (423 - a) + "G" * 203
        verts = {"".join(S[(x + i) % h] for i in range(h - 1)) for x in range(h)}
        wins = {"".join(S[(x + i) % h] for i in range(Lr)) for x in range(h)}
        ok(len(verts) == h and len(wins) == h,
           f"S_{a}: all (L-1)-mers and L-windows distinct (exact finite)")

    # scaled blocks witness at h=1632 parses but pair vector matches no split
    Sw = "A" * 408 + "C" * 408 + "A" * 408 + "G" * 408
    lamw = Fraction(1600, 1632)
    cntw = cyc_counts(Sw, 9)
    rw = {w: round_half_up(lamw * c) for w, c in cntw.items()}
    ok((rw["A" * 9] + 16, rw["C" * 9] + 8, rw["G" * 9] + 8) == (800, 400, 400),
       "scaled witness h=1632 parses to (800,400,400) (exact)")
    # A^L C at L=1600: no C^9/G^9 support, parse fails
    cntAL = cyc_counts("A" * 1600 + "C", 9)
    ok("C" * 9 not in cntAL and "G" * 9 not in cntAL,
       "A^L C at L=1600: spectrum parse fails (no C^9/G^9) (exact)")

    # [G] score-gap witness (composition3 pair, read length 3) NUMERIC + exact law
    Sw3 = "A" * 198 + "C"
    Gw3 = "A" * 199 + "C"
    pS3, _, _ = q_frac(Sw3, 3)
    pG3, _, _ = q_frac(Gw3, 3)
    ok(sum(pS3.values()) == 1 and sum(pG3.values()) == 1,
       "score witness laws normalise at read length 3 (exact)")
    KL3, _, D3, HS3, HG3, tv3 = float_stats(pS3, pG3)
    gap3 = (-KL3 - (HS3 - HG3))  # E_S s_g - E_g s_g
    ok(KL3 < 1e-6 and 0 < -gap3 < Fraction(1, 8),
       f"NUMERIC score witness: KL={KL3:.3g}<1e-6, |score gap|={abs(gap3):.3g}<1/8 "
       "(float; exact law above)")
    # compchk L=2 score blindness (candidate length 4 vs read length 2; scope caveat)
    g4 = "AACC"
    S2 = "AC"
    wins4 = ["".join(g4[(x + i) % 4] for i in range(2)) for x in range(4)]

    def group_T(Sx):
        px, _, _ = q_frac(Sx, 2)
        grp = {}
        for y, v in px.items():
            tval = sum(pow57(sum(1 for a2, b2 in zip(w, y) if a2 == b2)) for w in wins4)
            grp[tval] = grp.get(tval, Fraction(0)) + v
        return grp

    ok(group_T(g4) == group_T(S2),
       "score blindness at L=2 (g=0011,S=01): T_g law identical (exact; "
       "candidate-length!=read-length scope)")

    # [H] composite union cost arithmetic (method cost, not impossibility)
    for B in (10, 100, 1600):
        Mbound = sum(4 ** hh for hh in range(B + 1))
        ok(3 * Mbound <= 4 ** (B + 1),
           f"rivals sum_{{h<=B}}4^h <= (4/3)4^B at B={B} (exact)")
    # ceil(log2 M) for M=sum 4^h is >=2B-1 for B>=2 (exact bit_length)
    ok(all((sum(4 ** hh for hh in range(B + 1)) - 1).bit_length() >= 2 * B - 1
           for B in range(2, 60)),
       "ceil(log2 M_B) >= 2B-1 for B=2..59 (exact)")

    # [I] WinSep failure for T=A^(L-1)C
    for Lr in (10, 24, 100):
        T = "A" * (Lr - 1) + "C"
        wins = ["".join(T[(x + i) % Lr] for i in range(Lr)) for x in range(Lr)]
        mind = min(sum(1 for a2, b2 in zip(wins[i], wins[j]) if a2 != b2)
                   for i in range(Lr) for j in range(i + 1, Lr))
        ok(mind == 2 and 5 * mind < 2 * Lr - 5,
           f"T min window distance 2 < 2L/5-1, L={Lr} (exact finite)")

    # [J] Bcap vacuity / work-cap arithmetic for J=L
    def Bcap(n, Lr, u):
        best = Lr
        b = Lr
        while 1000 * (b + 1) ** 4 * u <= n * Lr:
            b += 1
            best = b
            if b > n + Lr + 2:
                break
        return best

    ok(all(Bcap(n, Lr, u) >= Lr for n in (1, 50, 5000) for Lr in (2, 10, 400)
           for u in (3, 10)),
       "Bcap(n,L,u) >= L always, so J=L passes the cap vacuously (exact)")
    ok(all((m * Lr <= n) == (m <= n // Lr) for n in range(1, 500)
           for Lr in (2, 7, 100) for m in (0, 1, 3, 70)),
       "brute-force d_g work cap m'.J.L<=nL with J=L iff m'<=n/L (exact)")

    print(f"OK: {CHECKS} full-read-pairwise-guard checks passed")


if __name__ == "__main__":
    main()
