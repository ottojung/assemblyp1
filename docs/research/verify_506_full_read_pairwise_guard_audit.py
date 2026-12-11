#!/usr/bin/env python3
"""Independent finite verifier for the audit of
full-read-pairwise-guard-506.md (#506, session 49).

Written by the auditor from the definitions; imports nothing from the
audited verifier or any branch verifier.  Standard library only.
Exact integer/Fraction arithmetic everywhere except lines labelled
NUMERIC (floats, corroboration only).

Run:  python3 docs/research/verify_506_full_read_pairwise_guard_audit.py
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
    """Rigorous bracket for ln 2 = 2 atanh(1/3), positive terms."""
    z = Fraction(1, 3)
    s = Fraction(0)
    for k in range(m + 1):
        s += z ** (2 * k + 1) / (2 * k + 1)
    lo = 2 * s
    tail = z ** (2 * m + 3) / ((2 * m + 3) * (1 - z * z))
    return lo, lo + 2 * tail


def floor_frac(x):
    return x.numerator // x.denominator


def round_half_up(x):
    assert (2 * x).denominator != 1 or (2 * x).numerator % 2 == 0, "half-integer"
    return floor_frac(x + Fraction(1, 2))


def dist_to_half(x):
    return abs(x - (floor_frac(x) + Fraction(1, 2)))


# ------------------------------------------------------------- read laws
def rotations(W):
    h = len(W)
    return {"".join(W[(x + i) % h] for i in range(h)) for x in range(h)}


def primitive(W):
    return len(rotations(W)) == len(W)


def windows(W, k):
    h = len(W)
    return ["".join(W[(x + i) % h] for i in range(k)) for x in range(h)]


def read_law(S, Lr):
    """Exact q_S on all 4^Lr reads: q(y) = sum_w 57^{matches}/(h 60^Lr)."""
    wins = windows(S, Lr)
    h = len(S)
    out = {}
    for yt in itertools.product("ACGT", repeat=Lr):
        y = "".join(yt)
        tot = 0
        for w in wins:
            tot += 57 ** sum(1 for a, b in zip(w, y) if a == b)
        out[y] = Fraction(tot, h * 60 ** Lr)
    return out


def dT(y, T):
    return min(sum(1 for a, b in zip(w, y) if a != b)
               for w in windows(T, len(T)))


# ------------------------------------------------------------- helpers
def cyc_counts(W, k):
    h = len(W)
    return Counter("".join(W[(x + i) % h] for i in range(k))
                   for x in range(h))


def Q(W, d, aa, bb):
    h = len(W)
    return sum(1 for x in range(h) if W[x] == aa and W[(x + d) % h] == bb)


def main():
    ln2lo, ln2hi = ln2_bracket()
    ok(Fraction(693147, 1000000) < ln2lo < ln2hi < Fraction(693149, 1000000),
       "ln2 bracket inside (0.693147,0.693149) (exact)")

    # [A] transfer constants: direction and size
    ok(all(3 * (u - 2) >= u for u in range(3, 2001)),
       "6N* sufficiency needs 3(u-2)>=u, all u=3..2000 (exact)")
    ok(all(1 - (1 - Fraction(2, 2 ** u)) ** 2
           == Fraction(4, 2 ** u) * (1 - Fraction(1, 2 ** u))
           for u in range(3, 301)),
       "necessity chain 1-(1-2^{1-u})^2 = 2^{2-u}(1-2^-u) (exact)")
    ok(all(Fraction(4, 2 ** u) * (1 - Fraction(1, 2 ** u)) <= Fraction(4, 2 ** u)
           for u in range(3, 301)),
       "2^{2-u}(1-2^-u) <= 2^{2-u}, so 2nD >= (u-2)ln2 (exact)")
    # sharp threshold of the 6N* argument (NUMERIC): T(u)=u ln2/[(u-2)ln2-ln(1-2^-u)]*2
    ts = []
    for u in range(3, 60):
        d = ((u - 2) * math.log(2) - math.log(1 - 2.0 ** -u)) / 2
        ts.append(u * math.log(2) / d)
    ok(abs(max(ts) - ts[0]) < 1e-12 and 5.0 < ts[0] < 5.1,
       f"NUMERIC sharp C0 threshold max at u=3, value {ts[0]:.4f}; C0=6 is the minimal integer")

    # [B] nearest-window gap formulas, independent enumeration
    for Lr in range(2, 7):
        T = "A" * (Lr - 1) + "C"
        S1 = "A" * Lr + "C"
        pT, pS = read_law(T, Lr), read_law(S1, Lr)
        ET = sum(pT[y] * dT(y, T) for y in pT)
        ES = sum(pS[y] * dT(y, T) for y in pS)
        form = Fraction(14, 15) / (Lr + 1) * (
            Fraction(59, 60) ** (Lr - 1) + Fraction(19, 20) ** (Lr - 1) - 1)
        ok(ES - ET == form,
           f"family-1 d-gap formula, L={Lr} (exact enumeration)")
    for Lr in (5, 6, 7):
        b = 3
        S = "A" * (2 * Lr - 2 - b) + "C" + "A" * b + "C"
        T = "A" * (Lr - 1) + "C"
        ok(primitive(S), f"doubled b=3 primitive, L={Lr} (exact finite)")
        pT, pS = read_law(T, Lr), read_law(S, Lr)
        ET = sum(pT[y] * dT(y, T) for y in pT)
        ES = sum(pS[y] * dT(y, T) for y in pS)
        form = (Fraction(Lr - b - 1, 2 * Lr) * Fraction(196, 225)
                * (Fraction(59, 60) ** (Lr - 2) + Fraction(19, 20) ** (Lr - 2)))
        ok(ES - ET == form,
           f"doubled b=3 d-gap formula, L={Lr} (exact enumeration)")

    def bracket1(Lr):
        return Fraction(59, 60) ** (Lr - 1) + Fraction(19, 20) ** (Lr - 1) - 1

    ok(bracket1(23) > 0 > bracket1(24),
       "family-1 sign threshold exactly L=24 (23 positive, 24 negative; exact)")
    ok(all(bracket1(Lr + 1) < bracket1(Lr) for Lr in range(2, 200)),
       "family-1 bracket strictly decreasing (exact, 2..200)")

    def gap2(Lr, b=8):
        return (Fraction(Lr - b - 1, 2 * Lr) * Fraction(196, 225)
                * (Fraction(59, 60) ** (Lr - 2) + Fraction(19, 20) ** (Lr - 2)))

    for Lr in (100, 200, 300):
        ub = Fraction(392, 225) * Fraction(59, 60) ** (Lr - 2)
        ok(0 < gap2(Lr) <= ub and gap2(Lr) < Fraction(1, 8),
           f"doubled b=8: 0<gap<={ub.numerator}/{ub.denominator}<1/8, L={Lr} (exact)")
    Lr = 1500
    ub = Fraction(392, 225) * Fraction(59, 60) ** (Lr - 2)
    need = Fraction(400 * Lr, 1) / (ub * ub)
    ok(need > 160 * 10 ** 6 * Lr ** 5,
       "doubled b=8: needed m' > 160 C0 L^5 at C0=1e6, L=1500 (exact)")

    # [C] local marginal equality at fresh (L,b), normalized frequencies
    for (Lr, b) in ((22, 8), (30, 9)):
        S = "A" * (2 * Lr - 2 - b) + "C" + "A" * b + "C"
        T = "A" * (Lr - 1) + "C"
        ok(all({w: Fraction(v, len(S)) for w, v in cyc_counts(S, k).items()}
               == {w: Fraction(v, len(T)) for w, v in cyc_counts(T, k).items()}
               for k in range(1, b + 2)),
           f"marginals: k-mer laws equal for k<={b + 1}, L={Lr}, b={b} (exact counts)")
        diffs = [d for d in range(1, Lr)
                 if Fraction(Q(S, d, "C", "C"), len(S))
                 != Fraction(Q(T, d, "C", "C"), len(T))]
        ok(diffs == [b + 1],
           f"marginals: pair (C,C) differs only at d={b + 1}, L={Lr} (exact)")
        npat = 0
        alleq = True
        for r in (1, 2, 3):
            for offs in itertools.combinations(range(b + 1), r):
                for letters in itertools.product("ACGT", repeat=r):
                    pat = tuple(zip(offs, letters))
                    npat += 1
                    fS = Fraction(sum(1 for x in range(len(S))
                                      if all(S[(x + o) % len(S)] == c for o, c in pat)), len(S))
                    fT = Fraction(sum(1 for x in range(len(T))
                                      if all(T[(x + o) % len(T)] == c for o, c in pat)), len(T))
                    alleq = alleq and fS == fT
        ok(alleq and npat > 1000,
           f"marginals: all {npat} span<={b} patterns of size<=3 equal, L={Lr} (exact counts)")

    # [D] pair-mixture identity (2.4) on small words: the inverse-channel pair
    # estimate M(G|a)M(C|b) is unbiased for the clean pair count, and its read
    # mean equals the mixture formula.  (The raw noisy count is not.)
    def M(letter, seen):
        return Fraction(59, 56) if seen == letter else Fraction(-1, 56)

    for (S, Lr, d) in (("AACAG", 4, 2), ("ACGTAC", 5, 2), ("ACGTA", 4, 3)):
        h = len(S)
        p = read_law(S, Lr)
        direct = Fraction(0)
        for y, v in p.items():
            c = sum(M("G", y[x]) * M("C", y[(x + d) % Lr]) for x in range(Lr))
            direct += v * c
        e = h - Lr
        form = Fraction((Lr - d) * Q(S, d, "G", "C") + d * Q(S, d + e, "G", "C"), h)
        ok(direct == form,
           f"inverse-channel pair mean = mixture formula (2.4), h={h}, L={Lr}, d={d} (exact)")

    # [E] S_a family at a fresh member a=210
    Lr, h = 1600, 1601
    a = 210
    S = "A" * a + "C" * 975 + "A" * (423 - a) + "G" * 203
    g = "A" * a + "C" * 974 + "A" * (423 - a) + "G" * 203
    ok(len(S) == h and primitive(S), "S_210: length 1601 and primitive (exact finite)")
    cnt = cyc_counts(S, 9)
    ok(cnt["A" * 9] == 407 and cnt["C" * 9] == 967 and cnt["G" * 9] == 195
       and len(cnt) == 35 and sum(1 for v in cnt.values() if v == 1) == 32,
       "S_210: 9-mer spectrum (407,967,195) plus 32 unit boundary windows (exact)")
    lam = Fraction(Lr, h)
    rounded_lam = {w: round_half_up(lam * c) for w, c in cnt.items()}
    parse_lam = (rounded_lam["A" * 9] + 16, rounded_lam["C" * 9] + 8,
                 rounded_lam["G" * 9] + 8)
    margins_lam = [dist_to_half(lam * c) for c in cnt.values()]
    ok(parse_lam == (423, 974, 203) and min(margins_lam) == Fraction(333, 3202),
       "S_210: lambda-model parse (423,974,203), min margin 333/3202>1/10 (exact; not the branch population)")

    # branch's cyclic estimator population (audit repair): (L-8) unwrapped + 8 wrapped
    def cyclic_mean(Sx, w):
        hh, k = len(Sx), len(w)
        # for each unwrapped offset x the start average of the indicator is c_w/h
        tot = (Lr - k + 1) * cyc_counts(Sx, k)[w]
        for R in range(hh):
            for j in range(1, k):
                if all(Sx[(R + (Lr - j + i) % Lr) % hh] == w[i] for i in range(k)):
                    tot += 1
        return Fraction(tot, hh)

    cyc = {w: cyclic_mean(S, w) for w in cnt}
    rounded_cyc = {w: round_half_up(v) for w, v in cyc.items()}
    parse_cyc = (rounded_cyc["A" * 9] + 16, rounded_cyc["C" * 9] + 8,
                 rounded_cyc["G" * 9] + 8)
    margins_cyc = [dist_to_half(v) for v in cyc.values()]
    ok(parse_cyc == (423, 974, 203) and min(margins_cyc) == Fraction(349, 3202),
       "S_210: cyclic-estimator parse also (423,974,203), min margin 349/3202>1/10 (exact)")
    ok(all(rounded_cyc[w] == rounded_lam[w] for w in cnt),
       "S_210: the two population models round identically (exact)")

    m2, m4 = 974, 203
    lags = [0] + [100 * j for j in range(1, 14)]
    vecS, vecG, margins_pair = [], [], []
    for xj in lags:
        d = m4 + xj
        val = Fraction((Lr - d) * Q(S, d, "G", "C") + d * Q(S, d + 1, "G", "C"), h)
        vecS.append(round_half_up(val))
        margins_pair.append(dist_to_half(val))
        vecG.append(Q(g, d, "G", "C"))
    ok(vecS == vecG, "S_210: rounded population pair vector = candidate g_a exact vector, x=0..1300 (exact)")
    ok(min(margins_pair) > Fraction(1, 4),
       f"S_210: every pair population value > 1/4 from a half-integer (min {float(min(margins_pair)):.4f}) (exact)")
    matches = []
    for s in range(200, 224):
        V = [max(0, min(xj + m4, s + m2) - max(xj, s)) for xj in lags]
        if V == vecS:
            matches.append(s)
    ok(matches == [a], "S_210: split search matches uniquely at s=a (exact)")
    ok(cyc_counts(g, 9) == rounded_cyc,
       "S_210: candidate spectrum equals rounded cyclic population (exact)")

    # [F] rival count and caps
    for B in (2, 10, 100, 1600):
        M = sum(4 ** hh for hh in range(2, B + 1))
        ok(4 ** B <= M <= Fraction(4, 3) * 4 ** B,
           f"rivals over lengths 2..B: 4^B <= M <= (4/3)4^B at B={B} (exact)")
        ok((M - 1).bit_length() >= 2 * B - 1,
           f"word count ceil(log2 M) >= 2B-1 at B={B} (exact)")
        # rotation classes: at least M/B words, so the exponent loses log2 B
        Mc = M // B
        ok((Mc).bit_length() >= 2 * B - B.bit_length() - 1,
           f"class count loses at most ceil(log2 B): ceil(log2(M/B)) >= 2B-ceil(log2 B)-1 at B={B} (exact)")
    ok(Fraction(10 ** 8, 52500 * 1000) == Fraction(40, 21),
       "Bcap promise arithmetic: C0*c_B/1000 = 40/21 >= 1 (exact, audit repair)")

    def Bcap(n, Lr, u):
        best, b = Lr, Lr
        while 1000 * (b + 1) ** 4 * u <= n * Lr:
            b += 1
            best = b
            if b > n + Lr + 2:
                break
        return best

    ok(all(Bcap(n, Lr, u) >= Lr for n in (1, 7, 1000) for Lr in (2, 9, 400)
           for u in (3, 50)),
       "Bcap(n,L,u) >= L always, so J=L passes the cap vacuously (exact)")
    ok(all((m * Lr <= n) == (m <= n // Lr) for n in range(1, 300)
           for Lr in (2, 5, 77) for m in (0, 1, 4, 50)),
       "brute-force d_g cap m'JL<=nL at J=L iff m'<=n/L (exact)")

    # [G] Lemma 4.1 (mean-gap sufficiency) constant audit
    # display t = sqrt(8(u+3)/m'), m' <= n/(2(u+1)), gamma^2 >= u/N*, n >= C0 N*
    # => gamma >= 4t needs C0 >= 256(u+3)(u+1)/u.
    needs = {u: Fraction(256 * (u + 3) * (u + 1), u) for u in range(3, 101)}
    ok(all(needs[u] > 256 * u for u in needs),
       "displayed t: required C0 = 256(u+3)(u+1)/u > 256u for every u (exact)")
    ok(all(needs[u + 1] > needs[u] for u in range(3, 100)),
       "displayed t: the required C0 is strictly increasing in u, hence unbounded (exact)")
    for C0 in (10, 1000, 10000):
        bad = [u for u in needs if needs[u] > C0]
        ok(bad,
           f"displayed t: C0={C0} fails at u={min(bad)} (exact)")
    # repaired t = sqrt(C/m') with C=2: C0 >= 64C = 128, per-block error 2e^-4 < 1/20.
    ok(20000 * 20 < (27 ** 4), "2e^{-4}<1/20 via e>(27/10) (exact integer comparison)")
    ok(Fraction(128, 1) >= Fraction(64 * 2, 1),
       "repaired t=sqrt(2/m'): C0=128 suffices (gamma^2 m' >= C0/4 = 32 = 16C) (exact)")
    ok(Fraction(19, 100) <= Fraction(1, 4),
       "majority: 4p(1-p)=19/100<=1/4 at p=1/20, so D(1/2||1/20)>=ln2 (exact)")

    # [H] the explicit-D display in the S_a pairwise paragraph
    cB = Fraction(1, 52500)
    Dlb = Fraction(98, 225) * Fraction(1, 1600 ** 2 * 1601 ** 2)
    prod = cB * Fraction(1601 ** 4, 1600) * 3 * Dlb
    ok(prod < Fraction(1, 2) * ln2lo,
       "S_a explicit bounds: X5(2)*Dlb at u=3 is far below ((u-2)ln2)/2 (exact ln2 bracket)")
    ok(prod < Fraction(1, 10 ** 6),
       f"S_a explicit product < 1e-6 ({float(prod):.3g}); the display alone does not give 6N* separation")

    # [I] score witnesses (NUMERIC floats; exact laws above them)
    pS2, pG2 = read_law("AC", 2), read_law("AACC", 2)
    kl2 = sum(float(v) * (math.log(float(v)) - math.log(float(pG2[y])))
              for y, v in pS2.items())
    ok(abs(kl2 - 0.5094) < 1e-3,
       f"NUMERIC L=2 score witness: KL(S||g)={kl2:.4f} ~ 0.5094 while the T_g law is identical (float)")
    pS3, pG3 = read_law("A" * 198 + "C", 3), read_law("A" * 199 + "C", 3)
    kl3 = sum(float(v) * (math.log(float(v)) - math.log(float(pG3[y])))
              for y, v in pS3.items())
    HS3 = -sum(float(v) * math.log(float(v)) for v in pS3.values())
    HG3 = -sum(float(v) * math.log(float(v)) for v in pG3.values())
    gap3 = -kl3 - (HS3 - HG3)
    ok(kl3 < 1e-6 and 0 < -gap3 < Fraction(1, 8),
       f"NUMERIC read-length-3 score witness: KL={kl3:.3g}<1e-6, |score gap|={abs(gap3):.3g}<1/8 (float)")

    print(f"OK: {CHECKS} pairwise-guard audit checks passed")


if __name__ == "__main__":
    main()
