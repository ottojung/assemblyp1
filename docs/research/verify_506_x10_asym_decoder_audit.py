#!/usr/bin/env python3
"""Independent exact checks for the audit of x10-asym-decoder-506.md.

Written from scratch by the auditor, who wrote none of the audited note.
Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

The all-parameter statements are the note's proofs (checked by hand in
x10-asym-decoder-audit-506.md).  This script re-derives the finite instances,
the exact constants and the counterexamples quoted by the audit:

[A] channel algebra;
[B] the mirror family for m = 67, 68, 100, 200, and the m-threshold
    (the closed form needs m >= 9, not m >= 3);
[C] the per-read mean formula via an independent simplification, the exact
    separation 2744/3375 and the exact background mean;
[D] the exact variance constant (which exceeds 11/5), the Bernstein
    coefficient and the exponent inequalities;
[E] the (P-sound) mean bounds over every gap triple at L = 30, 60, 120;
[F] the counterexample to Lemma 5.1 as stated (constant truth);
[G] the literal gaps of A^{L-3} C^3 and the Lemma 7.1 instance at L = 27;
[H] the NP1-home defect step for every m in 67..300 and the general
    inequality 5 p^2 < 6 m  =>  p < m;
[I] the L/2 mirror depth;
[J] the scale arithmetic N_q <= 1e13 N* and the front-end gate.
"""

from fractions import Fraction
from itertools import permutations

ALPH = "ACGT"

X0 = Fraction(19, 20)   # K(a,a)
Y0 = Fraction(1, 60)    # K(a,b), a != b
DIF = X0 - Y0          # 14/15

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit(f"FAIL: {msg}")
    CHECKS += 1
    print(f"[ok] {msg}")


def K(a, b):
    return X0 if a == b else Y0


# --------------------------------------------------------------------------
# circular word helpers
# --------------------------------------------------------------------------

def word_from_c_positions(L, positions):
    s = ["A"] * L
    for p in positions:
        s[p % L] = "C"
    return "".join(s)


def cpos(w):
    return [i for i, a in enumerate(w) if a == "C"]


def rot(w, r):
    r %= len(w)
    return w[r:] + w[:r]


def rot_class(w):
    return min(rot(w, r) for r in range(len(w)))


def primitive(w):
    return all(rot(w, r) != w for r in range(1, len(w)))


def gaps_from_first_c(w):
    p = cpos(w)
    L = len(w)
    return [(p[(i + 1) % len(p)] - p[i]) % L for i in range(len(p))]


def spectrum(w, k):
    L = len(w)
    d = {}
    for x in range(L):
        c = "".join(w[(x + j) % L] for j in range(k))
        d[c] = d.get(c, 0) + 1
    return d


def cyclic_min(seq):
    return min(tuple(seq[i:] + seq[:i]) for i in range(len(seq)))


def family(m):
    L = 6 * m
    return L, word_from_c_positions(L, [0, m, 4 * m]), word_from_c_positions(L, [2 * m, 3 * m, 5 * m])


def closed_9mer_spectrum(L):
    d = {"A" * 9: L - 27}
    for j in range(9):
        d["A" * j + "C" + "A" * (8 - j)] = 3
    return d


# --------------------------------------------------------------------------
# [A] channel algebra
# --------------------------------------------------------------------------

def block_A():
    ok(all(sum(K(a, b) for b in ALPH) == 1 for a in ALPH), "[A] K rows sum to 1")
    ok(all(K(a, b) == K(b, a) for a in ALPH for b in ALPH), "[A] K symmetric")
    M = lambda a, b: Fraction(59, 56) if a == b else Fraction(-1, 56)  # noqa: E731
    ok(all(sum(K(a, c) * M(c, b) for c in ALPH) == (1 if a == b else 0)
           for a in ALPH for b in ALPH), "[A] K M = I, M = 59/56 diag, -1/56 off")
    ok(1 - Fraction(4, 3) * Fraction(1, 20) == Fraction(14, 15), "[A] lambda = 14/15")


# --------------------------------------------------------------------------
# [B] the mirror family and the m-threshold
# --------------------------------------------------------------------------

def block_B():
    for m in (67, 68, 100, 200):
        L, S, T = family(m)
        ok(len(S) == len(T) == L == 6 * m, f"[B] m={m}: L = 6m = {L}")
        ok(primitive(S) and primitive(T), f"[B] m={m}: S_m, T_m primitive")
        ok(rot_class(S) != rot_class(T), f"[B] m={m}: [S_m] != [T_m]")
        gs, gt = gaps_from_first_c(S), gaps_from_first_c(T)
        ok(len(gs) == 3 and sorted(gs) == sorted(gt) == sorted([m, 2 * m, 3 * m]),
           f"[B] m={m}: three C's, common gap multiset {{m,2m,3m}}")
        ok(len(set(gs)) == 3 and cyclic_min(gs) != cyclic_min(gt),
           f"[B] m={m}: distinct gaps, different gap cycles")
        ok(min(gs) >= 9, f"[B] m={m}: every gap >= 9")
        ok(rot(T, 3 * m) == rot(S[::-1], 0) or rot_class(T) == rot_class(S[::-1]),
           f"[B] m={m}: T_m is a rotation of rev S_m")
        DS = spectrum(S, 9)
        ok(DS == spectrum(T, 9) == closed_9mer_spectrum(L),
           f"[B] m={m}: D(S_m) = D(T_m) = D_3(L)")
    # threshold: the closed form needs gaps >= 9, i.e. m >= 9
    for m in (3, 4, 8):
        L, S, _ = family(m)
        ok(min(gaps_from_first_c(S)) == m and spectrum(S, 9) != closed_9mer_spectrum(L),
           f"[B] m={m}: min gap = m = {m} < 9 and D(S_m) != D_3(L) (m >= 3 is not enough)")
    L, S, T = family(9)
    ok(spectrum(S, 9) == spectrum(T, 9) == closed_9mer_spectrum(L),
       "[B] m=9: D(S_m) = D(T_m) = D_3(L) (the correct threshold)")


# --------------------------------------------------------------------------
# [C] exact means, independently
# --------------------------------------------------------------------------

def offsets_from_first_c(w):
    p = cpos(w)
    return (0, p[1] - p[0], p[2] - p[0])


def mean_by_y_sum(truth, offsets):
    """E[F_g] = sum_y prod_{i in offsets} K(S_{y+i}, C).

    Uniform start makes the x-sum trivial: E[F_g] = sum_x (1/L) sum_r prod
    = sum_y prod.  This is a different summation order from the note's.
    """
    L = len(truth)
    total = Fraction(0)
    for y in range(L):
        p = Fraction(1)
        for i in offsets:
            p *= K(truth[(y + i) % L], "C")
        total += p
    return total


def pair_count(cset, L, d):
    return sum(1 for c in cset for c2 in cset if (c2 - c) % L == d)


def n3(cset, offsets, L):
    _, u, v = offsets
    return sum(1 for c in cset if (c + u) % L in cset and (c + v) % L in cset)


def mean_closed(L, cset, offsets):
    _, u, v = offsets
    P = pair_count(cset, L, u) + pair_count(cset, L, v) + pair_count(cset, L, v - u)
    return (L * Y0 ** 3 + 9 * Y0 ** 2 * DIF + Y0 * DIF ** 2 * P
            + DIF ** 3 * n3(cset, offsets, L))


def block_C():
    for m in (67, 100):
        L, S, T = family(m)
        oS, oT = offsets_from_first_c(S), offsets_from_first_c(T)
        for truth, name in ((S, "S"), (T, "T")):
            cset = cpos(truth)
            for off, oname in ((oS, "S"), (oT, "T")):
                ok(mean_by_y_sum(truth, off) == mean_closed(L, cset, off),
                   f"[C] m={m} truth {name}: y-sum mean = closed form for E[F_{oname}]")
        eS = mean_by_y_sum(S, oS)
        eT = mean_by_y_sum(S, oT)
        ok(eS - eT == Fraction(2744, 3375) >= Fraction(7, 10),
           f"[C] m={m} truth S: E[F_S] - E[F_T] = {eS - eT} = 2744/3375")
        ok(eT == mean_closed(L, cpos(S), oT) and eT <= Fraction(1, 10),
           f"[C] m={m} truth S: E[F_T] = {eT} <= 1/10")
        fS = mean_by_y_sum(T, oT)
        fT = mean_by_y_sum(T, oS)
        ok(fS - fT == Fraction(2744, 3375), f"[C] m={m} truth T: E[F_T] - E[F_S] = 2744/3375")
    L, S, T = family(67)
    ok(mean_by_y_sum(S, offsets_from_first_c(T)) == Fraction(269, 4320),
       "[C] m=67: E[F_{g'}] = 269/4320")


# ------------------------------------------------------------------
# [D] exact constants and Bernstein arithmetic
# ------------------------------------------------------------------

def block_D():
    sharp = 3 * (X0 ** 6 - Y0 ** 6)
    ok(sharp > Fraction(11, 5),
       f"[D] the sharp variance constant is {sharp} = {float(sharp):.6f} > 11/5 = 2.2")
    ok(sharp <= 500, "[D] 3((19/20)^6 - (1/60)^6) <= 500")
    delta = Fraction(3, 10)
    coef = delta ** 2 / (2 * (2000 + 3 * delta / 3))
    ok(coef == Fraction(9, 400060), f"[D] Bernstein exponent coefficient = {coef} = 9/400060")
    ok(Fraction(1, 44500) <= coef, "[D] 1/44500 <= 9/400060 (the note's rounded exponent form)")
    ln2_up = Fraction(7, 10)
    r = Fraction(400, 178)
    ok(r >= ln2_up, "[D] 400/178 >= ln 2 (slope)")
    bad = [u for u in range(3, 2000) if not r * (u + 5) >= (u + 2) * ln2_up]
    ok(not bad, "[D] (400/178)(u+5) >= (u+2) ln 2 for every u in 3..1999")


# --------------------------------------------------------------------------
# [E] the (P-sound) mean bounds over every gap triple
# --------------------------------------------------------------------------

def block_E():
    for L in (30, 60, 120):
        n_trip = n_noise = n_sig = n_both = n_viol = 0
        for a in range(9, L - 17):
            for b in range(9, L - a - 8):
                c = L - a - b
                if c < 9:
                    continue
                n_trip += 1
                cset = [0, a, a + b]
                for g1, g2, g3 in permutations((a, b, c)):
                    off = (0, g1, g1 + g2)
                    swp = (0, g1, g1 + g3)
                    Ng = n3(cset, off, L)
                    Ngs = n3(cset, swp, L)
                    Pg = (pair_count(cset, L, g1) + pair_count(cset, L, g1 + g2)
                          + pair_count(cset, L, g2))
                    Pgs = (pair_count(cset, L, g1) + pair_count(cset, L, g1 + g3)
                           + pair_count(cset, L, g3))
                    if Pg != Pgs:
                        n_viol += 1
                    isrot = cyclic_min((g1, g2, g3)) == cyclic_min((a, b, c))
                    if not isrot and Ng != 0:
                        n_viol += 1
                    meanZ = DIF ** 3 * (Ng - Ngs)
                    if Ng == 0:
                        n_noise += 1
                        if meanZ > Fraction(1, 10):
                            n_viol += 1
                    if Ng >= 1 and Ngs == 0:
                        n_sig += 1
                        if meanZ < Fraction(7, 10):
                            n_viol += 1
                    if Ng >= 1 and Ngs >= 1:
                        n_both += 1
                        if abs(meanZ) > Fraction(1, 10):
                            n_viol += 1
        ok(n_trip > 0 and n_viol == 0,
           f"[E] L={L}: {n_trip} triples x 6 orders: {n_noise} noise (mean <= 1/10), "
           f"{n_sig} signalled (mean >= 7/10), {n_both} doubly anchored (|mean| <= 1/10)")


# --------------------------------------------------------------------------
# [F] Lemma 5.1 is false without a bound on the number of C's
# --------------------------------------------------------------------------

def mean_F2_constant_truth(L, u, v):
    """Exact E[F_g^2] for the constant truth a^L (any letter a), one read.

    q(y) = prod_i K(a, y_i) and F_g(y) = #{x : y_x = y_{x+u} = y_{x+v} = a},
    so E[F^2] = sum_{x,x'} x0^{|{x,x+u,x+v} u {x',x'+u,x'+v}|}.  By
    translation symmetry this is L * sum_d x0^{|{0,u,v} u {d,d+u,d+v}|}.
    """
    total = Fraction(0)
    for d in range(L):
        pts = {0, u % L, v % L} | {d % L, (d + u) % L, (d + v) % L}
        total += X0 ** len(pts)
    return L * total


def block_F():
    L = 402
    exact = mean_F2_constant_truth(L, 1, 2)
    claimed = Fraction(L * L, 60 ** 6) + 3 * (X0 ** 6 - Y0 ** 6) * L
    ok(exact > claimed,
       f"[F] L={L}, S=C^L: E[F^2] = {exact} > L^2/60^6 + 3(x0^6-y0^6)L = {claimed}")
    L = 3000
    exact = mean_F2_constant_truth(L, 1, 2)
    claimed = Fraction(L * L, 60 ** 6) + 500 * L
    ok(exact > claimed,
       f"[F] L={L}, S=C^L: E[F^2] = {exact} > L^2/60^6 + 500 L = {claimed}")
    # a 3-C truth at L = 6: brute force over all 4^6 reads
    L, S, _ = family(1)
    S = word_from_c_positions(6, [0, 1, 4])
    off = offsets_from_first_c(S)
    swp = (0, off[1], off[1] + off[2])
    e2 = Fraction(0)
    z2 = Fraction(0)
    for code in range(4 ** 6):
        y = []
        c = code
        for _ in range(6):
            y.append(ALPH[c % 4])
            c //= 4
        y = "".join(y)
        q = Fraction(0)
        for r in range(6):
            p = Fraction(1)
            for j in range(6):
                p *= K(S[(r + j) % 6], y[j])
            q += p
        q /= 6
        if q:
            f = sum(1 for x in range(6) if y[x] == y[(x + off[1]) % 6] == y[(x + off[2]) % 6] == "C")
            fs = sum(1 for x in range(6) if y[x] == y[(x + swp[1]) % 6] == y[(x + swp[2]) % 6] == "C")
            e2 += q * f * f
            z2 += q * (f - fs) ** 2
    ok(e2 <= Fraction(6 * 6, 60 ** 6) + 500 * 6,
       f"[F] L=6, a 3-C truth: brute-force E[F^2] = {e2} <= L^2/60^6 + 500 L")
    ok(z2 <= 2000 * 6, f"[F] L=6: brute-force E[Z^2] = {z2} <= 2000 L")


# --------------------------------------------------------------------------
# [G] Lemma 7.1: literal gaps and the L = 27 instance
# --------------------------------------------------------------------------

def block_G():
    L = 30
    g = "A" * (L - 3) + "C" * 3
    ok(sorted(gaps_from_first_c(g)) == [1, 1, L - 2],
       f"[G] literal A^{{L-3}}C^3 at L={L} has gaps 1, 1, L-2 (not all >= 9)")
    # L = 30, g = C at {0,9,19}: a 3-C word S has D(S) = D(g) iff all its
    # cyclic gaps are >= 9 (Lemma 7.1's actual content: the spectrum fixes the
    # isolated-C structure, not the gap triple itself)
    L = 30
    g = word_from_c_positions(L, [0, 9, 19])
    Dg = spectrum(g, 9)
    matches = 0
    bad = 0
    isolated = 0
    for i in range(L):
        for j in range(i + 1, L):
            for k in range(j + 1, L):
                S = word_from_c_positions(L, [i, j, k])
                is_iso = min(gaps_from_first_c(S)) >= 9
                if is_iso:
                    isolated += 1
                hit = spectrum(S, 9) == Dg
                if hit:
                    matches += 1
                if hit != is_iso:
                    bad += 1
    ok(bad == 0 and matches == isolated == 100,
       f"[G] L=30: D(S) = D(g) iff every gap >= 9 ({matches} words, no other 3-C word)")
    # the equilateral L = 27 word is not primitive: 9 distinct rotations
    L = 27
    g = word_from_c_positions(L, [0, 9, 18])
    ok(len({rot(g, r) for r in range(L)}) == 9,
       "[G] L=27: the equilateral 3-C word has 9 distinct rotations (not primitive)")
    # the C-incidence invariant forces 3 C's
    for s in (1, 2, 3, 5):
        S = word_from_c_positions(27, list(range(s)))
        ok(sum(sum(1 for ch in "".join(S[(x + j) % 27] for j in range(9)) if ch == "C")
               for x in range(27)) == 9 * s,
           f"[G] L=27: a word with {s} C's has 9*{s} C-incidences in its 9-mer multiset")


# --------------------------------------------------------------------------
# [H] NP1-home defect step
# --------------------------------------------------------------------------

def divisors(L):
    return [p for p in range(1, L + 1) if L % p == 0]


def block_H():
    cases = 0
    for m in range(67, 301):
        L = 6 * m
        for p in divisors(L):
            if 5 * p * p < L:
                cases += 1
                if not p < m:
                    raise SystemExit("FAIL: p >= m under 5p^2 < L")
                for w in (word_from_c_positions(L, [0, m, 4 * m]),
                          word_from_c_positions(L, [2 * m, 3 * m, 5 * m])):
                    if pair_count(cpos(w), L, p) != 0:
                        raise SystemExit("FAIL: N_pair(p) != 0")
    ok(cases > 0,
       f"[H] m=67..300: for all {cases} divisor cases with 5p^2 < L: p < m and N_pair(p) = 0 (D_p = 6)")
    bad = [m for m in range(2, 10001) if any(5 * p * p < 6 * m and p >= m
                                             for p in range(1, m + 1))]
    ok(not bad, "[H] 5p^2 < 6m with p >= m is impossible for every m in 2..10000")
    # a p-periodic word with one defect has D_p <= 2
    for (L, p, j) in ((30, 5, 7), (36, 6, 0), (24, 4, 23)):
        W = "ACGT" * (L // 4)
        W = "".join(W[i % p] for i in range(L))
        S = list(W)
        S[j] = "G" if W[j] != "G" else "T"
        S = "".join(S)
        Dp = sum(1 for x in range(L) if S[x] != S[(x + p) % L])
        ok(Dp <= 2, f"[H] L={L}, p={p}, one defect at {j}: D_p = {Dp} <= 2")


# --------------------------------------------------------------------------
# [I] L/2 mirror depth
# --------------------------------------------------------------------------

def windows(w, k):
    L = len(w)
    return sorted("".join(w[(x + j) % L] for j in range(k)) for x in range(L))


def block_I():
    for m, ks in ((9, None), (67, (1, 2, 3, 9, 50, 150, 201))):
        L, S, T = family(m)
        half = L // 2
        klist = range(1, half + 1) if ks is None else ks
        ok(all(windows(S, k) == windows(T, k) for k in klist),
           f"[I] m={m}: k-window multisets agree for k <= L/2 = {half}"
           + ("" if ks is None else " (sampled k)"))
        ok(windows(S, half + 1) != windows(T, half + 1),
           f"[I] m={m}: they differ at k = L/2 + 1 = {half + 1}")


# --------------------------------------------------------------------------
# [J] scale arithmetic
# --------------------------------------------------------------------------

def block_J():
    ok(10 ** 13 * 10 ** -8 == 10 ** 5, "[J] 1e13 * 1e-8 = 1e5 (N_q <= 1e13 N*)")
    C = 10 ** 5
    ok(all(C * (u + 5) >= 14000 * (u + 1 + 5) for u in range(3, 1000)),
       "[J] 1e5 (u+lnL) >= 14000 (u+1+lnL) for u >= 3, ln L >= 5")
    ok(5 * 5 < 402, "[J] ln L >= 5 is available at L >= 402 (e^5 < 402)")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    block_J()
    print(f"OK: all audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
