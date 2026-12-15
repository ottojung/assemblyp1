#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-arc-506.md (#506 milestone 2, leaf O3).

Standard library only; exact integer/Fraction arithmetic; no randomness and
no floating point in any decision.  Checks the finite instances and the
rational coefficient inequalities used in the note.  The universal statements
(at every L >= 400) are the analytic proofs in the note; this script checks
the displayed instances (L = 400, 401, 1000 for the counterexample family,
small analogues for the fibre census) and every coefficient comparison.

Run:  python3 docs/research/verify_506_x10_o3_arc.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# ---------------------------------------------------------------- helpers
def windows(w, k):
    """Counter of cyclic k-mers of circular word w (tuple/list of ints)."""
    h = len(w)
    w2 = list(w) + list(w)
    return Counter(tuple(w2[s:s + k]) for s in range(h))


def occ(w, pat):
    """Cyclic occurrence starts of pattern pat = tuple((offset, letter),...)."""
    h = len(w)
    return [p for p in range(h)
            if all(w[(p + d) % h] == a for d, a in pat)]


def is_primitive(w):
    h = len(w)
    b = bytes(w)
    return all(b[d:] + b[:d] != b for d in range(1, h))


def is_rotation(w, t):
    return len(w) == len(t) and bytes(t) in bytes(w) + bytes(w)


def borders(w):
    h = len(w)
    return [b for b in range(1, h) if w[:b] == w[h - b:]]


# ---------------------------------------------------------------- Block A
def block_a():
    # Channel K (diag 19/20, off 1/60) and inverse M (diag 59/56, off -1/56).
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
         for a in range(4)]
    for a in range(4):
        for c in range(4):
            s = sum(K[a][b] * M[b][c] for b in range(4))
            ok(s == (1 if a == c else 0), "K*M=I")
    # e2(s,a) = E[M(a,Y)^2 | latent s]
    for s in range(4):
        for a in range(4):
            e2 = sum(K[s][y] * M[a][y] ** 2 for y in range(4))
            ok(e2 == (Fraction(3307, 3136) if s == a else Fraction(59, 3136)),
               "e2 value")
    # cross moments E[M(a,Y)M(b,Y)|s], a != b
    for a in range(4):
        for b in range(4):
            if a == b:
                continue
            for s in range(4):
                cr = sum(K[s][y] * M[a][y] * M[b][y] for y in range(4))
                want = Fraction(-57, 3136) if s in (a, b) else Fraction(-1, 3136)
                ok(cr == want, "cross value")
    a = Fraction(59, 56)
    ok(a ** 3 < Fraction(6, 5), "(59/56)^3 < 6/5")
    ok(a ** 4 < Fraction(5, 4), "(59/56)^4 < 5/4")
    ok(a ** 6 < Fraction(36, 25), "(59/56)^6 < 36/25")
    ok(a ** 8 < 2, "(59/56)^8 < 2")
    ok(a ** 9 < 2, "(59/56)^9 < 2")
    ok(a ** 18 < 4, "(59/56)^18 < 4")
    ok(a ** 6 + 1 < Fraction(61, 25), "(59/56)^6+1 < 61/25")
    print("A ok")


# ---------------------------------------------------------------- Block B
def counterexample(L):
    """g = A^{L-1} C (|g|=L), P = AC anchored bordered, S = A C A^{L-2} C A^{L-1}."""
    A, C = 0, 1
    g = [A] * (L - 1) + [C]
    S = [A, C] + [A] * (L - 2) + [C] + [A] * (L - 1)
    ok(len(g) == L and len(S) == 2 * L, "lengths")
    P = ((0, A), (1, C))
    ok(P[1][0] <= (19 * L) // 20, "P span <= floor(19L/20)")
    og, os_ = occ(g, P), occ(S, P)
    ok(len(og) == 1, "P unique in g")
    ok(len(os_) == 2, "count_S(P)=2")
    rho = og[0]
    gh = [g[(rho + i) % L] for i in range(L)]      # anchored word A C A^{L-2}
    ok(gh == [A, C] + [A] * (L - 2), "anchored word")
    ok(borders(gh) == [1], "anchored word bordered, border exactly 1")
    # two overlapping arcs at distance L-1 spelling gh, one uncovered position
    ok(all(S[i] == gh[i] for i in range(L)), "arc at 0 spells gh")
    ok(all(S[(L - 1 + i) % (2 * L)] == gh[i] for i in range(L)),
       "arc at L-1 spells gh (overlap 1)")
    ok(set(range(2 * L)) - set(range(L)) - {(L - 1 + i) % (2 * L) for i in range(L)}
       == {2 * L - 1}, "exactly one uncovered position")
    # (a) exact equality of frequencies
    ok(Fraction(len(os_), 2 * L) == Fraction(1, L), "(a) equality")
    # (b) every extension pattern Q_{x,a}: count_S = 2 * count_g (exact)
    for x in range(L):
        for a in (0, 1, 2, 3):
            q = ((0, A), (1, C), (x, a))
            ok(len(occ(S, q)) == 2 * len(occ(g, q)), "(b) exact proportionality")
    # (c) width-9 exact proportionality
    mg, ms = windows(g, 9), windows(S, 9)
    ok(all(ms.get(k, 0) == 2 * v for k, v in mg.items())
       and all(v == 0 or k in mg for k, v in ms.items()),
       "(c) width-9 proportionality")
    ok(is_primitive(g) and is_primitive(S), "primitivity")
    ok(not is_rotation(g + g, S) and len(S) != len(g), "conclusion fails (length)")
    # fibre data for S: relative-position C counts = 2, all-A L-window count = 1
    wL = windows(S, L)
    ok(wL.get(tuple([A] * L), 0) == 1, "S: exactly one all-A L-window")
    for j in (0, 1, L // 2, L - 1):
        ok(sum(v for w, v in wL.items() if w[j] == C) == 2,
           "S: windows with C at relative position j = 2")
    # g fibre data: relative counts = 1, |T| = L forced by window count
    wg = windows(g, L)
    ok(sum(v for w, v in wg.items() if w[L - 1] == C) == 1, "g: relative C count 1")
    return g, S


def variant_m_eq_Lplus1(L):
    """m = L+1 variant: g1 = A^L C, S1 arcs distance L; rival (g1)^2 same spectrum."""
    A, C = 0, 1
    m = L + 1
    g1 = [A] * L + [C]
    S1 = [A, C] + [A] * (L - 1) + [C] + [A] * L
    ok(len(S1) == 2 * m, "variant length")
    P = ((0, A), (1, C))
    ok(len(occ(g1, P)) == 1 and len(occ(S1, P)) == 2, "variant (a)")
    gh1 = [g1[(L - 1 + i) % m] for i in range(m)]
    ok(borders(gh1) == [1], "variant anchored bordered by 1")
    for x in range(m):
        for a in (0, 1, 2, 3):
            q = ((0, A), (1, C), (x, a))
            ok(len(occ(S1, q)) == 2 * len(occ(g1, q)), "variant (b)")
    ok(dict(windows(S1, 9)) == {k: 2 * v for k, v in windows(g1, 9).items()},
       "variant (c)")
    ok(is_primitive(g1) and is_primitive(S1), "variant primitivity")
    T = g1 + g1
    ok(windows(T, L) == windows(S1, L), "variant: (g1)^2 rival has same L-spectrum")
    ok(not is_primitive(T), "variant rival (g1)^2 is not primitive")
    ok(not is_rotation(S1, T), "variant rival is not a rotation of S1")


def block_b():
    for L in (400, 401, 1000):
        counterexample(L)
    variant_m_eq_Lplus1(400)
    print("B ok")


# ---------------------------------------------------------------- Block C
def fibre_small(L):
    """Small analogues (finite evidence): fibre of S_L over binary words."""
    A, C = 0, 1
    S = [A, C] + [A] * (L - 2) + [C] + [A] * (L - 1)
    target = windows(S, L)
    rots = {bytes(S[d:] + S[:d]) for d in range(2 * L)}
    # words over {A,C} with exactly two C's (letters forced by the spectrum;
    # #C=2 from relative-position counts, proved in the note)
    n = 0
    for pos in combinations(range(2 * L), 2):
        T = [A] * (2 * L)
        for p in pos:
            T[p] = C
        if windows(T, L) == target:
            n += 1
            ok(bytes(T) in rots, "small fibre: only rotations")
    ok(n == 2 * L, "small fibre: exactly the rotations found")
    # full binary census at the smallest sizes (no restriction)
    if L <= 8:
        full = 0
        for mask in range(1 << (2 * L)):
            T = [(mask >> i) & 1 for i in range(2 * L)]
            if windows(T, L) == target:
                full += 1
                ok(bytes(T) in rots, "full census: only rotations")
        ok(full == 2 * L, "full census count")


def block_c():
    for L in (7, 8, 9, 10, 12, 14):
        fibre_small(L)
    print("C ok (finite evidence only)")


# ---------------------------------------------------------------- Block D
def block_d():
    """Arc-consistency <=> border, for every binary word of length <= 9."""
    for m in range(3, 10):
        for mask in range(1 << m):
            gh = [(mask >> i) & 1 for i in range(m)]
            bl = set(borders(gh))
            for d in range(1, m):
                consistent = all(gh[t] == gh[t - d] for t in range(d, m))
                ok(consistent == (m - d in bl), "arc overlap <=> border")
    # anchored words for the two patterns of A^{L-1}C at L=400
    A, C = 0, 1
    gh_ac = [A, C] + [A] * 398
    gh_caa = [C] + [A] * 399
    ok(borders(gh_ac) == [1], "AC-anchored word bordered")
    ok(borders(gh_caa) == [], "CAA-anchored word unbordered")
    print("D ok")


# ---------------------------------------------------------------- Block E
def block_e():
    C0 = 10 ** 12
    cB = Fraction(1, 52500)
    ok(64 * 23 ** 4 <= C0 * cB, "Bcap >= 23B at C0=10^12")
    ok(4363 ** 2 <= C0 * cB, "4363 <= sqrt(C0*cB)")
    # marker soundness coefficients (exponent >= coeff * u)
    case_a1 = C0 * cB * 25 / (4 * 36 * 2003)
    ok(case_a1 >= 10, "marker case A, B<=7L^2: coeff >= 10")
    case_a2 = C0 * cB * 400 * 25 / (1148 * 36)
    ok(case_a2 >= 10, "marker case A, B>7L^2: coeff >= 10")
    case_b = C0 * cB * 400 / 176
    ok(case_b >= 10, "marker case B: coeff >= 10")
    # marker allocation: 10u >= (u+3) ln 2 for u>=3 (ln2 < 7/10)
    ok(Fraction(93 * 3, 1) >= 21, "10u >= (u+3)*7/10 at u=3 (monotone)")
    # completeness marker exponent >= 43u (coefficient check)
    ok(Fraction(100000 * 20 * 25, 32000 * 36) >= 43, "completeness marker coeff")
    ok(Fraction(43 * 3, 1) >= Fraction(7, 10) * 7, "43u >= (u+4)ln2 at u=3")
    # single-placement exponents: integers via squared bounds
    ok(109 * 40 <= 4363, "soundness extension exponent >= 109 uL")
    ok(60 * 72 <= 4363, "soundness width-9 exponent >= 60 uL")
    ok(1388 * 72 <= 100000, "completeness width-9 exponent >= 1388 uL")
    ok(100000 // 40 == 2500, "completeness extension exponent >= 2500 uL")
    # union-bound sufficient inequalities at the endpoint (u,L)=(3,400);
    # differences are increasing in each variable (checked coefficients)
    ok(109 * 3 * 400 >= Fraction(7, 10) * 7 + Fraction(400, 4),
       "extensions union endpoint")
    ok(60 * 3 * 400 >= Fraction(7, 10) * 7 + Fraction(63, 5),
       "width-9 union endpoint")
    ok(109 * 400 > Fraction(7, 10) and 109 * 3 > Fraction(1, 4),
       "union difference increasing")
    # width-9 work: 4^9 * 9 <= 5899 * L for L>=400
    ok(4 ** 9 * 9 <= 5899 * 400, "width-9 per-read work bound")
    # gate K=10^6 vs decoder scale C1=10^10 at L=400: C1*L*(u+1) >= K*u
    ok(10 ** 10 * 400 * 4 >= 10 ** 6 * 3, "gate holds at completeness scale")
    # c_q for the proved part: 2*C1/cB
    ok(2 * 10 ** 10 * 52500 == 1050000000000000, "c_q = 1.05*10^15")
    # SEP/BA6 thresholds at h=430 (Sec. 7): a_430 = 249, a_430^{(1)} = 427
    ok(248 ** 2 < 16 * 430 * 9 < 249 ** 2, "a_430 = ceil(sqrt(61920)) = 249")
    ok(426 ** 2 < 47 * 430 * 9 < 427 ** 2, "a_430^(1) = 427")
    ok(2 * 30 + 5 * 249 == 1305 and 1305 > 9, "SEP threshold 1305 > D_7 bound 9")
    ok(2 * 30 + 24 * 427 > 1305, "BA6 Q=1 threshold exceeds SEP threshold")
    print("E ok")


# ---------------------------------------------------------------- Block F
def block_f():
    """Sec. 5 certificate refutation (Chebyshev), L=400, witness u=40."""
    L, u = 400, 40
    n1lb = 51200 * L * 4 ** u          # n1 >= 51200 * L * 4^u
    # marker (placement-averaged): Var <= 27/399 + 1/400 <= 1/14
    ok(Fraction(27, 399) + Fraction(1, 400) <= Fraction(1, 14), "marker Var")
    # need n1*u >= L * (256*L^2*10*14)^2 / 64  [from Bcap^2 <= sqrt(nL/(64u))]
    need_m = Fraction(L * (256 * L * L * 10 * 14) ** 2, 64)
    ok(Fraction(n1lb * u) >= need_m, "marker Chebyshev <= 1/10")
    # single-placement marker reading: Var <= (6/5)^2 = 36/25
    need_m1 = Fraction(L * (256 * L * L * 10) ** 2 * Fraction(36, 25) ** 2, 64)
    ok(Fraction(n1lb * u) >= need_m1, "marker single-placement <= 1/10")
    # extensions: 1600 stats, Var <= 50, tol 1/(8Bcap): union <= 1/10
    need_e = Fraction(L * (1600 * 50 * 64 * 10) ** 2, 64)
    ok(Fraction(n1lb * u) >= need_e, "extensions Chebyshev union <= 1/10")
    # width-9: 262144 stats, Var <= 2: union <= 1/10
    need_w = Fraction(L * (262144 * 2 * 64 * 10) ** 2, 64)
    ok(Fraction(n1lb * u) >= need_w, "width-9 Chebyshev union <= 1/10")
    # single-placement width-9 reading: Var <= (59/56)^18 < 4: union <= 1/10
    need_w1 = Fraction(L * (262144 * 4 * 64 * 10) ** 2, 64)
    ok(Fraction(n1lb * u) >= need_w1, "width-9 single-placement union <= 1/10")
    # placement-averaged variance ingredients
    a = Fraction(59, 56)
    ok(a ** 8 + 1 < 3, "ext covariance bound")
    ok(a ** 18 + 1 < 5, "width9 covariance bound")
    ok(Fraction(85, 392) + 1 <= 2, "width9 placement-averaged Var <= 2")
    print("F ok")


# ---------------------------------------------------------------- Block G
def block_g():
    """Rem_R1 scaled instances (finite evidence; see note Sec. 7)."""
    # (i) m-sequence h=511 (x^9+x^4+1 feedback), D_s = 256 for all s != 0
    h = 511
    seq = [0] * 8 + [1]
    for n in range(9, h):
        seq.append(seq[n - 9] ^ seq[n - 5])
    ok(len(seq) == h, "mseq length")
    for sh in range(1, h):
        d = sum(1 for i in range(h) if seq[i] != seq[(i + sh) % h])
        ok(d == 256, "mseq D_s = 256")
    # window Hamming >= D_s - (h-L) = 195 >= 179 = 2L/5-1 at L=450
    ok(256 - (511 - 450) == 195 and 195 * 5 >= 2 * 450 - 5, "WinSep threshold")
    ok(5 * 511 < 6 * 450, "h in R1 at L=450")
    # (ii) single-defect period-7 binary family at L=400, h=430: every word
    # (63 nonconstant blocks Y with Y[0]=A, defect A->C at position 0) fails
    # WIN_R1 and SEP/BA6, and satisfies MARKext via a unique pattern among
    # offsets (0,1,b), b<=60, or (0,7,14) (finite check, fully covering this
    # family of instances).  Hence none of these 63 words lies in Rem_R1.
    from itertools import product as iproduct
    L, hh, p = 400, 430, 7
    for bits in iproduct((0, 1), repeat=6):
        Y = [0] + list(bits)
        if all(y == 0 for y in Y):
            continue
        S = [Y[i % p] for i in range(hh)]
        S[0] = 1
        ham = sum(1 for i in range(L) if S[i] != S[(7 + i) % hh])
        ok(ham == 1, "defect family: Hamming(W_0,W_7)=1, not WinSep")
        d7 = sum(1 for i in range(hh) if S[i] != S[(i + 7) % hh])
        ok(d7 <= 9, "defect family: D_7 <= 9 < SEP threshold 1305")
        ok(7 not in (0, 215, 86, 172, 258, 344),
           "shift 7 outside every subgroup of Z_430 of order <= 6")
        w2 = S + S
        found = False
        for b in range(2, 61):
            codes = Counter(w2[s] * 16 + w2[s + 1] * 4 + w2[s + b]
                            for s in range(hh))
            if any(v == 1 for v in codes.values()):
                found = True
                break
        if not found:
            codes = Counter(w2[s] * 16 + w2[s + 7] * 4 + w2[s + 14]
                            for s in range(hh))
            found = any(v == 1 for v in codes.values())
        ok(found, "defect family: MARKext unique pattern exists")
    print("G ok")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print("verify_506_x10_o3_arc: %d checks, all pass" % CHECKS)


if __name__ == "__main__":
    main()
