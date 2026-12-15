#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-reg-506.md (#506 milestone 2, leaf O3).

Standard library only; exact integer/Fraction arithmetic; no randomness.
Checks are of three kinds (labelled in the output):
  [A] channel constants (M = K^{-1}, e2 values, cross values, elementary bounds);
  [B] the obstruction pair (g = A^L C, rival S = A^x C A^y C): marker counts,
      width-9 spectrum count equality, window-count formulas, at the stated
      finite instances (the universal statements are proved in the note text;
      here the formulas and the x-construction arithmetic are checked);
  [C] variance-bound inequalities used in the note (quadratic/rational
      inequalities at their stated thresholds, plus a brute-force small-L
      sanity computation of Var_g(Z_{CAA}), labelled finite evidence);
  [D] Berry-Esseen forcing arithmetic (Gaussian tail lower bound constants,
      union-bound threshold U0).
Run: python3 docs/research/verify_506_x10_o3_reg.py
"""

from fractions import Fraction
from itertools import combinations

CHECKS = 0


def chk(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# ---------------------------------------------------------------- [A] constants
def block_A():
    n0 = CHECKS
    # K over alphabet {A,C,G,T}: diag 19/20, off 1/60. M: diag 59/56, off -1/56.
    K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)] for i in range(4)]
    M = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(4):
            s = sum(K[i][t] * M[t][j] for t in range(4))
            chk(s == (1 if i == j else 0), "K*M=I at (%d,%d)" % (i, j))
    # E[M(a,Y)^2 | latent s]: s=a -> 3307/3136 ; s!=a -> 59/3136.
    e2_match = Fraction(19, 20) * Fraction(59, 56) ** 2 + 3 * Fraction(1, 60) * Fraction(1, 56) ** 2
    chk(e2_match == Fraction(3307, 3136), "e2 match value")
    e2_mis = (Fraction(19, 20) * Fraction(1, 56) ** 2
              + Fraction(1, 60) * Fraction(59, 56) ** 2
              + 2 * Fraction(1, 60) * Fraction(1, 56) ** 2)
    chk(e2_mis == Fraction(59, 3136), "e2 mismatch value")
    # cross E[M(a,Y)M(b,Y)|s], a!=b: s=a -> -57/3136 ; s not in {a,b} -> -59/188160.
    cross1 = (Fraction(19, 20) * Fraction(59, 56) * Fraction(-1, 56)
              + Fraction(1, 60) * Fraction(-1, 56) * Fraction(59, 56)
              + 2 * Fraction(1, 60) * Fraction(-1, 56) ** 2)
    chk(cross1 == Fraction(-57, 3136), "cross s=a value")
    cross2 = (Fraction(19, 20) * Fraction(-1, 56) ** 2
              + 2 * Fraction(1, 60) * Fraction(59, 56) * Fraction(-1, 56)
              + Fraction(1, 60) * Fraction(-1, 56) ** 2)
    chk(cross2 == Fraction(-1, 3136), "cross s other value")
    chk(Fraction(59, 3136) >= Fraction(1, 54), "e2 mismatch >= 1/54")
    chk(abs(cross1) <= Fraction(1, 50) and abs(cross2) <= Fraction(1, 50),
        "|cross| <= 1/50")
    # negative-covariance pair bound: |cross| * e2match^5 <= 1/40
    chk(abs(cross1) * e2_match ** 5 <= Fraction(1, 40),
        "|cross|*e2match^5 <= 1/40 (exact: %s)" % (abs(cross1) * e2_match ** 5,))
    # powers of 59/56
    chk(Fraction(59, 56) ** 3 < Fraction(6, 5), "(59/56)^3 < 6/5")
    chk(Fraction(59, 56) ** 9 < 2, "(59/56)^9 < 2")
    chk(Fraction(59, 56) ** 6 < 2, "(59/56)^6 < 2")
    chk(Fraction(59, 56) ** 18 < 4, "(59/56)^18 < 4")
    # e2match^9 >= 8/5 (width-9 all-A placement variance >= 3/5)
    chk(e2_match ** 9 >= Fraction(8, 5), "e2match^9 >= 8/5")
    # e bounds from the series: e > 685/252 (partial sum), e < 11/4 (partial + tail)
    from math import factorial
    partial5 = sum(Fraction(1, factorial(k)) for k in range(6))
    partial7 = sum(Fraction(1, factorial(k)) for k in range(8))
    chk(partial7 == Fraction(685, 252), "sum_{k<=7} 1/k! = 685/252 (hence e > 685/252)")
    tail = Fraction(1, 720) * Fraction(7, 6)  # sum_{k>=6} 1/k! <= (1/720)(1+1/7+...)
    chk(partial5 + tail < Fraction(11, 4), "e < 11/4")
    # ln 2 < 7/10 via e^7 > 2^10 ; ln 2 > 1/2 via e < 4
    chk(Fraction(685, 252) ** 7 > 2 ** 10, "e^7 > 2^10 (ln2 < 7/10)")
    chk(Fraction(11, 4) < 4, "e < 4 (ln2 > 1/2)")
    # pi < 22/7 < 9/2 (Archimedes; only the rational comparison is checked)
    chk(Fraction(22, 7) < Fraction(9, 2), "22/7 < 9/2")
    print("[A] channel constants: %d checks" % (CHECKS - n0))


# ---------------------------------------------------------------- [B] the pair
def cyclic_windows(word, L):
    h = len(word)
    return [tuple(word[(s + i) % h] for i in range(L)) for s in range(h)]


def pattern_count(word, offsets, letters):
    h = len(word)
    return sum(1 for s in range(h)
               if all(word[(s + d) % h] == a for d, a in zip(offsets, letters)))


def build_S(L, x):
    y = 2 * L - x
    return tuple("A" * x + "C" + "A" * y + "C")


def choose_x(L, offsets, dstar_idx):
    span = offsets[-1]
    dstar = offsets[dstar_idx]
    m = max(dstar, span - dstar, 9)
    x = m + 1 if m + 1 != L else m + 2
    return m, x, 2 * L - x


def block_B():
    n0 = CHECKS
    # (B1) x-construction arithmetic for every pattern shape at L=400:
    # offsets tuples (r<=3, span<=380), C-position index dstar_idx.
    L = 400
    smax = (19 * L) // 20
    shapes = 0
    for r in (1, 2, 3):
        for offs_tail in combinations(range(1, smax + 1), r - 1):
            offsets = (0,) + offs_tail
            for idx in range(r):
                m, x, y = choose_x(L, offsets, idx)
                chk(x >= m and y >= m, "x,y >= m_P (B1)")
                chk(x != y and x != L, "x != y, x != L (B1)")
                chk(x >= 9 and y >= 9, "runs >= 9 (B1)")
                chk(x < L - 1, "x < L-1 (B1)")
                shapes += 1
    print("[B1] x-construction over %d (shape,C-position) pairs at L=400: %d checks"
          % (shapes, CHECKS - n0))

    # (B2) direct word counts at L=400 for several x (incl. x from P=CAA).
    n0 = CHECKS
    from collections import Counter
    for (L, x) in [(400, 10), (400, 9), (400, 300), (401, 10)]:
        g = tuple("A" * L + "C")
        S = build_S(L, x)
        chk(len(g) == L + 1 and len(S) == 2 * L + 2, "lengths (B2)")
        # P = CAA count: g -> 1 (at C), S -> 2 for x>=2 (both runs >= 2 after C)
        chk(pattern_count(g, (0, 1, 2), "CAA") == 1, "count_g(CAA)=1 (B2)")
        chk(pattern_count(S, (0, 1, 2), "CAA") == 2, "count_S(CAA)=2 (B2)")
        # other unique patterns of g: (A,C) offsets (0,1) and (C) r=1
        chk(pattern_count(g, (0, 1), "AC") == 1, "count_g(AC)=1 (B2)")
        chk(pattern_count(S, (0, 1), "AC") == 2, "count_S(AC)=2 (B2)")
        chk(pattern_count(g, (0,), "C") == 1, "count_g(C)=1 (B2)")
        chk(pattern_count(S, (0,), "C") == 2, "count_S(C)=2 (B2)")
        # #C per relative position in windows of S is 2 (fibre argument input)
        hS = len(S)
        for j in (0, 1, 7, L // 2, L - 1):
            c = sum(1 for s in range(hS) if S[(s + j) % hS] == "C")
            chk(c == 2, "relative-position C count = 2 (B2)")
        # windows of S with no C: direct count vs formula L-x+1 (x = min run)
        W = cyclic_windows(S, L)
        noc = sum(1 for w in W if "C" not in w)
        chk(noc == L - x + 1, "no-C windows = L-x+1 (B2): got %d want %d" % (noc, L - x + 1))
        # width-9 spectrum: count_S(w) = 2*count_g(w) for all w
        cg = Counter(tuple(g[(s + i) % len(g)] for i in range(9)) for s in range(len(g)))
        cS = Counter(tuple(S[(s + i) % hS] for i in range(9)) for s in range(hS))
        keys = set(cg) | set(cS)
        chk(all(cS.get(w, 0) == 2 * cg.get(w, 0) for w in keys),
            "9-mer counts proportional x2 (B2)")
        # primitivity of S: C gaps (x+1, y+1) distinct and C-set stabiliser trivial
        y = 2 * L - x
        chk(x != y, "gaps distinct (B2)")
        # no-C windows of g (for reference): windows missing the C: exactly 1 (A^L)
        Wg = cyclic_windows(g, L)
        chk(sum(1 for w in Wg if "C" not in w) == 1, "g no-C windows = 1 (B2)")
    print("[B2] direct pair counts: %d checks" % (CHECKS - n0))

    # (B3) small-L analogue: enumerate every unique pattern (r<=3,
    # span <= floor(19L/20)) of g=A^L C at L=12,13,14; construct x; verify
    # count_S(P)=2 and 9-mer proportionality where the run conditions hold.
    n0 = CHECKS
    for L in (12, 13, 14):
        g = tuple("A" * L + "C")
        smax = (19 * L) // 20
        seen = 0
        for r in (1, 2, 3):
            for offs_tail in combinations(range(1, smax + 1), r - 1):
                offsets = (0,) + offs_tail
                # all letterings occurring in g, with counts
                cnt = Counter()
                occ = {}
                for s in range(L + 1):
                    key = tuple(g[(s + d) % (L + 1)] for d in offsets)
                    cnt[key] += 1
                    occ.setdefault(key, []).append(s)
                for key, c in cnt.items():
                    if c != 1:
                        continue
                    # C-letter position(s) in the unique occurrence
                    cpos = [i for i, a in enumerate(key) if a == "C"]
                    chk(len(cpos) == 1, "unique pattern has exactly one C (B3)")
                    m, x, y = choose_x(L, offsets, cpos[0])
                    if x >= 9 and y >= 9 and x < L:
                        S = build_S(L, x)
                        chk(pattern_count(S, offsets, "".join(key)) == 2,
                            "count_S(P)=2 small analogue (B3) L=%d P=%s%s x=%d"
                            % (L, offsets, key, x))
                        seen += 1
        print("[B3] L=%d: %d unique patterns with valid rival checked" % (L, seen))
    print("[B3] small analogues: %d checks" % (CHECKS - n0))


# ---------------------------------------------------------------- [C] variances
def block_C():
    n0 = CHECKS
    # (C1) Z_P lower bound under g: suffices q*(73/5400) >= 23/90 for q>=19,
    # using sumVar >= (q-3)/54, 2*sumCov >= -1/5 (<=4 negative pairs, each >= -1/40),
    # Var >= v/L with v=1/200 via q^2 <= L q.
    chk(73 * 19 >= 23 * 60, "(73/5400)*19 >= 23/90 [1387 >= 1380]")
    chk(Fraction(1, 54) - Fraction(1, 200) > 0, "1/54 > 1/200")
    # q >= 20 at L>=400: q = L - span >= L - floor(19L/20) >= L/20 >= 20
    for L in range(400, 2000):
        q = L - (19 * L) // 20
        chk(q * 20 >= L or q >= 20, "q>=20 (C1)")
        chk(L * ((q - 3) * Fraction(1, 54) - Fraction(1, 5)) * 200 >= q * q,
            "quadratic Z-lower bound at L=%d q=%d" % (L, q))
    # (C2) width-9 lower bound under g: (3/5)(q9-9)/q9^2 >= (1/2)/L, q9=L-8, L>=400
    for L in range(400, 2000):
        q9 = L - 8
        chk(L * 3 * (q9 - 9) * 2 >= q9 * q9 * 5, "quadratic spec-lower at L=%d" % L)
    # (C3) upper-bound arithmetic: Var_S(Z) <= 27/q + 2/q^2 <= 28/q <= 560/L (q>=L/20>=20)
    for L in (400, 401, 1000, 10000):
        q = L - (19 * L) // 20
        chk(Fraction(27, q) + Fraction(2, q * q) <= Fraction(560, L),
            "Var_S(Z) <= 560/L arithmetic (C3)")
        q9 = L - 8
        chk(Fraction(85, q9) + Fraction(162, q9 * q9) <= Fraction(88, L),
            "Var_S(spec) <= 88/L arithmetic (C3)")
    print("[C1-C3] variance-bound inequalities: %d checks" % (CHECKS - n0))

    # (C4) brute-force sanity (finite evidence only): exact Var_g(Z_{CAA})
    # for small L via enumeration over latent starts, Fraction arithmetic.
    n0 = CHECKS
    Mv = {("A", "A"): Fraction(59, 56), ("C", "C"): Fraction(59, 56),
          ("A", "C"): Fraction(-1, 56), ("C", "A"): Fraction(-1, 56),
          ("A", "G"): Fraction(-1, 56), ("C", "G"): Fraction(-1, 56),
          ("C", "T"): Fraction(-1, 56), ("A", "T"): Fraction(-1, 56)}
    for a in "ACGT":
        for b in "ACGT":
            Mv.setdefault((a, b), Fraction(-1, 56))
    Kv = {}
    for a in "ACGT":
        for b in "ACGT":
            Kv[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)

    def moment(latent_letters, pat_letters, sq):
        # E[prod M(p_i,Y_i)] (sq=False) or E[prod M(p_i,Y_i)^2] (sq=True)
        out = Fraction(1)
        for s, a in zip(latent_letters, pat_letters):
            if sq:
                out *= sum(Kv[(s, y)] * Mv[(a, y)] ** 2 for y in "ACGT")
            else:
                out *= sum(Kv[(s, y)] * Mv[(a, y)] for y in "ACGT")
        return out

    for L in (20, 21, 22):
        g = tuple("A" * L + "C")
        h = L + 1
        q = L - 2  # span 2
        # Var(Z) = E[Z^2] - (1/h)^2 ; compute E[Z^2] by averaging over latent start X:
        # E[Z^2|X] = (1/q^2) sum_{j,j'} E[W_j W_j'|X]; E[W_jW_j'|X] via union product.
        EZ2 = Fraction(0)
        for X in range(h):
            lat = [g[(X + t) % h] for t in range(L)]
            tot = Fraction(0)
            for j in range(q):
                for jp in range(q):
                    # union positions
                    pos = {}
                    ok = True
                    prod = Fraction(1)
                    # build per-position letter pair
                    letters = {}
                    for (jj, sgn) in ((j, 0), (jp, 1)):
                        for i, a in enumerate("CAA"):
                            p = jj + i
                            letters.setdefault(p, []).append(a)
                    for p, ls in sorted(letters.items()):
                        s = lat[p]
                        if len(ls) == 1:
                            prod *= moment([s], [ls[0]], False)
                        else:
                            if ls[0] == ls[1]:
                                prod *= moment([s], [ls[0]], True)
                            else:
                                prod *= sum(Kv[(s, y)] * Mv[(ls[0], y)] * Mv[(ls[1], y)]
                                            for y in "ACGT")
                        if prod == 0:
                            break
                    tot += prod
            EZ2 += tot / (q * q)
        EZ2 /= h
        varZ = EZ2 - Fraction(1, h) ** 2
        bound = Fraction(q - 3, 54) - Fraction(1, 5)
        bound = bound / (q * q) if bound > 0 else Fraction(0)
        chk(varZ >= bound, "brute Var_g(Z_CAA) >= proof bound at L=%d (%s vs %s)"
            % (L, varZ, bound))
        chk(varZ > 0, "Var_g(Z_CAA) > 0 at L=%d" % L)
        print("[C4] L=%d exact Var_g(Z_CAA) = %s (bound %s)" % (L, varZ, bound))
    print("[C4] brute-force sanity: %d checks" % (CHECKS - n0))


# ---------------------------------------------------------------- [D] forcing
def block_D():
    n0 = CHECKS
    # Gaussian tail lower bound base case u=8: 2^{3u/4} >= (9/4)*sqrt(u)  (squared)
    chk(2 ** 12 * 16 >= 81 * 8, "2^{3*8/4} >= (9/4)sqrt(8) squared form")
    # monotonicity ratio squared: (2^{3/4} sqrt(u/(u+1)))^2 = 2^{3/2} u/(u+1) >= 1
    # for u>=1 since 2^{3/2} >= 2 > (u+1)/u... checked as 8*u^2 >= (u+1)^2 for u>=3.
    for u in range(3, 50):
        chk(8 * u * u >= (u + 1) ** 2, "tail monotonicity at u=%d" % u)
    # t_u <= (3/5) sqrt(u): t_u^2 = u ln2 /2 <= (7/20) u <= (9/25) u
    chk(Fraction(7, 20) <= Fraction(9, 25), "0.35 <= 0.36")
    # BE denominators: sigma_g(Z) sqrt(n) >= 16*2^u at n>=51200 L 4^u, sigma^2>=1/(200L):
    # n/(200L) >= 256*4^u  -> sqrt >= 16*2^u.  Integer check:
    chk(51200 * 200 == 256 * 40000, "51200/200 = 256 bookkeeping")
    chk(51200 >= 256 * 200, "n0 coefficient")
    # spectrum: sigma^2 >= 1/(2L): n/(2L) >= 25600*4^u -> >= (160*2^u)^2 for coeff 51200
    chk(51200 // 2 == 25600 == 160 * 160, "160^2 = 25600")
    # union bound at U0 = 2*10^9:
    total = 448000 + 262144 * 704
    chk(total * 8 < 2 * 10 ** 9, "union bound <= 1/8 at U0=2e9 (total=%d)" % total)
    chk(262144 * 704 == 184549376, "4^9*704")
    # 448000 = 560*800 ; 704 = 88*8
    chk(560 * 800 == 448000 and 88 * 8 == 704, "ratio bookkeeping")
    # eps_Z <= 2^{-u-3}: 2/(16*2^u) = 2^{-(u+3)} exact.
    chk(Fraction(2, 16) == Fraction(1, 8), "BE eps_Z bookkeeping")
    # eps_spec <= 2^{-u-3}: 3/(160*2^u) <= 2^{-(u+3)} iff 3*8 <= 160
    chk(3 * 8 <= 160, "BE eps_spec bookkeeping")
    print("[D] forcing arithmetic: %d checks" % (CHECKS - n0))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    print("TOTAL checks: %d  ALL OK" % CHECKS)


if __name__ == "__main__":
    main()
