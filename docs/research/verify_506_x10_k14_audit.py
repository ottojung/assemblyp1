#!/usr/bin/env python3
"""Exact companion verifier for docs/research/x10-k14-audit-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic in every decision; no randomness; no floating point anywhere
(not even in a printed value).  It independently checks the finite and
exact claims of the audited note docs/research/x10-k14-506.md and of this
audit:

  [A] the 5% channel algebra: K is symmetric with row sums 1 and exact
      eigenvalues 1 and 14/15, M = K^{-1} exactly, condition number 15/14
      (tensor power (15/14)^15), alpha = 59/56, V_15, C_B and the gate
      arithmetic, including an exact replacement for the one floating
      point decision in the audited note's verifier;
  [B] REFUTED (new, unaudited), H_inv is NOT the level-15 class: on
      primitive binary words of length 15 or 16, "D_15 forces a single
      L-cycle" (the 14 -> 15 map) against "the 15-windows are pairwise
      distinct", i.e. k* <= 15: 0 counterexamples at L = 15, 128 at L = 16,
      the first 0^15 1.  The earlier version tested the 15 -> 16 map;
  [C] the length-54 witness: letter counts, primitivity, k* = 14, R1
      failure, forced single-cycle D_15 reconstruction, and the exact
      anchor weights W(a) of its unique 9-mers (some <= 1/20, so A_dag
      excludes it only by the L >= 400 scope convention, not by its
      defining property);
  [D] the four-marker family at m = 182, L = 11m: primitivity, distinct
      rotation classes, repeated 13-mers, R1 failure, no unique 9-mer, no
      G, letter counts, exact period defects for every divisor p with
      2p^2 <= L, equal cyclic ordered pair profiles at every lag, equal
      k-mer spectra for every k <= m, and Remark 5.5's A^14 counts;
  [E] the reversal identity q_S(rev y) = q_{rev S}(y) exactly, for every
      DNA truth S and every read y at L = 2, 3, and the read-level
      transpose identity M_d(rev y) = M_d(y)^T;
  [F] Lemma 3.1 (marginalisation) on all ternary words up to length 6 and
      Lemma 3.2 (propagation) exhaustively on ternary words up to length 5;
  [G] Proposition 5.6 on an explicit instance: the naive choice of equal
      run lengths is imprimitive, while explicit primitive choices give
      equal spectra up to K and repeated 13-mers;
  [H] the h > L bias of the inversion: at L = 2, h = 3 the exact read law
      gives E[T_c] = m_c/h, not m_c/L, so the inversion is unbiased only
      on the slice h = L (which H_10 enforces).
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import sys

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        print(f"[FAIL] {label}")
        sys.exit(1)


LETTERS = "ACGT"


# ---------------------------------------------------------------- utilities
def kmers(w, k):
    """Cyclic k-mer multiset of the circular word w (k <= len(w))."""
    L = len(w)
    ww = w + w
    return Counter(ww[i:i + k] for i in range(L))


def primitive(w):
    L = len(w)
    for p in range(1, L):
        if L % p == 0 and w == w[:p] * (L // p):
            return False
    return True


def rotations_equal(w, v):
    return len(w) == len(v) and w in v + v


def kstar(w):
    """min{k >= 1 : the L cyclic k-windows are pairwise distinct}; L if none.

    For primitive w the value exists; the audited note's k* restricts to
    k >= 9, which for primitive w gives the same value whenever it is
    >= 9 and otherwise 9."""
    L = len(w)
    for k in range(1, L + 1):
        if len(set((w + w)[i:i + k] for i in range(L))) == L:
            return k
    return L


def nonloop_out_max(w):
    """Max over 8-mer vertices of total non-loop out-edge multiplicity."""
    D = kmers(w, 9)
    verts = Counter()
    for c, m in D.items():
        pre, suf = c[:8], c[1:]
        if pre != suf:
            verts[pre] += m
    return max(verts.values()) if verts else 0


def forced_successors(w, k, letters=LETTERS):
    """(forced, succ, cycle) for the k -> k+1 successor map.

    forced is True only if every k-mer has exactly one positive successor
    and the resulting map on the support is one cycle through all edges."""
    Dk = kmers(w, k)
    Dk1 = kmers(w, k + 1)
    succ = {}
    for e in Dk:
        zs = [z for z in letters if Dk1.get(e + z, 0) > 0]
        if len(zs) != 1:
            return False, None, None
        succ[e] = e[1:] + zs[0]
    edges = list(Dk)
    seen = set()
    cur = edges[0]
    cyc = []
    while cur not in seen:
        seen.add(cur)
        cyc.append(cur)
        cur = succ[cur]
    if len(cyc) != len(edges):
        return False, succ, None
    return True, succ, cyc


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def anchor_weight(w, a):
    """W(a) = sum over the L windows w_j != a of 60^{-d(w_j, a)} (exact)."""
    L = len(w)
    ww = w + w
    total = Fraction(0)
    for j in range(L):
        wj = ww[j:j + len(a)]
        if wj != a:
            total += Fraction(1, 60 ** hamming(wj, a))
    return total


def pair_profile(w):
    """Cyclic ordered pair counts M_d(a,b) for every lag d (whole word)."""
    L = len(w)
    ww = w + w
    out = []
    for d in range(L):
        M = Counter()
        for i in range(L):
            M[(ww[i], ww[i + d])] += 1
        out.append(M)
    return out


def ln2_bracket(nterms=18):
    """Exact rational bracket 69/100 < ln 2 < 7/10 from atanh(1/3)."""
    x = Fraction(1, 3)
    s = Fraction(0)
    for k in range(nterms):
        s += x ** (2 * k + 1) / (2 * k + 1)
    lower = 2 * s
    tail = 2 * x ** (2 * nterms + 1) / ((2 * nterms + 1) * (1 - x * x))
    return lower, lower + tail


# ------------------------------------------------------------------- block A
def block_A():
    # exact channel K and its inverse M
    K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)]
         for i in range(4)]
    M = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)]
         for i in range(4)]

    def matmul(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)]
                for i in range(4)]

    I4 = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    ok(matmul(K, M) == I4, "K M = I exactly")
    ok(matmul(M, K) == I4, "M K = I exactly")
    ok(all(K[i][j] == K[j][i] for i in range(4) for j in range(4)),
       "K symmetric")
    ok(all(sum(K[i]) == 1 for i in range(4)), "K row sums 1")
    ok(all(sum(M[i]) == 1 for i in range(4)), "M row sums 1")
    ok(all(sum(abs(x) for x in M[i]) == Fraction(62, 56) for i in range(4)),
       "|M| row sums 62/56 = 31/28 (infinity norm)")

    # K = (14/15) I + (1/60) J and M = (15/14) I - (1/56) J
    ok(all(K[i][j] == (Fraction(14, 15) if i == j else 0) + Fraction(1, 60)
           for i in range(4) for j in range(4)),
       "K = 14/15 I + 1/60 J")
    ok(all(M[i][j] == (Fraction(15, 14) if i == j else 0) - Fraction(1, 56)
           for i in range(4) for j in range(4)),
       "M = 15/14 I - 1/56 J")

    # eigenvalues: K 1 = 1 and K (e0-e1) = 14/15 (e0-e1)
    one = [Fraction(1)] * 4
    ok([sum(K[i][j] * one[j] for j in range(4)) for i in range(4)] == one,
       "K 1 = 1")
    w = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    Kw = [sum(K[i][j] * w[j] for j in range(4)) for i in range(4)]
    ok(Kw == [Fraction(14, 15) * x for x in w], "K w = 14/15 w")
    # hence spectrum {1, 14/15, 14/15, 14/15}: exact determinant and trace
    def det4(A):
        from itertools import permutations
        total = Fraction(0)
        for perm in permutations(range(4)):
            sign = 1
            for i in range(4):
                for j in range(i + 1, 4):
                    if perm[i] > perm[j]:
                        sign = -sign
            term = Fraction(sign)
            for i in range(4):
                term *= A[i][perm[i]]
            total += term
        return total

    ok(det4(K) == Fraction(14, 15) ** 3, "det K = (14/15)^3 nonzero")
    ok(sum(K[i][i] for i in range(4)) == 1 + 3 * Fraction(14, 15),
       "trace K = 1 + 3*(14/15)")

    # condition numbers, exact rational brackets
    kappa = Fraction(15, 14)
    ok(kappa ** 15 > Fraction(28, 10) and kappa ** 15 < Fraction(282, 100),
       "2.8 < cond(K^{tensor 15}) = (15/14)^15 < 2.82")

    alpha = Fraction(59, 56)
    ok(max(abs(M[i][j]) for i in range(4) for j in range(4)) == alpha,
       "alpha = max |M entry| = 59/56")
    V15 = 225 * alpha ** 30
    CB = 8 * V15 + Fraction(8, 3) * alpha ** 15
    ok(9000 >= Fraction(7, 10) * CB, "gate slope 9000 >= 0.7 C_B")
    ok(9000 * 25 >= CB * (31 * Fraction(7, 10) + Fraction(7, 10) * 3),
       "gate value at u = 3")
    ok(60 * 4 ** 15 <= 10 ** 11, "60*4^15 <= 10^11 (tensor work)")
    ok(4 ** 15 * 2 == 2 ** 31, "4^15 * 2 = 2^31 (union-bound count)")

    lo, hi = ln2_bracket()
    ok(Fraction(69, 100) < lo and hi < Fraction(7, 10), "69/100 < ln 2 < 7/10")

    p = {k: Fraction(19, 20) ** k for k in range(16)}
    ok(p[13] > Fraction(57, 113) > p[14], "p_13 > 57/113 > p_14")
    ok(p[14] < Fraction(1, 2) < 1 - p[14], "p_14 < 1/2 < 1-p_14")
    B13 = Fraction(19, 20) - p[14] + p[13] / 60
    B14 = Fraction(19, 20) - p[15] + p[14] / 60
    ok(B13 < p[14], "B_13 < p_14")
    ok(B14 > p[15], "B_14 > p_15 (level-14 overlap)")

    # N* comparisons at L >= 15, u >= 3:  N* >= 10^-8 L (u + ln L)
    ok(22 <= 7 * 3 + 8 * 2, "u+22 <= 8(u+lnL) at u=3, lnL>=2")
    ok(72000 * 10 ** 8 <= 10 ** 18, "72000*10^8 <= 10^18")
    ok(10 ** 11 <= 5 * 10 ** 10 * 2 * 2,
       "10^11/L <= 10^18 N* at L=2: 10^11 <= 5*10^10*L^2")
    ok(10 ** 11 * 10 ** 8 <= 10 ** 18 * 4 * 5,
       "exact integer replacement of the note verifier's float line")


# ------------------------------------------------------------------- block B
def block_B():
    """REFUTED (new, unaudited): H_inv = {k* <= 15} on the H_10 slice is
    false.  H_inv is the 14 -> 15 successor map; the earlier version of this
    block tested the 15 -> 16 map, which is why it saw agreement at L = 16.
    Exact check of the refutation: 0 mismatches at L = 15, 128 at L = 16,
    first 0^15 1."""
    for L in (15, 16):
        mismatches = []
        for t in product("AC", repeat=L):
            w = "".join(t)
            if not primitive(w):
                continue
            forced, _, _ = forced_successors(w, 14, letters="AC")
            distinct = len(kmers(w, 15)) == L
            ok(distinct == (kstar(w) <= 15),
               f"distinct-15-windows = k*<=15 at L={L} w={w}")
            if forced != distinct:
                mismatches.append(w)
        if L == 15:
            ok(not mismatches, "L=15: H_inv agrees with distinct 15-windows")
        else:
            ok(len(mismatches) == 128,
               f"L=16: exactly 128 counterexamples, got {len(mismatches)}")
            ok(mismatches[0] == "A" * 15 + "C",
               f"first L=16 counterexample is 0^15 1, got {mismatches[0]}")
        print(f"    L={L}: counterexamples to H_inv = distinct 15-windows: "
              f"{len(mismatches)}")


# ------------------------------------------------------------------- block C
W54 = "AGCCCTCTAAGAGTTGGTGCGAAGAGTTGGTGTAAGAGTTGGTGCTGCCCGTTC"


def block_C():
    w = W54
    ok(len(w) == 54, "witness length 54")
    ok(Counter(w) == Counter({"G": 19, "T": 15, "A": 10, "C": 10}),
       "witness letter counts A:10 G:19 C:10 T:15")
    ok(all(v not in (1, 2, 3) for v in Counter(w).values()),
       "witness no letter count 1,2,3")
    ok(primitive(w), "witness primitive (in H_10)")
    ok(max(kmers(w, 13).values()) >= 2, "witness repeated 13-mer")
    ok(kstar(w) == 14, "witness k* = 14 exactly")
    ok(kstar(w) <= 15, "witness in the level-15 class H_inv")
    ok(nonloop_out_max(w) == 3, "witness non-loop out-multiplicity 3 (not R1)")
    # H_inv is the 14 -> 15 successor map (D_15 forces the 14-mer map).
    forced, succ, cyc = forced_successors(w, 14)
    ok(forced, "witness D_15 forces the 14-mer successor map")
    g = "".join(e[0] for e in cyc)
    ok(rotations_equal(g, w), "witness reconstruction is a rotation")
    # A_dag is defined only for 400 <= L <= 4^9 [anchor Section 2].  Under its
    # own defining property the witness is NOT excluded: it has unique 9-mers
    # whose anchor weight is far below 1/20.  So "S in RES" at L = 54 rests on
    # the scope convention A_dag(54) = empty, not on the class definition.
    k9 = kmers(w, 9)
    uniq = [c for c, m in k9.items() if m == 1]
    ok(len(uniq) > 0, "witness has unique 9-mers")
    minW = min(anchor_weight(w, a) for a in uniq)
    ok(minW == Fraction(198254011, 2519424000000000),
       "witness minimum anchor weight is 198254011/2519424000000000")
    ok(minW < Fraction(1, 10 ** 7),
       "witness satisfies A_dag's defining property (min W < 10^-7)")


# ------------------------------------------------------------------- block D
M_MARK = 182
P_MARK = (0, 1, 4, 10)


def marker_word():
    L = 11 * M_MARK
    s = ["A"] * L
    for p in P_MARK:
        s[(p * M_MARK) % L] = "C"
    return "".join(s)


def period_defect(w, p):
    """Minimum Hamming distance from w to a p-periodic word (p | len w)."""
    L = len(w)
    matches = 0
    for r in range(p):
        matches += max(Counter(w[r::p]).values())
    return L - matches


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def block_D():
    S = marker_word()
    T = S[::-1]
    L = len(S)
    ok(L == 2002, "marker length 11*182 = 2002")
    ok(primitive(S) and primitive(T), "marker pair primitive (in H_10)")
    ok(not rotations_equal(S, T), "marker pair in distinct rotation classes")
    ok(max(kmers(S, 13).values()) >= 2 and max(kmers(T, 13).values()) >= 2,
       "marker pair has repeated 13-mers (k* >= 14)")
    ok(kstar(S) == 1091 and kstar(T) == 1091, "marker pair k* = 1091 >= 14")
    ok(kstar(S) > 15, "marker pair outside the level-15 class H_inv")
    ok(nonloop_out_max(S) >= 2 and nonloop_out_max(T) >= 2,
       "marker pair not R1 (so not H_R1, not H_V)")
    ok(min(kmers(S, 9).values()) >= 2 and min(kmers(T, 9).values()) >= 2,
       "marker pair has no unique 9-mer (not A_dag)")
    ok(Counter(S)["G"] == 0 and Counter(T)["G"] == 0,
       "marker pair has no G (not H_ACAG^bal)")
    ok(all(v not in (1, 2, 3) for v in Counter(S).values()),
       "marker no letter count 1,2,3 (SING/C2odd/C3neq reading)")
    for p in divisors(L):
        if 2 * p * p <= L:
            ok(period_defect(S, p) == 4, f"period defect 4 for S, p = {p}")
            ok(period_defect(T, p) == 4, f"period defect 4 for T, p = {p}")
    ok(pair_profile(S) == pair_profile(T),
       "cyclic ordered pair profiles equal at all 2002 lags")
    for k in range(1, M_MARK + 1):
        ok(kmers(S, k) == kmers(T, k), f"k-mer spectra equal at k = {k}")
    # Remark 5.5: the forcedness ambiguity at A^13.
    c14 = kmers(S, 14)["A" * 14]
    ok(c14 == 1946, "A^14 occurs 1946 times")
    succ = Counter((S + S)[i + 14] for i in range(L) if (S + S)[i:i + 14] == "A" * 14)
    ok(succ["A"] == 1942 and succ["C"] == 4,
       "A^14 is followed by A 1942 times and C 4 times")


# ------------------------------------------------------------------- block E
def read_law(S, y):
    """q_S(y) = (1/h) sum_r prod_i K(S_{r+i}, y_i), exactly."""
    h = len(S)
    L = len(y)
    total = Fraction(0)
    for r in range(h):
        term = Fraction(1)
        for i in range(L):
            s = S[(r + i) % h]
            a = y[i]
            term *= Fraction(19, 20) if s == a else Fraction(1, 60)
        total += term
    return total / h


def block_E():
    for L in (2, 3):
        for St in product(LETTERS, repeat=L):
            S = "".join(St)
            for yt in product(LETTERS, repeat=L):
                y = "".join(yt)
                ok(read_law(S, y[::-1]) == read_law(S[::-1], y),
                   f"reversal identity L={L} S={S} y={y}")
    # read-level transpose: M_d(rev y) = M_d(y)^T
    for yt in product("ACG", repeat=4):
        y = "".join(yt)
        for d in range(1, 4):
            Md = Counter((y[j], y[j + d]) for j in range(4 - d))
            Mr = Counter((y[::-1][j], y[::-1][j + d]) for j in range(4 - d))
            ok(Mr == Counter({(b, a): m for (a, b), m in Md.items()}),
               f"lag transpose d={d} y={y}")


# ------------------------------------------------------------------- block F
def block_F():
    q = 3
    letters = LETTERS[:q]
    for L in range(2, 7):
        words = ["".join(t) for t in product(letters, repeat=L)]
        for S in words:
            for k in range(1, L):
                Dk, Dk1 = kmers(S, k), kmers(S, k + 1)
                marg = Counter()
                for c, m in Dk1.items():
                    marg[c[:k]] += m
                ok(marg == Dk, f"marginalisation L={L} S={S} k={k}")
    for L in range(2, 6):
        words = ["".join(t) for t in product(letters, repeat=L)]
        prim = [w for w in words if primitive(w)]
        for S in prim:
            for k in range(1, L):
                DkS, Dk1S = set(kmers(S, k)), set(kmers(S, k + 1))
                if len(DkS) == L:
                    continue
                for g in prim:
                    if len(set(kmers(g, k))) != L:
                        continue
                    contained = (DkS <= set(kmers(g, k))
                                 and Dk1S <= set(kmers(g, k + 1)))
                    ok(not contained,
                       f"propagation L={L} S={S} g={g} k={k}")


# ------------------------------------------------------------------- block G
def block_G():
    K = 3
    x, y, z, w = 15, 15, 16, 17
    S = "A" * x + "C" * y + "A" * z + "C" * w
    S2 = "A" * x + "C" * w + "A" * z + "C" * y
    ok(S != S2, "run-swap pair is a genuine pair")
    ok(primitive(S) and primitive(S2), "run-swap pair primitive (in H_10)")
    ok(max(kmers(S, 13).values()) >= 2 and max(kmers(S2, 13).values()) >= 2,
       "run-swap pair has repeated 13-mers (k* >= 14)")
    for k in range(1, K + 1):
        ok(kmers(S, k) == kmers(S2, k), f"run-swap spectra equal at k = {k}")
    # the naive equal-run choice is imprimitive: A^K C^K A^K C^K = (A^K C^K)^2
    ok(not primitive("A" * K + "C" * K + "A" * K + "C" * K),
       "naive equal-run choice is imprimitive (repair needed)")


# ------------------------------------------------------------------- block H
def block_H():
    L = 2
    reads = ["".join(t) for t in product(LETTERS, repeat=L)]

    def expected_T(S, c):
        qS = {y: read_law(S, y) for y in reads}
        ET = Fraction(0)
        for y in reads:
            T = Fraction(0)
            for x in range(L):
                prod = Fraction(1)
                for i in range(L):
                    prod *= (Fraction(59, 56) if c[i] == y[(x + i) % L]
                             else Fraction(-1, 56))
                T += prod
            ET += qS[y] * T / L
        return ET

    # h = L: the inversion is exact, E[T_c] = m_c/L for every 2-mer.
    S2 = "AC"
    qS = {y: read_law(S2, y) for y in reads}
    ok(sum(qS.values()) == 1, "read law sums to 1 at L=h=2")
    for c in ["".join(t) for t in product(LETTERS, repeat=L)]:
        ok(expected_T(S2, c) == Fraction(kmers(S2, L)[c], L),
           f"h=L: E[T_c] = m_c/L for c={c}")
    # h = L+1: the read wraps inside L, the truth wraps inside h, and the
    # inversion is biased; e.g. for S = ACG and c = AC it is 1/6, not 1/2.
    S3 = "ACG"
    ok(expected_T(S3, "AC") == Fraction(1, 6),
       "h=L+1: E[T_AC] = 1/6 exactly")
    ok(Fraction(kmers(S3, L)["AC"], L) == Fraction(1, 2),
       "h=L+1: m_AC/L = 1/2, so the estimator is biased for h > L")


def main():
    block_A()
    print("[ok] [A] 5% channel algebra, condition numbers and constants")
    block_B()
    print("[ok] [B] H_inv vs the level-15 class (refuted at L=16, exhaustive binary)")
    block_C()
    print("[ok] [C] length-54 witness")
    block_D()
    print("[ok] [D] four-marker family at L=2002")
    block_E()
    print("[ok] [E] reversal identity (exact, L=2,3)")
    block_F()
    print("[ok] [F] marginalisation and propagation (ternary)")
    block_G()
    print("[ok] [G] run-swap spectra")
    block_H()
    print("[ok] [H] h > L inversion bias")
    print(f"OK: all x10-k14 audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
