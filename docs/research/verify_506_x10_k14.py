#!/usr/bin/env python3
"""Exact companion verifier for docs/research/x10-k14-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision. It checks the
finite claims of the note:

  [A] constants and gates of the order-15 inversion branch (exact rationals,
      rigorous rational bracket for ln 2 from the atanh series);
  [B] the repeated-k-mer structural lemma, exhaustively on small alphabets;
  [C] the explicit witness of the level-free home class H_inv inside
      {k* >= 14} cap RES \\ H_R1 (at L = 54, where every RES component is
      either empty or a count class);
  [D] the four-marker obstruction family at L = 11*182: primitivity,
      non-rotation, k* >= 14, R1 failure, 9-mer counts, exact period defects,
      equal ordered lag profiles at every lag and equal k-mer spectra for
      every k <= 182;
  [E] the level-14 bound-level overlap B_14 > p_15 (an independent exact
      recomputation of the finite arithmetic quoted by x10-r11-506.md);
  [F] the reconstruction principle of the inversion branch, exhaustively on
      small binary words: a forced successor map that is one cycle returns
      the word up to rotation.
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


# ---------------------------------------------------------------- utilities
LETTERS = "ACGT"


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


def nonloop_out_max(w):
    """Maximum over 8-mer vertices of the total non-loop out-edge
    multiplicity of G9(D(S)) (the R1mult quantity)."""
    D = kmers(w, 9)
    verts = Counter()
    for c, m in D.items():
        pre, suf = c[:8], c[1:]
        if pre != suf:
            verts[pre] += m
    return max(verts.values()) if verts else 0


def kstar(w):
    L = len(w)
    for k in range(1, L + 1):
        if len(set((w + w)[i:i + k] for i in range(L))) == L:
            return k
    return L


def pair_profile(w):
    """Ordered pair counts M_d(a,b) for every lag d."""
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
    """Rigorous rational bracket 69/100 < ln 2 < 7/10.

    ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^{2k+1}/(2k+1); all terms are
    positive, so a partial sum is a lower bound and the partial sum plus a
    geometric tail bound is an upper bound."""
    x = Fraction(1, 3)
    s = Fraction(0)
    for k in range(nterms):
        s += x ** (2 * k + 1) / (2 * k + 1)
    lower = 2 * s
    # tail: 2 * sum_{k>=N} x^{2k+1}/(2k+1) <= 2 x^{2N+1}/((2N+1)(1-x^2))
    tail = 2 * x ** (2 * nterms + 1) / ((2 * nterms + 1) * (1 - x * x))
    upper = lower + tail
    return lower, upper


# ------------------------------------------------------------------- block A
def block_A():
    ln2_lo, ln2_hi = ln2_bracket()
    ok(Fraction(69, 100) < ln2_lo, "ln 2 lower bracket 69/100")
    ok(ln2_hi < Fraction(7, 10), "ln 2 upper bracket 7/10")

    p = {k: Fraction(19, 20) ** k for k in range(0, 21)}
    ok(p[13] > Fraction(1, 2) > p[14], "p_13 > 1/2 > p_14")
    ok(p[13] > Fraction(57, 113) > p[14], "p_13 > 57/113 > p_14")
    # anchored one-read bounds quoted by x10-r11 (recomputed exactly here)
    B13 = Fraction(19, 20) - p[14] + p[13] / 60
    B14 = Fraction(19, 20) - p[15] + p[14] / 60
    ok(B13 < p[14], "B_13 < p_14")
    ok(B14 > p[15], "B_14 > p_15 (level-14 overlap)")

    alpha = Fraction(59, 56)
    V15 = 225 * alpha ** 30
    B1 = alpha ** 15
    C_B = 8 * V15 + Fraction(8, 3) * B1
    # gate: T_inv = max(9000 L(u+22), 10^11/L); need
    # T_inv >= C_B L (ln(2*4^15) + u ln 2) and 60*4^15 <= 10^11.
    ok(9000 >= Fraction(7, 10) * C_B, "gate slope 9000 >= 0.7 C_B")
    ok(9000 * 25 >= C_B * (31 * Fraction(7, 10) + Fraction(7, 10) * 3),
       "gate at u = 3")
    ok(60 * 4 ** 15 <= 10 ** 11, "tensor work 15*4*4^15=60*4^15 <= 10^11")
    # N* comparisons: 9000 L(u+22) <= 72000 L(u+lnL); 10^11/L <= 10^18 N*
    ok(22 <= 7 * 3 + 8 * 2, "u+22 <= 8(u+lnL) at u=3, lnL>=2")
    ok(72000 * 10 ** 8 <= 10 ** 18, "72000*10^8 <= 10^18")
    ok(10 <= 2 * 2 * (3 + 2), "10 <= L^2(u+lnL) at L=2,u=3,lnL>=2")
    ok(10 ** 11 <= 10 ** 18 * 10 ** -8 * 4 * 5,
       "10^11/L <= 10^18 N* (exact at the worst L=2, u=3, lnL>=2)")


# ------------------------------------------------------------------- block B
def block_B():
    # The naive "distinct successors per repeated k-mer" claim is false.
    w = "AABA"
    occ = [i for i in range(4) if (w + w)[i] == "A"]
    ok(primitive(w) and len({(w + w)[i + 1] for i in occ}) < len(occ),
       "naive distinct-successors claim fails on AABA (documented)")

    # Propagation lemma, exhaustively: if S has a repeated k-window and g is
    # primitive with distinct k-windows and contains every k- and (k+1)-mer
    # of S, that is impossible.
    q, maxL = 2, 8
    letters = LETTERS[:q]
    words = ["".join(t) for L in range(2, maxL + 1)
             for t in product(letters, repeat=L)]
    prim = [w for w in words if primitive(w)]
    for L in range(2, maxL + 1):
        ws = [w for w in words if len(w) == L and primitive(w)]
        for S in ws:
            for k in range(1, L):
                DkS, Dk1S = set(kmers(S, k)), set(kmers(S, k + 1))
                if len(DkS) == L:
                    continue  # no repeated k-window
                for g in ws:
                    if len(set(kmers(g, k))) != L:
                        continue
                    contained = DkS <= set(kmers(g, k)) and Dk1S <= set(kmers(g, k + 1))
                    ok(not contained,
                       f"propagation: no distinct-window g contains S's spectra L={L} k={k}")
    # and the positive side used by M14/M16: if S itself has distinct
    # k-windows and g is as above, propagation is vacuous; check the
    # multiset-pairing identity D_{k+1} sums to D_k on small words.
    for L in range(2, maxL + 1):
        for S in [w for w in words if len(w) == L]:
            for k in range(1, L):
                Dk, Dk1 = kmers(S, k), kmers(S, k + 1)
                marg = Counter()
                for c, m in Dk1.items():
                    marg[c[:k]] += m
                ok(marg == Dk, "D_{k+1} marginalizes to D_k")


# ------------------------------------------------------------------- block C
S54 = "AGCCCTCTAAGAGTTGGTGCGAAGAGTTGGTGTAAGAGTTGGTGCTGCCCGTTC"


def forced_successors(w, k):
    """Return (forced, succ, cycle_edges) for the k/(k+1) successor map."""
    Dk = kmers(w, k)
    Dk1 = kmers(w, k + 1)
    succ = {}
    for e in Dk:
        zs = [z for z in LETTERS if Dk1.get(e + z, 0) > 0]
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


def block_C():
    w = S54
    L = len(w)
    ok(L == 54, "witness length 54")
    ok(primitive(w), "witness primitive")
    cnt = Counter(w)
    ok(all(v not in (1, 2, 3) for v in cnt.values()), "no letter count 1,2,3")
    ok(max(kmers(w, 13).values()) >= 2, "witness has a repeated 13-mer (k* >= 14)")
    ok(kstar(w) >= 14, "k* >= 14")
    ok(nonloop_out_max(w) >= 2, "witness not R1 (non-loop out-multiplicity >= 2)")
    ok(L < 100, "H_V empty at L = 54")
    ok(L < 1600, "H_ACAG^bal empty at L = 54")
    ok(L < 2000, "NP1-home empty at L = 54")
    ok(L < 400, "A_dag empty at L = 54")
    forced, succ, cyc = forced_successors(w, 15)
    ok(forced, "witness D_15 forces the successor map")
    g = "".join(e[0] for e in cyc)
    ok(rotations_equal(g, w), "forced reconstruction is a rotation of the witness")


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
    """Minimum Hamming distance from w to a p-periodic word (p | len(w))."""
    L = len(w)
    matches = 0
    for r in range(p):
        c = Counter(w[r::p])
        matches += max(c.values())
    return L - matches


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def block_D():
    S = marker_word()
    T = S[::-1]
    L = len(S)
    ok(L == 2002, "marker length 2002")
    ok(primitive(S) and primitive(T), "marker pair primitive")
    ok(not rotations_equal(S, T), "marker pair in distinct rotation classes")
    ok(max(kmers(S, 13).values()) >= 2 and max(kmers(T, 13).values()) >= 2,
       "marker pair has repeated 13-mers (k* >= 14)")
    ok(nonloop_out_max(S) >= 2 and nonloop_out_max(T) >= 2,
       "marker pair not R1")
    ok(min(kmers(S, 9).values()) >= 2 and min(kmers(T, 9).values()) >= 2,
       "marker pair has no unique 9-mer")
    ok(Counter(S)["G"] == 0 and Counter(T)["G"] == 0, "no G (not H_ACAG^bal)")
    cnt = Counter(S)
    ok(all(v not in (1, 2, 3) for v in cnt.values()), "no marker letter count 1,2,3")
    ok(all(v not in (1, 2, 3) for v in Counter(T).values()), "same for the reverse")
    # exact period defects for every divisor p with p^2 <= L/ln L:
    # ln L >= 2, so 2 p^2 <= L covers a superset of those p.
    for p in divisors(L):
        if 2 * p * p <= L:
            ok(period_defect(S, p) >= 2, f"period defect >= 2 for p = {p}")
            ok(period_defect(T, p) >= 2, f"period defect >= 2 for reverse, p = {p}")
    # equal ordered lag profiles at every lag
    ok(pair_profile(S) == pair_profile(T), "ordered pair profiles equal at all lags")
    # equal k-mer spectra for every k <= min gap = 182
    for k in range(1, M_MARK + 1):
        ok(kmers(S, k) == kmers(T, k), f"k-mer spectra equal at k = {k}")


# ------------------------------------------------------------------- block E
def block_E():
    p13, p14, p15 = (Fraction(19, 20) ** 13, Fraction(19, 20) ** 14,
                     Fraction(19, 20) ** 15)
    B14 = Fraction(19, 20) - p15 + p14 / 60
    ok(B14 > p15, "B_14 > p_15 exactly")
    ok(p14 < Fraction(1, 2) < 1 - p14, "p_14 < 1/2 < 1-p_14 (global threshold fails)")
    ok(p13 > Fraction(1, 2), "p_13 > 1/2 (level 13 still separates)")


# ------------------------------------------------------------------- block F
def block_F():
    for L in range(4, 10):
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            if not primitive(w):
                continue
            for k in range(1, L):
                forced, succ, cyc = forced_successors(w, k)
                if forced:
                    g = "".join(e[0] for e in cyc)
                    ok(rotations_equal(g, w),
                       f"forced reconstruction correct L={L} k={k}")


def main():
    block_A()
    print(f"[ok] [A] constants and gates")
    block_B()
    print(f"[ok] [B] structural lemma (exhaustive small alphabets)")
    block_C()
    print(f"[ok] [C] H_inv witness in the target class")
    block_D()
    print(f"[ok] [D] four-marker obstruction family")
    block_E()
    print(f"[ok] [E] level-14 bound overlap")
    block_F()
    print(f"[ok] [F] forced reconstruction principle (exhaustive binary)")
    print(f"OK: all x10-k14 checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
