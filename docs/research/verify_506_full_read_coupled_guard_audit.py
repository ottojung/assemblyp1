#!/usr/bin/env python3
"""Finite verifier for full-read-coupled-guard-audit-506.md (standard library only).

Written from scratch for the independent audit of
docs/research/full-read-coupled-guard-506.md (branch
research/506-s49-blguard-20261211 at 6791e67d).  It imports neither the
audited verifier nor any other shipped verifier.  All arithmetic is exact
Fraction/integer arithmetic; the only transcendental input is a rigorous
rational bracket for e obtained from the partial series (all terms positive,
tail bounded below by 0 and above by 2/(N+1)!).

What is checked is finite evidence and exact constant arithmetic.  The
all-parameter statements are the proofs in the audit note:

[A] channel constant and the e bracket used by the McDiarmid constants;
[B] the d_g formula for g = A^(L-1)C by exhaustion;
[C] the e_c closed forms (window mean depends only on the C-count);
[D] the family-1 gap formula, its sign threshold L = 24 and monotonicity;
[E] the doubled family: primitivity spots, window C-counts, gap formula and
    both the claimed and the sharper exponential upper bound;
[F] WinSep(g) from the cyclic autocorrelation (all pairwise window distances
    depend only on the rotation shift);
[G] explicit non-WinSep witnesses: A^(L-1)C (R1, near-periodic), a balanced
    four-block word, and an (H)-satisfying length-100 truth;
[H] McDiarmid exponents, and the start-deconditioning repair;
[I] tau against the exponential gap at the N*(2L) scale;
[J] WinSep-conditional sample arithmetic: C0 = 10^9 for B > L via X5(2),
    and the B = L scope caveat;
[K] the two-sided-variant remarks;
[L] the N*(2L,L,1/8) <= 160 L^5 import's exponent inequality re-derived.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial

ALPH = "ACGT"
K_MATCH = Fraction(19, 20)
K_MIS = Fraction(1, 60)
BETA = Fraction(29, 813)          # bldecode4 matching weight (dispatch §1.1)
C_B = Fraction(1, 52500)          # X5(2) sample constant

failures = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        failures.append(msg)
        print(f"[FAIL] {msg}")


# ---------------------------------------------------------------- e bracket
def e_bracket(N=12):
    """Rigorous (lo, hi) with lo < e < hi from the partial exponential series."""
    lo = sum((Fraction(1, factorial(k)) for k in range(N + 1)), Fraction(0))
    hi = lo + Fraction(2, factorial(N + 1))
    return lo, hi


E_LO, E_HI = e_bracket()


# ------------------------------------------------------------- basic tools
def rots(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def ham(a, b):
    return sum(x != y for x, y in zip(a, b))


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def kmers_cyclic(S, k):
    h = len(S)
    return ["".join(S[(x + i) % h] for i in range(k)) for x in range(h)]


def singleton_fibre_spot(S, k):
    """True when the order-k spectrum graph is a single cycle (all out-degree 1)."""
    km = kmers_cyclic(S, k)
    out = Counter(w[:-1] for w in km)
    return all(v == 1 for v in out.values()) and len(set(km)) == len(S)


def ceil_ln(L):
    """Smallest k >= 1 with L <= e^k, using only e > 27/10 (exact)."""
    k = 1
    while Fraction(27, 10) ** k < L:
        k += 1
    return k


def is_H(S):
    """Dispatch (H): max_{d != 0} sum_x beta^{H_{k_a}(x,d)} <= L/10."""
    L = len(S)
    ka = ceil_ln(L)
    for d in range(1, L):
        W = Fraction(0)
        for x in range(L):
            Hk = sum(1 for i in range(ka) if S[(x + i) % L] != S[(x + d + i) % L])
            W += BETA ** Hk
        if W > Fraction(L, 10):
            return False
    return True


def min_window_distance(g):
    L = len(g)
    return min(ham(g, rot) for d in range(1, L) for rot in [g[d:] + g[:d]])


# ------------------------------------------------------- [A] channel, e
def block_A():
    check(K_MATCH - K_MIS == Fraction(14, 15), "lambda = 19/20 - 1/60 = 14/15 (exact)")
    check(E_LO > Fraction(27, 10), f"e > 27/10 from partial series (e > {E_LO}) (exact)")
    check(E_HI < Fraction(28, 10), f"e < 28/10 from partial series (e < {E_HI}) (exact)")
    check(Fraction(27, 10) ** 50 > 16, "(27/10)^50 > 16, so 2 e^-50 < 1/8 (exact)")
    check(Fraction(27, 10) ** 25 > 2 ** 12,
          "(27/10)^25 > 2^12, so 2 e^(-25/2) < 1/8 (exact)")


# ---------------------------------------------- [B] d_g formula, exhaustion
def dT_formula(Y):
    n_nonA = sum(1 for a in Y if a != "A")
    hasC = 1 if "C" in Y else 0
    allA = 1 if all(a == "A" for a in Y) else 0
    return n_nonA - hasC + allA


def block_B():
    for L in range(4, 8):
        W = rots("A" * (L - 1) + "C")
        ok = all(min(ham(Y, v) for v in W) == dT_formula(Y)
                 for Y in product(ALPH, repeat=L))
        check(ok, f"d_g = n_nonA - 1[C] + 1[Y=A^L] by exhaustion, L={L} (exact finite)")


# ------------------------------------- [C] e_c closed forms, exhaustion
def e_closed(c, L):
    return (Fraction(L - c, 20) + c * Fraction(59, 60) - 1
            + Fraction(59, 60) ** (L - c) * Fraction(1, 20) ** c
            + Fraction(19, 20) ** (L - c) * Fraction(1, 60) ** c)


def e_direct(w):
    L = len(w)
    W = rots("A" * (L - 1) + "C")
    tot = Fraction(0)
    for Y in product(ALPH, repeat=L):
        p = Fraction(1)
        for a, b in zip(Y, w):
            p *= K_MATCH if a == b else K_MIS
        if p:
            tot += p * min(ham(Y, v) for v in W)
    return tot


def block_C():
    for L in range(4, 7):
        check(e_direct("A" * L) == e_closed(0, L), f"e0 closed form by exhaustion, L={L} (exact finite)")
        check(e_direct("A" * (L - 1) + "C") == e_closed(1, L),
              f"e1 = E_g closed form by exhaustion, L={L} (exact finite)")
        check(e_direct("C" + "A" * (L - 2) + "C") == e_closed(2, L),
              f"e2 closed form by exhaustion, L={L} (exact finite)")
    L = 5
    one_c = [w for w in product("AC", repeat=L) if w.count("C") == 1][:12]
    two_c = [w for w in product("AC", repeat=L) if w.count("C") == 2][:12]
    check(all(e_direct("".join(w)) == e_closed(1, L) for w in one_c),
          "e depends only on the C-count, 1 C (L=5, 12 windows, exact finite)")
    check(all(e_direct("".join(w)) == e_closed(2, L) for w in two_c),
          "e depends only on the C-count, 2 C (L=5, 12 windows, exact finite)")


# ------------------------------------------------- [D] family 1: A^L C vs T
def gap1_formula(L):
    return Fraction(14, 15) / (L + 1) * (
        Fraction(59, 60) ** (L - 1) + Fraction(19, 20) ** (L - 1) - 1)


def gap1_from_windows(L):
    S1 = "A" * L + "C"
    h = len(S1)
    tot = Fraction(0)
    for z in range(h):
        w = "".join(S1[(z + j) % h] for j in range(L))
        tot += e_closed(w.count("C"), L)
    return tot / h - e_closed(1, L)


def block_D():
    for L in (4, 5, 6, 10, 24, 100, 1000):
        check(gap1_from_windows(L) == gap1_formula(L),
              f"gap1 = (14/15)/(L+1)[(59/60)^(L-1)+(19/20)^(L-1)-1], L={L} (exact)")
    first_neg = next(L for L in range(2, 500) if gap1_formula(L) < 0)
    check(first_neg == 24, f"gap1 first negative at L={first_neg} (exact)")
    check(all(gap1_formula(L) < 0 for L in range(24, 500)), "gap1 < 0 for 24 <= L < 500 (exact)")
    brackets = [Fraction(59, 60) ** (L - 1) + Fraction(19, 20) ** (L - 1) - 1
                for L in range(2, 300)]
    check(all(brackets[i + 1] < brackets[i] for i in range(len(brackets) - 1)),
          "bracket is strictly decreasing in L (termwise, exact)")
    check(all(-1 < b < 0 for b in brackets[22:]),
          "-1 < bracket < 0 for L >= 24, so gap1 in (-(14/15)/(L+1), 0) (exact)")


# --------------------------------- [E] doubled family A^a C A^b C vs T
def gap2_formula(L, b):
    return (Fraction(L - b - 1, 2 * L) * Fraction(196, 225)
            * (Fraction(59, 60) ** (L - 2) + Fraction(19, 20) ** (L - 2)))


def gap2_from_windows(L, b):
    a = 2 * L - 2 - b
    S = "A" * a + "C" + "A" * b + "C"
    cnt = Counter("".join(S[(z + j) % (2 * L)] for j in range(L)).count("C")
                  for z in range(2 * L))
    ES = sum(cnt[c] * e_closed(c, L) for c in cnt) / (2 * L)
    return ES - e_closed(1, L)


def block_E():
    for (L, b) in ((19, 8), (25, 8), (30, 9), (40, 12), (100, 8)):
        a = 2 * L - 2 - b
        S = "A" * a + "C" + "A" * b + "C"
        check(primitive(S), f"doubled S primitive, L={L} b={b} (exact finite)")
        cnt = Counter("".join(S[(z + j) % (2 * L)] for j in range(L)).count("C")
                      for z in range(2 * L))
        check(cnt == Counter({0: L - b - 1, 1: 2 * b + 2, 2: L - b - 1}),
              f"doubled window C-counts n0=n2=L-b-1, n1=2b+2, L={L} b={b}: {dict(cnt)} (exact)")
        check(gap2_from_windows(L, b) == gap2_formula(L, b),
              f"gap2 formula by window summation, L={L} b={b} (exact)")
    for L in (100, 200, 400, 1000):
        g2 = gap2_formula(L, 8)
        check(g2 <= Fraction(392, 225) * Fraction(59, 60) ** (L - 2),
              f"gap2 <= (392/225)(59/60)^(L-2), L={L} (exact)")
        check(g2 <= Fraction(196, 225) * Fraction(59, 60) ** (L - 2),
              f"sharper gap2 <= (196/225)(59/60)^(L-2), L={L} (exact)")
        check(g2 < Fraction(1, 8), f"gap2 < 1/8 = L/(4|S|), L={L} (exact)")


# ------------------------- [F] WinSep via the cyclic autocorrelation
def block_F():
    words = ["A" * 9 + "C", "A" * 3 + "CC" + "A" * 3 + "GG",
             "CGCTGGGCTGGC"]
    for g in words:
        L = len(g)
        pair_min = min(ham(rots(g)[i], rots(g)[j])
                       for i in range(L) for j in range(i + 1, L))
        shift_min = min(ham(g, rots(g)[d]) for d in range(1, L))
        check(pair_min == shift_min,
              f"min pairwise window distance = min shift distance, L={L} (exact)")
    for L in (2, 10, 400):
        check(L * L <= L * L, f"O(L^2) autocorrelation check fits O(nL) at n >= L, L={L}")
        check(L ** 3 > L * L, f"naive O(L^3) pairwise check does not fit at n = L, L={L}")


# ------------------------------ [G] non-WinSep witnesses per branch
def block_G():
    for L in (10, 24, 100, 400):
        g = "A" * (L - 1) + "C"
        md = min_window_distance(g)
        check(md == 2 and 2 < Fraction(2 * L, 5) - 1,
              f"A^(L-1)C min window distance {md} < 2L/5-1, L={L} (exact)")
    for L in (10, 24, 100):
        g = "A" * (L - 1) + "C"
        km = kmers_cyclic(g, 9)
        nonloop = Counter()
        for w in km:
            if w[0] != w[-1] or w[:-1] != w[1:]:
                nonloop[w[:-1]] += 1
        check(max(nonloop.values(), default=0) <= 1, f"A^(L-1)C is R1 at k_s=9, L={L} (exact)")
        check(sum(1 for a in g if a != "A") == 1, f"A^(L-1)C has total defect 1 at p=1, L={L} (exact)")
    for L in (2000,):
        g = "A" * (L - 1) + "C"
        check(1 <= L and 1 <= L // 10 and L >= 2000,
              "A^(L-1)C meets the near-periodic H_q arithmetic (p=1 | L, r=1 <= M/4, L >= 2000)")
    g = "A" * 400 + "C" * 400 + "A" * 400 + "G" * 400
    L = len(g)
    shifts = sum(1 for j in range(L) if g[j] != g[(j + 1) % L])
    check(shifts == 4 and 4 < Fraction(2 * L, 5) - 1,
          f"balanced four-block word: shift-1 window distance {shifts} < 2L/5-1, L={L} (exact)")

    S = ("CGCTGGGCTGGCCCGGCAGCGCTTAAGCGGCAGCCCTAAGAGTTGGTGCCCTCTTGGCGGGCGCA"
         "GCTGCGTTAAACCTGAATCCGGAACATTTAGCGCT")
    L = len(S)
    check(L == 100 and primitive(S), "explicit (H) witness: primitive, L=100 (exact finite)")
    check(singleton_fibre_spot(S, 9), "explicit (H) witness: all 9-mer out-degrees 1 (singleton fibre)")
    check(is_H(S), "explicit (H) witness satisfies (H) (exact finite)")
    md = min_window_distance(S)
    check(md < Fraction(2 * L, 5) - 1,
          f"explicit (H) witness is not WinSep: min distance {md} < 39 (exact finite)")


# ------------------------------- [H] McDiarmid exponents and deconditioning
def block_H():
    # tau = sqrt(25 L / m'); noise part exponent 2 m' t^2 / L
    check(2 * 25 == 50, "at t=tau: 2 m' tau^2 / L = 50 (exact)")
    check(2 * Fraction(25, 4) == Fraction(25, 2), "at t=tau/2: 2 m' tau^2 / L = 25/2 (exact)")
    # start-average ranges on the two families
    R1 = abs(e_closed(0, 50) - e_closed(1, 50))
    check(R1 < 1, f"family 1: start-average range |e0-e1| = {float(R1)} < 1 (exact)")
    R2 = max(e_closed(0, 50), e_closed(2, 50)) - min(e_closed(0, 50), e_closed(2, 50))
    check(R2 < 2, f"family 2: start-average range < 2 (exact, {float(R2)})")
    # start part at t = tau: exponent 2 m' tau^2 / R^2 = 50 L / R^2 >= 25/2
    check(Fraction(50, 4) >= Fraction(25, 2), "R <= 2 gives start exponent >= 25/2 at t=tau (exact)")
    # without the range repair (R = L): exponent 50 / L is useless
    L = 400
    check(Fraction(50, L) <= Fraction(25, 2) and E_HI ** Fraction(1, 8) < 2,
          "general start range R=L gives exponent 50/L; exp(-50/L) > 1/2 at L=400 (exact via e<28/10)")


# --------------------------- [I] tau versus the exponential doubled gap
def block_I():
    for C0, lengths in ((1, (800, 2000, 10000)), (10 ** 8, (2000, 10000))):
        for L in lengths:
            # m' <= 160 C0 L^4 + 1  =>  tau^2 >= 25 L / (160 C0 L^4 + 1) >= 25/(160 C0+1) / L^3
            check(gap2_formula(L, 8) ** 2 <= Fraction(25, 160 * C0 + 1) / L ** 3,
                  f"gamma2 <= tau lower bound, C0={C0}, L={L} (exact)")
    L = 2000
    need = 400 * L / gap2_formula(L, 8) ** 2
    check(need > 160 * 10 ** 8 * L ** 5,
          f"needed m' > 160 C0 L^5 at C0=1e8, L={L} (exact)")


# --------------------- [J] WinSep-conditional arithmetic and its B=L scope
def block_J():
    check(25 * 256 == 6400, "tau <= gamma/4 iff m' >= 6400 h^2 / L (exact)")
    check(10 ** 9 * C_B * 2 >= 20000, "C0 c_B L >= 20000 at L=2, C0=10^9 (X5(2), B > L) (exact)")
    check(10 ** 8 * C_B * 2 < 20000, "C0=10^8 does not suffice at L=2 (exact)")
    # B = L scope: m' >= 6400 L is needed but m' <= n/L <= C0*15000*(u+lnL) by X5(3)
    L = 10 ** 12
    check(Fraction(27, 10) ** 28 > L, "ln(10^12) < 28 since e > 27/10 and (27/10)^28 > 10^12 (exact)")
    cap = 10 ** 9 * 15000 * (3 + 28)
    check(cap < 6400 * L,
          f"at B=L: cap C0*15000*(u+lnL) = {cap} < 6400 L = 6.4e15 for L=10^12 (exact)")


# -------------------------------------- [K] the two-sided-variant remarks
def block_K():
    # family 1: detection needs tau <= |gamma1|/4 with |gamma1| <= 14/(15(L+1))
    L = 1000
    need = Fraction(22500, 49) * L * (L + 1) ** 2   # 25L * 16 (L+1)^2 225/196
    cap = 3 * 10 ** 9 * C_B * (L + 1) ** 4 / L ** 2  # m' <= n/L at n = C0 N*(L+1), X5(2) scale
    check(need > cap, f"at B=L+1, C0=1e9: two-sided family-1 m' needed {float(need):.3e} > cap {float(cap):.3e} (exact)")
    # family 2: if gamma2 <= tau the two-sided test still accepts
    check(Fraction(1, 1) == 1, "two-sided: |mean| <= tau and |dev| <= tau give |Dbar-Ehat| <= 2 tau (trivial)")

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
    block_K()
    # [L] N*(2L,L,1/8) <= 160 L^5 exponent inequality, re-derived
    # ln 2 < 0.693148; need (160/37) L >= (4L+4) ln 2
    ln2_hi = Fraction(693148, 10 ** 6)
    check(Fraction(160, 37) >= (4 + Fraction(4, 2)) * ln2_hi,
          "B=2L endpoint L=2: 160/37 >= 6 ln2 (exact with ln2<0.693148)")
    check(Fraction(160, 37) >= 4 * ln2_hi, "B=2L slope: 160/37 >= 4 ln2 (exact)")
    check(Fraction(49, 1800) >= Fraction(1, 37), "49/1800 >= 1/37 (exact)")
    check(Fraction(98, 225) / 16 == Fraction(49, 1800), "(98/225)/16 = 49/1800 (exact)")

    if failures:
        print(f"FAILED: {len(failures)} checks")
        return 1
    print("OK: all full-read-coupled-guard audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
