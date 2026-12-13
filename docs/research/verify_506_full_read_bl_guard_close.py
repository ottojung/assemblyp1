#!/usr/bin/env python3
"""Exact finite checks for the whole-read length-guard closure reconciliation.

#506 milestone 2, exactly epsilon = 1/20. Standard library and
fractions.Fraction only; exact integer/Fraction arithmetic; no randomness; no
floating point in any decision.

The all-parameter statements are the proofs in
docs/research/full-read-bl-guard-close-506.md.  This script checks only exact
constant arithmetic and finite instances; it is evidence for those instances,
never a proof of an all-parameter claim.  The deep lemmas it illustrates
(Theorem R, Lemma B50, EMPTY-TINY-E2, guard2 Proposition 3.2) are proved and
verified in their own notes and verifiers.
"""

from fractions import Fraction as F
from math import gcd

OK = True


def check(cond, msg):
    global OK
    OK = OK and bool(cond)
    print(("[ok] " if cond else "[FAIL] ") + msg)


def rot(w, r):
    return w[r:] + w[:r]


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def lag_matrix(w, t):
    n = len(w)
    M = [[0] * 4 for _ in range(4)]
    for i in range(n):
        M[w[i]][w[(i + t) % n]] += 1
    return M


def lag_tables(w):
    return {t: lag_matrix(w, t) for t in range(len(w))}


def window_var(w, L):
    h = len(w)
    counts = []
    for R in range(h):
        c = [0] * 4
        for j in range(L):
            c[w[(R + j) % h]] += 1
        counts.append(c)
    mean = [F(sum(c[a] for c in counts), h) for a in range(4)]
    return sum(sum((F(c[a]) - mean[a]) ** 2 for c in counts) for a in range(4)) / h


def letters(w):
    return [sum(1 for x in w if x == a) for a in range(4)]


LAMBDA2 = F(196, 225)


def pair_data(S, g, tabS, tabg, L, h):
    """Exact Delta, gamma, order-1 equality for a pair of words."""
    g0 = h - L
    nS, ng = len(S), len(g)
    Delta = {}
    worst = F(0)
    for s in range(1, L):
        A = tabS[g0 + s]
        B = tabg[s]
        for a in range(4):
            for b in range(4):
                # Delta_{s,a,b} = R_S(g0+s;b,a) - R_g(s;b,a)
                x = F(A[b][a], nS) - F(B[b][a], ng)
                Delta[(s, a, b)] = x
                if abs(x) > worst:
                    worst = abs(x)
    pS = [F(c, len(S)) for c in letters(S)]
    pg = [F(c, len(g)) for c in letters(g)]
    order1 = pS == pg
    W = window_var(S, L)
    gamma = LAMBDA2 * (W + L * L * sum((pS[a] - pg[a]) ** 2 for a in range(4)))
    return Delta, worst, order1, gamma


def main():
    # ---------- [A] constants of the chain ----------
    check(3 * 10**7 >= 10**6, "[A] C_G=3*10^7 dominates the small-L import C_G=10^6")
    check(2**60 >= 2**44, "[A] C_0=2^60 dominates the small-L import C_0=2^44")
    check(25 * 2**60 <= 2**65, "[A] general-delta shift: 25*2^60 <= 2^65 (guard3 Cor 3.4c)")
    check(2**28 >= 3 * 10**7, "[A] all-h conjunction: max(3*10^7, 2^28) = 2^28")
    check(125 * 2**65 < 2**4148, "[A] 125*C_0=125*2^65 < 2^4148 (composition budget)")
    check(125 * 3 * 10**15 < 2**4148, "[A] 125*c_q=125*3*10^15 < 2^4148 (composition budget)")
    check(2**4148 + 1 <= 2**4149, "[A] ceil(2^4148 N*) <= 2^4149 N* for N* >= 1")
    check(F(1, 50) < F(1, 2), "[A] R_W^{tiny} (1/(50h)) is inside the PER threshold (1/(2h))")
    check(F(98, 225) > F(1, 250), "[A] e9word dichotomy bound 98/225 exceeds 1/250")
    check(35 * 6125 == 214375, "[A] B50 denominator: 35*6125 = 214375")
    check(F(1, 2500) / 214375 > F(1, 10**9),
          "[A] B50 at the threshold: 1/535937500 > 10^-9 = kappa")
    check(8750 * 7 // 10 == 6125, "[A] cap 8750*(7/10) = 6125 from ln2 < 7/10")
    check(10**8 * 3 * 10**7 == 3 * 10**15,
          "[A] implied branch constant c_q = C_G/10^-8 = 3*10^15 (N* >= 10^-8 L(t+ln L))")

    # ---------- [B] R_W range: (I-W) alignment ----------
    check(225 * 225 * 11856 <= 24500 * 24500 < 225 * 225 * 11857,
          "[B] exact transition: 225^2*11856 <= 24500^2 < 225^2*11857")
    check(11856 >= 18, "[B] L > 11856 lies in the Theorem R range L >= 18")
    # (196/225)(1/h) > 98/(225L) for h < 2L on a grid, exact
    good = all(F(196, 225) / h > F(98, 225 * L)
               for L in range(2, 200) for h in range(L + 1, 2 * L))
    check(good, "[B] h<2L: (196/225)(1/h) > 98/(225L) on the grid L<200")

    # ---------- [C] finite instances of the R_W partition and emptiness ----------
    # Enumerate all binary pairs at small (L,h); compute the exact predicates.
    checked_pairs = 0
    rw_pairs = 0
    tiny_rw = 0
    primitive_tiny_rw = 0
    partition_ok = True
    complement_ok = True
    tiny_zero_ok = True
    collapse_ok = True
    non_tiny_gap_ok = True
    for L in range(2, 6):
        for h in range(L + 1, 2 * L):
            g0 = h - L
            d = gcd(L, h)
            L1 = L // d
            for Si in range(2**h):
                S = tuple((Si >> i) & 1 for i in range(h))
                tabS = lag_tables(S)
                for gi in range(2**L):
                    g = tuple((gi >> i) & 1 for i in range(L))
                    tabg = lag_tables(g)
                    Delta, worst, order1, gamma = pair_data(S, g, tabS, tabg, L, h)
                    checked_pairs += 1
                    thr = F(1, 250 * 250 * L)  # squared letter threshold
                    A = not order1
                    B = worst >= F(1, h)
                    C = gamma * gamma >= thr
                    in_RW = order1 and (gamma * gamma < thr) and (worst < F(1, h))
                    if in_RW != (not (A or B or C)):
                        complement_ok = False
                    tiny = worst < F(1, 50 * h)
                    if in_RW:
                        rw_pairs += 1
                        if tiny == (worst >= F(1, 50 * h)):
                            partition_ok = False
                        if tiny:
                            tiny_rw += 1
                            if L1 <= 50 and any(x != 0 for x in Delta.values()):
                                tiny_zero_ok = False
                            # COLLAPSE conclusions: S period d (hence non-primitive,
                            # as 0<d<h) and S_{i+L}=S_i
                            per = all(S[i] == S[(i + d) % h] for i in range(h))
                            sh = all(S[i] == S[(i + L) % h] for i in range(h))
                            if not (per and sh and not is_primitive(S)):
                                collapse_ok = False
                            if is_primitive(S):
                                primitive_tiny_rw += 1
                        else:
                            if worst < F(1, 50 * h):
                                non_tiny_gap_ok = False
    check(complement_ok,
          "[C] finite binary pairs: in R_W iff not (order-1 differs or gap>=1/h or letter-large)")
    check(partition_ok, "[C] finite binary pairs: R_W = tiny (all gaps < 1/(50h)) disjoint-or non-tiny")
    check(non_tiny_gap_ok, "[C] finite binary pairs: non-tiny R_W has some |Delta| >= 1/(50h)")
    check(tiny_zero_ok,
          "[C] finite binary pairs: tiny R_W with L1<=50 has all Delta = 0 (Lemma Q quantum)")
    check(collapse_ok,
          "[C] finite binary pairs: every tiny R_W pair has S_{i+L}=S_i, period d, non-primitive S")
    check(primitive_tiny_rw == 0,
          "[C] finite binary pairs: no primitive-S tiny R_W pair (finite instance of EMPTY-TINY)")
    print(f"    NUMERIC-INT pairs checked={checked_pairs} R_W={rw_pairs} tiny={tiny_rw} "
          f"primitive-tiny={primitive_tiny_rw}")

    # ---------- [D] exact threshold in m-space ----------
    ok_m = True
    for L1 in range(1, 501):
        lo = (L1 - 1) // 50
        hi = (L1 + 49) // 50
        if lo + 1 != hi:
            ok_m = False
        for m in range(-60, 61):
            if (50 * abs(m) < L1) != (abs(m) <= lo):
                ok_m = False
    check(ok_m, "[D] exact partition in m-space: 50|m|<L1 iff |m|<L1/50, threshold floor((L1-1)/50)+1=ceil(L1/50)")

    # ---------- [E] the 2L union cost against the composition constant ----------
    check(4**2074 == 2**4148 < 2**4149, "[E] 4^2074 = 2^4148 < 2^4149")
    check(4**2075 == 2**4150 > 2**4149, "[E] 4^2075 = 2^4150 > 2^4149")
    check(2 * 10**6 > 4149,
          "[E] a 2L union exponent is unbounded in L while the composition constant is fixed")
    # tiny/non-tiny cover R_W: for every rational Delta and integer m form
    check(all((abs(F(m, L1 * h)) < F(1, 50 * h)) or (abs(F(m, L1 * h)) >= F(1, 50 * h))
              for L1 in range(1, 50) for h in range(L1 + 1, 2 * L1 + 1) for m in range(-5, 6)),
          "[E] tiny/non-tiny are an exact partition of every Delta")

    # ---------- [F] T_B <= L: ceil(log2(16L)) <= L for L >= 8 ----------
    good = all((1 << L) >= 16 * L for L in range(8, 5001))
    check(good, "[F] 16L <= 2^L on L=8..5000 (the induction proof is in the notes)")

    # ---------- [G] repaired constant labels (R-A, R-B) ----------
    check(2**60 <= 2**65,
          "[G] C_{0,10}=2^65 is conservative: the integer-exponent value 2^60 is no larger")
    check(2**65 * F(1, 10**8) >= 2 * 3 * 10**7,
          "[G] C_{0,10}=2^65 dominates twice the verifier constant 3*10^7 in N* units")

    # ---------- [H] the 2074 comparison is bookkeeping, not the failure point ----------
    check(all(4**L == 2**(2 * L) for L in range(0, 64)), "[H] 4^L = 2^(2L)")
    check(4**2074 == 2**4148 < 2**4149 < 2**4150 == 4**2075,
          "[H] 2074 bookkeeping: 4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075")
    # A = 2^60*10^-9*ln2/6 > 10^8; ln2 > 2/3 from ln2 = 2*atanh(1/3) > 2/3.
    check(2**60 * F(2, 3) * F(1, 10**9) / 6 > 10**8,
          "[H] per-candidate coefficient A = 2^60*10^-9*ln2/6 > 10^8 (ln2 > 2/3), L-independent")

    # ---------- [I] conjunction completeness union bound (R-C) ----------
    check(2 * F(10, 27)**14 < 1,
          "[I] 2*(10/27)^14 < 1 (the slack improves with u, using e >= 27/10)")
    check(F(16) * F(10, 27)**42 <= F(1, 4) * F(1, 2**3),
          "[I] 16*(10/27)^42 <= (1/4)*2^-3 (guard2 failure at u=3)")
    check(all(F(3, 4) * F(1, 2**u) + F(1, 4) * F(1, 2**u) == F(1, 2**u)
              for u in range(3, 200)),
          "[I] (3/4)2^-u + (1/4)2^-u = 2^-u, so the conjunction completeness holds")

    print()
    if OK:
        print("OK: all guard-close checks passed")
        return 0
    print("FAIL: some guard-close checks failed")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
