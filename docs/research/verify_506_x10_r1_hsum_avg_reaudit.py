#!/usr/bin/env python3
"""Exact checker for the focused re-audit of repairs R-HA1-R-HA9.

Re-audit of the repairs that x10-r1-hsum-avg-audit-506.md applied to
x10-r1-hsum-avg-506.md (and of the gap-map entry that cites the note).
Standard library only; exact integers and Fractions; no floating point
in any decision; no randomness.

Sections:
  [A] R-HA1  local window scope: gaps >= R, including R = B0 = 2000 at L = 12000
  [B] R-HA2  Fourier constant chain: S2 >= 1475/18 gives 0.84 S2^2, S2 >= 81 does not
  [C] R-HA3  RES-FAIL case 2: the displayed event max_r Dbar_r > 0 is the one proved
  [D] R-HA4  RES-FAIL failure quantifier: along a subsequence
  [E] R-HA5  SPECTRUM-FAIL candidate count L - 2 - 2 B0
  [F] R-HA6  "identically distributed": exact counterexample at a scaled instance
  [G] R-HA7  section 6 wording: argmax screen, not "cannot be identified"
  [H] R-HA8  Sudakov separation constant renamed alpha_0
  [I] R-HA9  residue gap Theta(1/ell) qualified by ell_min/ell_max >= 1/2
  [J] gap-map entry: no refuted form left
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

CHECKS = 0

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = ROOT / "docs" / "research"


def norm(text):
    """Collapse whitespace so phrases can be matched across line breaks."""
    return " ".join(text.split())


def check(cond, label=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


# ---------------------------------------------------------------- helpers

def c_positions(L, x, a):
    """C-set of the 3C word with gaps (x, a, L-x-a), first C at 0."""
    return [0, x % L, (x + a) % L]


def window_offsets(L, x, a, R):
    """Multiset of length-R cyclic windows, encoded by the C offsets inside."""
    pos = c_positions(L, x, a)
    cnt = Counter()
    for t in range(L):
        cnt[tuple(sorted((p - t) % L for p in pos if (p - t) % L < R))] += 1
    return cnt


def ones_profile(L, x, a, R):
    """Number of windows of each Hamming weight (complete for a 3C word)."""
    prof = Counter()
    for offs, mult in window_offsets(L, x, a, R).items():
        prof[len(offs)] += mult
    return prof


# ---------------------------------------------------------------- [A] R-HA1

def test_A():
    # The explicit branch-scale pair: R = B0 = 2000 > L/7, L = 12000.
    L, R = 12000, 2000
    check(7 * R > L, "R = B0 exceeds L/7 at L = 12000")
    check(min(4000, 12000 - 1 - 4000) >= R, "gaps condition at the explicit pair")
    check(window_offsets(L, 1, 4000, R) == window_offsets(L, 1, 6000, R),
          "explicit pair at R = 2000")
    check(window_offsets(L, 1, 4000, 9) == window_offsets(L, 1, 6000, 9),
          "explicit pair at R = 9")

    # The count structure of the proof: R+1 cluster windows, R isolated
    # windows, L-2R-1 all-zero windows; ones: R-1 doubles, R+2 singles.
    prof = ones_profile(L, 1, 4000, R)
    check(prof[0] == L - 2 * R - 1 == 7999, "zero windows")
    check(prof[1] == R + 2 == 2002, "single-one windows")
    check(prof[2] == R - 1 == 1999, "double-one windows")
    check(sum(prof.values()) == L, "profiles total L")
    check(ones_profile(L, 1, 6000, R) == prof, "same profile for the partner")

    # Exhaustive over every valid split a (a >= R, L-1-a >= R) for small L,
    # including the instances with R > L/7.
    checked_large_radius = 0
    for L2 in range(14, 33):
        for R2 in range(1, (L2 - 1) // 2 + 1):
            if L2 - 2 * R2 - 1 < 0:
                continue
            base = None
            for a in range(R2, L2 - R2):
                cur = window_offsets(L2, 1, a, R2)
                if base is None:
                    base = cur
                else:
                    check(cur == base, f"valid split L={L2} R={R2} a={a}")
                if 7 * R2 > L2:
                    checked_large_radius += 1
    check(checked_large_radius > 0, "some checked instances have R > L/7")

    # The condition is used sharply: with a < R the window multisets can differ.
    check(min(3, 30 - 1 - 3) < 5, "a = 3 < R = 5")
    check(window_offsets(30, 1, 3, 5) != window_offsets(30, 1, 10, 5),
          "a < R differs")

    # R <= L/7 is a sufficient special case for the specific a, a' of the lemma.
    for L2 in range(14, 500):
        R2 = L2 // 7
        for a in (L2 // 3, L2 // 2):
            check(a >= R2 and L2 - 1 - a >= R2, f"R <= L/7 case L={L2}")


# ---------------------------------------------------------------- [B] R-HA2

def test_B():
    d0, y0 = Fraction(14, 15), Fraction(1, 60)
    S2_min = Fraction(59, 3600) * 5000
    check(S2_min == Fraction(1475, 18), "59*5000/3600 = 1475/18")
    check(13 / S2_min == Fraction(234, 1475), "13/S2 = 234/1475")
    check(Fraction(234, 1475) <= Fraction(4, 25), "234/1475 <= 4/25")
    check(1 - Fraction(234, 1475) == Fraction(1241, 1475) >= Fraction(21, 25),
          "1 - 13/S2 >= 21/25")
    check(Fraction(21, 25) == Fraction(84, 100), "21/25 = 0.84")
    # the refuted chain from S2 >= 81
    check(1 - Fraction(13, 81) == Fraction(68, 81) < Fraction(21, 25),
          "S2 = 81 gives only 68/81")
    # monotonicity: every S2 >= 1475/18 gives the 0.84 bound
    for k in (0, 1, 2, 5, 10, 100, 1000):
        S2 = S2_min + k
        check(S2 ** 2 - 13 * S2 >= Fraction(21, 25) * S2 ** 2,
              f"0.84 S2^2 at S2 = {S2}")
    # exact-lag signal and the variance constants quoted
    check(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135), "Delta")


# ---------------------------------------------------------------- [C] R-HA3

def test_C():
    # Dbar_r/sigma_r = X_r - tau_r exactly.
    cases = [
        # (Dbar_r, sigma_r, E Z_rstar - E Z_r); E Dbar_r = -(E Z_rstar - E Z_r)
        (Fraction(3, 2), Fraction(7, 5), Fraction(11, 6)),
        (Fraction(-2), Fraction(1, 2), Fraction(0)),
        (Fraction(5), Fraction(3), Fraction(2)),
    ]
    for Dbar, sigma, gap in cases:
        EDbar = -gap
        X = (Dbar - EDbar) / sigma
        tau = gap / sigma
        check(Dbar / sigma == X - tau, "X - tau identity")
        check(EDbar == -tau * sigma, "E Dbar = -tau sigma")

    # max X > sup tau implies some Dbar_r > 0.
    grid = [Fraction(p, q) for q in (1, 2, 3) for p in range(-3, 4)]
    sigmas = [Fraction(1), Fraction(1, 2), Fraction(3, 2)]
    count = 0
    for tau1, tau2, X1, X2 in product(grid, grid, grid, grid):
        if max(X1, X2) > max(tau1, tau2):
            D1 = (X1 - tau1) * sigmas[0]
            D2 = (X2 - tau2) * sigmas[2]
            check(D1 > 0 or D2 > 0, "strict max X wins a positive competitor")
            count += 1
    check(count > 0, "grid nonempty")

    # The old display does not imply it: max_r Dbar_r/sigma_r >= tau_r
    # for every r, yet no competitor is positive.
    tau = (Fraction(1), Fraction(1))
    Dbar_over_sigma = (Fraction(1), Fraction(-1))
    check(max(Dbar_over_sigma) >= tau[0] and max(Dbar_over_sigma) >= tau[1],
          "old display holds")
    check(not (Dbar_over_sigma[1] > 0), "but the second competitor is negative")
    # Strictness matters: equality max X = max tau gives Dbar = 0.
    tau = (Fraction(1), Fraction(0))
    Dbar_over_sigma = (Fraction(1), Fraction(0))
    check(max(Dbar_over_sigma) >= max(tau), "equality case")
    check(not (Dbar_over_sigma[1] > 0), "equality does not force positivity")


# ---------------------------------------------------------------- [D] R-HA4

def test_D():
    note = norm((RESEARCH / "x10-r1-hsum-avg-506.md").read_text(encoding="utf-8"))
    check("for all sufficiently large" in note, "sufficiently large present")
    check("in a subsequence" in note, "subsequence qualifier in the theorem")
    check("subsequence of the family" in note, "subsequence in the ledger")

    # The case split is a genuine disjunction: for a sequence r_m,
    # either r_m > K infinitely often or r_m <= K infinitely often.
    def witnesses(seq, K):
        # finite proxy for "infinitely often": the property holds in the tail half
        tail = seq[len(seq) // 2:]
        return (any(v > K for v in tail), any(v <= K for v in tail))

    K = 10
    seq_case1 = [Fraction(m) for m in range(2, 201)]          # ratio -> infinity
    seq_case2 = [1 + Fraction(1, m) for m in range(2, 201)]   # bounded
    seq_both = [Fraction(m) if m % 2 == 0 else Fraction(1, m)
                for m in range(2, 201)]                       # both along subsequences
    check(witnesses(seq_case1, K) == (True, False), "case 1 only")
    check(witnesses(seq_case2, K) == (False, True), "case 2 only")
    check(witnesses(seq_both, K) == (True, True), "both along subsequences")
    for seq in (seq_case1, seq_case2, seq_both):
        above, below = witnesses(seq, K)
        check(above or below, "dichotomy")


# ---------------------------------------------------------------- [E] R-HA5

def test_E():
    L, B0 = 12000, 2000
    cnt = len([a for a in range(L) if B0 < a < L - 1 - B0])
    check(cnt == L - 2 - 2 * B0 == 7998, "candidate count")
    check(cnt != L - 2 * B0 - 1, "differs from the refuted display")
    for L2, B in ((5001, 2000), (6000, 2), (12001, 2000), (40, 10)):
        if L2 > 2 * B + 2:
            c = len([a for a in range(L2) if B < a < L2 - 1 - B])
            check(c == L2 - 2 - 2 * B, f"count L={L2} B={B}")

    # every such split has the same 9-window multiset (small analogue)
    L2, B = 40, 10
    base = None
    for a in range(B + 1, L2 - B):
        cur = window_offsets(L2, 1, a, 9)
        if base is None:
            base = cur
        else:
            check(cur == base, f"W_9 equal a={a}")


# ---------------------------------------------------------------- [F] R-HA6

P1, P0 = Fraction(19, 20), Fraction(1, 60)


def read_law(S):
    """Law of the observed word: uniform-start rotation of S, positionwise channel.

    Exact integer numerators over the common denominator L * 60^L:
    p(C->1) = 57/60, p(A->1) = 1/60, p(C->0) = 3/60, p(A->0) = 59/60.
    """
    L = len(S)
    ones = [57 if S[t] else 1 for t in range(L)]
    zeros = [3 if S[t] else 59 for t in range(L)]
    acc = {}
    for tau in range(L):
        dist = {(): 1}
        for t in range(L):
            i = (tau + t) % L
            nd = {}
            for pref, w in dist.items():
                nd[pref + (1,)] = w * ones[i]
                nd[pref + (0,)] = w * zeros[i]
            dist = nd
        for u, w in dist.items():
            acc[u] = acc.get(u, 0) + w
    den = L * 60 ** L
    return {u: Fraction(w, den) for u, w in acc.items()}


def window_multiset(word, R):
    L = len(word)
    return tuple(sorted(tuple(word[(t + i) % L] for i in range(R)) for t in range(L)))


def window_multiset_law(law, R):
    out = {}
    for u, pr in law.items():
        key = window_multiset(u, R)
        out[key] = out.get(key, Fraction(0)) + pr
    return out


def test_F():
    # Exact counterexample to "equal true window multisets => identical
    # distribution": L = 12, R = 2, gaps (1,4,7) vs (1,5,6), min gap = 4 = 2R.
    L, R = 12, 2
    S = [0] * L
    S2 = [0] * L
    for p in (0, 1, 5):
        S[p] = 1
    for p in (0, 1, 6):
        S2[p] = 1
    check(sum(S) == sum(S2) == 3, "three C's")
    check(min(4, 7) >= R and min(5, 6) >= R, "gaps condition")
    check(window_multiset(S, R) == window_multiset(S2, R), "W_R equal")
    law1 = read_law(S)
    law2 = read_law(S2)
    check(sum(law1.values()) == sum(law2.values()) == 1, "laws normalised")
    # means agree for every observed pattern
    exp1 = Counter()
    exp2 = Counter()
    for u, pr in law1.items():
        for w in window_multiset(u, R):
            exp1[w] += pr
    for u, pr in law2.items():
        for w in window_multiset(u, R):
            exp2[w] += pr
    check(exp1 == exp2, "means agree")
    # but the full distributions differ
    mlaw1 = window_multiset_law(law1, R)
    mlaw2 = window_multiset_law(law2, R)
    check(mlaw1 != mlaw2, "window-multiset laws differ")
    tv = sum(abs(mlaw1.get(k, Fraction(0)) - mlaw2.get(k, Fraction(0)))
             for k in set(mlaw1) | set(mlaw2)) / 2
    check(tv > 0, "total variation positive")
    check(tv == Fraction(10063571, 328050000000), "exact total variation")

    # The moment engine is validated against the exact brute-force law.
    def moment(S, R, k):
        """E[N_{0^R}^k] for one fixed rotation (N is rotation invariant)."""
        Lw = len(S)
        q = [1 - (P1 if S[t] else P0) for t in range(Lw)]
        total = Fraction(0)
        for starts in product(range(Lw), repeat=k):
            covered = set()
            for t in starts:
                covered.update((t + i) % Lw for i in range(R))
            prod = Fraction(1)
            for p in covered:
                prod *= q[p]
            total += prod
        return total

    for k in (1, 2):
        brute = Fraction(0)
        for u, pr in law1.items():
            cnt = window_multiset(u, R).count(tuple([0] * R))
            brute += pr * cnt ** k
        check(moment(S, R, k) == brute, f"moment engine k={k}")

    # Same pattern in the actual regime min gap >= 2R: L = 30, R = 5,
    # gaps (1,10,19) vs (1,15,14).  First and second moments of N_{0^R}
    # agree, the third does not.
    L3, R3 = 30, 5
    A = [0] * L3
    A2 = [0] * L3
    for p in (0, 1, 11):
        A[p] = 1
    for p in (0, 1, 16):
        A2[p] = 1
    check(min(10, 19) == 2 * R3 and min(15, 14) >= 2 * R3,
          "min gap = 2R for the first truth, >= 2R for the second")
    check(window_multiset(A, R3) == window_multiset(A2, R3), "W_R equal 30")
    for k in (1, 2):
        check(moment(A, R3, k) == moment(A2, R3, k), f"moment {k} equal")
    check(moment(A, R3, 3) != moment(A2, R3, 3), "third moment differs")


# ---------------------------------------------------------------- [G] R-HA7

def test_G():
    note = norm((RESEARCH / "x10-r1-hsum-avg-506.md").read_text(encoding="utf-8"))
    check("spike residue cannot be identified" not in note, "refuted wording gone")
    check("argmax screen from them fails" in note, "repaired wording present")
    check("Pr[ argmax_r Zbar_r != r* ]" in note, "the theorem is about the argmax")


# ---------------------------------------------------------------- [H] R-HA8

def test_H():
    note = norm((RESEARCH / "x10-r1-hsum-avg-506.md").read_text(encoding="utf-8"))
    check("alpha_0^2" in note, "alpha_0^2 present")
    check("c_S alpha_0" in note, "Sudakov constant renamed")
    check("=: a0^2" not in note, "old name gone")
    check("c_S a0 " not in note, "old Sudakov display gone")


# ---------------------------------------------------------------- [I] R-HA9

def test_I():
    d0, y0 = Fraction(14, 15), Fraction(1, 60)
    Gamma = d0 ** 3 + 10 * y0 * d0 ** 2
    low = d0 ** 3 / 2 - 10 * y0 * d0 ** 2
    check(Gamma == Fraction(1078, 1125), "Gamma")
    check(low == Fraction(98, 375), "lower constant")
    # family class sizes m-1, m: ratio >= 1/2
    for m in range(10, 200):
        check(2 * (m - 1) >= m, f"class ratio m={m}")
    # with the ratio condition every ell_min, ell_max = ell_min..2 ell_min works
    for ell_min in range(4, 200):
        for ell_max in range(ell_min, 2 * ell_min + 1):
            check(d0 ** 3 * Fraction(ell_min, ell_max) - 10 * y0 * d0 ** 2
                  >= Fraction(98, 375), f"lower bound ell={ell_min},{ell_max}")
    # without it the displayed lower bound is not derivable: ratio 1/10
    ell_min, ell_max = 10, 100
    check(d0 ** 3 * Fraction(ell_min, ell_max) - 10 * y0 * d0 ** 2 < 0,
          "unqualified lower bound can be negative")
    # the note and the gap map carry the qualification
    note = norm((RESEARCH / "x10-r1-hsum-avg-506.md").read_text(encoding="utf-8"))
    check("whenever ell_min/ell_max >= 1/2" in note, "lemma qualification")
    check("Theta(1/ell)` on the family" in note, "ledger qualification")


# ---------------------------------------------------------------- [J] gap map

def test_J():
    gap = norm((RESEARCH / "m2-gap-map-506.md").read_text(encoding="utf-8"))
    # the O3 entry no longer uses the three refuted forms
    check("`R <= L/7`, including peak lags" not in gap, "R-HA1 form gone")
    check("all large gaps `>= R`" in gap, "R-HA1 repair present")
    check("fails at branch scale on `L = m 2^m`" not in gap, "R-HA4 form gone")
    check("subsequence of `L = m 2^m`" in gap, "R-HA4 repair present")
    check("with gap `Theta(1/ell)`, but" not in gap, "R-HA9 form gone")
    check("`Theta(1/ell)` on the family" in gap, "R-HA9 repair present")
    check("O3 stays OPEN" in gap, "O3 still open")


def main():
    for fn in (test_A, test_B, test_C, test_D, test_E, test_F, test_G,
               test_H, test_I, test_J):
        fn()
    print(f"verify_506_x10_r1_hsum_avg_reaudit: {CHECKS} exact checks, all pass")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
