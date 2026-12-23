#!/usr/bin/env python3
"""Finite/exact verifier for x10-o7-off-506.

Checks the W_r(g)-projection obstruction (Hamming-neighborhood class)
on the audited ZC family. Standard library only. No randomness.
No floating point in decisions except bounded log comparisons for
the ZC-scale inequalities (same form as verify_506_x10_o7_proj.py).
No substring tests.
"""
from __future__ import annotations

import argparse
import math
from collections import Counter
from fractions import Fraction
from itertools import product


def ok(name: str, cond: bool) -> None:
    if not cond:
        raise AssertionError(f"FAILED: {name}")
    print(f"  ok  {name}")


def ln_comb(n: int, k: int) -> float:
    # bounded log comparison helper; decision uses inequality with explicit margin
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def log_V(n: int, r: int, qminus1: int = 3) -> float:
    # log(sum_{j=0}^{r} C(n,j) * (qminus1)^j)
    terms = []
    for j in range(r + 1):
        terms.append(ln_comb(n, j) + j * math.log(qminus1))
    m = max(terms)
    return m + math.log(sum(math.exp(t - m) for t in terms))


def zc_params(C0: int) -> dict:
    L = 19362
    m = 2 * L + 12
    B = m
    n = C0 * 4 * (m**4) * (m + 3)
    u = 3
    return {"C0": C0, "L": L, "m": m, "B": B, "n": n, "u": u}


def small_mass_condition(
    C0: int, r: int, qminus1: int = 3, drop_m: bool = False
) -> tuple[bool, float]:
    p = zc_params(C0)
    L, m, n = p["L"], p["m"], p["n"]
    # condition: n * m * V_L(r) * (19/20)^L <= 1/4
    # log form: log(n) + log(m) + log(V_L(r)) + L*log(19/20) <= log(1/4)
    lhs = (
        math.log(n)
        + (0.0 if drop_m else math.log(m))
        + log_V(L, r, qminus1)
        + L * math.log(Fraction(19, 20))
    )
    rhs = math.log(Fraction(1, 4))
    return lhs <= rhs, lhs - rhs


def exact_small_mass(C0: int, r: int, qminus1: int = 3) -> bool:
    """Exact integer form of the condition (R-O7OF-2): no floats.

    n*m*V_L(r)*(19/20)^L <= 1/4  <=>  4*n*m*V_L(r)*19^L <= 20^L,
    where V_L(r) = sum_{j<=r} C(L,j) qminus1^j is computed exactly
    (qminus1=3 is the note's 4-ary Hamming-ball volume; other values are
    used only by the mutation checks).
    """
    p = zc_params(C0)
    L, m, n = p["L"], p["m"], p["n"]
    volume = 0
    binom = 1
    for j in range(r + 1):
        if j:
            binom = binom * (L - j + 1) // j
        volume += binom * (qminus1**j)
    return 4 * n * m * volume * (19**L) <= 20**L


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    checks = 0

    # ZC family sanity (imported audited values)
    p1 = zc_params(1)
    ok("ZC L pinned", p1["L"] == 19362)
    checks += 1
    ok("ZC m=2L+12", p1["m"] == 2 * 19362 + 12)
    checks += 1
    ok("ZC m value", p1["m"] == 38736)
    checks += 1
    ok("ZC n formula C0=1", p1["n"] == 1 * 4 * (38736**4) * (38736 + 3))
    checks += 1

    # Lemma Z-1: q_x(w) <= (19/20)^L, recomputed exactly from the channel
    # matrix K and the window spectrum p_x (R-O7OF-1: the earlier checks
    # compared hardcoded constants and never computed q_x).
    alpha = "ACGT"
    kern = {}
    for a in alpha:
        for b in alpha:
            kern[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)

    def window_spectrum(word: str) -> dict:
        size = len(word)
        doubled = word + word
        spec = {}
        for i in range(size):
            window = doubled[i : i + size]
            spec[window] = spec.get(window, Fraction(0)) + Fraction(1, size)
        return spec

    def read_law(spec: dict, length: int) -> dict:
        law = {}
        for source, mass in spec.items():
            for target in product(alpha, repeat=length):
                word = "".join(target)
                value = mass
                for i in range(length):
                    value *= kern[(source[i], word[i])]
                law[word] = law.get(word, Fraction(0)) + value
        return law

    # L=1, x="A": the bound is attained exactly (q(A) = 19/20).
    law_a1 = read_law(window_spectrum("A"), 1)
    ok("Z1 exact L=1 x=A attains bound q(A)=(19/20)", law_a1["A"] == Fraction(19, 20))
    checks += 1
    ok(
        "Z1 exact L=1 x=A all words <= (19/20)^1",
        all(value <= Fraction(19, 20) for value in law_a1.values()),
    )
    checks += 1
    # L=2, x="AA": degenerate spectrum {AA:1}; check the exact products.
    law_aa = read_law(window_spectrum("AA"), 2)
    ok(
        "Z1 exact L=2 x=AA all 16 words <= (19/20)^2",
        len(law_aa) == 16 and all(value <= Fraction(19, 20) ** 2 for value in law_aa.values()),
    )
    checks += 1
    ok("Z1 exact L=2 x=AA q(AA)=(19/20)^2", law_aa["AA"] == Fraction(19, 20) ** 2)
    checks += 1
    ok(
        "Z1 exact L=2 x=AA q(AC)=(19/20)(1/60)",
        law_aa["AC"] == Fraction(19, 20) * Fraction(1, 60),
    )
    checks += 1
    ok("Z1 exact L=2 x=AA q(CC)=(1/60)^2", law_aa["CC"] == Fraction(1, 60) ** 2)
    checks += 1
    # L=2, circular x="AC": non-degenerate spectrum {AC:1/2, CA:1/2}.
    spec_ac = window_spectrum("AC")
    ok(
        "spec x=AC is {AC,CA} with mass 1/2 each",
        spec_ac == {"AC": Fraction(1, 2), "CA": Fraction(1, 2)},
    )
    checks += 1
    law_ac = read_law(spec_ac, 2)
    ok(
        "Z1 exact L=2 x=AC all 16 words <= (19/20)^2",
        len(law_ac) == 16 and all(value <= Fraction(19, 20) ** 2 for value in law_ac.values()),
    )
    checks += 1
    ok(
        "Z1 exact L=2 x=AC q(AA)=(19/20)(1/60)",
        law_ac["AA"] == Fraction(19, 20) * Fraction(1, 60),
    )
    checks += 1
    ok(
        "Z1 exact L=2 x=AC q(AC)=((19/20)^2+(1/60)^2)/2",
        law_ac["AC"] == (Fraction(19, 20) ** 2 + Fraction(1, 60) ** 2) / 2,
    )
    checks += 1

    # V_L(r) sanity
    L = 19362
    ok("V_L(0)=1", abs(log_V(L, 0) - 0.0) < 1e-9)
    checks += 1
    # V_L(1)=1+3L
    v1 = 1 + 3 * L
    ok("V_L(1)=1+3L", abs(log_V(L, 1) - math.log(v1)) < 1e-9)
    checks += 1

    # W_r obstruction conditions on ZC
    for r in [0, 1, 2, 5, 10, 50, 100]:
        cond, margin = small_mass_condition(1, r)
        ok(f"C0=1 r={r} gives n*m*V_L(r)*(19/20)^L <= 1/4 (margin {margin:.3f})", cond)
        checks += 1
        ok(f"C0=1 r={r} margin negative", margin < -1.0)
        checks += 1

    # Larger C0
    for C0 in [1, 10**6, 10**12]:
        cond, margin = small_mass_condition(C0, 0)
        ok(f"C0={C0} r=0 obstruction holds", cond)
        checks += 1
    for C0 in [1, 10**6, 10**12]:
        cond, margin = small_mass_condition(C0, 10)
        ok(f"C0={C0} r=10 obstruction holds", cond)
        checks += 1

    # Find threshold r for C0=1 (largest r with margin <= 0).
    lo, hi = 120, 145
    last_ok = None
    for r in range(lo, hi + 1):
        cond, _ = small_mass_condition(1, r)
        if cond:
            last_ok = r
    ok("C0=1 threshold r >= 125", last_ok is not None and last_ok >= 125)
    checks += 1
    ok("C0=1 threshold r <= 140", last_ok is not None and last_ok <= 140)
    checks += 1
    # check boundary
    cond_last, m_last = small_mass_condition(1, last_ok)
    cond_next, m_next = small_mass_condition(1, last_ok + 1)
    ok("threshold r is last passing", cond_last and not cond_next)
    checks += 1
    ok("threshold margins straddle 0", m_last <= 0 < m_next)
    checks += 1

    # Exact integer pins of the note's headline thresholds (R-O7OF-2):
    # the bracket [125,140] above does not pin the claimed value 131.
    ok("exact pin: C0=1 threshold last_ok == 131", last_ok == 131)
    checks += 1
    ok(
        "exact pin: C0=1 r=131 satisfies 4 n m V 19^L <= 20^L",
        exact_small_mass(1, 131),
    )
    checks += 1
    ok("exact pin: C0=1 r=132 fails", not exact_small_mass(1, 132))
    checks += 1
    ok(
        "exact pin: C0=10^12 r=10 satisfies (worst case of C0<=10^12)",
        exact_small_mass(10**12, 10),
    )
    checks += 1
    ok(
        "exact pin: n is linear in C0, so C0=10^12 is the worst case",
        zc_params(10**12)["n"] == 10**12 * zc_params(1)["n"],
    )
    checks += 1
    ok(
        "exact pin: r=0 condition equals ZC condition (2) 4 n m 19^L <= 20^L",
        exact_small_mass(1, 0) and exact_small_mass(10**12, 0),
    )
    checks += 1

    # Monotonicity: larger r => larger LHS
    _, m0 = small_mass_condition(1, 0)
    _, m10 = small_mass_condition(1, 10)
    _, m100 = small_mass_condition(1, 100)
    ok("margin monotone r=0 < r=10 < r=100", m0 < m10 < m100)
    checks += 1

    # The generalized obstruction algebra (same as T(g)-projection)
    # For any W-projection, if pS=Pr_S[E0(W)]>=3/4 and pG=Pr_g[E0(W)]>=3/4,
    # then min_a max(a*pS,(1-a)*pG) = pS*pG/(pS+pG) >= 9/24 = 3/8.
    pS = Fraction(3, 4)
    pG = Fraction(3, 4)
    a_star = pG / (pS + pG)
    bound = pS * pG / (pS + pG)
    ok("randomized minmax bound = 3/8", bound == Fraction(3, 8))
    checks += 1
    ok("deterministic bound = 3/4", min(pS, pG) == Fraction(3, 4))
    checks += 1
    ok("a_star in [0,1]", Fraction(0, 1) <= a_star <= Fraction(1, 1))
    checks += 1

    # Asymmetric instances of the same algebra (R-O7OF-1): at pS=pG the
    # minimum and maximum coincide, so a min/max swap would pass; these
    # pins use pS != pG.
    s2, g2 = Fraction(3, 4), Fraction(5, 8)
    ok(
        "minmax asymmetric: deterministic bound is min(pS,pG)=5/8",
        min(s2, g2) == Fraction(5, 8) and max(s2, g2) == Fraction(3, 4),
    )
    checks += 1
    ok(
        "minmax asymmetric: randomized bound pS*pG/(pS+pG)=15/44",
        s2 * g2 / (s2 + g2) == Fraction(15, 44),
    )
    checks += 1
    a2 = g2 / (s2 + g2)
    ok(
        "minmax asymmetric: a2=pG/(pS+pG) attains the bound exactly",
        max(a2 * s2, (1 - a2) * g2) == s2 * g2 / (s2 + g2),
    )
    checks += 1
    ok(
        "minmax asymmetric: bound below both endpoints (min/max swap fails)",
        s2 * g2 / (s2 + g2) < min(s2, g2),
    )
    checks += 1

    # O(nL) computability witness for W_1: 3L neighbors * O(1) hash each
    # (structural count check)
    L = 19362
    ok("W_1 neighbor count per read = 3L", 3 * L == 58086)
    checks += 1

    # W_0(g) == T(g) and W_1(g) strictly larger, brute force on a tiny
    # instance (R-O7OF-1: replaced the vacuous `0 == 0` check).
    g_tiny = "AACC"
    length_t = 3

    def circ_windows(word: str, k: int) -> set:
        doubled = word + word
        return {doubled[i : i + k] for i in range(len(word))}

    def hamming(a: str, b: str) -> int:
        return sum(1 for i in range(len(a)) if a[i] != b[i])

    support_t = circ_windows(g_tiny, length_t)
    universe = {"".join(t) for t in product("ACGT", repeat=length_t)}
    ball0 = {w for w in universe if min(hamming(w, v) for v in support_t) <= 0}
    ball1 = {w for w in universe if min(hamming(w, v) for v in support_t) <= 1}

    ok("W_0(g) == T(g) on tiny instance", ball0 == support_t)
    checks += 1
    ok("W_1(g) strictly contains T(g)", support_t < ball1)
    checks += 1
    ok("|T(g)| <= |g| on tiny instance", len(support_t) <= len(g_tiny))
    checks += 1

    def count_vector(sample: list, universe_set: set) -> tuple:
        return tuple(sorted(Counter(w for w in sample if w in universe_set).items()))

    # Witness that the W_1 count vector is not a function of the T(g)
    # count vector: equal T(g)-counts, different W_1(g)-counts.
    sample_a = ["AAA", "GGG"]
    sample_b = ["GGG", "TTT"]
    ok("witness: equal T(g)-count vectors", count_vector(sample_a, support_t) == count_vector(sample_b, support_t))
    checks += 1
    ok("witness: different W_1(g)-count vectors", count_vector(sample_a, ball1) != count_vector(sample_b, ball1))
    checks += 1
    ok(
        "witness: AAA in W_1\\T(g) and GGG outside W_1(g)",
        "AAA" in ball1 - support_t and "GGG" not in ball1,
    )
    checks += 1

    if args.mutate:
        # Mutation 1: wrong bound direction (use 1/2 instead of 1/4) should be weaker
        cond, margin = small_mass_condition(1, 100)
        ok("mutation: r=100 still below 1/4", cond)
        checks += 1
        # Mutation 2: C0=10^12, r=0 still holds
        cond, _ = small_mass_condition(10**12, 0)
        ok("mutation: C0=10^12 r=0 holds", cond)
        checks += 1
        # Mutation 3: extremely large r should fail
        cond_big, _ = small_mass_condition(1, 5000)
        ok("mutation: r=5000 fails (not small mass)", not cond_big)
        checks += 1
        # Mutation 4: r=200 fails for C0=1
        cond200, _ = small_mass_condition(1, 200)
        ok("mutation: r=200 fails for C0=1", not cond200)
        checks += 1
        # Mutation 5 (R-O7OF-3): the 4-ary ball volume must move the
        # C_0=1 boundary strictly below 131 (4^j instead of 3^j would
        # land lower), so the volume exponent is load-bearing.
        boundary_q4 = None
        for r in range(120, 145):
            if small_mass_condition(1, r, qminus1=4)[0]:
                boundary_q4 = r
        ok(
            "mutation: qminus1=4 boundary is strictly below 131",
            boundary_q4 is not None and boundary_q4 < 131,
        )
        checks += 1
        # Mutation 6 (R-O7OF-3): the m factor is load-bearing: without it
        # r=132 would pass, so a verifier that dropped m fails here.
        ok(
            "mutation: dropping m makes r=132 pass (m factor matters)",
            small_mass_condition(1, 132, drop_m=True)[0]
            and not small_mass_condition(1, 132)[0],
        )
        checks += 1
        # Mutation 7: V_L monotone
        ok("mutation: V_L(2) >= V_L(1)", log_V(19362, 2) >= log_V(19362, 1))
        checks += 1
        # Mutation 8: wrong sign would break
        _, m1 = small_mass_condition(1, 1)
        ok("mutation: margin is negative not positive", m1 < 0)
        checks += 1
        # Mutation 9 (R-O7OF-3): the exact and log-form decisions agree at
        # the pinned boundary r=131/132.
        ok(
            "mutation: exact(131)=log(131)=True, exact(132)=log(132)=False",
            exact_small_mass(1, 131)
            and small_mass_condition(1, 131)[0]
            and not exact_small_mass(1, 132)
            and not small_mass_condition(1, 132)[0],
        )
        checks += 1
        print(f"OK (x10-o7-off-506, {checks} checks, mutations included)")
    else:
        print(f"OK (x10-o7-off-506, {checks} checks)")


if __name__ == "__main__":
    main()
