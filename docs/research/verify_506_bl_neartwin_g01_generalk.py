#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g01-generalk-506.md.

Checks the general-k Cauchy-Schwarz drift bound, the g0=1 => k=1 obstruction,
specialization to the k=1 letter-drift case, sufficient-condition algebra, and
a small sanity search. Stdlib only, deterministic. Does not prove any theorem.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction
from itertools import product


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


ALPH = "ACGT"


def cyclic_window(word: str, s: int, L: int) -> str:
    ww = word + word
    return ww[s : s + L]


def pattern_at(window: str, J: list[int]) -> tuple[str, ...]:
    # J uses 1-based positions in the window
    return tuple(window[j - 1] for j in J)


def counts_N(word: str, L: int, J: list[int], Sel: list[int]) -> dict[int, dict[tuple[str, ...], int]]:
    n = len(word)
    # all patterns
    m = len(J)
    out: dict[int, dict[tuple[str, ...], int]] = {}
    for s in range(n):
        w = cyclic_window(word, s, L)
        cnt: dict[tuple[str, ...], int] = {}
        for r in Sel:
            v = pattern_at(cyclic_window(word, s, L), [j + r for j in J] if False else J_shifted(J, r))
            cnt[v] = cnt.get(v, 0) + 1
        out[s] = cnt
    return out


def J_shifted(J: list[int], r: int) -> list[int]:
    return [j + r for j in J]


def pJ(word: str, J: list[int]) -> dict[tuple[str, ...], Fraction]:
    n = len(word)
    m = len(J)
    total: dict[tuple[str, ...], int] = {}
    for s in range(n):
        w = cyclic_window(word, s, n)  # full word as window of length n
        # but J positions are within an L-window; p_T^{(J)} is the marginal over
        # uniform cyclic starts of the J-pattern: equivalent to sampling start in word.
        # Here we compute directly: pattern at positions J in a uniform cyclic start of T.
        v = tuple((word + word)[s + j - 1] for j in J)
        total[v] = total.get(v, 0) + 1
    return {v: Fraction(c, n) for v, c in total.items()}


def pJ_window(word: str, L: int, J: list[int]) -> dict[tuple[str, ...], Fraction]:
    # p_T^{(J)} as marginal of J in a uniform cyclic L-window: by shift invariance
    # same as marginal at absolute positions J in a uniform cyclic start.
    n = len(word)
    total: dict[tuple[str, ...], int] = {}
    for s in range(n):
        w = cyclic_window(word, s, L)
        v = pattern_at(w, J)
        total[v] = total.get(v, 0) + 1
    return {v: Fraction(c, n) for v, c in total.items()}


def selected_counts(word: str, L: int, J: list[int], Sel: list[int]) -> list[dict[tuple[str, ...], int]]:
    # For each window start s, count selected-shift J-patterns.
    n = len(word)
    out = []
    for s in range(n):
        w = cyclic_window(word, s, L)
        cnt: dict[tuple[str, ...], int] = {}
        for r in Sel:
            v = tuple(w[j - 1 + r] for j in J)  # J shifted by r
            cnt[v] = cnt.get(v, 0) + 1
        out.append(cnt)
    return out


def drift_TJSel(word: str, L: int, J: list[int], Sel: list[int]) -> Fraction:
    n = len(word)
    nu = len(Sel)
    p = pJ_window(word, L, [j + Sel[0] - Sel[0] for j in J])  # base J
    # Actually p_T^{(J)} for the base pattern J; shift invariance means same for J+r.
    pbase = {}
    for s in range(n):
        w = cyclic_window(word, s, L)
        v = tuple(w[j - 1] for j in J)
        pbase[v] = pbase.get(v, 0) + Fraction(1, n)
    # compute E_s sum_v (N_v(s) - nu*p_v)^2
    total = Fraction(0)
    sc = selected_counts(word, L, J, Sel)
    # collect all seen patterns
    allv = set(pbase.keys())
    for cnt in sc:
        allv.update(cnt.keys())
    for cnt in sc:
        for v in allv:
            Nv = cnt.get(v, 0)
            pv = pbase.get(v, Fraction(0))
            total += (Fraction(Nv) - nu * pv) ** 2
    return total / (n * nu)


def beta_T(word: str, L: int, J: list[int], Sel: list[int], f: dict[tuple[str, ...], Fraction]) -> Fraction:
    n = len(word)
    nu = len(Sel)
    Phi = sum(val * val for val in f.values())
    if Phi == 0:
        return Fraction(0)
    # compute W(s)
    Ws = []
    sc = selected_counts(word, L, J, Sel)
    for cnt in sc:
        Ws.append(sum(f.get(v, Fraction(0)) * c for v, c in cnt.items()))
    mean = sum(Ws, Fraction(0)) / n
    var = sum((x - mean) ** 2 for x in Ws) / n
    return var / (nu * Phi)


def letter_drift(word: str, L: int) -> Fraction:
    # g01 definition
    n = len(word)
    ww = word + word
    pT = {a: Fraction(word.count(a), n) for a in ALPH}
    total = Fraction(0)
    for s in range(n):
        for a in ALPH:
            na = sum(1 for i in range(L) if ww[s + i] == a)
            total += (na - L * pT[a]) ** 2
    return total / (n * L)


def run(mutate: bool = False) -> None:
    C = 300_000_000_000_000
    c_B = math.log(2) / (684 * (45472 / 855))
    kappa = 18.08 / (C * c_B)
    G0 = 0.0111 * C
    Q_LC = 4.2e-4 * C
    Q_B = 2.1e7
    if mutate:
        Q_B = Q_B / 2

    check("Q_LC", abs(Q_LC - 1.26e11) < 1.0)
    check("Q_B", Q_B == 2.1e7)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)
    check("G0", abs(G0 - 3.33e12) < 1e6)

    # Lemma K obstruction: g0=1 => k=1
    for g0 in [1]:
        # k >=1 and k <= g0
        possible_k = [k for k in range(1, 100) if k <= g0]
        check(f"g0={g0} forces k=1", possible_k == [1])
    # R2 forces g0=1 when L < 2.2e9
    for L in [2, 1000, 10**6, 2_199_999_999]:
        g0_bound = math.sqrt(L / 5.5e8)
        check(f"R2 gives g0<2 for L={L}", g0_bound < 2)
    for L in [2_200_000_001, 10**10]:
        g0_bound = math.sqrt(L / 5.5e8)
        check(f"R2 allows g0>=2 for L={L}", g0_bound >= 2)

    # k=1 specialization: normalized J={1}, Sel={0,..,L-1} => Drift_{T,J,Sel} == letter Drift_T
    rng = random.Random(5060128)
    for _ in range(120):
        h = rng.randint(4, 16)
        L = rng.randint(2, h)
        w = "".join(rng.choice(ALPH) for _ in range(h))
        J = [1]  # singleton, normalized
        Sel = list(range(L))  # all shifts 0..L-1
        d_js = drift_TJSel(w, L, J, Sel)
        d_letter = letter_drift(w, L)
        check(f"k=1 specialization h={h} L={L}", d_js == d_letter)

    # General Cauchy-Schwarz drift bound: beta_T(f) <= Drift_{T,J,Sel}(L)
    for _ in range(220):
        h = rng.randint(4, 14)
        L = rng.randint(2, min(h, 8))
        w = "".join(rng.choice(ALPH) for _ in range(h))
        # choose a small normalized J (min 1, max 1+dJ) within window
        k = rng.randint(1, min(3, L))
        if rng.random() < 0.5:
            J = list(range(1, k + 1))  # contiguous normalized
        else:
            m0 = rng.randint(1, min(k, 3))
            # random normalized subset with min 1
            rest = sorted(rng.sample(range(2, L + 1), min(m0 - 1, L - 1))) if m0 > 1 else []
            J = [1] + rest
            J = sorted(set(J))
        m = len(J)
        dJ = J[-1] - J[0]
        N = L - dJ
        if N <= 0:
            continue
        nu_cap = (N + m - 1) // m
        Sel = [r * m for r in range(nu_cap) if r * m <= N - 1]
        if not Sel:
            continue
        nu = len(Sel)
        # ensure all selected shifts fit
        if any(j - 1 + r >= L for r in Sel for j in J):
            continue

        sc = selected_counts(w, L, J, Sel)
        allv = set()
        for cnt in sc:
            allv.update(cnt.keys())
        if not allv:
            continue
        f: dict[tuple[str, ...], Fraction] = {}
        vals = [Fraction(rng.randint(-4, 4)) for _ in range(len(allv))]
        for v, val in zip(sorted(allv), vals):
            f[v] = val
        if all(vv == 0 for vv in f.values()):
            some = next(iter(f))
            f[some] = Fraction(1)
        b = beta_T(w, L, J, Sel, f)
        d = drift_TJSel(w, L, J, Sel)
        check(f"CS drift bound h={h} L={L} J={J} nu={nu}", b <= d + Fraction(1, 10**10))

    # Drift <= nu bound
    for _ in range(120):
        h = rng.randint(4, 14)
        L = rng.randint(2, min(h, 8))
        w = "".join(rng.choice(ALPH) for _ in range(h))
        k = rng.randint(1, min(3, L))
        J = list(range(1, k + 1))
        m = len(J)
        dJ = J[-1] - J[0]
        N = L - dJ
        if N <= 0:
            continue
        nu_cap = (N + m - 1) // m
        Sel = [r * m for r in range(nu_cap) if r * m <= N - 1]
        nu = len(Sel)
        if nu == 0:
            continue
        if any(j - 1 + r >= L for r in Sel for j in J):
            continue
        d = drift_TJSel(w, L, J, Sel)
        check(f"Drift<=nu h={h} L={L} J={J} nu={nu}", d <= Fraction(nu) + Fraction(1, 10**10))

    # B^4 sufficient condition algebra with L/N factor
    for B in [100, 10**6, 10**9]:
        for L in [max(2, B // 2), B - 1]:
            for k in [1, 2, 5, 10]:
                N = L - k + 1
                if N <= 0:
                    continue
                lcm = B * (B - 1)  # coprime worst-ish case
                for Dmax in [0.0, 10.0, 2.1e7]:
                    lhs = (1 + Dmax) * (L / N) * (lcm / B**2) ** 2
                    rhs = Q_B
                    # equivalent rearrangement
                    lhs2 = (1 + Dmax) * (L / N)
                    rhs2 = Q_B * (B**4) / (lcm**2)
                    check(
                        f"B4 algebra B={B} L={L} k={k} Dmax={Dmax}",
                        (lhs <= rhs) == (lhs2 <= rhs2 + 1e-9),
                    )

    # L/N close to 1 under R3 / Lemma K
    for L in [10**6, 10**9, 2_200_000_000]:
        g0 = 1
        k = 1
        N = L - k + 1
        check(f"L/N=1 when k=1 L={L}", N == L)
        # general bound L/N <= 1/(1-g0/L)
        for g0 in [1, 2, 10, 1000]:
            if g0 >= L:
                continue
            k = g0
            N = L - k + 1
            check(f"L/N bound L={L} g0={g0}", Fraction(L, N) <= Fraction(L, L - g0))

    # Two-point near-twin sufficient condition algebra
    ratio = Q_LC / kappa
    check("Q_LC/kappa ~ 3.984e19", 3.98e19 < ratio < 3.99e19)
    for B in [10**9, 10**12]:
        for L in [B // 2, B - 1]:
            for k in [1, 2]:
                N = L - k + 1
                lcm = B * (B - 1)
                bound = ratio * (B**3) * N / (L * lcm**2)
                # approx ratio/B * (N/L)
                approx = ratio / B * (N / L)
                check(f"2pt bound approx B={B} L={L} k={k}", abs(bound - approx) / approx < 0.01)

    # Small sanity search: no tiny coprime pair violates B^4 certificate in this range.
    found = 0
    for h in range(3, 9):
        for hp in range(h + 1, 10):
            if math.gcd(h, hp) != 1:
                continue
            for _ in range(40):
                S = "".join(rng.choice("AC") for _ in range(h))
                g = "".join(rng.choice("AC") for _ in range(hp))
                # k=1 case only possible under g0=1 but also only if letter compositions differ
                # test all k>=1
                for L in range(2, min(h, hp) + 1):
                    # find first differing level
                    kdiff = None
                    for kk in range(1, L + 1):
                        # compare level-kk laws naively
                        def level_law(word: str, kk: int) -> dict[tuple[str, ...], Fraction]:
                            n = len(word)
                            tot: dict[tuple[str, ...], int] = {}
                            for s in range(n):
                                v = tuple((word + word)[s + i] for i in range(kk))
                                tot[v] = tot.get(v, 0) + 1
                            return {v: Fraction(c, n) for v, c in tot.items()}
                        pS = level_law(S, kk)
                        pG = level_law(g, kk)
                        if pS != pG:
                            kdiff = kk
                            break
                    if kdiff is None:
                        continue
                    # by Lemma K, kdiff <= g0 = 1 for coprime lengths? but Lemma K
                    # applies to first differing level; check it.
                    g0 = math.gcd(h, hp)
                    check(f"Lemma K k<=g0 h={h} hp={hp} L={L}", kdiff <= g0)
                    if g0 != 1:
                        continue
                    # g0==1 => kdiff must be 1
                    if kdiff != 1:
                        # obstruction violated
                        check(f"g0=1 => k=1 h={h} hp={hp}", False)
                    # k=1 drift certificate (normalized J={1})
                    J = [1]
                    Sel = list(range(L))
                    # f = lcm * D_1
                    lcm = h * hp
                    dd1 = {a: Fraction(S.count(a), h) - Fraction(g.count(a), hp) for a in ALPH}
                    f = {(a,): lcm * dd1[a] for a in ALPH}
                    bS = beta_T(S, L, J, Sel, f)
                    bG = beta_T(g, L, J, Sel, f)
                    B = max(h, hp)
                    if (1 + max(bS, bG)) * (lcm / B**2) ** 2 > Q_B:
                        found += 1
    check("no small-range B4 violation", found == 0)

    print("OK")


def main() -> None:
    mutate = "--mutate" in sys.argv
    if mutate:
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("ERROR: mutation did not fail")
        raise SystemExit(2)
    else:
        run(mutate=False)


if __name__ == "__main__":
    main()
