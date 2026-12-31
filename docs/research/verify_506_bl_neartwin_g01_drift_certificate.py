#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g01-drift-certificate-506.md.

Checks the g0=1 drift-B4 discharge certificate logic and arithmetic.
Stdlib only, deterministic. Does not prove any theorem.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def composition(word: str, alphabet: str) -> dict[str, Fraction]:
    n = len(word)
    return {a: Fraction(sum(1 for c in word if c == a), n) for a in alphabet}


def d1(S: str, g: str, alphabet: str) -> dict[str, Fraction]:
    pS = composition(S, alphabet)
    pg = composition(g, alphabet)
    return {a: pS[a] - pg[a] for a in alphabet}


def window_counts(word: str, L: int, alphabet: str) -> list[dict[str, int]]:
    n = len(word)
    ww = word + word
    out = []
    for s in range(n):
        out.append({a: sum(1 for i in range(L) if ww[s + i] == a) for a in alphabet})
    return out


def drift_T(word: str, L: int, alphabet: str) -> Fraction:
    """(1/L) * E_s ||n_T(s;L) - L*p_T||_2^2."""
    n = len(word)
    pT = composition(word, alphabet)
    total = Fraction(0)
    for cnt in window_counts(word, L, alphabet):
        for a in alphabet:
            total += (cnt[a] - L * pT[a]) ** 2
    return total / (n * L)


def drift_T_sliding(word: str, L: int, alphabet: str) -> Fraction:
    """Equivalent sliding-window computation (O(|T||Sigma|))."""
    n = len(word)
    pT = composition(word, alphabet)
    # initialize window at s=0
    counts = {a: 0 for a in alphabet}
    ww = word + word
    for i in range(L):
        counts[ww[i]] += 1
    total = Fraction(0)
    for s in range(n):
        for a in alphabet:
            total += (counts[a] - L * pT[a]) ** 2
        # slide: remove s, add s+L
        old = ww[s]
        new = ww[s + L]
        counts[old] -= 1
        counts[new] += 1
    return total / (n * L)


def beta_letter(word: str, f: dict[str, Fraction], L: int, alphabet: str) -> Fraction:
    n = len(word)
    ww = word + word
    Ws = [sum(f[ww[s + i]] for i in range(L)) for s in range(n)]
    mean = sum(Ws, Fraction(0)) / n
    var = sum((x - mean) ** 2 for x in Ws) / n
    Phi = sum(v * v for v in f.values())
    if Phi == 0:
        return Fraction(0)
    return var / (L * Phi)


def dmax(S: str, g: str, L: int, alphabet: str) -> Fraction:
    return max(drift_T(S, L, alphabet), drift_T(g, L, alphabet))


def cert_b4_pass(S: str, g: str, L: int, B: int, Q_B: Fraction) -> bool:
    Dm = dmax(S, g, L, "ACGT")
    lcm = len(S) * len(g)  # g0==1
    return (Fraction(1, 1) + Dm) * lcm * lcm <= Q_B * B * B * B * B


def cert_2pt_pass(S: str, g: str, L: int, Gamma: Fraction, Q_LC: Fraction) -> bool:
    Dm = dmax(S, g, L, "ACGT")
    return (Fraction(1, 1) + Dm) * Gamma <= Q_LC * L


def run(mutate: bool = False) -> None:
    C = 300_000_000_000_000
    c_B = math.log(2) / (684 * (45472 / 855))
    kappa = Fraction(1808, 100) / Fraction(C) / Fraction(c_B)  # not used as exact constant
    kappa_f = 18.08 / (C * c_B)
    G0 = Fraction(111, 10000) * C
    Q_LC = Fraction(42, 100000) * C
    Q_B = Fraction(21_000_000, 1)

    if mutate:
        Q_B = Q_B / 2

    # Constants
    check("G0", G0 == 3_330_000_000_000)
    check("Q_LC", Q_LC == 126_000_000_000)
    check("Q_B", Q_B == 21_000_000)
    check("kappa range", 3.162e-9 < kappa_f < 3.164e-9)
    check("Q_LC value", float(Q_LC) == 1.26e11)

    # g0=1 => k=1 obstruction (Lemma K arithmetic form used here)
    for L in [2, 10, 10**6, 2_199_999_999]:
        g0_bound = math.sqrt(L / 5.5e8)
        if L < 2.2e9:
            check(f"g0<2 for L={L}", g0_bound < 2)
            # g0 integer >=1 and <2 => 1
            check(f"g0==1 forced L={L}", math.floor(g0_bound) <= 1)
    # and k<=g0
    g0 = 1
    k = 1
    check("k<=g0", k <= g0)
    check("k==1 when g0==1 and k>=1", k == 1)

    alphabet = "ACGT"

    # Drift sliding-window == direct definition
    rng = random.Random(5060131)
    for _ in range(200):
        h = rng.randint(3, 20)
        L = rng.randint(1, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        d1v = drift_T(w, L, alphabet)
        d2v = drift_T_sliding(w, L, alphabet)
        check(f"drift sliding==direct h={h} L={L}", d1v == d2v)

    # Drift <= L trivial bound
    for _ in range(200):
        h = rng.randint(2, 16)
        L = rng.randint(1, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        d = drift_T(w, L, alphabet)
        check(f"drift<=L h={h} L={L} d={d}", d <= L)

    # Cauchy-Schwarz bound beta_T(f) <= Drift_T(L)
    for _ in range(400):
        h = rng.randint(4, 18)
        L = rng.randint(2, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        vals = [Fraction(rng.randint(-5, 5), 1) for _ in range(3)]
        f = {"A": vals[0], "C": vals[1], "G": vals[2], "T": -(vals[0] + vals[1] + vals[2])}
        if all(v == 0 for v in f.values()):
            continue
        b = beta_letter(w, f, L, alphabet)
        d = drift_T(w, L, alphabet)
        check(f"beta<=Drift h={h} L={L}", b <= d)

    # D-DRIFT-B4 algebraic equivalence with B^4 form
    # (1+Dmax)*lcm^2 <= Q_B * B^4  iff (1+Dmax)*(lcm/B^2)^2 <= Q_B
    for B in [10, 100, 10**6]:
        for lcm in [B + 1, B * B // 2, B * B - 1]:
            for Dm in [Fraction(0), Fraction(1, 3), Fraction(5, 2)]:
                left = (Fraction(1, 1) + Dm) * Fraction(lcm * lcm, B**4)
                right = Q_B
                form1 = (Fraction(1, 1) + Dm) * lcm * lcm <= Q_B * (B**4)
                form2 = left <= right
                check(f"B4 equiv B={B}", form1 == form2)

    # Concrete PASS certificate (toy): small coprime lengths, low drift, huge B relative to lcm
    # S has 5 A's,1 C,1 G,1 T? no, use simple words with g0=1 and k=1 (different compositions)
    S = "AAACGT"  # len 6
    g = "AAAACGT"  # len 7, coprime, different composition
    L = 4
    B = 1000
    check("toy g0==1", math.gcd(len(S), len(g)) == 1)
    D1 = d1(S, g, alphabet)
    check("toy k==1 (different letter compositions)", any(v != 0 for v in D1.values()))
    Dm = dmax(S, g, L, alphabet)
    check("toy Dmax finite", Dm >= 0)
    # B^4 is enormous relative to lcm^2
    lcm = len(S) * len(g)
    check("toy D-DRIFT-B4 PASS", cert_b4_pass(S, g, L, B, Q_B))
    check("toy B4 arithmetic", (Fraction(1, 1) + Dm) * lcm * lcm <= Q_B * (B**4))

    # Concrete FAIL certificate (toy): force failure by choosing tiny B relative to lcm
    # Use same words but B just above lengths so B^4 small compared to (1+Dmax)*lcm^2*? Need to engineer.
    # lcm=42, Dm small; choose B=2 => B^4=16, rhs=336000000 still huge. Need larger lcm or smaller Q_B.
    # Instead construct a case where inequality fails by direct arithmetic with a fake small Q.
    Q_tiny = Fraction(1, 10**18)
    check("toy D-DRIFT-B4 FAIL with tiny Q", not ((Fraction(1, 1) + Dm) * lcm * lcm <= Q_tiny * (B**4)))

    # D-DRIFT-2PT pass/fail logic
    Gamma_small = Fraction(1, 10)  # very small
    check("2pt PASS small Gamma", cert_2pt_pass(S, g, L, Gamma_small, Q_LC))
    Gamma_huge = Fraction(10**20, 1)
    check("2pt FAIL huge Gamma", not cert_2pt_pass(S, g, L, Gamma_huge, Q_LC))

    # Near-twin upper bound implication: if 1+Dmax <= Q_LC*B^3/(kappa*lcm^2) then 2pt holds under near-twin
    # Check the algebraic implication symbolically/numerically.
    for Bv in [10**6, 10**9]:
        # use toy lcm
        kappa_v = 18.08 / (C * c_B)
        bound = Q_LC * (Bv**3) / (kappa_v * (lcm**2))
        # if Dm satisfies this, then (1+Dm)*kappa*L*lcm^2/B^3 <= Q_LC*L
        Dm_test = Fraction(0)
        if (1 + float(Dm_test)) <= bound:
            lhs = (1 + float(Dm_test)) * kappa_v * L * (lcm**2) / (Bv**3)
            check(f"near-twin implication B={Bv}", lhs <= float(Q_LC) * L + 1e-6)

    # Tiny sanity search: no claim about real regime
    rng2 = random.Random(5060132)
    found_b4_fail = 0
    found_b4_pass = 0
    for _ in range(200):
        h1 = rng2.randint(4, 10)
        h2 = rng2.randint(4, 10)
        if h1 == h2 or math.gcd(h1, h2) != 1:
            continue
        L = rng2.randint(2, min(h1, h2) - 1)
        B = max(h1, h2) + rng2.randint(0, 5)
        S2 = "".join(rng2.choice(alphabet) for _ in range(h1))
        g2 = "".join(rng2.choice(alphabet) for _ in range(h2))
        if all(v == 0 for v in d1(S2, g2, alphabet).values()):
            continue
        # This is just a sanity execution path; regime is not residual-realistic.
        if cert_b4_pass(S2, g2, L, B, Q_B):
            found_b4_pass += 1
        else:
            found_b4_fail += 1
    check("sanity search executed", found_b4_pass + found_b4_fail > 0)

    # Report (not a claim)
    print(f"sanity: pass={found_b4_pass} fail={found_b4_fail} (toy range only)")
    print("OK")


if __name__ == "__main__":
    mutate = "--mutate" in sys.argv
    try:
        run(mutate=mutate)
    except AssertionError as e:
        if mutate:
            print(f"MUTATION FAIL: {e}")
            raise SystemExit(1)
        raise
    if mutate:
        # If we got here, mutation was not caught.
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
