#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-g01-drift-certificate-506 (commit 0aed81a6b).

Stdlib only, deterministic. Checks the certificate's arithmetic/logic claims.
Not a proof; no M2 closure claim.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


ALPH = "ACGT"


def composition(word: str) -> dict[str, Fraction]:
    n = len(word)
    return {a: Fraction(sum(1 for c in word if c == a), n) for a in ALPH}


def window_counts(word: str, L: int) -> list[dict[str, int]]:
    n = len(word)
    ww = word + word
    return [{a: sum(1 for i in range(L) if ww[s + i] == a) for a in ALPH} for s in range(n)]


def drift_direct(word: str, L: int) -> Fraction:
    n = len(word)
    p = composition(word)
    total = Fraction(0)
    for cnt in window_counts(word, L):
        for a in ALPH:
            total += (cnt[a] - L * p[a]) ** 2
    return total / (n * L)


def drift_sliding(word: str, L: int) -> Fraction:
    n = len(word)
    p = composition(word)
    ww = word + word
    counts = {a: 0 for a in ALPH}
    for i in range(L):
        counts[ww[i]] += 1
    total = Fraction(0)
    for s in range(n):
        for a in ALPH:
            total += (counts[a] - L * p[a]) ** 2
        counts[ww[s]] -= 1
        counts[ww[s + L]] += 1
    return total / (n * L)


def beta_letter(word: str, f: dict[str, Fraction], L: int) -> Fraction:
    n = len(word)
    ww = word + word
    Ws = [sum(f[ww[s + i]] for i in range(L)) for s in range(n)]
    mean = sum(Ws, Fraction(0)) / n
    var = sum((x - mean) ** 2 for x in Ws) / n
    Phi = sum(v * v for v in f.values())
    if Phi == 0:
        return Fraction(0)
    return var / (L * Phi)


def run(mutate: bool = False) -> None:
    # Constants (scope lock)
    C = 300_000_000_000_000
    v5 = Fraction(45472, 855)
    c_B = math.log(2) / (684 * float(v5))
    kappa = 18.08 / (C * c_B)
    G0 = Fraction(111, 10000) * C
    Q_LC = Fraction(42, 100000) * C
    Q_B = Fraction(21_000_000, 1)

    check("v5", abs(float(v5) - 53.18362573099415) < 1e-12)
    check("c_B range", 1.905e-5 < c_B < 1.906e-5)
    check("kappa range", 3.162e-9 < kappa < 3.164e-9)
    check("G0", G0 == 3_330_000_000_000)
    check("Q_LC", Q_LC == 126_000_000_000)
    check("Q_B", Q_B == 21_000_000)

    if mutate:
        # Mutation: weaken Q_B so a failing case would be accepted.
        Q_B = Q_B * 10**30

    # R2/Lemma K arithmetic: g0=1 forced for L < 2.2e9
    for L in [2, 10**6, 2_199_999_999]:
        g0_bound = math.sqrt(L / 5.5e8)
        check(f"g0 bound <2 L={L}", g0_bound < 2)
    check("boundary 2.2e9 gives 2", abs(math.sqrt(2.2e9 / 5.5e8) - 2.0) < 1e-12)
    # k <= g0 and g0==1 => k==1
    g0 = 1
    k = 1
    check("k<=g0", 1 <= k <= g0)
    check("k forced 1", k == 1)

    # Drift identity: direct == sliding; drift >= 0
    rng = random.Random(50620261231)
    for _ in range(250):
        h = rng.randint(2, 22)
        L = rng.randint(1, h)
        w = "".join(rng.choice(ALPH) for _ in range(h))
        dd = drift_direct(w, L)
        ds = drift_sliding(w, L)
        check(f"direct==sliding h={h} L={L}", dd == ds)
        check(f"drift>=0 h={h} L={L}", dd >= 0)
        check(f"drift<=L h={h} L={L}", dd <= L)

    # Cauchy-Schwarz bound beta_T(f) <= Drift_T(L)
    for _ in range(400):
        h = rng.randint(3, 18)
        L = rng.randint(2, h)
        w = "".join(rng.choice(ALPH) for _ in range(h))
        vals = [Fraction(rng.randint(-7, 7), 1) for _ in range(3)]
        f = {"A": vals[0], "C": vals[1], "G": vals[2], "T": -(vals[0] + vals[1] + vals[2])}
        if all(v == 0 for v in f.values()):
            continue
        b = beta_letter(w, f, L)
        d = drift_direct(w, L)
        check(f"CS beta<=Drift h={h} L={L}", b <= d)

    # Cor A B^4 specialization (g0=1,k=1 => N=L): (1+beta)*(L/N)*(lcm/B^2)^2 <= Q_B
    # becomes (1+beta)*lcm^2 <= Q_B*B^4.
    for B in [10, 10**6, 10**9]:
        for hS in [B - 1, B // 2 + 1]:
            for hg in [B, B // 3 + 2]:
                if hS < 2 or hg < 2 or math.gcd(hS, hg) != 1:
                    continue
                lcm = hS * hg
                N = 17  # arbitrary L here; specialization means N==L
                L = N
                for Dm in [Fraction(0), Fraction(1, 5), Fraction(3, 2)]:
                    corA = (Fraction(1) + Dm) * Fraction(L, N) * Fraction(lcm * lcm, B**4)
                    b4 = (Fraction(1) + Dm) * lcm * lcm <= Q_B * B**4
                    check("B4==CorA specialization", (corA <= Q_B) == b4)
                break
            break

    # Two-point specialization: (1+beta)*Gamma/N <= Q_LC, N==L => (1+beta)*Gamma <= Q_LC*L
    for L in [2, 10**6]:
        for Dm in [Fraction(0), Fraction(7, 3)]:
            for Gamma in [Fraction(0), Fraction(10**20), Fraction(1, 10)]:
                left = (Fraction(1) + Dm) * Gamma / L
                check("2pt specialization", (left <= Q_LC) == ((Fraction(1) + Dm) * Gamma <= Q_LC * L))

    # Concrete toy PASS/FAIL
    S = "AAACGT"
    g = "AAAACGT"
    L = 4
    B = 1000
    check("toy coprime", math.gcd(len(S), len(g)) == 1)
    check("toy different composition", composition(S) != composition(g))
    Dm = max(drift_direct(S, L), drift_direct(g, L))
    lcm = len(S) * len(g)
    check("toy PASS B4", (Fraction(1) + Dm) * lcm * lcm <= Q_B * B**4)
    # Real FAIL: make the inequality false by using tiny Q
    Q_tiny = Fraction(1, 10**18)
    check("toy FAIL tiny Q", not ((Fraction(1) + Dm) * lcm * lcm <= Q_tiny * B**4))

    # Also a real arithmetic FAIL under true Q_B by choosing impossible small B
    # Need (1+Dmax)*lcm^2 > Q_B*B^4. Pick B=2, lcm large? but need B>L>=2 and lengths <=B.
    # Not possible in real regime; so instead certify a direct arithmetic counterexample:
    Dm_big = Fraction(10**9)
    lcm_big = 10**12
    B_small = 10**5
    check("arith FAIL true Q_B", not ((Fraction(1) + Dm_big) * lcm_big * lcm_big <= Q_B * B_small**4))

    # Sanity search (toy range): all pass because B^4 dominates; this is NOT a regime claim.
    rng2 = random.Random(5060132)
    pass_n = fail_n = 0
    for _ in range(200):
        h1 = rng2.randint(4, 10)
        h2 = rng2.randint(4, 10)
        if h1 == h2 or math.gcd(h1, h2) != 1:
            continue
        Lw = rng2.randint(2, min(h1, h2) - 1)
        Bw = max(h1, h2) + rng2.randint(0, 5)
        w1 = "".join(rng2.choice(ALPH) for _ in range(h1))
        w2 = "".join(rng2.choice(ALPH) for _ in range(h2))
        if composition(w1) == composition(w2):
            continue
        Dmw = max(drift_direct(w1, Lw), drift_direct(w2, Lw))
        lcmw = h1 * h2
        if (Fraction(1) + Dmw) * lcmw * lcmw <= Q_B * Bw**4:
            pass_n += 1
        else:
            fail_n += 1
    check("sanity executed", pass_n + fail_n > 0)
    # Documented toy-range property: in this tiny range B^4 dominates overwhelmingly.
    # We do not assert pass_n==200 as a theorem, but record it.
    print(f"sanity toy-range: pass={pass_n} fail={fail_n} (not a residual-regime claim)")
    print("AUDIT OK")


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
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
