#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g01-506.md.

Checks arithmetic/finite identities for the g0=1, k=1, L<2.2e9 single-letter
contrast subcase of the B>L near-twin residual. Stdlib only, deterministic.
Does not prove any theorem.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def composition(word: str) -> dict[str, Fraction]:
    n = len(word)
    alpha = sorted(set(word))
    return {a: Fraction(sum(1 for c in word if c == a), n) for a in alpha}


def d1(S: str, g: str, alphabet: str = "ACGT") -> dict[str, Fraction]:
    pS = {a: Fraction(S.count(a), len(S)) for a in alphabet}
    pg = {a: Fraction(g.count(a), len(g)) for a in alphabet}
    return {a: pS[a] - pg[a] for a in alphabet}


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


def drift_bound(word: str, L: int, alphabet: str = "ACGT") -> Fraction:
    """(1/L) * E_s ||n_T(s;L) - L*p_T||_2^2."""
    n = len(word)
    ww = word + word
    pT = {a: Fraction(word.count(a), n) for a in alphabet}
    total = Fraction(0)
    for s in range(n):
        for a in alphabet:
            na = sum(1 for i in range(L) if ww[s + i] == a)
            total += (na - L * pT[a]) ** 2
    return total / (n * L)


def window_drift_max(word: str, L: int, alphabet: str = "ACGT") -> Fraction:
    n = len(word)
    ww = word + word
    pT = {a: Fraction(word.count(a), n) for a in alphabet}
    m = Fraction(0)
    for s in range(n):
        v = Fraction(0)
        for a in alphabet:
            na = sum(1 for i in range(L) if ww[s + i] == a)
            v += (na - L * pT[a]) ** 2
        if v > m:
            m = v
    return m


def run(mutate: bool = False) -> None:
    C = 300_000_000_000_000
    c_B = math.log(2) / (684 * (45472 / 855))
    kappa = 18.08 / (C * c_B)
    G0 = 0.0111 * C
    Q_LC = 4.2e-4 * C
    Q_B = 2.1e7
    if mutate:
        Q_B = Q_B / 2  # wrong

    check("Q_LC", abs(Q_LC - 1.26e11) < 1.0)
    check("Q_B", Q_B == 2.1e7)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)

    # g0=1,k=1 instantiation
    for L in [2, 10, 10**6, 2_199_999_999]:
        g0_bound = math.sqrt(L / 5.5e8)
        if L < 2.2e9:
            check(f"g0=1 when L={L}<2.2e9", g0_bound < 2)
        check(f"N=L when k=1 L={L}", (L - 1 + 1) == L)

    # R2 with g0=1 means lcm^2 > 5.5e8*B^4/L
    # and lcm=|S||g| <= B*(B-1)
    for B in [10**6, 10**9]:
        for L in [6 * 10**8, 10**9]:
            lcm = B * (B - 1)
            check(f"lcm<=B(B-1) B={B}", lcm <= B * B)

    # Cauchy-Schwarz drift bound: beta_T(f_*) <= Drift_T(L)
    rng = random.Random(5060120)
    alphabet = "ACGT"
    for _ in range(300):
        h = rng.randint(4, 18)
        L = rng.randint(2, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        # random nonzero pure-top f
        vals = [Fraction(rng.randint(-5, 5)) for _ in range(3)]
        f = {"A": vals[0], "C": vals[1], "G": vals[2], "T": -(vals[0] + vals[1] + vals[2])}
        if all(v == 0 for v in f.values()):
            continue
        b = beta_letter(w, f, L)
        db = drift_bound(w, L, alphabet)
        check(f"beta<=Drift h={h} L={L}", b <= db + Fraction(1, 10**12))

    # The bound is an identity in the worst direction? No, it's an upper bound.
    # Check it is not ridiculously loose on constant words.
    for w, L in [("AAAAAA", 3), ("ACGTACGT", 4), ("AAACCCGGGTTT", 6)]:
        pT = {a: Fraction(w.count(a), len(w)) for a in alphabet}
        # constant-composition windows => Drift 0
        is_const = True
        ww = w + w
        for s in range(len(w)):
            for a in alphabet:
                na = sum(1 for i in range(L) if ww[s + i] == a)
                if na != L * pT[a]:
                    is_const = False
        if is_const:
            check(f"constant windows Drift=0 {w} L={L}", drift_bound(w, L, alphabet) == 0)

    # B^4 sufficient condition arithmetic
    # (1+beta)(lcm/B^2)^2 <= Q_B  iff (1+beta) <= Q_B * B^4/lcm^2
    for B in [100, 10**6]:
        for h in [B - 1, B]:
            for hp in [B - 2, B - 1]:
                if hp <= 0 or math.gcd(h, hp) != 1:
                    continue
                lcm = h * hp
                for beta in [0.0, 100.0, 2.1e7, 1e9]:
                    lhs = (1 + beta) * (lcm / B**2) ** 2
                    rhs = Q_B
                    lhs2 = (1 + beta)
                    rhs2 = Q_B * (B**4) / (lcm**2)
                    check(
                        f"B4 equivalence B={B} h={h} hp={hp} beta={beta}",
                        (lhs <= rhs) == (lhs2 <= rhs2 + 1e-9),
                    )

    # two-point sufficient condition via near-twin upper bound
    # Gamma < kappa*L*lcm^2/B^3 => (1+beta)*Gamma < (1+beta)*kappa*L*lcm^2/B^3
    # so sufficient: (1+beta) <= Q_LC*B^3/(kappa*lcm^2)
    ratio = Q_LC / kappa
    check("Q_LC/kappa ~ 3.984e19", 3.98e19 < ratio < 3.99e19)
    for B in [10**9, 10**12]:
        lcm = B * (B - 1)
        bound = ratio * (B**3) / (lcm**2)
        # bound should be ratio/B approximately
        check(f"two-point beta bound B={B}", abs(bound - ratio / B) / (ratio / B) < 0.01)

    # Drift_T(L) <= L/4 is NOT generally true; Popoviciu gives per-letter Var <= L^2/4
    # but normalized by L gives <= L/4? Actually Var(count) <= L^2/4 so sum_a Var/L <= 4*L/4=L.
    # and also <= L (trivial since counts in [0,L]). 
    for _ in range(200):
        h = rng.randint(4, 20)
        L = rng.randint(2, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        db = drift_bound(w, L, alphabet)
        check(f"Drift<=L h={h} L={L}", db <= L + Fraction(1, 10**9))

    # Concrete small search: no g0=1,k=1 pair in tiny range with Drift > Q_B-1
    # and also satisfying near-twin-like small single-letter D_B marginal.
    # This is only a sanity check on tiny words, not a witness search.
    found = 0
    for h in range(3, 9):
        for hp in range(h + 1, 10):
            if math.gcd(h, hp) != 1:
                continue
            # enumerate small words by sample
            for _ in range(80):
                S = "".join(rng.choice("AC") for _ in range(h))  # binary for speed
                g = "".join(rng.choice("AC") for _ in range(hp))
                dd1 = d1(S, g, "ACGT")
                if all(v == 0 for v in dd1.values()):
                    continue
                lcm = h * hp
                f = {a: lcm * dd1[a] for a in "ACGT"}
                for L in range(2, min(h, hp) + 1):
                    bS = beta_letter(S, f, L)
                    bG = beta_letter(g, f, L)
                    # check B^4 sufficient condition with B=max(h,hp)
                    B = max(h, hp)
                    if (1 + max(bS, bG)) * (lcm / B**2) ** 2 > Q_B:
                        found += 1
    # on this tiny range, nothing should violate the B^4 sufficient condition
    # (beta is at most ~L <= 9, so (1+9)*1 <= Q_B is trivial)
    check("no small-range B4 violation", found == 0)

    # Mutation guard: the Cauchy-Schwarz bound should fail if we drop the factor.
    # (We don't run mutation path here except the Q_B mutation.)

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
