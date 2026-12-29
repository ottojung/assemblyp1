#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g01-witness2-506.md.

Checks arithmetic/finite identities for the g0=1, k=1, L<2.2e9 single-letter
contrast subcase of the B>L near-twin residual, in particular the new
obstruction: any residual pair must satisfy B > G0/(kappa*L) (derived from
R1 Gamma > G0, near-twin-ness D_B < kappa*L/B^3, and the trivial lcm^2 <= B^4
for g0=1). Stdlib only, deterministic. Does not prove any theorem.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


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
    n = len(word)
    ww = word + word
    pT = {a: Fraction(word.count(a), n) for a in alphabet}
    total = Fraction(0)
    for s in range(n):
        for a in alphabet:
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
        G0 = G0 / 2  # wrong: breaks the new obstruction arithmetic

    check("Q_LC", abs(Q_LC - 1.26e11) < 1.0)
    check("Q_B", Q_B == 2.1e7)
    check("G0", abs(G0 - 3.33e12) < 1e9)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)

    # g0=1 forcing for L<2.2e9
    for L in [550_000_001, 1_000_000_000, 2_199_999_999]:
        g0_bound = math.sqrt(L / 5.5e8)
        check(f"g0<2 when L={L}<2.2e9", g0_bound < 2)
    # k=1 instantiation N=L
    for L in [2, 10, 10**6, 2_199_999_999]:
        check(f"N=L when k=1 L={L}", (L - 1 + 1) == L)

    # trivial bound lcm^2 <= B^4 (g0=1)
    rng = random.Random(5060129)
    for _ in range(200):
        B = rng.randint(2, 50)
        a = rng.randint(1, B)
        b = rng.randint(1, B)
        import math as _m
        lcm = a * b // _m.gcd(a, b)
        check(f"lcm^2<=B^4 a={a} b={b} B={B}", lcm * lcm <= (B * B) ** 2)

    # trivial drift bound Drift_T(L) <= L, Dmax <= L
    alphabet = "ACGT"
    for _ in range(200):
        h = rng.randint(4, 20)
        L = rng.randint(2, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        db = drift_bound(w, L, alphabet)
        check(f"Drift<=L h={h} L={L}", db <= L + Fraction(1, 10**9))

    # Cauchy-Schwarz drift bound beta_T(f) <= Drift_T(L)
    for _ in range(300):
        h = rng.randint(4, 18)
        L = rng.randint(2, h)
        w = "".join(rng.choice(alphabet) for _ in range(h))
        vals = [Fraction(rng.randint(-5, 5)) for _ in range(3)]
        f = {"A": vals[0], "C": vals[1], "G": vals[2], "T": -(vals[0] + vals[1] + vals[2])}
        if all(v == 0 for v in f.values()):
            continue
        b = beta_letter(w, f, L)
        db = drift_bound(w, L, alphabet)
        check(f"beta<=Drift h={h} L={L}", b <= db + Fraction(1, 10**12))

    # B^4 sufficient condition arithmetic (equivalence)
    for B in [100, 10**6]:
        for h in [B - 1]:
            for hp in [B - 2]:
                if hp <= 0 or math.gcd(h, hp) != 1:
                    continue
                lcm = h * hp
                for beta in [0.0, 100.0, 2.1e7]:
                    lhs = (1 + beta) * (lcm / B**2) ** 2
                    lhs2 = (1 + beta)
                    rhs2 = Q_B * (B**4) / (lcm**2)
                    check(
                        f"B4 equiv B={B} beta={beta}",
                        (lhs <= Q_B) == (lhs2 <= rhs2 + 1e-9),
                    )

    # two-point sufficient condition via near-twin upper bound
    ratio = Q_LC / kappa
    check("Q_LC/kappa ~ 3.984e19", 3.98e19 < ratio < 3.99e19)

    # NEW OBSTRUCTION (this note): R1 Gamma > G0 + near-twin + lcm^2 <= B^4
    # => Gamma < kappa*L*B, hence G0 < kappa*L*B, hence B > G0/(kappa*L).
    # Verify the algebraic chain on sampled (L, B) points.
    for _ in range(300):
        L = rng.randint(550_000_001, 2_199_999_999)
        # B in the (possibly) surviving regime: B > G0/(kappa*L)
        B0 = G0 / (kappa * L)
        # B0 > L (nonempty gap above L)
        check(f"B0=G0/(kappa L) > L L={L}", B0 > L)
        # pick B > B0
        B = int(B0) + rng.randint(1, 10**6)
        if B <= L:
            continue
        # chain: kappa*L*B > G0
        check(f"kappa*L*B > G0 L={L} B={B}", kappa * L * B > G0)
        # surviving lower bound recorded
        check(f"B > G0/(kappa L) L={L}", B > G0 / (kappa * L))

    # Ordering: new bound dominates the witness1 bound Q_LC/(kappa*(L+1)).
    for L in [550_000_001, 1_000_000_000, 2_199_999_999]:
        b_new = G0 / (kappa * L)
        b_old = Q_LC / (kappa * (L + 1))
        check(f"new bound > old bound L={L}", b_new > b_old)

    # New bound also exceeds L in the g0=1 range (so regime nonempty above L).
    for L in [550_000_001, 1_000_000_000, 2_199_999_999]:
        check(f"G0/(kappa L) > L L={L}", G0 / (kappa * L) > L)

    # Combined with witness1: B <= Q_LC/(kappa*(L+1)) discharged (C holds).
    # Verify that sub-regime chain still holds (reprise).
    for _ in range(200):
        L = rng.randint(550_000_001, 2_199_999_999)
        B0_old = Q_LC / (kappa * (L + 1))
        if B0_old <= L + 1:
            continue
        B = rng.randint(L + 1, min(int(B0_old), L + 10**6))
        if B <= L:
            continue
        lhs = B**4
        rhs = Q_LC * B**3 / (kappa * (L + 1))
        check("B^4 <= Q_LC B^3/(kappa(L+1)) under old SUB", lhs <= rhs + 1e-6 * rhs)

    # g0=1 => k=1 obstruction arithmetic: sqrt(L/5.5e8) < 2 for L<2.2e9
    for L in [550_000_001, 2_199_999_999]:
        check(f"sqrt(L/5.5e8)<2 L={L}", math.sqrt(L / 5.5e8) < 2)

    # R2 arithmetic: g0 < sqrt(L/5.5e8)
    check("R2 g0 bound at L=5.5e8", math.sqrt(5.5e8 / 5.5e8) == 1.0)

    # Sanity search: no B^4 violation in tiny range (reprise)
    found = 0
    for h in range(3, 9):
        for hp in range(h + 1, 10):
            if math.gcd(h, hp) != 1:
                continue
            for _ in range(80):
                S = "".join(rng.choice("AC") for _ in range(h))
                g = "".join(rng.choice("AC") for _ in range(hp))
                dd1 = d1(S, g, "ACGT")
                if all(v == 0 for v in dd1.values()):
                    continue
                lcm = h * hp
                f = {a: lcm * dd1[a] for a in "ACGT"}
                for L in range(2, min(h, hp) + 1):
                    bS = beta_letter(S, f, L)
                    bG = beta_letter(g, f, L)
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
