#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-t2c-certificate-506.md (commit d3da4b929).

Checks the T2C algebra/scope claims defensibly; not a closure of B>L near-twin
residual and not a general lower bound. Stdlib only, deterministic.

Run:
  python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate_audit.py
  python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate_audit.py --mutate
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction

EPS = Fraction(1, 20)
LAMBDA = Fraction(14, 15)
C_FAM = 3 * 10**14
V5 = Fraction(45472, 855)
C_B = math.log(2) / (684 * float(V5))
KAPPA = 18.08 / (C_FAM * C_B)
G0 = 0.0111 * C_FAM
Q_LC = 4.2e-4 * C_FAM
Q_B = 2.1e7


def ok(name: str) -> None:
    print(f"[OK] {name}")


def check(name: str, cond: bool, msg: str = "") -> None:
    if not cond:
        raise SystemExit(f"[FAIL] {name}: {msg}")
    ok(name)


def t2c_objects(q: int, lcm_val: int, L: int, var_ny_nx: Fraction, qT_x_plus_y: Fraction):
    """T2C objects for f_*=q(e_y-e_x), m=1, nu=N=L, c=1."""
    Phi = Fraction(2 * q * q, 1)
    Delta = Fraction(L, 1) * LAMBDA * Phi / Fraction(lcm_val, 1)
    R = Fraction(2 * abs(q) * L, 1)
    varW = Fraction(q * q, 1) * var_ny_nx
    Ef2 = Fraction(q * q, 1) * qT_x_plus_y
    sigma2 = LAMBDA * LAMBDA * varW + Fraction(L, 1) * Ef2
    e = (Delta * Delta) / (8 * sigma2 + Fraction(4, 3) * R * Delta)
    beta = varW / (Fraction(L, 1) * Phi)
    return Phi, Delta, R, varW, Ef2, sigma2, e, beta


def test_constants() -> None:
    check("A1 lambda", LAMBDA == Fraction(14, 15))
    check("A2 cB range", 1.905e-5 < C_B < 1.906e-5, str(C_B))
    check("A3 C*cB", abs(C_FAM * C_B - 5.716269192249724e9) < 1e-3)
    check("A4 kappa", abs(KAPPA - 18.08 / (C_FAM * C_B)) < 1e-30)
    check("A5 Q_LC", Q_LC == 1.26e11)
    check("A6 Q_B/G0", Q_B == 2.1e7 and G0 == 3.33e12)
    check("A7 lambda^2/2 floor", LAMBDA * LAMBDA / 2 == Fraction(98, 225))


def test_algebra() -> None:
    rng = random.Random(20261231)
    for i in range(250):
        q = rng.choice([-5, -2, -1, 1, 2, 3, 4])
        L = rng.randint(2, 2000)
        h = rng.randint(L + 1, 5000)
        hp = h + rng.randint(1, 5000)
        if math.gcd(h, hp) != 1:
            hp += 1
        lcm_val = (h * hp) // math.gcd(h, hp)
        # random valid variance and qT mass
        var_ny_nx = Fraction(rng.randint(0, 10**6), 10**6) * Fraction(L * L, 2)
        qT = Fraction(rng.randint(1, 10**6), 10**6)
        Phi, Delta, R, varW, Ef2, sigma2, e, beta = t2c_objects(q, lcm_val, L, var_ny_nx, qT)
        # independent formula for e
        e_note = (Fraction(L, 1) * LAMBDA * LAMBDA * q * q) / (
            Fraction(lcm_val * lcm_val, 1) * (
                2 * LAMBDA * LAMBDA * var_ny_nx / Fraction(L, 1)
                + 2 * qT
                + Fraction(4, 3) * abs(q) * Fraction(L, 1) * LAMBDA / Fraction(lcm_val, 1)
            )
        )
        check("B1 e matches note formula" if i == 0 else "B1e", abs(float(e - e_note)) < 1e-18 * max(1.0, float(abs(e_note))), f"{e} vs {e_note}")
        check("B2 Phi" if i == 0 else "B2e", Phi == 2 * q * q)
        check("B3 Delta" if i == 0 else "B3e", Delta == Fraction(L, 1) * LAMBDA * Fraction(2 * q * q, lcm_val))
        check("B4 R uses |q|" if i == 0 else "B4e", R == Fraction(2 * abs(q) * L, 1))
        check("B5 beta" if i == 0 else "B5e", beta == var_ny_nx / Fraction(2 * L, 1))
        if e <= 0:
            raise SystemExit(f"[FAIL] B6 positive e: {e}")
    ok("B1-B6 algebraic identities (250 random points, signed q)")


def test_s4_equivalence() -> None:
    # For g0=1,k=1,N=L: (1+beta)*Gamma/N <= Q_LC  <=> (1+beta)*Gamma <= Q_LC*L.
    rng = random.Random(17)
    for _ in range(100):
        L = rng.randint(2, 10**6)
        beta = Fraction(rng.randint(0, 10**8), 10**6)
        Gamma = Fraction(rng.randint(1, 10**12), 10**3)
        N = L
        a = (Fraction(1, 1) + beta) * Gamma / Fraction(N, 1) <= Fraction(Q_LC)
        b = (Fraction(1, 1) + beta) * Gamma <= Fraction(Q_LC) * Fraction(L, 1)
        check("C S4 equivalence" if _ == 0 else "Ceq", a == b)
    ok("C S4 equivalence (g0=1,k=1,N=L)")


def test_one_c() -> None:
    rng = random.Random(506)
    for _ in range(120):
        L = rng.randint(2, 300)
        h = rng.randint(L + 1, 1000)
        hp = h + rng.randint(1, 1000)
        if math.gcd(h, hp) != 1:
            continue
        lcm_val = h * hp
        B = hp
        for truth_h in (h, hp):
            p = Fraction(L, truth_h)
            var_ny_nx = 4 * p * (1 - p)
            # noisy mass qT(A)+qT(C) for one-C truth
            pTA = Fraction(truth_h - 1, truth_h)
            pTC = Fraction(1, truth_h)
            qA = LAMBDA * pTA + (1 - LAMBDA) * Fraction(1, 4)
            qC = LAMBDA * pTC + (1 - LAMBDA) * Fraction(1, 4)
            qT = qA + qC
            check("D1 qT<=1" if _ == 0 else "D1e", qT <= 1)
            Phi, Delta, R, varW, Ef2, sigma2, e, beta = t2c_objects(1, lcm_val, L, var_ny_nx, qT)
            check("D2 var<=1" if _ == 0 else "D2e", var_ny_nx <= 1)
            check("D3 beta<=1/(2L)" if _ == 0 else "D3e", beta <= Fraction(1, 2 * L))
            n2 = (C_FAM * C_B * (B**4) * 3 / L - 1) / 2
            thresh = math.log(4 * 16 * 8)
            check("D4 margin" if _ == 0 else "D4e", n2 * float(e) >= thresh, f"margin {n2*float(e)} < {thresh}")
    ok("D1-D4 one-C discharge sanity (sampled)")


def window_var_two_block(M: int, Lw: int) -> Fraction:
    T = ["y"] * M + ["x"] * M
    vals = []
    for s in range(len(T)):
        w = [T[(s + j) % len(T)] for j in range(Lw)]
        vals.append(w.count("y") - w.count("x"))
    mean = Fraction(sum(vals), len(vals))
    return Fraction(sum((v - mean) * (v - mean) for v in vals), len(vals))


def test_obstruction_witness() -> None:
    # explicit high-spread two-block word: variance is Omega(Lw^2)
    M = 1000
    Lw = 300
    var_ny_nx = window_var_two_block(M, Lw)
    check("E1 high spread", var_ny_nx > Fraction(Lw * Lw, 10), str(var_ny_nx))
    beta = var_ny_nx / Fraction(2 * Lw, 1)
    check("E2 beta linear-scale", beta > Fraction(Lw, 20), str(beta))

    # bounded-spread synthetic instance is certified (actual computation)
    q = 1
    L = 1000
    h = 10**6
    hp = 10**6 + 3
    lcm_val = h * hp
    B = hp
    var_small = Fraction(1, 1)
    qT = Fraction(29, 30)
    _, _, _, _, _, _, e_good, beta_good = t2c_objects(q, lcm_val, L, var_small, qT)
    n2 = (C_FAM * C_B * (B**4) * 3 / L - 1) / 2
    thresh = math.log(4 * 16 * 8)
    check("E3 bounded spread small beta", beta_good <= Fraction(1, 2000))
    check("E4 bounded spread certified", n2 * float(e_good) > 100 * thresh)


def mutation_check() -> bool:
    """Return True if the mutation is detected (i.e. audit catches the bad formula)."""
    # Mutant: drop variance term (range-only / no-spread control).
    q = 1
    L = 2 * 10**9
    h = 2 * 10**9 + 1
    hp = 2 * 10**9 + 3
    lcm_val = h * hp
    B = hp
    V0 = Fraction(3 * 10**9, 1)  # huge spread
    var_ny_nx = V0 * L  # Omega(L^2)
    qT = Fraction(1, 1)
    _, _, _, _, _, _, e_true, _ = t2c_objects(q, lcm_val, L, var_ny_nx, qT)
    # wrong e: omit variance contribution
    e_wrong = (Fraction(L, 1) * LAMBDA * LAMBDA * q * q) / (
        Fraction(lcm_val * lcm_val, 1) * (
            2 * qT + Fraction(4, 3) * abs(q) * Fraction(L, 1) * LAMBDA / Fraction(lcm_val, 1)
        )
    )
    n2 = (C_FAM * C_B * (B**4) * 3 / L - 1) / 2
    thresh = math.log(4 * 16 * 8)
    true_pass = n2 * float(e_true) >= thresh
    wrong_pass = n2 * float(e_wrong) >= thresh
    return (not true_pass) and wrong_pass


def test_mutation() -> None:
    check("F mutation detected", mutation_check(), "dropped-variance mutant not detected")


def main() -> None:
    if "--mutate" in sys.argv:
        # In mutate mode, run the BAD formula as if it were the certificate.
        # The audit should reject it.
        detected = mutation_check()
        if detected:
            print("MUTATION FAIL: dropped-variance formula falsely certifies a high-spread T2C case")
            sys.exit(1)
        print("MUTATION UNDETECTED")
        sys.exit(1)

    test_constants()
    test_algebra()
    test_s4_equivalence()
    test_one_c()
    test_obstruction_witness()
    test_mutation()
    print("OK")


if __name__ == "__main__":
    main()
