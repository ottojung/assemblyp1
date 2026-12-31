#!/usr/bin/env python3
"""Verifier for bl-neartwin-t2c-certificate-506.md (T2C subclass, #506 M2).

Stdlib only, deterministic. Checks algebraic identities / certificate logic;
NOT a closure of the B>L near-twin residual and not a general lower bound.

Run:
  python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate.py
  python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate.py --mutate
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction

# Fixed parameters (scope-locked / imported)
EPS = Fraction(1, 20)
LAMBDA = Fraction(14, 15)
C_FAM = 3 * 10**14
V5 = Fraction(45472, 855)
C_B_FLOAT = math.log(2) / (684 * float(V5))
KAPPA = 18.08 / (C_FAM * C_B_FLOAT)
G0 = 0.0111 * C_FAM
Q_LC = 4.2e-4 * C_FAM
Q_B = 2.1e7


def ok(name: str) -> None:
    print(f"[OK] {name}")


def fail(name: str, msg: str) -> None:
    raise SystemExit(f"[FAIL] {name}: {msg}")


def check(name: str, cond: bool, msg: str = "") -> None:
    if not cond:
        fail(name, msg or "condition false")
    ok(name)


# --- [A] constants / identities ---

def test_constants() -> None:
    check("A1 lambda", LAMBDA == Fraction(14, 15))
    check("A2 c_B approx", abs(C_B_FLOAT - 1.9054230640832415e-05) < 1e-15, str(C_B_FLOAT))
    check("A2b C*c_B", abs(C_FAM * C_B_FLOAT - 5.716269192249724e9) < 1e-3, str(C_FAM*C_B_FLOAT))
    check("A3 kappa approx", abs(KAPPA - 18.08 / 5.716269192249724e9) < 1e-18, str(KAPPA))
    check("A4 G0", G0 == 3.33e12)
    check("A5 Q_LC", Q_LC == 1.26e11)
    check("A6 Q_B", Q_B == 2.1e7)
    # Gamma floor from gcd=1 marginal obstruction: lambda^2/2 = 98/225
    check("A7 lambda^2/2", LAMBDA * LAMBDA / 2 == Fraction(98, 225))


# --- [B] T2C algebra ---

def t2c_objects(q: int, lcm_val: int, L: int, var_W: Fraction, E_f2: Fraction):
    """Return (Phi, Delta, R, sigma2, e, beta) for singleton T2C.

    f_* = q*(e_y - e_x), m=1, nu=N=L, c=1.
    var_W is Var_{p_T}(W) (a rational/nonnegative real represented as Fraction/float-compatible).
    E_f2 is E_T[f_*(Y)^2].
    """
    Phi = Fraction(2 * q * q, 1)
    Delta = Fraction(L, 1) * LAMBDA * Fraction(2 * q * q, lcm_val)
    R = Fraction(2 * q * L, 1)
    sigma2 = LAMBDA * LAMBDA * Fraction(var_W) + Fraction(L, 1) * Fraction(1, 1) * Fraction(E_f2)
    # Lemma 3.3: e = Delta^2/(8*sigma2 + (4/3)*R*Delta)
    denom = 8 * sigma2 + Fraction(4, 3) * R * Delta
    e = (Delta * Delta) / denom
    beta = Fraction(var_W) / (Fraction(L, 1) * Phi)
    return Phi, Delta, R, sigma2, e, beta


def test_t2c_algebra() -> None:
    # Generic symbolic-consistency on integer/rational points
    rng = random.Random(5061228)
    for _ in range(200):
        q = rng.randint(1, 7)
        L = rng.randint(3, 500)
        h = rng.randint(L + 1, 4000)
        hp = rng.randint(L + 1, 4000)
        lcm_val = (h * hp) // math.gcd(h, hp)
        # Var(W) in [0, q^2*L^2/4] (Popoviciu for range [-qL,qL]); sample a rational
        var_W = Fraction(rng.randint(0, 10**6), 10**6) * Fraction(q * q * L * L, 4)
        # E_f2 in [0,q^2]
        E_f2 = Fraction(rng.randint(1, 10**6), 10**6) * Fraction(q * q, 1)
        Phi, Delta, R, sigma2, e, beta = t2c_objects(q, lcm_val, L, var_W, E_f2)
        # B1 Phi
        check("B1 Phi", Phi == 2 * q * q) if _ == 0 else None
        # B2 Delta formula
        Delta2 = Fraction(L, 1) * LAMBDA * (Phi / Fraction(lcm_val, 1))
        if Delta != Delta2:
            fail("B2 Delta", f"{Delta} != {Delta2}")
        # B3 e positive
        if e <= 0:
            fail("B3 e>0", str(e))
        # B4 beta nonnegative
        if beta < 0:
            fail("B4 beta>=0", str(beta))
        # B5 manual denominator/numerator equivalence
        num = Delta * Delta
        den = 8 * sigma2 + Fraction(4, 3) * R * Delta
        if e != num / den:
            fail("B5 e formula", "mismatch")
    ok("B1-B5 T2C algebra (200 random rational points)")

    # B6 exact one-C numbers (q=1, L=100, h=1000,h'=1001, lcm=1001000)
    q, L, h, hp = 1, 100, 1000, 1001
    lcm_val = h * hp
    # one-C: W = #C-#A = 2#C-L, #C is Bernoulli(L/h) or (L/h') depending on truth
    p = Fraction(L, h)
    varW = Fraction(4, 1) * p * (1 - p)
    E_f2 = Fraction(1, 1)  # <=1, use 1 as in note's safe bound
    Phi, Delta, R, sigma2, e, beta = t2c_objects(q, lcm_val, L, varW, E_f2)
    check("B6 one-C Phi", Phi == 2)
    check("B6 one-C Delta", Delta == Fraction(L, 1) * LAMBDA * Fraction(2, lcm_val))
    check("B6 one-C beta small", beta <= Fraction(1, 100))  # 4*p*(1-p) <=1 => beta <= 1/(100*2)
    # e should be >= 0.12 * L / lcm^2 in the safe bound regime (Cor F' style)
    # use the note's safe sigma^2 <= L+4
    sigma2_safe = LAMBDA * LAMBDA * Fraction(4, 1) + Fraction(L, 1) * Fraction(1, 1)
    e_safe = (Delta * Delta) / (8 * sigma2_safe + Fraction(4, 3) * R * Delta)
    check("B6 one-C e_safe lower", float(e_safe) >= 0.12 * L / (lcm_val * lcm_val),
          f"e_safe={float(e_safe):.6g} bound={0.12*L/(lcm_val*lcm_val):.6g}")


# --- [C] range-only obstruction / witness ---

def test_range_only_obstruction() -> None:
    # Range-only (Popoviciu) bound: for T2C (q,e_y-e_x), W ranges over an interval
    # of length <= 2qL, so Var(W) <= q^2*L^2 (and in fact <= q^2*L^2 by range;
    # sharp Popoviciu gives q^2*L^2). Therefore beta = Var(W)/(L*Phi) <= q^2*L^2/(L*2q^2)=L/2.
    # This is NOT sufficient by itself: it leaves S4 as (1+L/2)*Gamma <= Q_LC*L.
    q = 1
    L = 10**6
    h = 2 * 10**6
    hp = 2 * 10**6 + 1
    lcm_val = h * hp
    B = hp
    t = 3
    n2 = (C_FAM * C_B_FLOAT * (B**4) * t / L - 1) / 2
    threshold = math.log(4 * 16 * 8)  # ln(4k/delta), k=16, delta=1/8

    # C1: range-only beta can be as large as L/2 (synthetic worst spread).
    varW_worst = Fraction(q * q * L * L, 2)  # range-only upper bound shape
    _, _, _, _, e_worst, beta_worst = t2c_objects(q, lcm_val, L, varW_worst, Fraction(q*q,1))
    check("C1 range-only beta is linear in L", beta_worst == Fraction(L, 4), str(beta_worst))

    # C2: exhibit an explicit high-spread synthetic word pair witness where
    # the T2C score variance is large (two-block word), making the
    # range-only/beta-large regime real.
    # Word T = y^M x^M, length 2M, window Lw=M/2 (M even): as the window slides
    # it picks up between 0 and Lw y's in the x-block boundary etc., so
    # W = n_y-n_x swings over a range of size 2Lw.
    M = 1000
    Lw = 300  # not dividing M
    T = ["y"] * M + ["x"] * M
    assert len(T) == 2 * M
    vals = []
    for s in range(len(T)):
        w = [T[(s + j) % len(T)] for j in range(Lw)]
        vals.append(w.count("y") - w.count("x"))
    mean = sum(vals) / len(vals)
    var = sum((v - mean) ** 2 for v in vals) / len(vals)
    check("C2 synthetic high-spread witness has large var", var > Lw * Lw / 10,
          f"var={var} L^2/10={Lw*Lw/10} mean={mean}")
    # this gives beta proportional to Lw, so S4 would fail for large Gamma
    beta_syn = Fraction(int(round(var)), 1) / (Fraction(Lw, 1) * Fraction(2, 1))
    check("C3 synthetic beta is Omega(L)", float(beta_syn) > Lw / 20,
          f"beta={float(beta_syn)}")

    # C4: same algebraic family but bounded spread (one-C-like) is certified.
    varW_good = Fraction(4 * q * q, 1)
    _, _, _, _, e_good, beta_good = t2c_objects(q, lcm_val, L, varW_good, Fraction(q*q,1))
    margin_good = n2 * float(e_good)
    check("C4 bounded-spread beta small", beta_good <= Fraction(1, 1000))
    check("C5 bounded-spread margin passes", margin_good > threshold * 10**6,
          f"margin={margin_good:.6g} threshold={threshold:.6g}")
    ok("C6 obstruction/witness: high spread is real; bounded spread certifies")


# --- [D] linear-spread sufficient condition ---

def test_linear_spread_certificate() -> None:
    # Sufficient condition: Var_T(W) <= V0 * q^2 * L (linear spread), q>=1.
    # Then beta <= V0/2 and e >= L*lambda^2*q^2/(lcm^2*(2*lambda^2*V0 + 2 + (4/3)*q*L*lambda/lcm)).
    # Also since q/lcm <= 1/2 and L/lcm <= 1, (4/3)*q*L*lambda/lcm <= (2/3)*lambda.
    # Under promise this gives n_2*e >= ... >= ln(4k/delta) when V0 is bounded.
    rng = random.Random(506999)
    for i in range(120):
        q = rng.randint(1, 5)
        L = rng.randint(10, 10**5)
        h = rng.randint(L + 2, 5 * 10**5)
        hp = h + rng.randint(1, 10**4)
        g0 = math.gcd(h, hp)
        if g0 != 1:
            continue
        lcm_val = h * hp
        B = max(h, hp)
        V0 = Fraction(rng.randint(1, 20), 1)  # bounded spread constant
        varW = V0 * q * q * L  # linear spread
        E_f2 = Fraction(q * q, 1)
        Phi, Delta, R, sigma2, e, beta = t2c_objects(q, lcm_val, L, varW, E_f2)
        # D1 beta bound
        if beta > V0 / 2:
            fail("D1 beta<=V0/2", f"beta={beta} V0={V0}")
        # D2 closed-form lower bound
        e_lb = (Fraction(L, 1) * LAMBDA * LAMBDA * q * q) / (
            Fraction(lcm_val * lcm_val, 1) * (2 * LAMBDA * LAMBDA * V0 + Fraction(2, 1) + Fraction(4, 3) * q * L * LAMBDA / Fraction(lcm_val, 1))
        )
        # algebraically equal by construction; check numerically tight
        if abs(float(e) - float(e_lb)) > 1e-12 * max(1.0, float(e_lb)):
            fail("D2 closed form", f"{float(e)} vs {float(e_lb)}")
        # D3 range term bound q*L/lcm <= 1 (since q<=lcm/L in admissible? no, q can vary)
        # but q/lcm = |D1| component <= 1 and L <= min(h,h') so q*L/lcm <= q/min(h,h').
        # We only use the formula as-is; no false universal claim.
        # D4 promise margin for bounded V0 and moderate q with the actual lcm
        t = 3
        delta = Fraction(1, 8)
        n2 = (C_FAM * C_B_FLOAT * (B**4) * t / L - 1) / 2
        margin = n2 * float(e)
        thresh = math.log(4 * 16 / float(delta))
        # this may or may not pass depending on parameters; we only assert the formula is sound
        # and check a sufficient arithmetic condition when it holds.
        if margin >= thresh:
            # certified
            pass
        # no failure: this is a conditional certificate
    ok("D1-D2 linear-spread formula checks (sampled)")

    # D5 explicit certified instance: one-C-like bounded spread, big B
    q = 1
    L = 1000
    h = 10**6
    hp = 10**6 + 3
    lcm_val = h * hp
    B = hp
    varW = Fraction(1, 1)  # very small spread
    E_f2 = Fraction(1, 1)
    _, _, _, _, e, _ = t2c_objects(q, lcm_val, L, varW, E_f2)
    n2 = (C_FAM * C_B_FLOAT * (B**4) * 3 / L - 1) / 2
    check("D5 certified instance", n2 * float(e) > 100 * math.log(4 * 16 * 8))


# --- [E] one-C family finite sanity ---

def one_C_W_stats(h: int, hp: int, L: int, truth_h: int) -> tuple[Fraction, Fraction]:
    """Return (Var(W), E[f(Y)^2]) for f=e_C-e_A on one-C pair.

    truth_h is the length of the true word (h or hp).
    W = #C - #A = 2#C - L over a random L-window of the truth.
    """
    # count of C in a random L-window of A^{m-1}C is 1 if window covers the C, else 0.
    p = Fraction(L, truth_h)
    var_numC = p * (1 - p)
    varW = Fraction(4, 1) * var_numC
    # E f(Y)^2 = q_T(A) + q_T(C) <= 1
    # exact at read level: q_T(x)=lambda*p_T(x)+(1-lambda)/4
    pTA = Fraction(truth_h - 1, truth_h)
    pTC = Fraction(1, truth_h)
    qA = LAMBDA * pTA + (1 - LAMBDA) * Fraction(1, 4)
    qC = LAMBDA * pTC + (1 - LAMBDA) * Fraction(1, 4)
    Ef2 = qA + qC
    return varW, Ef2


def test_one_C_family() -> None:
    rng = random.Random(50611)
    for _ in range(80):
        L = rng.randint(2, 200)
        h = rng.randint(L + 1, 500)
        hp = h + rng.randint(1, 200)
        if math.gcd(h, hp) != 1:
            continue
        lcm_val = h * hp
        B = max(h, hp)
        for truth_h in (h, hp):
            varW, Ef2 = one_C_W_stats(h, hp, L, truth_h)
            # E1 var bound
            if varW > 1:
                fail("E1 one-C var<=1", f"varW={varW}")
            if Ef2 > 1:
                fail("E2 one-C Ef2<=1", f"Ef2={Ef2}")
            _, _, _, _, e, beta = t2c_objects(1, lcm_val, L, varW, Ef2)
            # E3 beta small
            if beta > Fraction(1, 2 * L):
                # beta = varW/(L*2) <= 1/(2L)
                fail("E3 beta", f"beta={beta}")
            # E4 certificate passes under promise
            n2 = (C_FAM * C_B_FLOAT * (B**4) * 3 / L - 1) / 2
            if n2 * float(e) < math.log(4 * 16 * 8):
                fail("E4 one-C certified", f"margin={n2*float(e)}")
    ok("E1-E4 one-C family finite sanity (gcd=1 sampled)")


# --- [F] mutation ---

def test_mutation() -> None:
    # Mutate: drop the lambda^2*V0 term in denominator (wrongly making e larger).
    q = 1
    L = 10**5
    h = 2 * 10**5
    hp = 2 * 10**5 + 1
    lcm_val = h * hp
    B = hp
    V0 = Fraction(10**4, 1)  # large but linear spread
    varW = V0 * q * q * L
    E_f2 = Fraction(1, 1)
    _, _, _, _, e_true, _ = t2c_objects(q, lcm_val, L, varW, E_f2)
    # wrong formula missing 2*lambda^2*V0
    e_wrong = float((Fraction(L, 1) * LAMBDA * LAMBDA * q * q) / (
        Fraction(lcm_val * lcm_val, 1) * (Fraction(2, 1) + Fraction(4, 3) * q * L * LAMBDA / Fraction(lcm_val, 1))
    ))
    n2 = (C_FAM * C_B_FLOAT * (B**4) * 3 / L - 1) / 2
    # the wrong one would over-certify by a large factor
    ratio = e_wrong / float(e_true)
    check("F1 mutation inflates e", ratio > 10, f"ratio={ratio}")
    # and the wrong certificate would falsely certify a bad case
    # construct a case where true fails but wrong passes: need V0 large.
    # True margin ~ C*c_B*t*q^2/(2*V0) (when lcm ~ B^2), so true fails when V0 > C*c_B*t*q^2/(2*thresh).
    q2 = 1
    L2 = 2 * 10**9  # in g0=1 regime boundary
    h2 = 2 * 10**9 + 1
    hp2 = 2 * 10**9 + 3
    lcm2 = h2 * hp2  # coprime
    B2 = hp2
    V0_2 = Fraction(3 * 10**9, 1)  # very large spread
    varW2 = V0_2 * q2 * q2 * L2
    _, _, _, _, e_true2, _ = t2c_objects(q2, lcm2, L2, varW2, E_f2)
    e_wrong2 = float((Fraction(L2, 1) * LAMBDA * LAMBDA * q2 * q2) / (
        Fraction(lcm2 * lcm2, 1) * (Fraction(2, 1) + Fraction(4, 3) * q2 * L2 * LAMBDA / Fraction(lcm2, 1))
    ))
    n2_2 = (C_FAM * C_B_FLOAT * (B2**4) * 3 / L2 - 1) / 2
    thresh = math.log(4 * 16 * 8)
    true_pass = n2_2 * float(e_true2) >= thresh
    wrong_pass = n2_2 * e_wrong2 >= thresh
    check("F2 mutation would falsely certify", (not true_pass) and wrong_pass,
          f"true_pass={true_pass} wrong_pass={wrong_pass} true_margin={n2_2*float(e_true2):.3g} wrong_margin={n2_2*e_wrong2:.3g}")


def main() -> None:
    mutate = "--mutate" in sys.argv
    if mutate:
        # Deliberately wrong variant: drop variance term from denominator.
        # This should be caught (it would falsely certify a high-spread case).
        q2 = 1
        L2 = 2 * 10**9
        h2 = 2 * 10**9 + 1
        hp2 = 2 * 10**9 + 3
        lcm2 = h2 * hp2
        B2 = hp2
        V0_2 = Fraction(3 * 10**9, 1)
        varW2 = V0_2 * q2 * q2 * L2
        E_f2 = Fraction(1, 1)
        _, _, _, _, e_true2, _ = t2c_objects(q2, lcm2, L2, varW2, E_f2)
        e_wrong2 = float((Fraction(L2, 1) * LAMBDA * LAMBDA * q2 * q2) / (
            Fraction(lcm2 * lcm2, 1) * (Fraction(2, 1) + Fraction(4, 3) * q2 * L2 * LAMBDA / Fraction(lcm2, 1))
        ))
        n2_2 = (C_FAM * C_B_FLOAT * (B2**4) * 3 / L2 - 1) / 2
        thresh = math.log(4 * 16 * 8)
        true_pass = n2_2 * float(e_true2) >= thresh
        wrong_pass = n2_2 * e_wrong2 >= thresh
        if (not true_pass) and wrong_pass:
            print("MUTATION FAIL: dropped-variance formula falsely certifies a high-spread T2C case")
            sys.exit(1)
        print("MUTATION UNDETECTED")
        sys.exit(1)

    test_constants()
    test_t2c_algebra()
    test_range_only_obstruction()
    test_linear_spread_certificate()
    test_one_C_family()
    test_mutation()
    print("OK")


if __name__ == "__main__":
    main()
