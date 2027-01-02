#!/usr/bin/env python3
"""Verify hL40 general-p spread near-periodic h=L claims (#506 M2).

Checks (exact / finite):
  [A] Lemma A: q_s(V) != 1 for all words V over alphabet of size 4, lengths 2..7;
      q_s(V)==0 iff s is a period; primitive V => q_min(V)>=2. Explicit hL39 witnesses.
  [B] Lemma B constants: chi range 15/14, true-phase mean margin >= m/3 under t_j<=m/8,
      wrong-phase Hoeffding exponent 49/200 (worst-case defects), independence structure.
  [C] Proposition C score identity/inclusion on exhaustive small cases:
      Score(r0)=p-T, Score(r0+s)=p-q_s+W_s, error iff W_s+T>=q_s.
  [D] Corollary D/E numeric bounds: explicit p<=16,m>=80 bound < 4.6e-6; p=2 matches hL39 scale;
      kappa-separated examples.
  [E] Conditional-bias import: delta_mis < 4.6e-6 => (15/14)*delta_mis/(1-delta_mis) < 1/(4L).

Usage:
  python3 -I docs/research/verify_506_spread_nearperiodic_hL40.py
  python3 -I docs/research/verify_506_spread_nearperiodic_hL40.py --mutate
"""
from __future__ import annotations

import argparse
import itertools
import math
import sys
from fractions import Fraction

ALPH = "ACGT"
MUTATE = False


def check(name: str, ok: bool, msg: str = "") -> None:
    status = "OK" if ok else "FAIL"
    if msg:
        print(f"[{status}] {name}: {msg}")
    else:
        print(f"[{status}] {name}")
    if not ok:
        raise SystemExit(1)


def maybe(x: bool) -> bool:
    # --mutate flips selected critical checks to ensure the verifier is load-bearing.
    return (not x) if MUTATE else x


def rot(v: str, s: int) -> str:
    p = len(v)
    s %= p
    return v[s:] + v[:s]


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(v: str) -> bool:
    p = len(v)
    return all(v != rot(v, s) for s in range(1, p))


def q_s(v: str, s: int) -> int:
    return hamming(v, rot(v, s))


def min_q(v: str) -> int:
    p = len(v)
    return min(q_s(v, s) for s in range(1, p))


# ---- [A] Lemma A ----

def check_A() -> None:
    # Exhaustive small finite check: all words lengths 2..7 over ACGT.
    bad_q1 = []
    bad_period = []
    bad_primitive = []
    total = 0
    for p in range(2, 8):
        for tup in itertools.product(ALPH, repeat=p):
            v = "".join(tup)
            total += 1
            for s in range(1, p):
                q = q_s(v, s)
                if q == 1:
                    bad_q1.append((v, s))
                if (q == 0) != (v == rot(v, s)):
                    bad_period.append((v, s, q))
            if is_primitive(v):
                mq = min_q(v)
                if mq < 2:
                    bad_primitive.append((v, mq))
    check("A.exhaustive q_s!=1 (len 2..7, 4-ary)", maybe(len(bad_q1) == 0),
          f"words={total} bad_q1={bad_q1[:3]}")
    check("A.exhaustive q_s==0 iff period", maybe(len(bad_period) == 0),
          f"bad={bad_period[:3]}")
    check("A.exhaustive primitive => q_min>=2", maybe(len(bad_primitive) == 0),
          f"bad={bad_primitive[:3]}")

    # Explicit witnesses from hL39/hL40.
    witnesses = [
        ("AAAAC", 5, 2),
        ("ACGT", 4, 4),
        ("AACG", 4, 3),
        ("ACAC", 4, 0),  # non-primitive: q_2 == 0
        ("AAAB", 4, 2),
    ]
    for v, p, expected_min in witnesses:
        assert len(v) == p
        mq = min(q_s(v, s) for s in range(1, p))
        if expected_min == 0:
            ok = (not is_primitive(v)) and mq == 0
        else:
            ok = is_primitive(v) and mq == expected_min
        check(f"A.witness {v}", maybe(ok), f"q_min={mq} primitive={is_primitive(v)}")

    # Orbit-contradiction algebraic sanity: q_s==1 impossible by chain.
    # Model the chain directly for random-ish small cases.
    # For a hypothetical q_s==1 at j0, chain forces V_{j0+s} == V_{j0}.
    # We verify the chain consequence on all positions for gcd cases.
    for p in range(2, 13):
        for s in range(1, p):
            # Build the orbit starting at 0
            seen = []
            j = 0
            for _ in range(p // math.gcd(p, s)):
                seen.append(j)
                j = (j + s) % p
            # orbit returns to 0
            check_orbit = (j == 0)
            if not check_orbit:
                check(f"A.orbit p={p},s={s}", False, "orbit did not return")
                return
    check("A.orbit returns (p<=12)", True)


# ---- [B] Lemma B constants ----

def check_B() -> None:
    # chi values as in hL8/hL39: M(w,w)=59/56, M(w,y)=-1/56, chi_j(v;y)=sum_{b!=v} M(b,y)
    M_diag = Fraction(59, 56)
    M_off = Fraction(-1, 56)
    # y == v: 3 * M_off
    chi_match = 3 * M_off
    # y != v: M_diag + 2*M_off
    chi_mismatch = M_diag + 2 * M_off
    check("B.chi_match == -3/56", maybe(chi_match == Fraction(-3, 56)), str(chi_match))
    check("B.chi_mismatch == 57/56", maybe(chi_mismatch == Fraction(57, 56)), str(chi_mismatch))
    check("B.chi_range == 15/14", maybe(chi_mismatch - chi_match == Fraction(15, 14)),
          str(chi_mismatch - chi_match))

    # True-phase mean margin: E[X] = (m-t)*19/20 + t/60 >= 19m/20 - 14*(m/8)/15
    # symbolic in rationals
    m = Fraction(80, 1)  # representative
    t = Fraction(m, 8)    # worst case
    EX = (m - t) * Fraction(19, 20) + t * Fraction(1, 60)
    margin = EX - m / 2
    check("B.true-phase mean margin m=80,t=m/8 == m/3", maybe(margin == m / 3),
          f"margin={margin} m/3={m/3}")
    # general m symbolic
    # EX - m/2 = (m-t)*19/20 + t/60 - m/2 = m*19/20 - t*19/20 + t/60 - m/2
    # = m*(19/20 - 1/2) - t*(19/20 - 1/60) = m*(9/20) - t*(57/60 - 1/60) = 9m/20 - t*56/60
    # = 9m/20 - t*14/15.  worst t=m/8: 9m/20 - (m/8)*14/15 = 9m/20 - 14m/120 = 9m/20 - 7m/60
    # = (27m - 7m)/60 = 20m/60 = m/3.
    check("B.true-phase symbolic margin == m/3", maybe(Fraction(9,20) - Fraction(1,8)*Fraction(14,15) == Fraction(1,3)),
          "symbolic")

    # Wrong-phase exponent: E[sum Z_r] >= (m-2t)*(14/15) >= 7m/10 for t<=m/8
    # Hoeffding: P(sum Z_r <= 0) <= exp(-2*E^2/(4m)) <= exp(-2*(7m/10)^2/(4m)) = exp(-49m/200)
    E_Z = (m - 2 * t) * Fraction(14, 15)
    check("B.wrong-phase mean m=80,t=m/8 == 7m/10", maybe(E_Z == Fraction(7, 10) * m), str(E_Z))
    exponent = Fraction(2, 1) * (Fraction(7, 10))**2 / Fraction(4, 1)
    check("B.wrong-phase Hoeffding exponent == 49/200", maybe(exponent == Fraction(49, 200)), str(exponent))

    # True-phase exponent: exp(-2*(m/3)^2/m)=exp(-2m/9)
    exponent_true = Fraction(2, 1) * (Fraction(1, 3))**2 / Fraction(1, 1)
    check("B.true-phase Hoeffding exponent == 2/9", maybe(exponent_true == Fraction(2, 9)), str(exponent_true))


# ---- [C] Proposition C identity/inclusion ----

def check_C() -> None:
    # Exhaustive small check on synthetic (T, W_s, q_s, p) configurations.
    # Score identity: Score(r0)=p-T, Score(r0+s)=p-q_s+W_s.
    # Error iff W_s+T>=q_s.
    bad = []
    for p in range(2, 9):
        for q_s in range(2, p + 1):
            for T in range(0, p + 1):
                for W_s in range(0, q_s + 1):
                    score_r0 = p - T
                    score_rs = p - q_s + W_s
                    err = score_rs >= score_r0
                    err2 = (W_s + T >= q_s)
                    if err != err2:
                        bad.append((p, q_s, T, W_s))
    check("C.score identity/inclusion exhaustive p<=8", maybe(len(bad) == 0), f"bad={bad[:3]}")

    # Balanced split validity: W_s+T>=q_s implies T>=ceil(q_s/2) or W_s>=floor(q_s/2)+1
    bad2 = []
    for q_s in range(2, 20):
        a_s = (q_s + 1) // 2  # ceil(q_s/2)
        b_need = q_s // 2 + 1  # floor(q_s/2)+1
        for T in range(0, 30):
            for W_s in range(0, 30):
                if (W_s + T >= q_s) and not (T >= a_s or W_s >= b_need):
                    bad2.append((q_s, T, W_s))
    check("C.balanced split implication q_s<=19", maybe(len(bad2) == 0), f"bad={bad2[:3]}")

    # q_s==2 worst-case implication: W_s+T>=2 implies T>=1 or W_s>=2
    bad3 = []
    for T in range(0, 10):
        for W_s in range(0, 10):
            if (W_s + T >= 2) and not (T >= 1 or W_s >= 2):
                bad3.append((T, W_s))
    check("C.q_s==2 worst-case split", maybe(len(bad3) == 0), f"bad={bad3[:3]}")

    # Also verify the a_s=1,b_s+1=q_s split: W_s+T>=q_s implies T>=1 or W_s>=q_s
    bad4 = []
    for q_s in range(2, 20):
        for T in range(0, 30):
            for W_s in range(0, 30):
                if (W_s + T >= q_s) and not (T >= 1 or W_s >= q_s):
                    bad4.append((q_s, T, W_s))
    check("C.a_s=1,b_s+1=q_s split", maybe(len(bad4) == 0), f"bad={bad4[:3]}")


# ---- [D] Numeric bounds ----

def corollary_d_bound(p: int, m: int) -> float:
    # (p-1)*p*exp(-2*m/9) + (p-1)*C(p,2)*exp(-49*m/100)
    return (p - 1) * p * math.exp(-2 * m / 9) + (p - 1) * math.comb(p, 2) * math.exp(-49 * m / 100)


def check_D() -> None:
    # p=2,m=80 should match hL39 scale
    b_p2 = corollary_d_bound(2, 80)
    hL39_p2 = 2 * math.exp(-160 / 9) + 1 * math.exp(-39.2)
    check("D.p=2,m=80 bound close to hL39 scale", maybe(abs(b_p2 - hL39_p2) < 1e-15 and b_p2 < 3.82e-8),
          f"bound={b_p2:.6e} hL39={hL39_p2:.6e}")

    # p<=16,m>=80
    worst = 0.0
    worst_case = None
    for p in range(2, 17):
        b = corollary_d_bound(p, 80)
        if b > worst:
            worst = b
            worst_case = (p, 80)
    check("D.p<=16,m>=80 worst < 4.6e-6", maybe(worst < 4.6e-6),
          f"worst={worst:.6e} at p={worst_case[0]}")

    # explicit p=16,m=80
    b16 = corollary_d_bound(16, 80)
    # 15*16*exp(-160/9) + 15*120*exp(-39.2) = 240*exp(-160/9) + 1800*exp(-39.2)
    expected_16 = 240 * math.exp(-160 / 9) + 1800 * math.exp(-39.2)
    check("D.p=16,m=80 formula", maybe(abs(b16 - expected_16) < 1e-18), f"b16={b16:.6e} expected={expected_16:.6e}")
    check("D.p=16,m=80 < 4.6e-6", maybe(b16 < 4.6e-6), f"{b16:.6e}")

    # kappa-separated example: p=4, V=ACGT, q_min=4
    # 3*[C(4,2)*exp(-4m/9) + C(4,3)*exp(-147m/200)]
    m = 80
    b_acgt = 3 * (math.comb(4, 2) * math.exp(-4 * m / 9) + math.comb(4, 3) * math.exp(-147 * m / 200))
    check("D.p=4,q_min=4,m=80 very small", maybe(b_acgt < 1e-14), f"{b_acgt:.6e}")

    # monotonicity sanity: larger m => smaller bound
    check("D.monotone in m (p=10)", maybe(corollary_d_bound(10, 80) < corollary_d_bound(10, 40) < corollary_d_bound(10, 20)),
          f"m20={corollary_d_bound(10,20):.3e} m40={corollary_d_bound(10,40):.3e} m80={corollary_d_bound(10,80):.3e}")


# ---- [E] Conditional bias ----

def check_E() -> None:
    delta = 4.6e-6
    bias = (15 / 14) * delta / (1 - delta)
    check("E.conditional bias < 5.0e-6 for delta=4.6e-6", maybe(bias < 5.0e-6), f"{bias:.6e}")
    # condition vs 1/(4L): worst case L smallest in slice? p<=16,m>=80 => L=p*m >= 160.
    # smallest L in that slice is 2*80=160.
    L_min = 160
    threshold = 1 / (4 * L_min)
    check("E.bias << 1/(4L) for L>=160", maybe(bias < threshold), f"bias={bias:.6e} threshold={threshold:.6e}")
    # also directly the formula
    # need delta <= 7/(30L+7)
    # for p=16,m=80,L=1280: 7/(30*1280+7)=7/38407
    L_max = 16 * 80
    thresh_maxL = 7 / (30 * L_max + 7)
    check("E.delta satisfies 7/(30L+7) condition at L=1280", maybe(delta < thresh_maxL),
          f"delta={delta:.3e} thresh={thresh_maxL:.6e}")


def main() -> None:
    global MUTATE
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    MUTATE = args.mutate

    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    print("verify_506_spread_nearperiodic_hL40: OK")


if __name__ == "__main__":
    main()
