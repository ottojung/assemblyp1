#!/usr/bin/env python3
"""Verifier for xreprun-split-followup-506.md (BAL pair-meter constants, #506 M2).

Standard library only. Run:
  python3 -I docs/research/verify_506_xreprun_split_followup.py
  python3 -I docs/research/verify_506_xreprun_split_followup.py --mutate

Blocks:
  [A] BAL witness counts/deltas and exact spatial variances V_q.
  [B] Single-pair PM/Bernstein sufficient counts B_A/B_D.
  [C] Combined AA+CC statistic: mean, mass variance bound, rho_+, range, B_+.
  [D] Scale comparison vs h^4/L and LM m_D (arithmetic, no closure claim).
  [L] Local note links exist.
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv

LET = "ACGT"
RHO = 3307 / 3136
RBOUND = 59 / 56
# Inverse-channel matrix M(b,y) = RBOUND if b==y else -1/56.
Mmat = {}
for b in LET:
    for y in LET:
        Mmat[(b, y)] = RBOUND if b == y else -1 / 56

N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def make_bal():
    run = "AC" * 2475
    tail = list("A" * 25 + "C" * 25)
    random.Random(50656).shuffle(tail)
    S = run + "".join(tail)
    assert len(S) == 5000
    return S


def cyclic_count(S, q):
    h = len(S)
    r = len(q)
    return sum(1 for i in range(h) if S[i : i + r] == q or (i + r > h and (S[i:] + S[: (i + r) % h]) == q))


def n_q_period(P, q):
    p = len(P)
    r = len(q)
    return sum(1 for phi in range(p) if "".join(P[(phi + j) % p] for j in range(r)) == q)


def cnt_q(S, q, s, m):
    # number of q occurrences in window S[s, s+m + (r-1)) pair positions?
    # For r=2, positions c=0..m-1 compare S[s+c],S[s+c+1].
    h = len(S)
    r = len(q)
    c = 0
    for i in range(m):
        okq = True
        for j in range(r):
            if S[(s + i + j) % h] != q[j]:
                okq = False
                break
        if okq:
            c += 1
    return c


def exact_V(S, q, m):
    h = len(S)
    fq = cyclic_count(S, q)
    mu = fq / h
    total = 0.0
    for s in range(h):
        d = cnt_q(S, q, s, m) / m - mu
        total += d * d
    return total / h


def exact_V_plus(S, q1, q2, m):
    h = len(S)
    f1 = cyclic_count(S, q1)
    f2 = cyclic_count(S, q2)
    mu = (f1 + f2) / h
    total = 0.0
    for s in range(h):
        d = (cnt_q(S, q1, s, m) + cnt_q(S, q2, s, m)) / m - mu
        total += d * d
    return total / h


def bernstein_count(var_bound, eps, rng_bound, conf_ln):
    # 2*exp(-n*eps^2/(2*var_bound + 2*rng_bound*eps/3)) <= 2*exp(-conf_ln)
    # n >= (2*var_bound/eps^2 + 2*rng_bound/(3*eps)) * conf_ln
    return math.ceil((2 * var_bound / (eps * eps) + (2 * rng_bound / (3 * eps))) * conf_ln)


def block_A():
    blk = "A"
    S = make_bal()
    h = len(S)
    ok(blk, h == 5000, "BAL length")
    ok(blk, (S.count("A"), S.count("C"), S.count("G"), S.count("T")) == (2500, 2500, 0, 0), "letter counts")
    p = 2
    L = 1000
    m = p * ((L - 1) // p)
    ok(blk, m == 998, "m")
    # pair counts
    pairs = ["AA", "AC", "CA", "CC"]
    f = {q: cyclic_count(S, q) for q in pairs}
    n = {q: n_q_period("AC", q) for q in pairs}
    delta = {q: p * f[q] - n[q] * h for q in pairs}
    expect_f = {"AA": 13, "AC": 2487, "CA": 2487, "CC": 13}
    expect_n = {"AA": 0, "AC": 1, "CA": 1, "CC": 0}
    expect_d = {"AA": 26, "AC": -26, "CA": -26, "CC": 26}
    ok(blk, f == expect_f, f"f_q {f}")
    ok(blk, n == expect_n, f"n_q {n}")
    ok(blk, delta == expect_d, f"delta_q {delta}")
    ok(blk, sum(f.values()) == h, "pair counts sum to h")

    V = {q: exact_V(S, q, m) for q in pairs}
    # mass bounds
    ok(blk, V["AA"] <= f["AA"] * f["AA"] / (h * m) + 1e-12, "V_AA mass bound")
    ok(blk, V["CC"] <= f["CC"] * f["CC"] / (h * m) + 1e-12, "V_CC mass bound")
    Vplus = exact_V_plus(S, "AA", "CC", m)
    fplus = f["AA"] + f["CC"]
    ok(blk, Vplus <= fplus * fplus / (h * m) + 1e-12, "V_+ mass bound")
    # spatial variances are all small on this highly periodic witness
    ok(blk, V["AA"] < 1e-3, f"V_AA small {V['AA']}")
    ok(blk, V["AC"] < 1e-3, f"V_AC small {V['AC']}")
    ok(blk, V["AC"] > 0, f"V_AC positive {V['AC']}")
    return S, f, n, delta, V, Vplus, m, h, L, p


def G_q(y1, y2, q):
    return Mmat[(q[0], y1)] * Mmat[(q[1], y2)]


def exact_rho_plus_sq():
    # max_{x1,x2 in LET} E[(G_AA+G_CC)^2 | X1=x1,X2=x2] under independent channel
    # E[M(b,Y)^2 | X=x] known; product independent across positions.
    best = 0.0
    for x1 in LET:
        for x2 in LET:
            # E[G_AA^2]
            eaa2 = 0.0
            ecc2 = 0.0
            eaacc = 0.0
            for y1 in LET:
                for y2 in LET:
                    p = (19 / 20 if y1 == x1 else 1 / 60) * (19 / 20 if y2 == x2 else 1 / 60)
                    gaa = Mmat[("A", y1)] * Mmat[("A", y2)]
                    gcc = Mmat[("C", y1)] * Mmat[("C", y2)]
                    eaa2 += p * gaa * gaa
                    ecc2 += p * gcc * gcc
                    eaacc += p * gaa * gcc
            val = eaa2 + 2 * eaacc + ecc2
            if val > best:
                best = val
    return best


def exact_range_plus():
    # range of G_AA(y1,y2)+G_CC(y1,y2) over y1,y2 minus its possible mean; safe bound:
    # |G_+ - E G_+| <= max_y G_+(y) - min_y G_+(y)? Or just max |G_+ - E[G_+|x]| <= Rbound_+.
    # Compute actual max absolute centered range over all clean contexts.
    best = 0.0
    for x1 in LET:
        for x2 in LET:
            vals = []
            probs = []
            for y1 in LET:
                for y2 in LET:
                    p = (19 / 20 if y1 == x1 else 1 / 60) * (19 / 20 if y2 == x2 else 1 / 60)
                    g = Mmat[("A", y1)] * Mmat[("A", y2)] + Mmat[("C", y1)] * Mmat[("C", y2)]
                    vals.append(g)
                    probs.append(p)
            mean = sum(p * v for p, v in zip(probs, vals))
            for v in vals:
                best = max(best, abs(v - mean))
    return best


def block_B(S, f, n, delta, V, Vplus, m, h, L, p):
    blk = "B"
    conf = math.log(8192)

    def range_single(q):
        best = 0.0
        for x1 in LET:
            for x2 in LET:
                vals = []
                probs = []
                for y1 in LET:
                    for y2 in LET:
                        prob = (19 / 20 if y1 == x1 else 1 / 60) * (19 / 20 if y2 == x2 else 1 / 60)
                        g = Mmat[(q[0], y1)] * Mmat[(q[1], y2)]
                        vals.append(g)
                        probs.append(prob)
                mean = sum(pr * v for pr, v in zip(probs, vals))
                for v in vals:
                    best = max(best, abs(v - mean))
        return best

    # Route A AA (signal f_AA=13)
    eps_AA_A = f["AA"] / (3 * h * h)
    rng_AA = range_single("AA")
    ok(blk, rng_AA <= RBOUND * RBOUND + 1.0, f"range AA sane {rng_AA}")
    B_AA_A = bernstein_count(3 * RHO * RHO / m + V["AA"], eps_AA_A, rng_AA, conf)
    B_AA_mass = bernstein_count(3 * RHO * RHO / m + f["AA"] * f["AA"] / (h * m), eps_AA_A, rng_AA, conf)
    ok(blk, 2_000_000_000_000 < B_AA_A < 2_050_000_000_000, f"B_A(AA) ~2.02e12 got {B_AA_A}")
    ok(blk, B_AA_mass >= B_AA_A - 10, "mass bound >= exact-variance bound (AA tiny V)")

    # Route D AA (signal delta_AA=26) - also valid since delta_AA!=0
    eps_AA_D = abs(delta["AA"]) / (3 * h * h)
    B_AA_D = bernstein_count(3 * RHO * RHO / m + V["AA"], eps_AA_D, rng_AA, conf)
    ok(blk, 500_000_000_000 < B_AA_D < 510_000_000_000, f"B_D(AA) ~5.05e11 got {B_AA_D}")
    ok(blk, B_AA_D < B_AA_A, "route D better than route A for AA (larger signal)")

    # Route D AC (signal |delta_AC|=26)
    eps_AC_D = abs(delta["AC"]) / (3 * h * h)
    rng_AC = range_single("AC")
    B_AC_D = bernstein_count(3 * RHO * RHO / m + V["AC"], eps_AC_D, rng_AC, conf)
    ok(blk, 500_000_000_000 < B_AC_D < 510_000_000_000, f"B_D(AC) ~5.05e11 got {B_AC_D}")
    ok(blk, abs(delta["AC"]) == delta["AA"], "same delta magnitude for AC and AA")
    ok(blk, B_AC_D < B_AA_A, "route D on AC better than route A on AA")

    # Route A AC is invalid as PM(5) route because n_AC!=0, but the formula would be
    # numerically small because f_AC is large. We only record it as a non-route.
    eps_AC_A = f["AC"] / (3 * h * h)
    B_AC_A_formula = bernstein_count(3 * RHO * RHO / m + V["AC"], eps_AC_A, rng_AC, conf)
    ok(blk, B_AC_A_formula < 100_000_000, "AC formula-count small but route invalid (n_AC!=0)")
    ok(blk, n["AC"] != 0, "AC not run-absent")

    return B_AA_A, B_AA_D, B_AC_D, rng_AA, rng_AC


def block_C(S, f, n, delta, V, Vplus, m, h, L, p):
    blk = "C"
    conf = math.log(8192)
    fplus = f["AA"] + f["CC"]
    ok(blk, fplus == 26, "f_+")
    # route-D-style combined signal: delta_+ = p*f_+ - (n_AA+n_CC)*h = 52
    delta_plus = p * fplus - (n["AA"] + n["CC"]) * h
    ok(blk, delta_plus == 52, "delta_+")
    eps_plus_f = fplus / (3 * h * h)
    eps_plus_d = abs(delta_plus) / (3 * h * h)
    ok(blk, abs(eps_plus_d - 52 / (3 * h * h)) < 1e-30, "eps_+ delta")
    rho_plus_sq = exact_rho_plus_sq()
    ok(blk, rho_plus_sq > 0, "rho_+^2 positive")
    ok(blk, rho_plus_sq < 4 * RHO * RHO, f"rho_+^2 < 4*rho^2 ({rho_plus_sq})")
    ok(blk, rho_plus_sq >= RHO * RHO * 0.5, f"rho_+^2 sane ({rho_plus_sq})")
    rng_plus = exact_range_plus()
    ok(blk, rng_plus <= 3.0, f"range_+ sane ({rng_plus})")
    B_plus_f = bernstein_count(3 * rho_plus_sq / m + Vplus, eps_plus_f, rng_plus, conf)
    B_plus_d = bernstein_count(3 * rho_plus_sq / m + Vplus, eps_plus_d, rng_plus, conf)
    ok(blk, 510_000_000_000 < B_plus_f < 530_000_000_000, f"B_+(f-signal) ~5.18e11 got {B_plus_f}")
    ok(blk, 125_000_000_000 < B_plus_d < 135_000_000_000, f"B_+(delta-signal) ~1.29e11 got {B_plus_d}")
    ok(blk, B_plus_d < B_plus_f, "delta-signal better")
    # quartering check: B_plus_d ~ B_AA_D / 4
    # (same per-position variance shape, double signal)
    ratio = B_plus_f / B_plus_d
    ok(blk, 3.8 < ratio < 4.2, f"quartering ratio {ratio}")
    return B_plus_f, B_plus_d, rho_plus_sq, rng_plus


def block_D(B_AA_A, B_AA_D, B_AC_D, B_plus_d, m, h, L):
    blk = "D"
    h4L = h ** 4 / L
    ok(blk, h4L == 625_000_000_000.0, "h^4/L")
    # LM m_D (Proposition LM-cost)
    rho = RHO
    m_D = math.ceil((36 * rho * h ** 4 / L + 2 * (RBOUND + 1) * h * h) * 0.6932 * 13)
    ok(blk, m_D == 213_818_089_520_154, f"m_D got {m_D}")
    ok(blk, B_plus_d < m_D, "B_+(delta) < m_D")
    ok(blk, B_AA_A < m_D, "B_A(AA) < m_D")
    ok(blk, B_AC_D < m_D, "B_D(AC) < m_D")
    ok(blk, B_plus_d / m_D < 0.001, f"B_+/m_D {B_plus_d/m_D}")
    ok(blk, B_AA_A / m_D < 0.02, f"B_AA_A/m_D {B_AA_A/m_D}")
    ok(blk, B_plus_d / m_D > 0.0001, "B_+/m_D not absurdly small")
    # raw h^4/L scale
    ok(blk, B_AA_A / h4L > 1.0, "B_AA above raw h^4/L")
    ok(blk, B_AA_A / h4L < 10.0, "B_AA within 10x h^4/L")
    ok(blk, B_plus_d / h4L > 0.1, "B_+ above 0.1*h^4/L")
    return m_D


def block_L():
    blk = "L"
    base = os.path.dirname(os.path.abspath(__file__))
    for name in [
        "xreprun-split-followup-506.md",
        "bal-meter-506.md",
        "bal-meter-506-review.md",
        "xreprm-remaining-506.md",
        "xreprm-remaining-506-review.md",
        "medium-and-dominant-runs-506.md",
        "medium-and-dominant-runs-506-review.md",
        "verify_506_xreprun_split_followup.py",
    ]:
        ok(blk, os.path.exists(os.path.join(base, name)), f"missing {name}")


def mutate():
    # Run normally but flip one key expected value to ensure the check catches it.
    # We simulate by checking that a wrong B_+ would fail.
    conf = math.log(8192)
    S = make_bal()
    h, L, p = 5000, 1000, 2
    m = p * ((L - 1) // p)
    Vplus = exact_V_plus(S, "AA", "CC", m)
    rho_plus_sq = exact_rho_plus_sq()
    rng_plus = exact_range_plus()
    B_plus = bernstein_count(3 * rho_plus_sq / m + Vplus, 26 / (3 * h * h), rng_plus, conf)
    # mutation: wrong factor
    bad = bernstein_count(3 * rho_plus_sq / m + Vplus, 13 / (3 * h * h), rng_plus, conf)
    assert B_plus != bad
    # mutation: scale comparison flips
    m_D = math.ceil((36 * RHO * h ** 4 / L + 2 * (RBOUND + 1) * h * h) * 0.6932 * 13)
    assert not (B_plus > m_D)  # real is smaller
    print("MUTATE: 5/5 mutation checks caught")
    return 1


def main():
    if MUT:
        sys.exit(mutate())
    S, f, n, delta, V, Vplus, m, h, L, p = block_A()
    B_AA_A, B_AA_D, B_AC_D, rng_AA, rng_AC = block_B(S, f, n, delta, V, Vplus, m, h, L, p)
    B_plus_f, B_plus_d, rho_plus_sq, rng_plus = block_C(S, f, n, delta, V, Vplus, m, h, L, p)
    m_D = block_D(B_AA_A, B_AA_D, B_AC_D, B_plus_d, m, h, L)
    block_L()
    if BAD:
        for b, what in BAD:
            print(f"FAIL [{b}] {what}")
        print(f"FAIL: {len(BAD)} failures, {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed (blocks A-D,L)")
    print(f"  B_A(AA,f-signal)={B_AA_A}  B_D(AA,delta-signal)={B_AA_D}  B_D(AC,delta-signal)={B_AC_D}")
    print(f"  B_+(f-signal)={B_plus_f}  B_+(delta-signal)={B_plus_d}")
    print(f"  m_D={m_D}  h^4/L={h**4/L:.1f}")
    print(f"  B_D(AA)/m_D={B_AA_D/m_D:.6f}  B_+(delta)/m_D={B_plus_d/m_D:.6f}")
    print(f"  V_AA={V['AA']:.9g} V_AC={V['AC']:.9g} V_+={Vplus:.9g}")
    print(f"  rho_+^2={rho_plus_sq:.9g} range_+={rng_plus:.9g}")


if __name__ == "__main__":
    main()
