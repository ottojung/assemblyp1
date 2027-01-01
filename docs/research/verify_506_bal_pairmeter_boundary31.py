#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary31-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary31-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


# ---------------------------------------------------------------------------
# Channel V2 finite evaluation
# ---------------------------------------------------------------------------

K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> tuple[float, tuple[str, str]]:
    worst = -1.0
    worst_r = ("", "")
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for q in Qpairs:
                        g += M(q[0], y1) * M(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
                worst_r = (r1, r2)
    return worst, worst_r


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    H_A = 18 * ln8192 * L / (m * c_B)
    H_D = 9 * L * ln8192 / (2 * m * c_B)
    v2_ac, _ = v2_for_set(["AC"])
    v2_ca, _ = v2_for_set(["CA"])
    v2_aa, _ = v2_for_set(["AA"])
    return {
        "rho": rho,
        "R": R,
        "c_B": c_B,
        "ln8192": ln8192,
        "L": L,
        "p": p,
        "m": m,
        "H_A": H_A,
        "H_D": H_D,
        "V2_AC": v2_ac,
        "V2_CA": v2_ca,
        "V2_AA": v2_aa,
    }


# ---------------------------------------------------------------------------
# Boundary coefficients
# ---------------------------------------------------------------------------


def D_D(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 9 * h ** 3 / (2 * c["m"])


def A_AC(h: int, c: dict) -> float:
    return 27 * c["rho"] ** 2 * h ** 4 / (2 * c["m"]) + 9 * h ** 4 / (8 * c["m"] ** 2)


def B_AC(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 1) * h ** 2 + 9 * h ** 4 / (2 * c["m"] * math.sqrt(h * c["m"]))


def A_AA(h: int, c: dict) -> float:
    return 27 * c["rho"] ** 2 * h ** 4 / (2 * c["m"])


def B_AA(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 1) * h ** 2


def t_star_AC(h: int, c: dict) -> int:
    d = D_D(h, c)
    if d <= 0:
        raise ValueError("D_D<=0")
    a = A_AC(h, c)
    b = B_AC(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq_AC(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return A_AC(h, c) / (t * t) + B_AC(h, c) / t <= d


def holds_quad_AC(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return d * t * t - B_AC(h, c) * t - A_AC(h, c) >= 0


# ---------------------------------------------------------------------------
# BAL-AC helpers
# ---------------------------------------------------------------------------


def bal_ac_word(w: int, t: int) -> str:
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("need w>=2,1<=t<=w-1")
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def pair_at(word: str, i: int) -> str:
    h = len(word)
    return word[i % h] + word[(i + 1) % h]


def pair_counts(word: str, pairs: list[str]) -> int:
    h = len(word)
    return sum(1 for i in range(h) if pair_at(word, i) in pairs)


def spatial_variance(word: str, pairs: list[str], m: int) -> float:
    h = len(word)
    f_q = pair_counts(word, pairs)
    mean = f_q / h
    ind = [1 if pair_at(word, i) in pairs else 0 for i in range(h)]
    reps = (m // h) + 3
    ext = ind * reps
    pref = [0]
    for v in ext:
        pref.append(pref[-1] + v)
    total = 0.0
    for s in range(h):
        cnt = pref[s + m] - pref[s]
        d = cnt / m - mean
        total += d * d
    return total / h


def cnt_q(word: str, pairs: list[str], start: int, m: int) -> int:
    return sum(1 for k in range(m) if pair_at(word, start + k) in pairs)


# ---------------------------------------------------------------------------
# Original Bernstein inequality (using the stated V_AC bound)
# ---------------------------------------------------------------------------


def original_bernstein_ok(h: int, t: int, c: dict) -> tuple[bool, float, float]:
    """Check the Bernstein sufficient condition using the explicit V_AC bound."""
    m = c["m"]
    L = c["L"]
    rho = c["rho"]
    R = c["R"]
    c_B = c["c_B"]
    ln8192 = c["ln8192"]
    # spatial condition
    V_AA_CC_bound = 4 * t * t / (h * m)
    V_AC_bound = (math.sqrt(V_AA_CC_bound) / 2 + 1 / (2 * m)) ** 2
    delta_sq = 4 * t * t
    spatial_ok = m * V_AC_bound <= delta_sq + 1e-12
    # Bernstein
    eps = 2 * t / (3 * h * h)
    Var_bound = 3 * rho * rho / m + V_AC_bound
    n_needed = ln8192 * (2 * Var_bound / (eps * eps) + 2 * (R * R + 1) / (3 * eps))
    budget = c_B * h ** 4 / L
    return spatial_ok and (n_needed <= budget + 1e-9), n_needed, budget


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------


def block_a(c: dict) -> None:
    name = "A"
    singleton_expected = c["rho"] ** 2
    for label, val in [("V2(AC)", c["V2_AC"]), ("V2(CA)", c["V2_CA"]), ("V2(AA)", c["V2_AA"])]:
        if abs(val - singleton_expected) > 1e-12:
            fail(name, f"{label}={val} != rho^2={singleton_expected}")
    H_D = c["H_D"]
    H_A = c["H_A"]
    if abs(H_D - H_A / 4) > 1e-6:
        fail(name, f"H_D != H_A/4: {H_D} vs {H_A/4}")
    expected_HD = 9 * c["L"] * c["ln8192"] / (2 * c["m"] * c["c_B"])
    if abs(H_D - expected_HD) > 1e-6:
        fail(name, f"H_D formula mismatch: {H_D} vs {expected_HD}")
    if not (H_D > 2_133_094 and H_D < 2_133_095):
        fail(name, f"H_D unexpected: {H_D}")
    if D_D(2_133_094, c) > 0:
        fail(name, "D_D should be <=0 at h=2,133,094")
    if D_D(2_133_095, c) <= 0:
        fail(name, "D_D should be >0 at h=2,133,095")
    ok("A: constants and singleton V2")


def block_b(c: dict) -> None:
    name = "B"
    m = c["m"]
    for w, t in [(2, 1), (5, 2), (6, 1), (10, 4), (50, 7), (100, 33)]:
        s = bal_ac_word(w, t)
        h = 2 * w
        f_ac = pair_counts(s, ["AC"])
        f_ca = pair_counts(s, ["CA"])
        f_aa = pair_counts(s, ["AA"])
        f_cc = pair_counts(s, ["CC"])
        if f_aa != t or f_cc != t:
            fail(name, f"AA/CC counts wrong at w={w},t={t}")
        if f_ac != w - t or f_ca != w - t:
            fail(name, f"AC/CA counts wrong at w={w},t={t}")
        n_ac = 1
        delta_ac = c["p"] * f_ac - n_ac * h
        if delta_ac != -2 * t:
            fail(name, f"delta_AC wrong: {delta_ac}")
        if n_ac == 0:
            fail(name, "route A should not apply")
        # telescoping identity and partition
        for start in range(h):
            d_tel = cnt_q(s, ["AC"], start, m) - cnt_q(s, ["CA"], start, m)
            ind = (1 if s[start % h] == "A" else 0) - (1 if s[(start + m) % h] == "A" else 0)
            if d_tel != ind:
                fail(name, f"telescoping failed at w={w},t={t},start={start}")
            if d_tel not in (-1, 0, 1):
                fail(name, f"d not in {{-1,0,1}}")
            total = (
                cnt_q(s, ["AC"], start, m)
                + cnt_q(s, ["CA"], start, m)
                + cnt_q(s, ["AA"], start, m)
                + cnt_q(s, ["CC"], start, m)
            )
            if total != m:
                fail(name, f"partition failed at start={start}")
        # spatial variance bound
        V_aa_cc = spatial_variance(s, ["AA", "CC"], m)
        V_ac = spatial_variance(s, ["AC"], m)
        V_ca = spatial_variance(s, ["CA"], m)
        bound_aa_cc = 4 * t * t / (h * m)
        if V_aa_cc > bound_aa_cc + 1e-12:
            fail(name, f"V_AA+CC universal bound failed: {V_aa_cc} > {bound_aa_cc}")
        bound_ac = (math.sqrt(V_aa_cc) / 2 + 1 / (2 * m)) ** 2
        if V_ac > bound_ac + 1e-12:
            fail(name, f"V_AC bound failed: {V_ac} > {bound_ac}")
        if V_ca > bound_ac + 1e-12:
            fail(name, f"V_CA bound failed: {V_ca} > {bound_ac}")
        # automatic spatial condition
        if m * V_ac > 4 * t * t + 1e-9:
            fail(name, f"spatial condition failed for AC")
        if m * V_ca > 4 * t * t + 1e-9:
            fail(name, f"spatial condition failed for CA")
    ok("B: BAL-AC identities, telescoping, V_AC bound, spatial condition")


def block_c(c: dict) -> None:
    name = "C"
    for h in [2, 100, 1000, 100000, 2_133_094]:
        if D_D(h, c) > 0:
            fail(name, f"D_D should be <=0 at h={h}")
    if D_D(2_133_096, c) <= 0:
        fail(name, "D_D should be >0 just above floor")
    h = 10_000_000
    tstar = t_star_AC(h, c)
    if tstar != 3022:
        fail(name, f"t_star_AC at 10^7 expected 3022 got {tstar}")
    if holds_ineq_AC(h, 3021, c):
        fail(name, "t=3021 should fail at h=10^7")
    if not holds_ineq_AC(h, 3022, c):
        fail(name, "t=3022 should pass at h=10^7")
    if not holds_quad_AC(h, 3022, c):
        fail(name, "quadratic should pass at t=3022")
    if holds_quad_AC(h, 3021, c):
        fail(name, "quadratic should fail at t=3021")
    # original Bernstein form matches
    ok3021, n3021, b3021 = original_bernstein_ok(h, 3021, c)
    ok3022, n3022, b3022 = original_bernstein_ok(h, 3022, c)
    if ok3021:
        fail(name, f"original Bernstein should fail at 3021 (n={n3021}, budget={b3021})")
    if not ok3022:
        fail(name, f"original Bernstein should pass at 3022 (n={n3022}, budget={b3022})")
    # 2*H_floor
    h2 = 17_064_756
    t2 = t_star_AC(h2, c)
    if t2 != 2862:
        fail(name, f"t_star_AC at 2*H_floor expected 2862 got {t2}")
    if holds_ineq_AC(h2, t2 - 1, c):
        fail(name, "t2-1 should fail")
    if not holds_ineq_AC(h2, t2, c):
        fail(name, "t2 should pass")
    # just above floor
    h3 = 2_133_096
    t3 = t_star_AC(h3, c)
    if t3 != 64_492_651:
        fail(name, f"t_star_AC just above floor expected 64492651 got {t3}")
    if t3 <= h3 // 2 - 1:
        fail(name, "expected empty just above floor")
    # coefficient comparison with AA
    for hh in [10_000_000, 17_064_756, 2_133_096]:
        if A_AC(hh, c) < A_AA(hh, c):
            fail(name, "A_AC should be >= A_AA")
        if B_AC(hh, c) < B_AA(hh, c):
            fail(name, "B_AC should be >= B_AA")
    ok("C: exact boundary arithmetic and coefficient comparison")


def block_d(c: dict) -> None:
    name = "D"
    # quadratic/original equivalence on sampled cases
    for h in [10_000_000, 17_064_756, 2_133_096, 5_000_000]:
        d = D_D(h, c)
        if d <= 0:
            continue
        ts = t_star_AC(h, c)
        for t in [max(1, ts - 2), max(1, ts - 1), ts, ts + 1, ts + 100]:
            ineq = holds_ineq_AC(h, t, c)
            quad = holds_quad_AC(h, t, c)
            orig, _, _ = original_bernstein_ok(h, t, c)
            if ineq != quad:
                fail(name, f"ineq!=quad at h={h},t={t}")
            if ineq != orig:
                fail(name, f"ineq!=original at h={h},t={t}")
        # monotone tail from t_star upward
        for t in range(ts, min(ts + 50, h // 2)):
            if not holds_ineq_AC(h, t, c):
                fail(name, f"monotone tail failed at h={h},t={t}")
    ok("D: quadratic/original equivalence and monotone tail")


def block_l() -> None:
    name = "L"
    here = os.path.dirname(__file__)
    with open(os.path.join(here, NOTE), "r", encoding="utf-8") as f:
        text = f.read()
    for needle in [
        "bal-pairmeter-boundary30-506.md",
        "bal-pairmeter-boundary29-506.md",
        "bal-pairmeter-routeD-exact-boundary-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary31.py",
        "No closure claim for milestone 2",
        "No Lean proof",
    ]:
        if needle not in text:
            fail(name, f"missing local reference/text: {needle}")
    ok("L: local links and no-closure marker")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    c = constants()
    block_a(c)
    block_b(c)
    block_c(c)
    block_d(c)
    block_l()

    if args.mutate:
        # break the telescoping identity by using the wrong sign
        s = bal_ac_word(10, 4)
        h = len(s)
        m = c["m"]
        bad = 0
        for start in range(h):
            d_tel = cnt_q(s, ["AC"], start, m) - cnt_q(s, ["CA"], start, m)
            ind_wrong = (1 if s[start % h] == "A" else 0) + (1 if s[(start + m) % h] == "A" else 0)
            if d_tel != ind_wrong:
                bad += 1
        if bad == 0:
            fail("mutate", "mutated telescoping check unexpectedly passed")
        print("[ok] mutate: injected fault detected")

    print("verify_506_bal_pairmeter_boundary31: PASS")


if __name__ == "__main__":
    main()
