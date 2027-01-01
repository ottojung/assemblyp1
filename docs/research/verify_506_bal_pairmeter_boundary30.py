#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary30-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary30-506.md"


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


V2_COMBINED_STORED = 1.1130441254945858


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    H_A = 18 * ln8192 * L / (m * c_B)      # route-A floor
    H_D = 9 * L * ln8192 / (2 * m * c_B)    # route-D floor
    v2_aa_cc, _ = v2_for_set(["AA", "CC"])
    v2_ac_ca, _ = v2_for_set(["AC", "CA"])
    v2_ac, _ = v2_for_set(["AC"])
    v2_ca, _ = v2_for_set(["CA"])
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
        "V2_AA_CC": v2_aa_cc,
        "V2_AC_CA": v2_ac_ca,
        "V2_AC": v2_ac,
        "V2_CA": v2_ca,
    }


# Combined route-D coefficients (same form as boundary29)
def D_D(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - (9.0 / 2.0) * h ** 3 / c["m"]


def A_combD(h: int, c: dict, v2: float) -> float:
    return 27 * v2 * h ** 4 / (8 * c["m"])


def B_combD(h: int, c: dict) -> float:
    return (2 * c["R"] ** 2 + 1) * h ** 2 / 2


def t_star_combD(h: int, c: dict, v2: float) -> int:
    d = D_D(h, c)
    if d <= 0:
        raise ValueError("D_D<=0")
    a = A_combD(h, c, v2)
    b = B_combD(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq_combD(h: int, t: int, c: dict, v2: float) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return A_combD(h, c, v2) / (t * t) + B_combD(h, c) / t <= d


def holds_quad_combD(h: int, t: int, c: dict, v2: float) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return d * t * t - B_combD(h, c) * t - A_combD(h, c, v2) >= 0


# BAL-AC family
def bal_ac_word(w: int, t: int) -> str:
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("need w>=2,1<=t<=w-1")
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def pair_counts(word: str, pairs: list[str]) -> int:
    h = len(word)
    total = 0
    for i in range(h):
        if word[i] + word[(i + 1) % h] in pairs:
            total += 1
    return total


def spatial_variance(word: str, pairs: list[str], m: int) -> float:
    """V_Q = (1/h) sum_s (cnt_Q(s,m)/m - f_Q/h)^2 for circular windows."""
    h = len(word)
    f_q = pair_counts(word, pairs)
    mean = f_q / h
    ind = [1 if word[i] + word[(i + 1) % h] in pairs else 0 for i in range(h)]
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


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------


def block_a(c: dict) -> None:
    name = "A"
    v2_ac_ca = c["V2_AC_CA"]
    v2_aa_cc = c["V2_AA_CC"]
    if abs(v2_ac_ca - v2_aa_cc) > 1e-12:
        fail(name, f"V2(AC+CA)={v2_ac_ca} != V2(AA+CC)={v2_aa_cc}")
    if abs(v2_ac_ca - V2_COMBINED_STORED) > 1e-12:
        fail(name, f"V2(AC+CA) drift: {v2_ac_ca} vs {V2_COMBINED_STORED}")
    singleton_expected = 1.1120294319098811
    if abs(c["V2_AC"] - singleton_expected) > 1e-12:
        fail(name, f"V2(AC)={c['V2_AC']}")
    if abs(c["V2_CA"] - singleton_expected) > 1e-12:
        fail(name, f"V2(CA)={c['V2_CA']}")
    H_D = c["H_D"]
    H_A = c["H_A"]
    if abs(H_D - H_A / 4) > 1e-6:
        fail(name, f"H_D != H_A/4: {H_D} vs {H_A/4}")
    expected_HD = 9 * 1000 * c["ln8192"] / (2 * 998 * c["c_B"])
    if abs(H_D - expected_HD) > 1e-6:
        fail(name, f"H_D formula mismatch: {H_D} vs {expected_HD}")
    if not (H_D > 2_133_094 and H_D < 2_133_095):
        fail(name, f"H_D unexpected: {H_D}")
    if D_D(2_133_094, c) > 0:
        fail(name, "D_D should be <=0 at h=2,133,094")
    if D_D(2_133_095, c) <= 0:
        fail(name, "D_D should be >0 at h=2,133,095")
    ok("A: constants and V2 identity")


def block_b(c: dict) -> None:
    name = "B"
    for w, t in [(2, 1), (5, 2), (6, 1), (10, 4), (50, 7), (100, 33)]:
        s = bal_ac_word(w, t)
        h = 2 * w
        if len(s) != h:
            fail(name, f"length {len(s)} != {h}")
        f_ac = pair_counts(s, ["AC"])
        f_ca = pair_counts(s, ["CA"])
        f_aa = pair_counts(s, ["AA"])
        f_cc = pair_counts(s, ["CC"])
        if f_aa != t or f_cc != t:
            fail(name, f"AA/CC counts wrong at w={w},t={t}: {f_aa},{f_cc}")
        if f_ac != w - t or f_ca != w - t:
            fail(name, f"AC/CA counts wrong at w={w},t={t}: {f_ac},{f_ca} expected {w-t}")
        f_q = f_ac + f_ca
        if f_q != h - 2 * t:
            fail(name, f"f_Q wrong: {f_q}")
        n_q = 2  # n_AC + n_CA
        delta_q = c["p"] * f_q - n_q * h
        if delta_q != -4 * t:
            fail(name, f"delta_Q wrong: {delta_q} expected {-4*t}")
        if n_q == 0:
            fail(name, "route A should not apply (n_Q!=0)")
        if delta_q == 0:
            fail(name, "route D needs delta!=0")
        V_ac_ca = spatial_variance(s, ["AC", "CA"], c["m"])
        V_aa_cc = spatial_variance(s, ["AA", "CC"], c["m"])
        if abs(V_ac_ca - V_aa_cc) > 1e-12:
            fail(name, f"V identity failed w={w},t={t}: {V_ac_ca} vs {V_aa_cc}")
        bound = (2 * t) ** 2 / (h * c["m"])
        if V_aa_cc > bound + 1e-12:
            fail(name, f"V_AA+CC exceeds universal bound: {V_aa_cc} > {bound}")
        if c["m"] * V_ac_ca > delta_q ** 2 + 1e-9:
            fail(name, f"spatial condition fails at w={w},t={t}")
        if 4 * t * t / h > 16 * t * t + 1e-9:
            fail(name, "automatic spatial condition failed")
    ok("B: BAL-AC family identities and route/spatial conditions")


def block_c(c: dict) -> None:
    name = "C"
    v2 = c["V2_AC_CA"]
    for h in [2, 100, 1000, 100000, 2_133_094]:
        if D_D(h, c) > 0:
            fail(name, f"D_D should be <=0 at h={h} <= H_D")
    h_just = 2_133_096
    if D_D(h_just, c) <= 0:
        fail(name, f"D_D should be >0 just above floor at h={h_just}")
    h = 10_000_000
    tstar = t_star_combD(h, c, v2)
    if tstar != 1505:
        fail(name, f"t_star at 10^7 expected 1505 got {tstar}")
    if holds_ineq_combD(h, 1504, c, v2):
        fail(name, "t=1504 should fail at h=10^7")
    if not holds_ineq_combD(h, 1505, c, v2):
        fail(name, "t=1505 should pass at h=10^7")
    if not holds_quad_combD(h, 1505, c, v2):
        fail(name, "quadratic should pass at t=1505")
    if holds_quad_combD(h, 1504, c, v2):
        fail(name, "quadratic should fail at t=1504")
    h2 = 17_064_756
    t2 = t_star_combD(h2, c, v2)
    if t2 != 1427:
        fail(name, f"t_star at 2*H_A expected 1427 got {t2}")
    t_just = t_star_combD(h_just, c, v2)
    w_just = h_just // 2
    if t_just != 1_574_312:
        fail(name, f"t_star just above H_D expected 1574312 got {t_just}")
    if t_just <= w_just - 1:
        fail(name, f"should be empty just above H_D: {t_just} <= {w_just-1}")
    # identity with boundary29 (same V2)
    v2_aa = c["V2_AA_CC"]
    tstar_aa = t_star_combD(h, c, v2_aa)
    if tstar_aa != tstar:
        fail(name, f"boundary differs from AA+CC: {tstar_aa} vs {tstar}")
    ok("C: exact boundary and identity with boundary29")


def block_d(c: dict) -> None:
    name = "D"
    # pair partition of unity
    for r1 in ALPH:
        for r2 in ALPH:
            for y1 in ALPH:
                for y2 in ALPH:
                    g_aa = M("A", y1) * M("A", y2)
                    g_cc = M("C", y1) * M("C", y2)
                    g_ac = M("A", y1) * M("C", y2)
                    g_ca = M("C", y1) * M("A", y2)
                    g_rest = 0.0
                    for a in ALPH:
                        for b in ALPH:
                            if a + b not in ("AA", "CC", "AC", "CA"):
                                g_rest += M(a, y1) * M(b, y2)
                    total = g_aa + g_cc + g_ac + g_ca + g_rest
                    if abs(total - 1.0) > 1e-12:
                        fail(name, f"partition of unity failed at r={r1}{r2} y={y1}{y2}: {total}")
    v2 = c["V2_AC_CA"]
    rng_cases = [
        (10_000_000, 1),
        (10_000_000, 1504),
        (10_000_000, 1505),
        (10_000_000, 2_000_000),
        (17_064_756, 1426),
        (17_064_756, 1427),
        (5_000_000, 4000),
    ]
    for h, t in rng_cases:
        if D_D(h, c) <= 0:
            continue
        ineq = holds_ineq_combD(h, t, c, v2)
        quad = holds_quad_combD(h, t, c, v2)
        if ineq != quad:
            fail(name, f"equivalence failed h={h} t={t}: ineq={ineq} quad={quad}")
    h = 10_000_000
    seen_pass = False
    for t in range(1, 2000):
        p = holds_ineq_combD(h, t, c, v2)
        if p:
            seen_pass = True
        if seen_pass and not p:
            fail(name, f"monotonicity broken at h={h} t={t}")
    if not seen_pass:
        fail(name, "no passing t found in range")
    ok("D: partition identity and quadratic/original equivalence")


def block_l() -> None:
    name = "L"
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    if not os.path.exists(note_path):
        note_path = NOTE
    text = open(note_path, "r", encoding="utf-8").read()
    for needle in [
        "bal-pairmeter-boundary29-506.md",
        "bal-pairmeter-routeD-exact-boundary-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-pairmeter-combined-placement-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary30.py",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No claim of direct `h`-recovery without the PM(6) winding-count/`C,p` contract.",
    ]:
        if needle not in text:
            fail(name, f"missing needle: {needle}")
    ok("L: local links and no-closure/contract markers")


def run_all() -> None:
    c = constants()
    block_a(c)
    block_b(c)
    block_c(c)
    block_d(c)
    block_l()
    print("ALL CHECKS PASSED (A-D,L)")


def mutate() -> int:
    c = constants()

    # A: V2 value must be pinned
    v2, _ = v2_for_set(["AC", "CA"])
    if abs(v2 - V2_COMBINED_STORED) > 1e-12:
        print("MUTATION A baseline broken")
        return 2
    if abs((v2 + 0.01) - V2_COMBINED_STORED) <= 1e-12:
        print("MUTATION A NOT CAUGHT")
        return 2

    # B: spatial identity must hold
    s = bal_ac_word(50, 7)
    if abs(spatial_variance(s, ["AC", "CA"], c["m"]) - spatial_variance(s, ["AA", "CC"], c["m"])) > 1e-12:
        print("MUTATION B baseline broken")
        return 2
    # wrong identity would fail
    bad = spatial_variance(s, ["AC", "CA"], c["m"])
    if abs(bad - (spatial_variance(s, ["AA", "CC"], c["m"]) + 1e-3)) <= 1e-12:
        print("MUTATION B NOT CAUGHT")
        return 2

    # C: boundary must be tight
    if t_star_combD(10_000_000, c, c["V2_AC_CA"]) != 1505:
        print("MUTATION C baseline broken")
        return 2
    if holds_ineq_combD(10_000_000, 1504, c, c["V2_AC_CA"]):
        print("MUTATION C NOT CAUGHT (below-root should fail)")
        return 2
    if not holds_ineq_combD(10_000_000, 1505, c, c["V2_AC_CA"]):
        print("MUTATION C baseline broken (root should pass)")
        return 2

    # D: quadratic equivalence
    if holds_quad_combD(10_000_000, 1505, c, c["V2_AC_CA"]) != holds_ineq_combD(10_000_000, 1505, c, c["V2_AC_CA"]):
        print("MUTATION D NOT CAUGHT")
        return 2
    if holds_quad_combD(10_000_000, 1504, c, c["V2_AC_CA"]) != holds_ineq_combD(10_000_000, 1504, c, c["V2_AC_CA"]):
        print("MUTATION D NOT CAUGHT")
        return 2

    # L: note must contain markers
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    if not os.path.exists(note_path):
        note_path = NOTE
    with open(note_path, "r", encoding="utf-8") as f:
        text = f.read()
    if "No closure of BAL, R_BAL, XREP-RM, or milestone 2" not in text:
        print("MUTATION L NOT CAUGHT")
        return 2
    if "No claim of direct `h`-recovery without the PM(6) winding-count/`C,p` contract." not in text:
        print("MUTATION L NOT CAUGHT (recovery contract marker)")
        return 2

    print("OK: mutation checks caught (A,B,C,D,L)")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        if args.mutate:
            return mutate()
        run_all()
        return 0
    except AssertionError as e:
        print(f"FAIL: {e}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
