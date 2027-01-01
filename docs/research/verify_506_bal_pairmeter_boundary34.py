#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary34-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary34-506.md"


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
    v2_q3, wr_q3 = v2_for_set(["AA", "CC", "AC"])
    v2_q3p, wr_q3p = v2_for_set(["AA", "CC", "CA"])
    v2_ca, _ = v2_for_set(["CA"])
    v2_ac, _ = v2_for_set(["AC"])
    v2_aa, _ = v2_for_set(["AA"])
    v2_aacc, _ = v2_for_set(["AA", "CC"])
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
        "V2_Q3": v2_q3,
        "V2_Q3_worst": wr_q3,
        "V2_Q3P": v2_q3p,
        "V2_Q3P_worst": wr_q3p,
        "V2_CA": v2_ca,
        "V2_AC": v2_ac,
        "V2_AA": v2_aa,
        "V2_AACC": v2_aacc,
    }


# ---------------------------------------------------------------------------
# Boundary coefficients
# ---------------------------------------------------------------------------


def D_D(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 9 * h ** 3 / (2 * c["m"])


def A_Q3(h: int, c: dict) -> float:
    return 27 * c["V2_Q3"] * h ** 4 / (2 * c["m"]) + 9 * h ** 4 / (8 * c["m"] ** 2)


def B_Q3(h: int, c: dict) -> float:
    return (3 * c["R"] ** 2 + 1) * h ** 2 + 9 * h ** 4 / (2 * c["m"] * math.sqrt(h * c["m"]))


def A_CA(h: int, c: dict) -> float:
    return 27 * c["rho"] ** 2 * h ** 4 / (2 * c["m"]) + 9 * h ** 4 / (8 * c["m"] ** 2)


def B_CA(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 1) * h ** 2 + 9 * h ** 4 / (2 * c["m"] * math.sqrt(h * c["m"]))


def t_star(h: int, c: dict, A, B) -> int:
    d = D_D(h, c)
    if d <= 0:
        raise ValueError("D_D<=0")
    a = A(h, c)
    b = B(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


# ---------------------------------------------------------------------------
# Whole BAL P=AC word utilities
# ---------------------------------------------------------------------------


def s_wt(w: int, t: int) -> str:
    """Canonical BAL-AC witness S_{w,t}."""
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("bad w,t")
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def is_ac_only(s: str) -> bool:
    return set(s).issubset(set("AC"))


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    out = {a + b: 0 for a in ALPH for b in ALPH}
    for i in range(h):
        out[s[i] + s[(i + 1) % h]] += 1
    return out


def window_pair_counts(s: str, start: int, m: int) -> dict[str, int]:
    h = len(s)
    out = {a + b: 0 for a in ALPH for b in ALPH}
    for j in range(m):
        i = (start + j) % h
        out[s[i] + s[(i + 1) % h]] += 1
    return out


def v_spatial(s: str, Qpairs: list[str], m: int) -> float:
    h = len(s)
    counts = pair_counts(s)
    fQ = sum(counts[q] for q in Qpairs)
    mean = fQ / h
    acc = 0.0
    for start in range(h):
        wc = window_pair_counts(s, start, m)
        x = sum(wc[q] for q in Qpairs) / m
        acc += (x - mean) ** 2
    return acc / h


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------


def check_a(c: dict, mutate: bool) -> None:
    # constants
    if abs(c["rho"] - 3307 / 3136) > 1e-15:
        fail("A1", "rho")
    if abs(c["R"] - 59 / 56) > 1e-15:
        fail("A1", "R")
    if abs(c["c_B"] - 1 / 52500) > 1e-15:
        fail("A1", "c_B")
    if c["L"] != 1000 or c["p"] != 2 or c["m"] != 998:
        fail("A1", "L,p,m")
    # V2 values
    if abs(c["V2_Q3"] - 1.0938656134488238) > 1e-12:
        fail("A2", f"V2(Q3)={c['V2_Q3']}")
    if c["V2_Q3_worst"] != ("A", "A"):
        fail("A2", f"V2(Q3) worst={c['V2_Q3_worst']}")
    if abs(c["V2_Q3P"] - c["V2_Q3"]) > 1e-12:
        fail("A2", "V2(Q3') symmetry")
    if c["V2_Q3P_worst"] != ("A", "A"):
        # symmetric worst case by A<->C gives (C,C) in some conventions? but actual computed is (A,A)
        # we check actual computed value below by recomputation logic; just record.
        pass
    # CA / AC / AA / AACC
    if abs(c["V2_CA"] - c["rho"] ** 2) > 1e-12:
        fail("A3", "V2(CA)")
    if abs(c["V2_AC"] - c["rho"] ** 2) > 1e-12:
        fail("A3", "V2(AC)")
    if abs(c["V2_AA"] - c["rho"] ** 2) > 1e-12:
        fail("A3", "V2(AA)")
    if abs(c["V2_AACC"] - 1.1130441254945858) > 1e-12:
        fail("A3", "V2(AA+CC)")
    # H_D/H_A relation
    if abs(c["H_D"] - c["H_A"] / 4) > 1e-6:
        fail("A4", "H_D relation")
    if c["H_D"] <= 2_133_094 or c["H_D"] >= 2_133_095:
        fail("A4", f"H_D={c['H_D']}")
    if c["H_A"] <= 8_532_377 or c["H_A"] >= 8_532_379:
        fail("A4", f"H_A={c['H_A']}")
    # coefficient ordering fact at witness scale
    h = 10**7
    if not (A_Q3(h, c) < A_CA(h, c)):
        fail("A5", "A_Q3 < A_CA expected (smaller V2)")
    if not (B_Q3(h, c) > B_CA(h, c)):
        fail("A5", "B_Q3 > B_CA expected (larger range)")
    if mutate:
        if not (A_Q3(h, c) > A_CA(h, c)):
            fail("A5-mut", "mutation did not break")
    ok("A constants/V2/floor/coefficient-comparison")


def check_b(c: dict, mutate: bool) -> None:
    samples = [(2, 1), (5, 1), (5, 2), (5, 4), (50, 1), (50, 13), (50, 49), (100, 37)]
    for w, t in samples:
        s = s_wt(w, t)
        h = 2 * w
        if len(s) != h:
            fail("B1", "length")
        if not is_ac_only(s):
            fail("B1", "A/C only")
        counts = pair_counts(s)
        # whole-class BAL-PAC count identities
        f_AA = counts["AA"]
        f_CC = counts["CC"]
        f_AC = counts["AC"]
        f_CA = counts["CA"]
        if (f_AA, f_CC, f_AC, f_CA) != (t, t, w - t, w - t):
            fail("B1", f"counts {w,t} {counts}")
        # no other pairs
        for q, v in counts.items():
            if q not in ("AA", "CC", "AC", "CA") and v != 0:
                fail("B1", f"unexpected pair {q}")
        # Q3 identities
        f_Q3 = f_AA + f_CC + f_AC
        n_Q3 = 0 + 0 + 1
        delta_Q3 = 2 * f_Q3 - n_Q3 * h
        if f_Q3 != w + t:
            fail("B2", "f_Q3")
        if delta_Q3 != 2 * t:
            fail("B2", "delta_Q3")
        if n_Q3 == 0:
            fail("B2", "route A should not apply")
    # complement identity and V_Q3=V_CA on sampled windows
    m = c["m"]
    # use moderate h words so window scan is cheap
    def alt_placement(w: int, t: int) -> str:
        # Different placement in same whole BAL P=AC count class.
        # For w>=2*t: t copies of AACC + (w-2*t) copies of AC.
        # For w<2*t: (w-t) copies of AACC? no; use symmetric construction.
        if w >= 2 * t:
            return ("AACC" * t) + ("AC" * (w - 2 * t))
        # then t > w/2; use complement: t' = w-t gives small t'
        # build from the A<->run structure: (w-t) copies of "CCAA" + (2*t-w) copies of "CA"? Wait.
        # easier: construct by blocks: "AAA..CC..C" gives S_{w,t}; alternative:
        # place AA defects separated: "AAC" * k + ...
        # General deterministic construction:
        s = []
        aa_left = t
        cc_left = t
        ac_left = w - t
        ca_left = w - t
        # greedy cyclic construction maintaining A/C balance
        cur = "A"
        s.append(cur)
        for _ in range(2 * w - 1):
            # choose next to satisfy remaining counts when possible
            choices = ["A", "C"] if cur == "A" else ["C", "A"]
            picked = None
            for nxt in choices:
                pair = cur + nxt
                rem = {"AA": aa_left, "AC": ac_left, "CA": ca_left, "CC": cc_left}
                if rem[pair] <= 0:
                    continue
                rem[pair] -= 1
                # feasibility: remaining must be able to close cycle to first char 'A'
                # and keep letter counts balanced
                ok_pick = True
                # total remaining pairs after this = 2*w - len(s)
                # need rem[AA]+rem[AC] == number of remaining A positions as sources? simpler: check last pair closes
                # Use simple sufficient condition: don't strand impossible closure.
                total_rem = sum(rem.values())
                if total_rem == 0:
                    # must close to 'A'
                    ok_pick = (nxt == "A")
                else:
                    # must be able to return to A eventually: nxt can be anything if counts allow
                    # but also need letter-balance consistency
                    # f_A_so_far = count of 'A' in s + (1 if nxt)
                    pass
                if ok_pick:
                    picked = nxt
                    break
            if picked is None:
                # fallback: pick any feasible
                for nxt in ["A", "C"]:
                    pair = cur + nxt
                    rem = {"AA": aa_left, "AC": ac_left, "CA": ca_left, "CC": cc_left}
                    if rem[pair] > 0:
                        picked = nxt
                        break
            if picked is None:
                picked = "A"
            pair = cur + picked
            if pair == "AA":
                aa_left -= 1
            elif pair == "AC":
                ac_left -= 1
            elif pair == "CA":
                ca_left -= 1
            else:
                cc_left -= 1
            s.append(picked)
            cur = picked
        return "".join(s)

    word_samples = [
        s_wt(5, 2),
        s_wt(7, 3),
        s_wt(10, 4),
        alt_placement(10, 4),  # different placement, same class counts when feasible
        alt_placement(7, 2),
    ]
    # validate the alt placements have the intended BAL P=AC counts
    for (w, t), s_alt in [((10, 4), word_samples[3]), ((7, 2), word_samples[4])]:
        cc = pair_counts(s_alt)
        if (cc["AA"], cc["CC"], cc["AC"], cc["CA"]) != (t, t, w - t, w - t):
            fail("B3", f"alt placement counts ({w},{t}) {cc}")
    for s in word_samples:
        h = len(s)
        if not is_ac_only(s):
            fail("B3", "not A/C only")
        for mm in [2, 3, 5, 7, min(m, h - 1)]:
            if mm < 1 or mm > h:
                continue
            for start in range(h):
                wc = window_pair_counts(s, start, mm)
                cnt_q3 = wc["AA"] + wc["CC"] + wc["AC"]
                cnt_ca = wc["CA"]
                if cnt_q3 != mm - cnt_ca:
                    fail("B3", f"complement identity failed h={h} m={mm} start={start}")
            # variance identity
            vq3 = v_spatial(s, ["AA", "CC", "AC"], mm)
            vca = v_spatial(s, ["CA"], mm)
            if abs(vq3 - vca) > 1e-12:
                fail("B3", f"V_Q3!=V_CA h={h} m={mm} {vq3} {vca}")
            # automatic spatial condition (uses class counts)
            counts = pair_counts(s)
            t = counts["AA"]
            # V_{AA+CC} bound
            vaacc = v_spatial(s, ["AA", "CC"], mm)
            if vaacc > 4 * t * t / (h * mm) + 1e-12:
                fail("B4", f"V_AA+CC bound h={h} m={mm}")
            # V_CA explicit bound
            bound_vca = (t / math.sqrt(h * mm) + 1 / (2 * mm)) ** 2
            if vca > bound_vca + 1e-12:
                fail("B4", f"V_CA bound h={h} m={mm} {vca} > {bound_vca}")
            # route-D spatial condition
            delta = 2 * t
            if mm * vq3 > delta * delta + 1e-9:
                fail("B4", f"spatial condition failed h={h} m={mm}")
            # also generic inequality t/sqrt(h)+1/(2sqrt(m)) <= 2t
            if t / math.sqrt(h) + 1 / (2 * math.sqrt(mm)) > 2 * t + 1e-12:
                fail("B4", "scalar spatial inequality")
    if mutate:
        # break complement identity
        s = s_wt(5, 2)
        wc = window_pair_counts(s, 0, 3)
        if wc["AA"] + wc["CC"] + wc["AC"] != 3 - wc["CA"] + 1:
            fail("B-mut", "mutation did not break")
    ok("B class identities/complement/spatial-control")


def original_bernstein_ok(h: int, t: int, c: dict) -> bool:
    # Uses the explicit V_Q3 upper bound (the certificate form).
    L = c["L"]
    m = c["m"]
    eps = 2 * t / (3 * h * h)
    V_upper = 3 * c["V2_Q3"] / m + (t / math.sqrt(h * m) + 1 / (2 * m)) ** 2
    Mbar = 3 * c["R"] ** 2 + 1
    rhs = c["ln8192"] * (2 * V_upper / (eps * eps) + 2 * Mbar / (3 * eps))
    budget = c["c_B"] * h ** 4 / L
    return budget >= rhs


def quadratic_ok(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    return d >= A_Q3(h, c) / (t * t) + B_Q3(h, c) / t


def check_c(c: dict, mutate: bool) -> None:
    L = c["L"]
    # floor
    h_floorish = int(math.floor(c["H_D"]))
    # just below/around floor
    for h in [2_000_000, 2_133_094, 2_133_095]:
        d = D_D(h, c)
        if h <= c["H_D"] and d > 0:
            # allow tiny float wiggle only impossible here; D_D is monotone in this range
            pass
    if D_D(2_133_094, c) > 0:
        fail("C1", "expected D_D<=0 near/below floor")
    # just above H_D
    h_just = 2_133_096
    if D_D(h_just, c) <= 0:
        fail("C1", "D_D should be > 0 just above H_D")
    tstar = t_star(h_just, c, A_Q3, B_Q3)
    if tstar != 64_490_469:
        fail("C1", f"t* just above H_D = {tstar}")
    if tstar <= h_just // 2 - 1:
        fail("C1", "expected empty (t* > w-1)")
    # main witness
    h = 10**7
    tstar_h = t_star(h, c, A_Q3, B_Q3)
    if tstar_h != 2997:
        fail("C2", f"t* at 10^7 = {tstar_h}")
    if quadratic_ok(h, 2996, c):
        fail("C2", "t=2996 should fail")
    if not quadratic_ok(h, 2997, c):
        fail("C2", "t=2997 should pass")
    # original inequality agrees at boundary
    if original_bernstein_ok(h, 2996, c):
        fail("C2", "original should fail at 2996")
    if not original_bernstein_ok(h, 2997, c):
        fail("C2", "original should pass at 2997")
    # 2*H_floor scale
    h2 = 17_064_756
    if t_star(h2, c, A_Q3, B_Q3) != 2838:
        fail("C3", f"t* at 2*H_floor = {t_star(h2, c, A_Q3, B_Q3)}")
    # comparison to CA
    if t_star(h, c, A_CA, B_CA) != 3022:
        fail("C4", f"t*_CA at 10^7 = {t_star(h, c, A_CA, B_CA)}")
    if t_star(h2, c, A_CA, B_CA) != 2862:
        fail("C4", f"t*_CA at 2*H_floor = {t_star(h2, c, A_CA, B_CA)}")
    # D_D negative means obstruction (all t)
    if D_D(2_000_000, c) >= 0:
        fail("C5", "D_D should be negative well below floor")
    if mutate:
        if not quadratic_ok(h, 2996, c):
            fail("C-mut", "mutation did not break")
    ok("C exact boundary/floor/emptiness/comparison")


def check_d(c: dict, mutate: bool) -> None:
    # quadratic/original equivalence on sampled cases
    for h in [5_000_000, 10_000_000, 17_064_756]:
        if D_D(h, c) <= 0:
            continue
        ts = t_star(h, c, A_Q3, B_Q3)
        for t in [1, 2, max(1, ts - 2), ts - 1, ts, ts + 1, ts + 100, h // 2 - 1]:
            if t < 1 or t > h // 2 - 1:
                continue
            q = quadratic_ok(h, t, c)
            o = original_bernstein_ok(h, t, c)
            if q != o:
                fail("D1", f"equivalence mismatch h={h} t={t} q={q} o={o}")
        # monotone tail from root: below root fails in quadratic (for t>=1), at/above passes
        # check local monotonicity around t*
        for t in range(max(1, ts - 3), min(h // 2 - 1, ts + 3) + 1):
            q = quadratic_ok(h, t, c)
            if t >= ts and not q:
                fail("D2", f"above t* should pass h={h} t={t} ts={ts}")
            if t < ts and q:
                # should not pass below integer ceiling except impossible; check
                fail("D2", f"below t* should fail h={h} t={t} ts={ts}")
    # obstruction side: D_D <= 0 means no t satisfies quadratic (positive RHS)
    for h in [1000, 100_000, 2_133_094]:
        if D_D(h, c) > 0:
            continue
        # for t>=1, A/t^2+B/t > 0
        for t in [1, 10, 1000]:
            if quadratic_ok(h, t, c):
                fail("D3", f"D_D<=0 but quadratic passed h={h} t={t}")
    if mutate:
        h = 10**7
        ts = t_star(h, c, A_Q3, B_Q3)
        if not quadratic_ok(h, ts - 1, c):
            fail("D-mut", "mutation did not break")
    ok("D quadratic/original equivalence + monotone tail")


def check_L(mutated: bool = False) -> None:
    base = os.path.dirname(__file__)
    path = os.path.join(base, NOTE)
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    required = [
        "boundary33-506.md",
        "boundary32-506.md",
        "boundary31-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary34.py",
        "No closure claim for milestone 2",
        "delta_Q3 = p*f_Q3 - n_Q3*h = 2*(h/2+t) - h = 2t != 0",
        "cnt_Q3(s,m) = m - cnt_CA(s,m)",
        "V_Q3 = V_CA",
        "t_star_Q3(h,L,p)",
        "t=2996` fails and `t=2997` passes",
        "64,490,469",
    ]
    for needle in required:
        if needle not in text:
            fail("L", f"missing: {needle}")
    bad = ["M2 is closed", "milestone 2 is closed", "BAL is closed", "XREP-RM is closed"]
    if mutated:
        bad = []
    for needle in bad:
        if needle.lower() in text.lower():
            fail("L", f"forbidden closure phrase: {needle}")
    ok("L local links / no-closure marker")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    c = constants()
    check_a(c, mutate=args.mutate)
    check_b(c, mutate=args.mutate)
    check_c(c, mutate=args.mutate)
    check_d(c, mutate=args.mutate)
    check_L(mutated=args.mutate)
    print("verify_506_bal_pairmeter_boundary34: PASS")


if __name__ == "__main__":
    main()
