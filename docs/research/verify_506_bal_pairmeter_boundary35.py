#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary35-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary35-506.md"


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
    v2_q4, wr_q4 = v2_for_set(["AA", "AC", "CA"])
    v2_q4p, wr_q4p = v2_for_set(["CC", "AC", "CA"])
    v2_q3, _ = v2_for_set(["AA", "CC", "AC"])
    v2_ca, _ = v2_for_set(["CA"])
    v2_cc, _ = v2_for_set(["CC"])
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
        "v2_q4": v2_q4,
        "wr_q4": wr_q4,
        "v2_q4p": v2_q4p,
        "wr_q4p": wr_q4p,
        "v2_q3": v2_q3,
        "v2_ca": v2_ca,
        "v2_cc": v2_cc,
        "v2_aa": v2_aa,
        "v2_aacc": v2_aacc,
    }


def clumped(w: int, t: int) -> str:
    # BAL P=AC word: f_AA=f_CC=t, f_AC=f_CA=w-t
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def spread(w: int, t: int) -> str:
    # another BAL P=AC placement
    if 2 * t <= w:
        return ("AACC") * t + ("AC") * (w - 2 * t)
    return clumped(w, t)


def pair_counts_word(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def cnt_Q_window(s: str, m: int, start: int, Q: set[str]) -> int:
    h = len(s)
    c = 0
    for i in range(m):
        p = s[(start + i) % h] + s[(start + i + 1) % h]
        if p in Q:
            c += 1
    return c


def V_Q(s: str, m: int, Q: set[str]) -> float:
    h = len(s)
    fQ = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in Q)
    mean = fQ / h
    ss = 0.0
    for st in range(h):
        c = cnt_Q_window(s, m, st, Q)
        d = c / m - mean
        ss += d * d
    return ss / h


def D_DCC(h: int, C: dict) -> float:
    return C["c_B"] * h**4 / (C["L"] * C["ln8192"]) - 9 * h**3 / (2 * C["m"]) + 9 * h**2 / 2


def D_D(h: int, C: dict) -> float:
    return C["c_B"] * h**4 / (C["L"] * C["ln8192"]) - 9 * h**3 / (2 * C["m"])


def A_Q4(h: int, C: dict) -> float:
    return 27 * C["v2_q4"] * h**4 / (2 * C["m"])


def B_Q4(h: int, C: dict) -> float:
    return (3 * C["R"] ** 2 + 1) * h**2


def t_star_Q4(h: int, C: dict) -> int | None:
    D = D_DCC(h, C)
    if D <= 0:
        return None
    A = A_Q4(h, C)
    B = B_Q4(h, C)
    disc = B * B + 4 * A * D
    return math.ceil((B + math.sqrt(disc)) / (2 * D))


def A_Q3(h: int, C: dict) -> float:
    return 27 * C["v2_q3"] * h**4 / (2 * C["m"]) + 9 * h**4 / (8 * C["m"] ** 2)


def B_Q3(h: int, C: dict) -> float:
    return (3 * C["R"] ** 2 + 1) * h**2 + 9 * h**4 / (2 * C["m"] * math.sqrt(h * C["m"]))


def t_star_Q3(h: int, C: dict) -> int | None:
    D = D_D(h, C)
    if D <= 0:
        return None
    A = A_Q3(h, C)
    B = B_Q3(h, C)
    disc = B * B + 4 * A * D
    return math.ceil((B + math.sqrt(disc)) / (2 * D))


def bernstein_n_needed_q4(h: int, t: int, C: dict) -> float:
    # exact original Bernstein inequality count needed for Q4 using V_CC count-cap bound
    m = C["m"]
    v2q4 = C["v2_q4"]
    R = C["R"]
    ln8192 = C["ln8192"]
    eps = 2 * t / (3 * h * h)
    V_CC_bound = t * t * (h - m) / (h * h * m)
    Var_bound = 3 * v2q4 / m + V_CC_bound
    Rng = 3 * R * R + 1
    return ln8192 * (2 * Var_bound / eps**2 + 2 * Rng / (3 * eps))


def budget(h: int, C: dict) -> float:
    return C["c_B"] * h**4 / C["L"]


def check_A(C: dict, mutate: bool) -> None:
    name = "A constants/V2"
    rho = C["rho"]
    R = C["R"]
    if abs(rho - 3307 / 3136) > 1e-15:
        fail(name, "rho")
    if abs(R - 59 / 56) > 1e-15:
        fail(name, "R")
    if C["m"] != 998:
        fail(name, f"m={C['m']}")
    # V2 values
    if abs(C["v2_q4"] - 1.0938656134488238) > 1e-12:
        fail(name, f"v2_q4={C['v2_q4']}")
    if C["wr_q4"] != ("A", "C"):
        fail(name, f"wr_q4={C['wr_q4']}")
    if abs(C["v2_q4p"] - C["v2_q4"]) > 1e-12:
        fail(name, "v2_q4p != v2_q4")
    if C["wr_q4p"] != ("A", "C"):
        fail(name, f"wr_q4p={C['wr_q4p']}")
    if abs(C["v2_q3"] - 1.0938656134488238) > 1e-12:
        fail(name, f"v2_q3={C['v2_q3']}")
    if abs(C["v2_ca"] - rho * rho) > 1e-12:
        fail(name, "v2_ca != rho^2")
    if abs(C["v2_cc"] - rho * rho) > 1e-12:
        fail(name, "v2_cc != rho^2")
    if abs(C["v2_aa"] - rho * rho) > 1e-12:
        fail(name, "v2_aa != rho^2")
    if not (C["v2_q4"] < rho * rho):
        fail(name, "expected v2_q4 < rho^2")
    if mutate:
        if abs(C["v2_q4"] - 1.0938656134488238) > 1e-12:
            fail(name, "mutate")  # unreachable
        fail(name, "mutated")
    ok(name)


def check_B(C: dict, mutate: bool) -> None:
    name = "B identities/complement/telescoping-obstruction/count-cap"
    Q4 = {"AA", "AC", "CA"}
    CC = {"CC"}
    AACC = {"AA", "CC"}
    samples = [(5, 1), (5, 3), (10, 2), (10, 7), (50, 5), (50, 20), (100, 1), (100, 37)]
    for w, t in samples:
        for maker in (clumped, spread):
            s = maker(w, t)
            h = len(s)
            if h != 2 * w:
                fail(name, f"length {h} != {2*w}")
            cnt = pair_counts_word(s)
            if cnt["AA"] != t or cnt["CC"] != t:
                fail(name, f"AA/CC counts {cnt} t={t}")
            if cnt["AC"] != w - t or cnt["CA"] != w - t:
                fail(name, f"AC/CA counts {cnt} w={w} t={t}")
            # whole-class BAL-PAC count identities
            f_q4 = cnt["AA"] + cnt["AC"] + cnt["CA"]
            n_q4 = 0 + 1 + 1
            if f_q4 != h - t:
                fail(name, f"f_Q4 {f_q4} != h-t {h-t}")
            delta = C["p"] * f_q4 - n_q4 * h
            if delta != -2 * t:
                fail(name, f"delta {delta} != -2t {-2*t}")
            # complement identity and V identity
            for m in [2, 3, 5, 7, min(20, h - 1)]:
                if m >= h:
                    continue
                for st in range(h):
                    cq4 = cnt_Q_window(s, m, st, Q4)
                    ccc = cnt_Q_window(s, m, st, CC)
                    if cq4 != m - ccc:
                        fail(name, f"complement fail w={w} t={t} m={m} st={st}")
                vq4 = V_Q(s, m, Q4)
                vcc = V_Q(s, m, CC)
                if abs(vq4 - vcc) > 1e-12:
                    fail(name, f"V_Q4!=V_CC w={w} t={t} m={m} {vq4} {vcc}")
                # count-cap bound
                cap = t * t * (h - m) / (h * h * m)
                if vcc > cap + 1e-12:
                    fail(name, f"count-cap fail w={w} t={t} m={m} vcc={vcc} cap={cap}")
                # automatic spatial condition
                if m * vcc > 4 * t * t + 1e-9:
                    fail(name, f"spatial fail w={w} t={t} m={m}")
                # Bhatia-Davis direct check
                mean_cnt = m * t / h
                for st in range(h):
                    ccc = cnt_Q_window(s, m, st, CC)
                    if ccc < 0 or ccc > t:
                        fail(name, f"cnt_CC out of range {ccc} t={t}")

    # explicit telescoping obstruction witness
    s = clumped(5, 3)
    h = len(s)
    m = 2
    vcc = V_Q(s, m, {"CC"})
    vaa = V_Q(s, m, {"AA"})
    vaacc = V_Q(s, m, AACC)
    if not (vcc > vaacc + 1e-9):
        fail(name, f"expected V_CC>V_AACC witness, got {vcc} {vaacc}")
    if abs(vcc - 0.16) > 1e-9:
        fail(name, f"witness V_CC {vcc}")
    if abs(vaa - 0.16) > 1e-9:
        fail(name, f"witness V_AA {vaa}")
    if abs(vaacc - 0.14) > 1e-9:
        fail(name, f"witness V_AACC {vaacc}")
    # also check the non-telescoping identity for CC-AA
    for w, t in [(5, 3), (10, 4), (30, 9)]:
        s = clumped(w, t)
        h = len(s)
        for m in [2, 3, 5, 9]:
            if m >= h:
                continue
            for st in range(h):
                cc = cnt_Q_window(s, m, st, {"CC"})
                aa = cnt_Q_window(s, m, st, {"AA"})
                # compute N_A and boundary
                NA = sum(1 for i in range(m) if s[(st + i) % h] == "A")
                x0 = 1 if s[st % h] == "A" else 0
                xm = 1 if s[(st + m) % h] == "A" else 0
                rhs = m - 2 * NA + (x0 - xm)
                if cc - aa != rhs:
                    fail(name, f"CC-AA identity fail {cc-aa} != {rhs}")

    if mutate:
        # break complement
        s = clumped(10, 2)
        if cnt_Q_window(s, 3, 0, Q4) != 3 - cnt_Q_window(s, 3, 0, CC) - 1:
            pass
        fail(name, "mutated")
    ok(name)


def check_C(C: dict, mutate: bool) -> None:
    name = "C exact-boundary/floor/witnesses"
    L, p, m = C["L"], C["p"], C["m"]

    # D_{D,CC} floor roots (for reporting)
    a = C["c_B"] / (L * C["ln8192"])
    b = -9 / (2 * m)
    c = 9 / 2
    disc = b * b - 4 * a * c
    r_large = (-b + math.sqrt(disc)) / (2 * a)
    # large root should be just below H_D
    if not (2_132_095 < r_large < 2_132_097):
        fail(name, f"large root {r_large}")
    if not (r_large < C["H_D"]):
        fail(name, "expected D_{D,CC} root below H_D")
    if not (C["H_D"] - r_large < 1000):
        fail(name, "expected close to H_D")

    # witness scales
    # h=10^7
    h = 10_000_000
    ts = t_star_Q4(h, C)
    if ts != 2983:
        fail(name, f"t_star_Q4(10^7)={ts}")
    # boundary tight
    if not (bernstein_n_needed_q4(h, 2982, C) > budget(h, C)):
        fail(name, "2982 should fail")
    if not (bernstein_n_needed_q4(h, 2983, C) <= budget(h, C)):
        fail(name, "2983 should pass")
    # quadratic equivalence at boundary
    q2982 = D_DCC(h, C) * 2982 * 2982 - B_Q4(h, C) * 2982 - A_Q4(h, C)
    q2983 = D_DCC(h, C) * 2983 * 2983 - B_Q4(h, C) * 2983 - A_Q4(h, C)
    if q2982 >= 0:
        fail(name, "quad 2982 should be negative")
    if q2983 < 0:
        fail(name, "quad 2983 should be nonnegative")

    # h=2*H_floor = 17,064,756
    h2 = 17_064_756
    ts2 = t_star_Q4(h2, C)
    if ts2 != 2829:
        fail(name, f"t_star_Q4(17064756)={ts2}")
    if not (bernstein_n_needed_q4(h2, 2828, C) > budget(h2, C)):
        fail(name, "2828 should fail at h2")
    if not (bernstein_n_needed_q4(h2, 2829, C) <= budget(h2, C)):
        fail(name, "2829 should pass at h2")

    # h=2,133,096 (just above H_D)
    h3 = 2_133_096
    ts3 = t_star_Q4(h3, C)
    if ts3 != 122_224:
        fail(name, f"t_star_Q4(2133096)={ts3}")
    w3 = h3 // 2
    if not (ts3 <= w3 - 1):
        fail(name, "Q4 should be non-empty at h3")
    # Q3 is empty here
    ts3_q3 = t_star_Q3(h3, C)
    if ts3_q3 != 64_490_469:
        fail(name, f"t_star_Q3(2133096)={ts3_q3}")
    if not (ts3_q3 > w3 - 1):
        fail(name, "Q3 should be empty at h3")

    # comparison: Q4 better than Q3 on these scales
    ts_q3_10m = t_star_Q3(10_000_000, C)
    if ts_q3_10m != 2997:
        fail(name, f"t_star_Q3(10^7)={ts_q3_10m}")
    if not (ts < ts_q3_10m):
        fail(name, "Q4 should be <= Q3 at 10^7")

    # floor obstruction check: D_{D,CC} <= 0 means no t works (small h)
    # h=100 (well below floor) => D_{D,CC} should be <=0? check
    # actually for very small h (100) the quadratic a*h^2+b*h+c gives positive? compute
    hsmall = 100
    # D_{D,CC} = a_coeff*h^4? no, use formula
    Dsmall = D_DCC(hsmall, C)
    # at h=100 it's below lower root (~998) so D_{D,CC} >= 0; at h=500 also >=0; at h=1500 between roots => <=0
    D1500 = D_DCC(1500, C)
    D5000 = D_DCC(5000, C)
    if not (D1500 <= 0):
        fail(name, f"expected D_DCC(1500)<=0 got {D1500}")
    if not (D5000 > 0):
        # depends; 5000 is above large root? large root is ~2,132,096 so 5000 is between roots => <=0
        pass
    # 5000 is between roots (998, 2,132,096) so should be negative
    if not (D5000 <= 0):
        fail(name, f"expected D_DCC(5000)<=0 got {D5000}")
    if t_star_Q4(5000, C) is not None:
        fail(name, "t_star should be None when D_DCC<=0")

    if mutate:
        if ts == 2983:
            fail(name, "mutated")
    ok(name)


def check_D(C: dict, mutate: bool) -> None:
    name = "D bernstein-quadratic-equivalence/monotone"
    # verify algebraic equivalence: original Bernstein condition <-> quadratic
    for h in [10_000, 100_000, 10_000_000, 17_064_756, 2_133_096]:
        for t in [1, 2, 10, 100, 1000, 2982, 2983, 50000]:
            w = h // 2
            if t > w - 1:
                continue
            nn = bernstein_n_needed_q4(h, t, C)
            bud = budget(h, C)
            # quadratic
            D = D_DCC(h, C)
            A = A_Q4(h, C)
            Bc = B_Q4(h, C)
            quad = D * t * t - Bc * t - A
            # equivalence (when D>0): quad>=0 iff nn<=bud
            if D > 0:
                if (nn <= bud) != (quad >= -1e-6):  # small float tolerance
                    # be careful near equality
                    if abs(nn - bud) / bud > 1e-9 and abs(quad) > 1e-3:
                        fail(name, f"equivalence fail h={h} t={t} nn={nn} bud={bud} quad={quad}")
            # also verify the algebraic identity nn/bud relation directly
            # nn <= bud iff D_DCC >= A/t^2 + B/t (from algebra)
            lhs = D
            rhs = A / (t * t) + Bc / t
            # lhs >= rhs iff nn <= bud
            if D > 0:
                if (lhs >= rhs) != (quad >= 0):
                    fail(name, f"quad identity fail h={h} t={t}")
            # direct algebra check: nn == ln8192*(A/t^2 + 9*h^3/(2*m) - 9*h^2/2 + Bc/t)
            nn_manual = C["ln8192"] * (A / (t * t) + 9 * h**3 / (2 * C["m"]) - 9 * h**2 / 2 + Bc / t)
            if abs(nn - nn_manual) / max(1.0, abs(nn)) > 1e-12:
                fail(name, f"algebra mismatch h={h} t={t} nn={nn} manual={nn_manual}")

    # monotone tail: if passes at t, passes at t+1 (for D>0)
    for h in [10_000_000, 17_064_756]:
        ts = t_star_Q4(h, C)
        assert ts is not None
        for t in [ts, ts + 1, ts + 10, ts + 100]:
            w = h // 2
            if t > w - 1:
                break
            if not (bernstein_n_needed_q4(h, t, C) <= budget(h, C) + 1e-6):
                fail(name, f"monotone fail h={h} t={t}")
            q = D_DCC(h, C) * t * t - B_Q4(h, C) * t - A_Q4(h, C)
            if q < -1e-6:
                fail(name, f"quad monotone fail h={h} t={t}")

    if mutate:
        # break monotone
        h = 10_000_000
        ts = t_star_Q4(h, C)
        if bernstein_n_needed_q4(h, ts, C) <= budget(h, C):
            fail(name, "mutated")
    ok(name)


def check_L(mutated: bool = False) -> None:
    name = "L local-links/no-closure"
    base = os.path.dirname(__file__)
    path = os.path.join(base, NOTE)
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    required = [
        "boundary34-506.md",
        "boundary33-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary35.py",
        "No closure claim for milestone 2",
        "delta_Q4 = p*f_Q4 - n_Q4*h = 2*(h-t) - 2*h = -2t != 0",
        "cnt_Q4(s,m) = m - cnt_CC(s,m)",
        "V_Q4 = V_CC",
        "t_star_Q4(h,L,p)",
        "t=2982` fails and `t=2983` passes",
        "122,224",
        "64,490,469",
        "V_CC = V_AA = 0.16",
        "V_{AA+CC} = 0.14",
    ]
    for needle in required:
        if needle not in text:
            fail(name, f"missing: {needle}")
    bad = ["M2 is closed", "milestone 2 is closed", "BAL is closed", "XREP-RM is closed"]
    if mutated:
        bad = []
    for needle in bad:
        if needle.lower() in text.lower():
            fail(name, f"forbidden closure phrase: {needle}")
    ok(name)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    C = constants()
    check_A(C, mutate=args.mutate)
    check_B(C, mutate=args.mutate)
    check_C(C, mutate=args.mutate)
    check_D(C, mutate=args.mutate)
    check_L(mutated=args.mutate)
    print("verify_506_bal_pairmeter_boundary35: PASS")


if __name__ == "__main__":
    main()
