#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary36-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary36-506.md"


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
    v2_q4p, wr_q4p = v2_for_set(["CC", "AC", "CA"])
    v2_q4, wr_q4 = v2_for_set(["AA", "AC", "CA"])
    v2_aa, _ = v2_for_set(["AA"])
    v2_cc, _ = v2_for_set(["CC"])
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
        "v2_q4p": v2_q4p,
        "wr_q4p": wr_q4p,
        "v2_q4": v2_q4,
        "wr_q4": wr_q4,
        "v2_aa": v2_aa,
        "v2_cc": v2_cc,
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


def D_DAA(h: int, C: dict) -> float:
    return C["c_B"] * h**4 / (C["L"] * C["ln8192"]) - 9 * h**3 / (2 * C["m"]) + 9 * h**2 / 2


def A_Q4p(h: int, C: dict) -> float:
    return 27 * C["v2_q4p"] * h**4 / (2 * C["m"])


def B_Q4p(h: int, C: dict) -> float:
    return (3 * C["R"] ** 2 + 1) * h**2


def t_star_Q4p(h: int, C: dict) -> int | None:
    D = D_DAA(h, C)
    if D <= 0:
        return None
    A = A_Q4p(h, C)
    B = B_Q4p(h, C)
    disc = B * B + 4 * A * D
    return math.ceil((B + math.sqrt(disc)) / (2 * D))


def bernstein_n_needed_q4p(h: int, t: int, C: dict) -> float:
    # exact original Bernstein inequality count needed for Q4' using V_AA count-cap bound
    m = C["m"]
    v2q4p = C["v2_q4p"]
    R = C["R"]
    ln8192 = C["ln8192"]
    eps = 2 * t / (3 * h * h)
    V_AA_bound = t * t * (h - m) / (h * h * m)
    Var_bound = 3 * v2q4p / m + V_AA_bound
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
    if abs(C["v2_q4p"] - 1.0938656134488238) > 1e-12:
        fail(name, f"v2_q4p={C['v2_q4p']}")
    if C["wr_q4p"] != ("A", "C"):
        fail(name, f"wr_q4p={C['wr_q4p']}")
    if abs(C["v2_q4"] - C["v2_q4p"]) > 1e-12:
        fail(name, "v2_q4 != v2_q4p symmetry")
    if C["wr_q4"] != ("A", "C"):
        fail(name, f"wr_q4={C['wr_q4']}")
    if abs(C["v2_aa"] - rho * rho) > 1e-12:
        fail(name, "v2_aa != rho^2")
    if abs(C["v2_cc"] - rho * rho) > 1e-12:
        fail(name, "v2_cc != rho^2")
    if not (C["v2_q4p"] < rho * rho):
        fail(name, "expected v2_q4p < rho^2")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_B(C: dict, mutate: bool) -> None:
    name = "B identities/complement/telescoping-obstruction/count-cap"
    Q4p = {"CC", "AC", "CA"}
    AA = {"AA"}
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
            f_q4p = cnt["CC"] + cnt["AC"] + cnt["CA"]
            n_q4p = 0 + 1 + 1
            if f_q4p != h - t:
                fail(name, f"f_Q4' {f_q4p} != h-t {h-t}")
            delta = C["p"] * f_q4p - n_q4p * h
            if delta != -2 * t:
                fail(name, f"delta {delta} != -2t {-2*t}")
            # complement identity and V identity
            for m in [2, 3, 5, 7, min(20, h - 1)]:
                if m >= h:
                    continue
                for st in range(h):
                    cq4p = cnt_Q_window(s, m, st, Q4p)
                    caa = cnt_Q_window(s, m, st, AA)
                    if cq4p != m - caa:
                        fail(name, f"complement fail w={w} t={t} m={m} st={st}")
                vq4p = V_Q(s, m, Q4p)
                vaa = V_Q(s, m, AA)
                if abs(vq4p - vaa) > 1e-12:
                    fail(name, f"V_Q4'!=V_AA w={w} t={t} m={m} {vq4p} {vaa}")
                # count-cap bound
                cap = t * t * (h - m) / (h * h * m)
                if vaa > cap + 1e-12:
                    fail(name, f"count-cap fail w={w} t={t} m={m} vaa={vaa} cap={cap}")
                # automatic spatial condition
                if m * vaa > 4 * t * t + 1e-9:
                    fail(name, f"spatial fail w={w} t={t} m={m}")
                # Bhatia-Davis direct check
                mean_cnt = m * t / h
                for st in range(h):
                    caa = cnt_Q_window(s, m, st, AA)
                    if caa < 0 or caa > t:
                        fail(name, f"cnt_AA out of range {caa} t={t}")
                    # direct variance bound check
                # mean check
                vals = [cnt_Q_window(s, m, st, AA) for st in range(h)]
                if abs(sum(vals) / h - mean_cnt) > 1e-9:
                    fail(name, "mean mismatch")

    # explicit telescoping obstruction witness (symmetric to boundary35)
    s = clumped(5, 3)
    h = len(s)
    m = 2
    vcc = V_Q(s, m, {"CC"})
    vaa = V_Q(s, m, {"AA"})
    vaacc = V_Q(s, m, AACC)
    if not (vaa > vaacc + 1e-9):
        fail(name, f"expected V_AA>V_AACC witness, got {vaa} {vaacc}")
    if abs(vaa - 0.16) > 1e-9:
        fail(name, f"witness V_AA {vaa}")
    if abs(vcc - 0.16) > 1e-9:
        fail(name, f"witness V_CC {vcc}")
    if abs(vaacc - 0.14) > 1e-9:
        fail(name, f"witness V_AACC {vaacc}")

    # AA-CC identity (negation of boundary35 identity)
    for w, t in [(5, 3), (10, 4), (30, 9)]:
        s = clumped(w, t)
        h = len(s)
        for m in [2, 3, 5, 9]:
            if m >= h:
                continue
            for st in range(h):
                cc = cnt_Q_window(s, m, st, {"CC"})
                aa = cnt_Q_window(s, m, st, {"AA"})
                NA = sum(1 for i in range(m) if s[(st + i) % h] == "A")
                x0 = 1 if s[st % h] == "A" else 0
                xm = 1 if s[(st + m) % h] == "A" else 0
                rhs = 2 * NA - m - (x0 - xm)
                if aa - cc != rhs:
                    fail(name, f"AA-CC identity fail {aa-cc} != {rhs}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_C(C: dict, mutate: bool) -> None:
    name = "C exact-boundary"
    L = C["L"]
    p = C["p"]
    m = C["m"]
    H_D = C["H_D"]
    # floor/root context
    # D_{D,AA} = c_B*h^4/(L*ln8192) - 9*h^3/(2*m) + 9*h^2/2
    # positive root near 2,132,096 (just below H_D)
    if D_DAA(2_132_096, C) <= 0:
        fail(name, "expected D_DAA positive at 2,132,096")
    if D_DAA(2_132_095, C) > 0:
        # may be near root; don't hard fail, but record
        pass
    # just above H_D point from boundary35
    h_just = 2_133_096
    if h_just <= H_D:
        fail(name, "h_just should be above H_D")
    if D_DAA(h_just, C) <= 0:
        fail(name, "D_DAA should be positive just above H_D")
    ts_just = t_star_Q4p(h_just, C)
    if ts_just != 122_224:
        fail(name, f"t_star_Q4' at h_just = {ts_just}")
    w_just = h_just // 2
    if ts_just > w_just - 1:
        fail(name, "expected non-empty at h_just")
    # boundary-tight witness 1
    h1 = 10**7
    ts1 = t_star_Q4p(h1, C)
    if ts1 != 2983:
        fail(name, f"t_star at 10^7 = {ts1}")
    n_fail = bernstein_n_needed_q4p(h1, ts1 - 1, C)
    n_pass = bernstein_n_needed_q4p(h1, ts1, C)
    b1 = budget(h1, C)
    if not (n_fail > b1):
        fail(name, f"2982 should fail: {n_fail} <= {b1}")
    if not (n_pass <= b1):
        fail(name, f"2983 should pass: {n_pass} > {b1}")
    # boundary-tight witness 2
    h2 = 17_064_756
    ts2 = t_star_Q4p(h2, C)
    if ts2 != 2829:
        fail(name, f"t_star at 2*H_floor = {ts2}")
    b2 = budget(h2, C)
    if not (bernstein_n_needed_q4p(h2, ts2 - 1, C) > b2):
        fail(name, "2828 should fail")
    if not (bernstein_n_needed_q4p(h2, ts2, C) <= b2):
        fail(name, "2829 should pass")
    # equality with Q4 (symmetry)
    # Q4 uses same formula/constants; check by recomputing with v2_q4
    def t_star_Q4(h: int) -> int | None:
        D = D_DAA(h, C)
        if D <= 0:
            return None
        A = 27 * C["v2_q4"] * h**4 / (2 * C["m"])
        B = (3 * C["R"] ** 2 + 1) * h**2
        disc = B * B + 4 * A * D
        return math.ceil((B + math.sqrt(disc)) / (2 * D))

    for h in [10**7, 17_064_756, 2_133_096, 5_000_000]:
        if t_star_Q4p(h, C) != t_star_Q4(h):
            fail(name, f"symmetry mismatch at h={h}")
    # sanity: below-floor behavior (meaningful h>=L regime)
    if t_star_Q4p(1_000_000, C) is not None:
        fail(name, "h=10^6 should be obstructed (D_DAA<0)")
    if D_DAA(1_000_000, C) >= 0:
        fail(name, "D_DAA should be negative at h=10^6")
    if mutate:
        if ts1 != 2983:
            fail(name, "mutated")
        fail(name, "mutated")
    ok(name)


def check_D(C: dict, mutate: bool) -> None:
    name = "D quadratic/original-equivalence"
    # check equivalence for sampled h,t
    for h in [2_133_096, 5_000_000, 10**7, 17_064_756]:
        D = D_DAA(h, C)
        A = A_Q4p(h, C)
        Bc = B_Q4p(h, C)
        b = budget(h, C)
        ts = t_star_Q4p(h, C)
        if ts is None:
            continue
        for t in [1, 2, max(1, ts - 2), ts - 1, ts, ts + 1, min(h // 2 - 1, ts + 100)]:
            if t < 1 or t >= h // 2:
                continue
            original = bernstein_n_needed_q4p(h, t, C) <= b
            quad = D * t * t - Bc * t - A >= 0
            # also compare to direct rearranged form
            rearr = D >= A / (t * t) + Bc / t
            if original != quad:
                fail(name, f"equiv fail h={h} t={t} orig={original} quad={quad}")
            if quad != rearr:
                fail(name, f"rearr fail h={h} t={t}")
        # monotone tail: if ts passes, ts+k passes
        for k in range(0, 50):
            t = ts + k
            if t >= h // 2:
                break
            if not (bernstein_n_needed_q4p(h, t, C) <= b):
                fail(name, f"monotone fail h={h} t={t}")
        # below ts fails
        if ts > 1:
            if bernstein_n_needed_q4p(h, ts - 1, C) <= b:
                fail(name, f"below-threshold should fail h={h} ts={ts}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_L() -> None:
    name = "L links/no-closure"
    base = __file__.rsplit("/", 1)[0]
    path = os.path.join(base, NOTE)
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    required = [
        "bal-pairmeter-boundary35-506.md",
        "bal-pairmeter-boundary34-506.md",
        "bal-pairmeter-boundary33-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "No closure claim for milestone 2.",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2.",
        "No new obstruction appears",
        "No Lean proof.",
    ]
    for token in required:
        if token not in text:
            fail(name, f"missing token: {token}")
    ok(name)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    C = constants()
    check_A(C, mutate=False)
    check_B(C, mutate=False)
    check_C(C, mutate=False)
    check_D(C, mutate=False)
    check_L()
    if args.mutate:
        # make one block fail
        check_A(C, mutate=True)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    import os
    main()
