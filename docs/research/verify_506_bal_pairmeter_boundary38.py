#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary38-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary38-506.md"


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
    v2_ac, wr_ac = v2_for_set(["AC"])
    v2_ca, wr_ca = v2_for_set(["CA"])
    v2_aacc, _ = v2_for_set(["AA", "CC"])
    v2_aa, _ = v2_for_set(["AA"])
    v2_cc, _ = v2_for_set(["CC"])
    return {
        "rho": rho,
        "R": R,
        "c_B": c_B,
        "ln8192": ln8192,
        "L": L,
        "p": p,
        "m": m,
        "v2_ac": v2_ac,
        "wr_ac": wr_ac,
        "v2_ca": v2_ca,
        "wr_ca": wr_ca,
        "v2_aacc": v2_aacc,
        "v2_aa": v2_aa,
        "v2_cc": v2_cc,
    }


def clumped(w: int, t: int) -> str:
    # BAL P=AC word: f_AA=f_CC=t, f_AC=f_CA=w-t
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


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


def check_A(C: dict, mutate: bool) -> None:
    name = "A constants/V2"
    rho = C["rho"]
    R = C["R"]
    if abs(rho - 3307 / 3136) > 1e-15:
        fail(name, "rho")
    if abs(R - 59 / 56) > 1e-15:
        fail(name, "R")
    if abs(C["v2_ac"] - rho * rho) > 1e-12:
        fail(name, f"v2_ac={C['v2_ac']}")
    if abs(C["v2_ca"] - rho * rho) > 1e-12:
        fail(name, f"v2_ca={C['v2_ca']}")
    if abs(C["v2_aa"] - rho * rho) > 1e-12:
        fail(name, "v2_aa")
    if abs(C["v2_cc"] - rho * rho) > 1e-12:
        fail(name, "v2_cc")
    # AC/CA worst-case r for singleton channels
    if C["wr_ac"] != ("A", "C"):
        fail(name, f"wr_ac={C['wr_ac']}")
    if C["wr_ca"] != ("C", "A"):
        fail(name, f"wr_ca={C['wr_ca']}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_B(C: dict, mutate: bool) -> None:
    name = "B witness-tightness"
    # Explicit BAL P=AC witness: A^{t+1} C^{t+1} (AC)^{w-t-1} with w=36,t=35
    w, t = 36, 35
    s = clumped(w, t)
    h = 2 * w
    m = 36
    if s != "A" * 36 + "C" * 36:
        fail(name, "witness word shape")
    if h != 72:
        fail(name, "h")
    cnt = pair_counts_word(s)
    if cnt != {"AA": 35, "CC": 35, "AC": 1, "CA": 1}:
        fail(name, f"counts {cnt}")
    # whole-class identities
    if cnt["AA"] != t or cnt["CC"] != t or cnt["AC"] != w - t or cnt["CA"] != w - t:
        fail(name, "BAL-PAC count identity")
    # window counts
    aacc_vals = [cnt_Q_window(s, m, st, {"AA", "CC"}) for st in range(h)]
    ac_vals = [cnt_Q_window(s, m, st, {"AC"}) for st in range(h)]
    ca_vals = [cnt_Q_window(s, m, st, {"CA"}) for st in range(h)]
    if set(aacc_vals) != {35}:
        fail(name, f"AACC not constant: {set(aacc_vals)}")
    if min(ac_vals) != 0 or max(ac_vals) != 1:
        fail(name, f"AC window range {min(ac_vals)} {max(ac_vals)}")
    if min(ca_vals) != 0 or max(ca_vals) != 1:
        fail(name, f"CA window range {min(ca_vals)} {max(ca_vals)}")
    # d range
    for st in range(h):
        d = cnt_Q_window(s, m, st, {"AC"}) - cnt_Q_window(s, m, st, {"CA"})
        x0 = 1 if s[st % h] == "A" else 0
        xm = 1 if s[(st + m) % h] == "A" else 0
        if d != x0 - xm:
            fail(name, "AC telescoping identity")
        if d not in (-1, 0, 1):
            fail(name, f"d out of range {d}")
        dc = cnt_Q_window(s, m, st, {"CA"}) - cnt_Q_window(s, m, st, {"AC"})
        y0 = 1 if s[st % h] == "C" else 0
        ym = 1 if s[(st + m) % h] == "C" else 0
        if dc != y0 - ym:
            fail(name, "CA telescoping identity")

    v_aacc = V_Q(s, m, {"AA", "CC"})
    v_ac = V_Q(s, m, {"AC"})
    v_ca = V_Q(s, m, {"CA"})
    if abs(v_aacc) > 1e-15:
        fail(name, f"V_AACC should be 0, got {v_aacc}")
    target = 1 / (4 * m * m)
    if abs(v_ac - target) > 1e-15:
        fail(name, f"V_AC {v_ac} != 1/(4m^2) {target}")
    if abs(v_ca - target) > 1e-15:
        fail(name, f"V_CA {v_ca} != 1/(4m^2) {target}")
    # Cauchy-Schwarz+|d| bound attained
    cs_bound = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
    if abs(cs_bound - target) > 1e-15:
        fail(name, f"CS bound {cs_bound} != target {target}")
    if abs(v_ac - cs_bound) > 1e-15:
        fail(name, "CS bound not attained for AC")
    if abs(v_ca - cs_bound) > 1e-15:
        fail(name, "CS bound not attained for CA")
    # the proposed V_{AA+CC}-only tightening is false
    v_aacc_only = v_aacc / 4
    if v_ac <= v_aacc_only + 1e-15:
        fail(name, "V_AACC-only bound should be false for AC")
    if v_ca <= v_aacc_only + 1e-15:
        fail(name, "V_AACC-only bound should be false for CA")
    # explicit margin
    if not (v_ac > 0 and v_aacc_only == 0.0):
        fail(name, "expected zero V_AACC-only bound")
    # also verify the full CS bound holds on a small scan
    for ww in range(2, 25):
        for tt in range(1, ww):
            ss = clumped(ww, tt)
            hh = 2 * ww
            for mm in range(2, min(hh, 40)):
                va = V_Q(ss, mm, {"AA", "CC"})
                vac = V_Q(ss, mm, {"AC"})
                vca = V_Q(ss, mm, {"CA"})
                bnd = (math.sqrt(va) / 2 + 1 / (2 * mm)) ** 2
                if vac > bnd + 1e-12:
                    fail(name, f"CS bound violated AC ww={ww} tt={tt} mm={mm}")
                if vca > bnd + 1e-12:
                    fail(name, f"CS bound violated CA ww={ww} tt={tt} mm={mm}")
                # also D_C / D identity form
                # E[d^2] <= 1
                # check d range
                for st in range(hh):
                    d = cnt_Q_window(ss, mm, st, {"AC"}) - cnt_Q_window(ss, mm, st, {"CA"})
                    if abs(d) > 1 + 1e-9:
                        fail(name, "d range")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_C(C: dict, mutate: bool) -> None:
    name = "C coefficient-consequence"
    rho = C["rho"]
    R = C["R"]
    c_B = C["c_B"]
    ln8192 = C["ln8192"]
    L = C["L"]
    m = C["m"]

    # boundary31/32 coefficients for singleton AC/CA (with crossing term)
    def D_D(h: int) -> float:
        return c_B * h**4 / (L * ln8192) - 9 * h**3 / (2 * m)

    def A_AC(h: int) -> float:
        return 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)

    def B_AC(h: int) -> float:
        return (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))

    # hypothetical V_{AA+CC}-only coefficients (would drop crossing term)
    def A_AC_vonly(h: int) -> float:
        return 27 * rho * rho * h**4 / (2 * m)

    def B_AC_vonly(h: int) -> float:
        return (R * R + 1) * h**2

    def t_star(h: int, A, B) -> int | None:
        D = D_D(h)
        if D <= 0:
            return None
        disc = B * B + 4 * A * D
        return math.ceil((B + math.sqrt(disc)) / (2 * D))

    # The crossing-term contribution is strictly positive
    for h in [10_000_000, 17_064_756, 5_000_000]:
        if A_AC(h) <= A_AC_vonly(h):
            fail(name, "A_AC should be larger")
        if B_AC(h) <= B_AC_vonly(h):
            fail(name, "B_AC should be larger")
        # the dropped term is exactly the 1/(4m^2) / d-crossing contribution
        diff_A = A_AC(h) - A_AC_vonly(h)
        expected = 9 * h**4 / (8 * m * m)
        if abs(diff_A - expected) / max(1.0, abs(expected)) > 1e-9:
            fail(name, f"A diff {diff_A} {expected}")
        diff_B = B_AC(h) - B_AC_vonly(h)
        expected_B = 9 * h**4 / (2 * m * math.sqrt(h * m))
        if abs(diff_B - expected_B) / max(1.0, abs(expected_B)) > 1e-9:
            fail(name, f"B diff {diff_B} {expected_B}")

    # The hypothetical tightened threshold would be numerically smaller (so the
    # obstruction matters) but is NOT justified by the V_{AA+CC}-only route.
    h = 10_000_000
    ts_actual = t_star(h, A_AC(h), B_AC(h))
    ts_vonly = t_star(h, A_AC_vonly(h), B_AC_vonly(h))
    if ts_actual != 3022:
        fail(name, f"actual t_star {ts_actual}")
    # AA route-D exact boundary from routeD-exact-boundary is 3008 at this scale
    # v-only gives the same coefficients as AA route-D (A_D and B_D).
    if ts_vonly != 3008:
        fail(name, f"vonly t_star {ts_vonly}")
    if not (ts_vonly < ts_actual):
        fail(name, "vonly should be smaller (shows obstruction matters)")

    # Witness certifies the obstruction is real (not vacuous): at (w,t,h,m)=(36,35,72,36)
    # V_AC = 1/(4m^2) while V_AACC-only gives 0.
    w, t, hh, mm = 36, 35, 72, 36
    s = clumped(w, t)
    v_ac = V_Q(s, mm, {"AC"})
    v_aacc = V_Q(s, mm, {"AA", "CC"})
    # actual V_AC contributes 3*rho^2/m + V_AC to Var bound
    # vonly would contribute 3*rho^2/m + V_AACC/4
    actual_var_term = 3 * rho * rho / mm + v_ac
    vonly_var_term = 3 * rho * rho / mm + v_aacc / 4
    if not (actual_var_term > vonly_var_term):
        fail(name, "actual var term should be larger")
    # the gap is exactly the crossing-term contribution 1/(4m^2)
    if abs((actual_var_term - vonly_var_term) - 1 / (4 * mm * mm)) > 1e-15:
        fail(name, "gap should be 1/(4m^2)")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_D(C: dict, mutate: bool) -> None:
    name = "D identity-decomposition"
    # Verify the exact AC/CA variance decomposition on sampled BAL P=AC words.
    for w in range(2, 30):
        for t in range(1, w):
            s = clumped(w, t)
            h = 2 * w
            for m in range(2, min(h, 35)):
                # AC decomposition
                f_ac = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] == "AC")
                f_aacc = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in {"AA", "CC"})
                mean_ac = f_ac / h
                mean_aacc = f_aacc / h
                # compute components
                v_ac = 0.0
                v_aacc = 0.0
                edd = 0.0
                ed2 = 0.0
                for st in range(h):
                    cnt_ac = cnt_Q_window(s, m, st, {"AC"})
                    cnt_ca = cnt_Q_window(s, m, st, {"CA"})
                    cnt_aacc = cnt_Q_window(s, m, st, {"AA", "CC"})
                    d = cnt_ac - cnt_ca
                    D = cnt_aacc / m - mean_aacc
                    v_ac += (cnt_ac / m - mean_ac) ** 2
                    v_aacc += D * D
                    edd += D * d
                    ed2 += d * d
                v_ac /= h
                v_aacc /= h
                edd /= h
                ed2 /= h
                # identity: V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)
                rhs = v_aacc / 4 - edd / (2 * m) + ed2 / (4 * m * m)
                if abs(v_ac - rhs) > 1e-12:
                    fail(name, f"AC identity fail w={w} t={t} m={m}: {v_ac} {rhs}")
                # CA decomposition
                v_ca = V_Q(s, m, {"CA"})
                eddc = 0.0
                ed2c = 0.0
                for st in range(h):
                    cnt_ac = cnt_Q_window(s, m, st, {"AC"})
                    cnt_ca = cnt_Q_window(s, m, st, {"CA"})
                    cnt_aacc = cnt_Q_window(s, m, st, {"AA", "CC"})
                    dc = cnt_ca - cnt_ac
                    D = cnt_aacc / m - mean_aacc
                    eddc += D * dc
                    ed2c += dc * dc
                eddc /= h
                ed2c /= h
                rhs_ca = v_aacc / 4 - eddc / (2 * m) + ed2c / (4 * m * m)
                if abs(v_ca - rhs_ca) > 1e-12:
                    fail(name, f"CA identity fail w={w} t={t} m={m}: {v_ca} {rhs_ca}")
                # CS bound follows
                cs = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
                if v_ac > cs + 1e-12 or v_ca > cs + 1e-12:
                    fail(name, "CS bound")

    # Witness decomposition components
    w, t, h, m = 36, 35, 72, 36
    s = clumped(w, t)
    # compute E[D*d] and E[d^2] for AC
    f_aacc = 2 * t
    mean_aacc = f_aacc / h
    edd = 0.0
    ed2 = 0.0
    for st in range(h):
        cnt_ac = cnt_Q_window(s, m, st, {"AC"})
        cnt_ca = cnt_Q_window(s, m, st, {"CA"})
        cnt_aacc = cnt_Q_window(s, m, st, {"AA", "CC"})
        d = cnt_ac - cnt_ca
        D = cnt_aacc / m - mean_aacc
        edd += D * d
        ed2 += d * d
    edd /= h
    ed2 /= h
    v_aacc = V_Q(s, m, {"AA", "CC"})
    if abs(v_aacc) > 1e-15:
        fail(name, "witness V_AACC")
    if abs(edd) > 1e-15:
        fail(name, f"witness E[D*d] should be 0, got {edd}")
    # d is +1 on 35 starts, -1 on 35 starts, 0 on 2 starts? Let's just check E[d^2].
    # for this word, d in {-1,0,1} and E[d^2] should be 1.
    if abs(ed2 - 1.0) > 1e-12:
        fail(name, f"witness E[d^2] should be 1, got {ed2}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_L(mutate: bool) -> None:
    name = "L links/no-closure"
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    with open(note_path, "r", encoding="utf-8") as f:
        text = f.read()
    required = [
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-pairmeter-boundary37-506.md",
        "bal-pairmeter-routeD-exact-boundary-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "No closure claim for milestone 2.",
        "fail-closed obstruction",
    ]
    for needle in required:
        if needle not in text:
            fail(name, f"missing: {needle}")
    # local links resolve
    import re

    links = re.findall(r"\[[^\]]+\]\(([^)#]+)", text)
    for link in links:
        if link.startswith("http") or link.startswith("#"):
            continue
        p = os.path.join(base, link)
        if not os.path.exists(p):
            fail(name, f"broken link: {link}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    C = constants()
    check_A(C, args.mutate)
    check_B(C, args.mutate)
    check_C(C, args.mutate)
    check_D(C, args.mutate)
    check_L(args.mutate)
    if args.mutate:
        raise SystemExit("mutate mode: expected a failure but all checks passed")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
