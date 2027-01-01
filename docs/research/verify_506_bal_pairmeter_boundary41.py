#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary41-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary41-506.md"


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
    }


def clumped(w: int, t: int) -> str:
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def clumped_r3(w: int) -> str:
    # r=f_AC=f_CA=3, t=w-3
    return clumped(w, w - 3)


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


def f_overlap(h: int, m: int, d: int) -> int:
    d = min(d % h, (-d) % h)
    return max(0, m - d) + max(0, m - (h - d))


def V_pair(h: int, m: int, d: int) -> float:
    # variance of (I_p + I_q)/m for two cyclic indicators at distance d
    return 2 / (h * m) + 2 * f_overlap(h, m, d) / (h * m * m) - 4 / (h * h)


def exact_r3_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w
    # AC distances 2, w-1, w-1; CA distances 2,2,4
    v_ac = 3 / (h * m) + 2 * (f_overlap(h, m, 2) + 2 * f_overlap(h, m, w - 1)) / (h * m * m) - 9 / (h * h)
    v_ca = 3 / (h * m) + 2 * (2 * f_overlap(h, m, 2) + f_overlap(h, m, 4)) / (h * m * m) - 9 / (h * h)
    E_ac2 = 3 * m / h + 2 * (f_overlap(h, m, 2) + 2 * f_overlap(h, m, w - 1)) / h
    E_ca2 = 3 * m / h + 2 * (2 * f_overlap(h, m, 2) + f_overlap(h, m, 4)) / h
    # cross distances 1,1,1,1,3,3,w-2,w-2,w
    E_cross = (
        4 * f_overlap(h, m, 1)
        + 2 * f_overlap(h, m, 3)
        + 2 * f_overlap(h, m, w - 2)
        + f_overlap(h, m, w)
    ) / h
    ed2 = E_ac2 - 2 * E_cross + E_ca2
    edd = -(E_ac2 - E_ca2) / m
    edd_formula = -2 * (2 * f_overlap(h, m, w - 1) - f_overlap(h, m, 2) - f_overlap(h, m, 4)) / (h * m)
    # V_{AA+CC} from AC decomposition identity
    v_aacc = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    # also direct: Var((I_ac+I_ca)/m)
    v_aacc_direct = v_ac + v_ca + 2 * (E_cross / (m * m) - 9 / (h * h))
    return {
        "v_ac": v_ac,
        "v_ca": v_ca,
        "v_aacc": v_aacc,
        "v_aacc_direct": v_aacc_direct,
        "edd": edd,
        "edd_formula": edd_formula,
        "ed2": ed2,
        "E_cross": E_cross,
        "E_ac2": E_ac2,
        "E_ca2": E_ca2,
    }


def D_D(h: int, L: int, m: int, c_B: float, ln8192: float) -> float:
    return c_B * h**4 / (L * ln8192) - 9 * h**3 / (2 * m)


def t_star_cs_ac(h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float):
    # Class-level boundary31/32 CS t_star (uses generic V_{AA+CC} <= t/(h*m)).
    D = D_D(h, L, m, c_B, ln8192)
    if D <= 0:
        return None, D
    A = 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)
    B = (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))
    disc = B * B + 4 * A * D
    return math.ceil((B + math.sqrt(disc)) / (2 * D)), D


def exact_r3_certified(
    h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float, pair: str = "AC"
):
    w = h // 2
    if h != 2 * w or w < 4 or m >= h:
        return False, float("inf"), c_B * h**4 / L, w - 3
    t = w - 3
    eps = 2 * t / (3 * h * h)
    comp = exact_r3_components(h, m)
    v_pair = comp["v_ac"] if pair == "AC" else comp["v_ca"]
    var_exact = 3 * rho * rho / m + v_pair
    Bcoef = R * R + 1
    N_needed = ln8192 * (2 * var_exact / (eps * eps) + 2 * Bcoef / (3 * eps))
    budget = c_B * h**4 / L
    return N_needed <= budget, N_needed, budget, t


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
    if C["wr_ac"] != ("A", "C"):
        fail(name, f"wr_ac={C['wr_ac']}")
    if C["wr_ca"] != ("C", "A"):
        fail(name, f"wr_ca={C['wr_ca']}")
    if mutate:
        fail(name, "mutated")
    ok(name)

def check_B(C: dict, mutate: bool) -> None:
    name = "B r3-clumped-exact-structure"
    # r=3 clumped subclass: S=A^{w-2} C^{w-2} (AC)^2, h=2w, t=w-3, f_AC=f_CA=3.
    for w in [4, 5, 6, 8, 10, 20, 50]:
        s = clumped_r3(w)
        h = 2 * w
        t = w - 3
        cnt = pair_counts_word(s)
        if cnt != {"AA": t, "CC": t, "AC": 3, "CA": 3}:
            fail(name, f"counts w={w}: {cnt}")
        # explicit positions
        ac_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "AC"]
        ca_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "CA"]
        if ac_pos != [w - 3, 2 * w - 4, 2 * w - 2]:
            fail(name, f"AC positions w={w}: {ac_pos}")
        if ca_pos != [2 * w - 5, 2 * w - 3, 2 * w - 1]:
            fail(name, f"CA positions w={w}: {ca_pos}")

        # distances
        def dists(pos):
            r = []
            for i in range(len(pos)):
                for j in range(i + 1, len(pos)):
                    d = min((pos[j] - pos[i]) % h, (pos[i] - pos[j]) % h)
                    r.append(d)
            return sorted(r)

        if dists(ac_pos) != sorted([2, w - 1, w - 1]):
            fail(name, f"AC distances w={w}: {dists(ac_pos)}")
        if dists(ca_pos) != sorted([2, 2, 4]):
            fail(name, f"CA distances w={w}: {dists(ca_pos)}")
        cross = sorted(min((a - c) % h, (c - a) % h) for a in ac_pos for c in ca_pos)
        expect_cross = sorted([1, 1, 1, 1, 3, 3, w - 2, w - 2, w])
        if cross != expect_cross:
            fail(name, f"cross distances w={w}: {cross} != {expect_cross}")

        for m in range(1, h):
            comp = exact_r3_components(h, m)
            v_ac = V_Q(s, m, {"AC"})
            v_ca = V_Q(s, m, {"CA"})
            v_aacc = V_Q(s, m, {"AA", "CC"})
            if abs(v_ac - comp["v_ac"]) > 1e-10:
                fail(name, f"v_ac w={w} m={m}: {v_ac} {comp['v_ac']}")
            if abs(v_ca - comp["v_ca"]) > 1e-10:
                fail(name, f"v_ca w={w} m={m}: {v_ca} {comp['v_ca']}")
            if abs(v_aacc - comp["v_aacc"]) > 1e-10:
                fail(name, f"v_aacc decomp w={w} m={m}: {v_aacc} {comp['v_aacc']}")
            if abs(v_aacc - comp["v_aacc_direct"]) > 1e-10:
                fail(name, f"v_aacc direct w={w} m={m}: {v_aacc} {comp['v_aacc_direct']}")
            if abs(comp["edd"] - comp["edd_formula"]) > 1e-12:
                fail(name, f"edd formula w={w} m={m}")

            # E[d^2], E[D*d] explicit formulas from window indicators
            # compute d and D moments directly
            hloc = h
            ed2_num = 0.0
            edd_num = 0.0
            f_aacc = 2 * t
            for st in range(hloc):
                I_ac = cnt_Q_window(s, m, st, {"AC"})
                I_ca = cnt_Q_window(s, m, st, {"CA"})
                dval = I_ac - I_ca
                Dval = cnt_Q_window(s, m, st, {"AA", "CC"}) / m - f_aacc / hloc
                ed2_num += dval * dval
                edd_num += Dval * dval
            ed2_num /= hloc
            edd_num /= hloc
            if abs(ed2_num - comp["ed2"]) > 1e-9:
                fail(name, f"ed2 w={w} m={m}: {ed2_num} {comp['ed2']}")
            if abs(edd_num - comp["edd"]) > 1e-9:
                fail(name, f"edd w={w} m={m}: {edd_num} {comp['edd']}")

            # decomposition identity
            v_ac_decomp = comp["v_aacc"] / 4 - comp["edd"] / (2 * m) + comp["ed2"] / (4 * m * m)
            if abs(v_ac_decomp - v_ac) > 1e-10:
                fail(name, f"decomp identity w={w} m={m}: {v_ac_decomp} {v_ac}")

            # CS bound validity (telescoping: |d|<=1 for all A/C-only words)
            B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
            if v_ac > B_cs + 1e-10:
                fail(name, f"CS violated AC w={w} m={m}: {v_ac} > {B_cs}")
            if v_ca > B_cs + 1e-10:
                fail(name, f"CS violated CA w={w} m={m}: {v_ca} > {B_cs}")

    if mutate:
        # break the AC distance claim
        w = 8
        s = clumped_r3(w)
        h = 2 * w
        ac_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "AC"]
        if ac_pos == [w - 3, 2 * w - 4, 2 * w - 2]:
            fail(name, "mutated")
    ok(name)

def check_C(C: dict, mutate: bool) -> None:
    name = "C class-level-empty-vs-exact-certified"
    rho = C["rho"]
    R = C["R"]
    c_B = C["c_B"]
    ln8192 = C["ln8192"]
    L = C["L"]
    m = C["m"]

    h = 2_133_096
    t_star, D = t_star_cs_ac(h, L, m, rho, R, c_B, ln8192)
    if t_star != 64_492_651:
        fail(name, f"t_star={t_star}")
    if D <= 0:
        fail(name, f"D={D}")
    w = h // 2
    t = w - 3
    if t != 1_066_545:
        fail(name, f"t={t}")
    if t_star <= t:
        fail(name, "class-level CS should be empty at this point")

    ok_ac, N_ac, budget, t2 = exact_r3_certified(h, L, m, rho, R, c_B, ln8192, "AC")
    ok_ca, N_ca, budget2, t3 = exact_r3_certified(h, L, m, rho, R, c_B, ln8192, "CA")
    if t2 != t or t3 != t or abs(budget - budget2) > 1e-6:
        fail(name, "basic mismatch")
    if not ok_ac or not ok_ca:
        fail(name, f"not certified: ac={ok_ac} ca={ok_ca}")
    ratio_ac = N_ac / budget
    ratio_ca = N_ca / budget
    # explicit ratios from note
    if abs(ratio_ac - 6.256102295416534e-06) > 1e-18:
        fail(name, f"ratio_ac={ratio_ac!r}")
    if abs(ratio_ca - 6.2561058012707315e-06) > 1e-18:
        fail(name, f"ratio_ca={ratio_ca!r}")

    comp = exact_r3_components(h, m)
    v_aacc = comp["v_aacc"]
    # CS bound uses telescoping |d|<=1 (not r)
    B_cs = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
    slack_ac = B_cs / comp["v_ac"]
    slack_ca = B_cs / comp["v_ca"]
    if abs(slack_ac - 131.93037066675296) > 1e-9:
        fail(name, f"slack_ac={slack_ac!r}")
    if abs(slack_ca - 73.33912633044494) > 1e-9:
        fail(name, f"slack_ca={slack_ca!r}")

    # small-h boundary over h>m
    ok_5376_ac, _, _, _ = exact_r3_certified(5376, L, m, rho, R, c_B, ln8192, "AC")
    ok_5378_ac, _, _, _ = exact_r3_certified(5378, L, m, rho, R, c_B, ln8192, "AC")
    ok_5376_ca, _, _, _ = exact_r3_certified(5376, L, m, rho, R, c_B, ln8192, "CA")
    ok_5378_ca, _, _, _ = exact_r3_certified(5378, L, m, rho, R, c_B, ln8192, "CA")
    if ok_5376_ac or (not ok_5378_ac):
        fail(name, f"AC small-h boundary wrong: {ok_5376_ac} {ok_5378_ac}")
    if ok_5376_ca or (not ok_5378_ca):
        fail(name, f"CA small-h boundary wrong: {ok_5376_ca} {ok_5378_ca}")

    # sampled larger h
    for hh in [6000, 10000, 50000, 100000, 10**6, 10**7]:
        ok_a, _, _, _ = exact_r3_certified(hh, L, m, rho, R, c_B, ln8192, "AC")
        ok_c, _, _, _ = exact_r3_certified(hh, L, m, rho, R, c_B, ln8192, "CA")
        if not ok_a or not ok_c:
            fail(name, f"sampled h={hh} not certified: ac={ok_a} ca={ok_c}")

    # h=10^7 ratios
    ok_a7, Na7, B7, _ = exact_r3_certified(10**7, L, m, rho, R, c_B, ln8192, "AC")
    ok_c7, Nc7, _, _ = exact_r3_certified(10**7, L, m, rho, R, c_B, ln8192, "CA")
    if not ok_a7 or not ok_c7:
        fail(name, "10^7 not certified")
    if Na7 / B7 > 3e-7 or Nc7 / B7 > 3e-7:
        fail(name, f"10^7 ratios too large: {Na7/B7} {Nc7/B7}")

    if mutate:
        ok_bad, _, _, _ = exact_r3_certified(5378, L, m, rho, R, c_B, ln8192, "AC")
        if not ok_bad:
            fail(name, "mutated")
    ok(name)

def check_D(C: dict, mutate: bool) -> None:
    name = "D decomposition-identity-sampled"
    L = C["L"]
    m = C["m"]

    # exact AC decomposition identity on sampled BAL P=AC words
    # (generic identity, not only r=3)
    def decomp_check(s: str, mloc: int) -> None:
        h = len(s)
        f_aacc = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in {"AA", "CC"})
        v_ac = V_Q(s, mloc, {"AC"})
        v_aacc = V_Q(s, mloc, {"AA", "CC"})
        # compute E[d^2], E[D*d] directly
        ed2 = 0.0
        edd = 0.0
        for st in range(h):
            I_ac = cnt_Q_window(s, mloc, st, {"AC"})
            I_ca = cnt_Q_window(s, mloc, st, {"CA"})
            dval = I_ac - I_ca
            Dval = cnt_Q_window(s, mloc, st, {"AA", "CC"}) / mloc - f_aacc / h
            ed2 += dval * dval
            edd += Dval * dval
        ed2 /= h
        edd /= h
        rhs = v_aacc / 4 - edd / (2 * mloc) + ed2 / (4 * mloc * mloc)
        if abs(v_ac - rhs) > 1e-10:
            fail(name, f"identity mismatch h={h} m={mloc}: {v_ac} {rhs}")

    # r=3 instances and other sampled BAL P=AC words
    for w in [4, 5, 6, 9, 15]:
        s = clumped_r3(w)
        h = 2 * w
        for mm in [1, 2, 3, max(1, h // 3), h - 1]:
            if mm < h:
                decomp_check(s, mm)

    # other BAL P=AC clumped words (different r)
    samples = [
        clumped(10, 1),   # r=9
        clumped(10, 5),   # r=5
        clumped(10, 8),   # r=2
        clumped(10, 9),   # r=1
        clumped(12, 4),   # r=8? no, w=12,t=4 => r=8
        clumped(12, 9),   # r=3
    ]
    for s in samples:
        h = len(s)
        for mm in [1, 2, 5, h // 2, h - 1]:
            if mm < h:
                decomp_check(s, mm)

    # also a small non-clumped BAL P=AC periodic-like word
    s2 = "AACC" * 3  # length 12
    for mm in [1, 2, 5, 7, 11]:
        decomp_check(s2, mm)

    # r=3 formula agreement with direct computation already done in B,
    # but include one explicit cross-check here.
    w = 20
    s = clumped_r3(w)
    h = 2 * w
    for mm in [7, 19, 39]:
        comp = exact_r3_components(h, mm)
        if abs(V_Q(s, mm, {"AC"}) - comp["v_ac"]) > 1e-10:
            fail(name, "r=3 formula mismatch")
        if abs(V_Q(s, mm, {"CA"}) - comp["v_ca"]) > 1e-10:
            fail(name, "r=3 CA formula mismatch")

    if mutate:
        s = clumped_r3(10)
        if abs(V_Q(s, 3, {"AC"}) - exact_r3_components(20, 3)["v_ac"]) > 1e-10:
            fail(name, "mutated")
    ok(name)

def check_L(mutate: bool) -> None:
    name = "L local-links-and-no-closure"
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(here, NOTE)
    text = open(note_path, "r", encoding="utf-8").read()
    for needle in [
        "bal-pairmeter-boundary40-506.md",
        "bal-pairmeter-boundary39-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary41.py",
        "No closure claim for milestone 2.",
        "not a closure of BAL and not a bounded-r-family theorem",
        "No whole-BAL-class replacement",
        "No bounded-r-family theorem",
    ]:
        if needle not in text:
            fail(name, f"missing: {needle}")
    if mutate:
        if "No closure claim for milestone 2." in text:
            fail(name, "mutated")
    ok(name)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    C = constants()
    check_A(C, args.mutate)
    check_B(C, args.mutate)
    check_C(C, args.mutate)
    check_D(C, args.mutate)
    check_L(args.mutate)
    print("all checks passed")


if __name__ == "__main__":
    main()
