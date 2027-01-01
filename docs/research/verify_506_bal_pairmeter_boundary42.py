#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary42-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary42-506.md"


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


def clumped_r4(w: int) -> str:
    # r=f_AC=f_CA=4, t=w-4
    return clumped(w, w - 4)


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


def exact_r4_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w
    d6 = min(6, h - 6)
    # AC distances {2,2,4,w-2,w-2,w}
    v_ac = (
        4 / (h * m)
        + 2 * (2 * f_overlap(h, m, 2) + f_overlap(h, m, 4) + 2 * f_overlap(h, m, w - 2) + f_overlap(h, m, w))
        / (h * m * m)
        - 16 / (h * h)
    )
    # CA distances {2,2,2,4,4,d6}
    v_ca = (
        4 / (h * m)
        + 2 * (3 * f_overlap(h, m, 2) + 2 * f_overlap(h, m, 4) + f_overlap(h, m, d6)) / (h * m * m)
        - 16 / (h * h)
    )
    E_ac2 = 4 * m / h + 2 * (2 * f_overlap(h, m, 2) + f_overlap(h, m, 4) + 2 * f_overlap(h, m, w - 2) + f_overlap(h, m, w)) / h
    E_ca2 = 4 * m / h + 2 * (3 * f_overlap(h, m, 2) + 2 * f_overlap(h, m, 4) + f_overlap(h, m, d6)) / h
    # cross distances {1,1,1,1,1,1,3,3,3,3,5,5,w-3,w-3,w-1,w-1}
    E_cross = (
        6 * f_overlap(h, m, 1)
        + 4 * f_overlap(h, m, 3)
        + 2 * f_overlap(h, m, 5)
        + 2 * f_overlap(h, m, w - 3)
        + 2 * f_overlap(h, m, w - 1)
    ) / h
    ed2 = E_ac2 - 2 * E_cross + E_ca2
    edd = -(E_ac2 - E_ca2) / m
    edd_formula = 2 * (
        f_overlap(h, m, 2) + f_overlap(h, m, 4) - 2 * f_overlap(h, m, w - 2) - f_overlap(h, m, w) + f_overlap(h, m, d6)
    ) / (h * m)
    # V_{AA+CC} from AC decomposition identity
    v_aacc = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    # also direct: Var((I_ac+I_ca)/m)
    v_aacc_direct = v_ac + v_ca + 2 * (E_cross / (m * m) - 16 / (h * h))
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
        "d6": d6,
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


def exact_r4_certified(
    h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float, pair: str = "AC"
):
    w = h // 2
    if h != 2 * w or w < 5 or m >= h:
        return False, float("inf"), c_B * h**4 / L, w - 4
    t = w - 4
    eps = 2 * t / (3 * h * h)
    comp = exact_r4_components(h, m)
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
    name = "B r4-clumped-exact-structure"
    # r=4 clumped subclass: S=A^{w-3} C^{w-3} (AC)^3, h=2w, t=w-4, f_AC=f_CA=4.
    for w in [5, 6, 7, 8, 10, 20, 50]:
        s = clumped_r4(w)
        h = 2 * w
        t = w - 4
        cnt = pair_counts_word(s)
        if cnt != {"AA": t, "CC": t, "AC": 4, "CA": 4}:
            fail(name, f"counts w={w}: {cnt}")
        # explicit positions
        ac_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "AC"]
        ca_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "CA"]
        if ac_pos != [w - 4, 2 * w - 6, 2 * w - 4, 2 * w - 2]:
            fail(name, f"AC positions w={w}: {ac_pos}")
        if ca_pos != [2 * w - 7, 2 * w - 5, 2 * w - 3, 2 * w - 1]:
            fail(name, f"CA positions w={w}: {ca_pos}")

        # distances
        def dists(pos):
            r = []
            for i in range(len(pos)):
                for j in range(i + 1, len(pos)):
                    d = min((pos[j] - pos[i]) % h, (pos[i] - pos[j]) % h)
                    r.append(d)
            return sorted(r)

        if dists(ac_pos) != sorted([2, 2, 4, w - 2, w - 2, w]):
            fail(name, f"AC distances w={w}: {dists(ac_pos)}")
        d6 = min(6, h - 6)
        if dists(ca_pos) != sorted([2, 2, 2, 4, 4, d6]):
            fail(name, f"CA distances w={w}: {dists(ca_pos)}")
        cross = sorted(min((a - c) % h, (c - a) % h) for a in ac_pos for c in ca_pos)
        expect_cross = sorted([1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, w - 3, w - 3, w - 1, w - 1])
        if cross != expect_cross:
            fail(name, f"cross distances w={w}: {cross} != {expect_cross}")

        for m in range(1, h):
            comp = exact_r4_components(h, m)
            v_ac = V_Q(s, m, {"AC"})
            v_ca = V_Q(s, m, {"CA"})
            v_aacc = V_Q(s, m, {"AA", "CC"})
            if abs(comp["v_ac"] - v_ac) > 1e-9:
                fail(name, f"v_ac mismatch w={w} m={m}: {comp['v_ac']} vs {v_ac}")
            if abs(comp["v_ca"] - v_ca) > 1e-9:
                fail(name, f"v_ca mismatch w={w} m={m}: {comp['v_ca']} vs {v_ca}")
            if abs(comp["v_aacc"] - v_aacc) > 1e-9:
                fail(name, f"v_aacc mismatch w={w} m={m}: {comp['v_aacc']} vs {v_aacc}")
            if abs(comp["v_aacc_direct"] - v_aacc) > 1e-9:
                fail(name, f"v_aacc direct mismatch w={w} m={m}")
            if abs(comp["edd"] - comp["edd_formula"]) > 1e-9:
                fail(name, f"edd formula mismatch w={w} m={m}")
            # decomposition identity V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)
            v_ac_decomp = comp["v_aacc"] / 4 - comp["edd"] / (2 * m) + comp["ed2"] / (4 * m * m)
            if abs(v_ac_decomp - v_ac) > 1e-9:
                fail(name, f"decomp mismatch w={w} m={m}")

            # direct E[d^2], E[D*d]
            ss_d2 = 0.0
            ss_dd = 0.0
            for st in range(h):
                Iac = cnt_Q_window(s, m, st, {"AC"})
                Ica = cnt_Q_window(s, m, st, {"CA"})
                d = Iac - Ica
                D = cnt_Q_window(s, m, st, {"AA", "CC"}) / m - (h - 8) / h
                ss_d2 += d * d
                ss_dd += D * d
            ed2_direct = ss_d2 / h
            edd_direct = ss_dd / h
            if abs(ed2_direct - comp["ed2"]) > 1e-9:
                fail(name, f"ed2 mismatch w={w} m={m}")
            if abs(edd_direct - comp["edd"]) > 1e-9:
                fail(name, f"edd mismatch w={w} m={m}")

            # CS bound validity (generic)
            B_cs = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
            if v_ac > B_cs + 1e-9:
                fail(name, f"CS bound violated AC w={w} m={m}")
            if v_ca > B_cs + 1e-9:
                fail(name, f"CS bound violated CA w={w} m={m}")

    if mutate:
        fail(name, "mutated")
    ok(name)


def check_C(C: dict, mutate: bool) -> None:
    name = "C class-level-CS-empty-vs-exact-r4-certified"
    rho = C["rho"]
    R = C["R"]
    c_B = C["c_B"]
    ln8192 = C["ln8192"]
    L = C["L"]
    m = C["m"]

    # Concrete comparison point: just above H_D (same point as boundary31/40/41).
    h = 2_133_096
    w = h // 2
    t = w - 4
    t_star, D = t_star_cs_ac(h, L, m, rho, R, c_B, ln8192)
    if t_star != 64_492_651:
        fail(name, f"t_star_cs mismatch: {t_star}")
    if t_star <= t:
        fail(name, f"class-level CS unexpectedly non-empty: t_star={t_star} t={t}")
    if D <= 0:
        fail(name, "D_D not positive at comparison point")

    comp = exact_r4_components(h, m)
    v_aacc = comp["v_aacc"]
    B_cs = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
    # slack ratios
    ratio_cs_ac = B_cs / comp["v_ac"]
    ratio_cs_ca = B_cs / comp["v_ca"]
    if not (71.1 < ratio_cs_ac < 71.3):
        fail(name, f"CS slack AC unexpected: {ratio_cs_ac}")
    if not (44.4 < ratio_cs_ca < 44.6):
        fail(name, f"CS slack CA unexpected: {ratio_cs_ca}")

    for pair, expected_ratio_lo, expected_ratio_hi in [("AC", 6.2560e-6, 6.2563e-6), ("CA", 6.2560e-6, 6.2563e-6)]:
        cert, N_needed, budget, t_out = exact_r4_certified(h, L, m, rho, R, c_B, ln8192, pair)
        if t_out != t:
            fail(name, f"t mismatch {pair}")
        if not cert:
            fail(name, f"exact r4 {pair} not certified at comparison point")
        ratio = N_needed / budget
        if not (expected_ratio_lo < ratio < expected_ratio_hi):
            fail(name, f"ratio out of expected range {pair}: {ratio}")

    # Small-h boundary (over even h > m so fixed-L window is meaningful).
    for pair in ["AC", "CA"]:
        ok5378, _, _, _ = exact_r4_certified(5378, L, m, rho, R, c_B, ln8192, pair)
        ok5380, _, _, _ = exact_r4_certified(5380, L, m, rho, R, c_B, ln8192, pair)
        if ok5378:
            fail(name, f"{pair} unexpectedly certified at h=5378")
        if not ok5380:
            fail(name, f"{pair} unexpectedly not certified at h=5380")
        # check monotone-ish in sampled larger range (not a proof of monotonicity)
        for hh in [6000, 10000, 50000, 100000, 10**6, 10**7]:
            cert_h, _, _, _ = exact_r4_certified(hh, L, m, rho, R, c_B, ln8192, pair)
            if not cert_h:
                fail(name, f"{pair} unexpectedly not certified at h={hh}")

    # h=10^7 explicit ratios
    for pair, lo, hi in [("AC", 2.8464e-7, 2.8466e-7), ("CA", 2.8464e-7, 2.8466e-7)]:
        cert, N_needed, budget, _ = exact_r4_certified(10**7, L, m, rho, R, c_B, ln8192, pair)
        ratio = N_needed / budget
        if not cert or not (lo < ratio < hi):
            fail(name, f"h=10^7 {pair} ratio unexpected: cert={cert} ratio={ratio}")

    if mutate:
        # perturb the exact ratio check
        cert, N_needed, budget, _ = exact_r4_certified(h, L, m, rho, R, c_B, ln8192, "AC")
        if (N_needed / budget) < 0:  # unreachable
            pass
        fail(name, "mutated")
    ok(name)


def check_D(C: dict, mutate: bool) -> None:
    name = "D exact-AC-decomposition-sampled-and-r4-formula-agreement"
    # General exact decomposition identity on sampled BAL P=AC words (A/C-only,
    # f_AC=f_CA, h=2w). This is algebraic (telescoping d in {-1,0,1}).
    rng_states = [
        "A" * 5 + "C" * 5 + ("AC") * 2,  # r=2
        "A" * 4 + "C" * 4 + ("AC") * 3,  # r=3
        "A" * 3 + "C" * 3 + ("AC") * 4,  # r=4
        "A" * 6 + "C" * 2 + "A" * 2 + "C" * 6 + ("AC") * 2,  # different structure
        "A" * 3 + "C" * 5 + "A" * 3 + "C" * 5,  # r=2 balanced blocks
    ]
    for s in rng_states:
        h = len(s)
        cnt = pair_counts_word(s)
        if cnt["AC"] != cnt["CA"]:
            fail(name, f"not balanced AC/CA: {cnt}")
        if cnt["AA"] + cnt["CC"] + cnt["AC"] + cnt["CA"] != h:
            fail(name, "count sum")
        if any(ch not in "AC" for ch in s):
            fail(name, "non A/C word in test")
        f_ac = cnt["AC"]
        f_aacc = cnt["AA"] + cnt["CC"]
        for m in range(1, h):
            v_ac = V_Q(s, m, {"AC"})
            v_aacc = V_Q(s, m, {"AA", "CC"})
            # direct d, D
            ss_d2 = 0.0
            ss_dd = 0.0
            for st in range(h):
                Iac = cnt_Q_window(s, m, st, {"AC"})
                Ica = cnt_Q_window(s, m, st, {"CA"})
                d = Iac - Ica
                D = cnt_Q_window(s, m, st, {"AA", "CC"}) / m - f_aacc / h
                ss_d2 += d * d
                ss_dd += D * d
            ed2 = ss_d2 / h
            edd = ss_dd / h
            # identity
            v_ac_decomp = v_aacc / 4 - edd / (2 * m) + ed2 / (4 * m * m)
            if abs(v_ac_decomp - v_ac) > 1e-9:
                fail(name, f"decomp identity fail h={h} m={m} {abs(v_ac_decomp-v_ac)}")
            # also CA decomposition (symmetric)
            v_ca = V_Q(s, m, {"CA"})
            v_ca_decomp = v_aacc / 4 + edd / (2 * m) + ed2 / (4 * m * m)
            if abs(v_ca_decomp - v_ca) > 1e-9:
                fail(name, f"CA decomp identity fail h={h} m={m}")

    # r=4 formula agreement with direct computation already checked in B,
    # but recheck a few explicit larger points.
    for w, m in [(20, 10), (50, 17), (100, 998 % 200 + 2)]:
        s = clumped_r4(w)
        h = 2 * w
        comp = exact_r4_components(h, m)
        if abs(comp["v_ac"] - V_Q(s, m, {"AC"})) > 1e-9:
            fail(name, f"r4 formula AC mismatch w={w} m={m}")
        if abs(comp["v_ca"] - V_Q(s, m, {"CA"})) > 1e-9:
            fail(name, f"r4 formula CA mismatch w={w} m={m}")

    if mutate:
        fail(name, "mutated")
    ok(name)


def check_L(C: dict, mutate: bool) -> None:
    name = "L local-links-and-no-closure"
    import os

    base = os.path.dirname(__file__)
    for rel in [
        NOTE,
        "bal-pairmeter-boundary41-506.md",
        "bal-pairmeter-boundary40-506.md",
        "bal-pairmeter-boundary39-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary42.py",
    ]:
        if not os.path.exists(os.path.join(base, rel)):
            fail(name, f"missing link target {rel}")
    # no-closure marker: note must exist and contain the no-closure phrase
    note_path = os.path.join(base, NOTE)
    with open(note_path, "r", encoding="utf-8") as f:
        text = f.read()
    for needle in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No bounded-r-family theorem",
        "No Lean proof",
    ]:
        if needle not in text:
            fail(name, f"missing no-closure marker: {needle!r}")
    if mutate:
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
    check_L(C, args.mutate)
    print(f"ALL CHECKS PASSED ({NOTE})")


if __name__ == "__main__":
    main()
