#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary39-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary39-506.md"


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


def clumped_max(w: int) -> str:
    # maximal-clump BAL P=AC: A^w C^w, t=w-1, f_AC=f_CA=1
    return "A" * w + "C" * w


def clumped(w: int, t: int) -> str:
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


def exact_components_maxclump(w: int, m: int) -> dict:
    # For S=A^w C^w, h=2w. AC transition only at w-1, CA only at 2w-1.
    h = 2 * w
    # cnt_AC(s,m) indicator
    vals_ac = []
    vals_ca = []
    vals_aacc = []
    vals_d = []
    vals_D = []
    f_aacc = 2 * (w - 1)
    mean_aacc = f_aacc / h
    for st in range(h):
        i_ac = 1 if (w - 1 - st) % h < m else 0
        i_ca = 1 if (2 * w - 1 - st) % h < m else 0
        vals_ac.append(i_ac)
        vals_ca.append(i_ca)
        vals_aacc.append(m - i_ac - i_ca)
        vals_d.append(i_ac - i_ca)
        vals_D.append((m - i_ac - i_ca) / m - mean_aacc)
    def avg(x):
        return sum(x) / len(x)
    v_ac = avg([(x / m - 1 / h) ** 2 for x in vals_ac])
    v_ca = avg([(x / m - 1 / h) ** 2 for x in vals_ca])
    v_aacc = avg([x * x for x in vals_D])
    edd = avg([D * d for D, d in zip(vals_D, vals_d)])
    ed2 = avg([d * d for d in vals_d])
    return {
        "v_ac": v_ac,
        "v_ca": v_ca,
        "v_aacc": v_aacc,
        "edd": edd,
        "ed2": ed2,
        "mean_ac": avg(vals_ac) / m,
    }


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
    name = "B maximal-clump-exact-structure"
    # Maximal-clump BAL P=AC: S=A^w C^w, unique up to rotation for f_AC=f_CA=1.
    for w in [2, 5, 10, 36, 50]:
        s = clumped_max(w)
        h = 2 * w
        t = w - 1
        cnt = pair_counts_word(s)
        if cnt != {"AA": t, "CC": t, "AC": 1, "CA": 1}:
            fail(name, f"maxclump counts w={w}: {cnt}")
        # uniqueness among BAL P=AC clumped family representatives: only t=w-1 gives f_AC=1
        for tt in range(1, w):
            cnt2 = pair_counts_word(clumped(w, tt))
            expect = {"AA": tt, "CC": tt, "AC": w - tt, "CA": w - tt}
            if cnt2 != expect:
                fail(name, f"clumped counts w={w} t={tt}")
            if (w - tt == 1) != (tt == w - 1):
                fail(name, "equivalence")

        for m in range(1, h):
            # exact indicator structure
            comp = exact_components_maxclump(w, m)
            v_ac = V_Q(s, m, {"AC"})
            v_ca = V_Q(s, m, {"CA"})
            v_aacc = V_Q(s, m, {"AA", "CC"})
            if abs(v_ac - comp["v_ac"]) > 1e-12:
                fail(name, f"v_ac mismatch w={w} m={m}")
            if abs(v_ca - comp["v_ca"]) > 1e-12:
                fail(name, f"v_ca mismatch w={w} m={m}")
            if abs(v_aacc - comp["v_aacc"]) > 1e-12:
                fail(name, f"v_aacc mismatch w={w} m={m}")

            # closed forms
            v_ac_formula = (h - m) / (h * h * m)
            v_aacc_formula = 1 / (w * m) + 2 * max(0, m - w) / (w * m * m) - 1 / (w * w)
            if abs(v_ac - v_ac_formula) > 1e-12:
                fail(name, f"v_ac formula w={w} m={m}: {v_ac} {v_ac_formula}")
            if abs(v_aacc - v_aacc_formula) > 1e-12:
                fail(name, f"v_aacc formula w={w} m={m}: {v_aacc} {v_aacc_formula}")

            # d range and exact decomposition
            for st in range(h):
                d = cnt_Q_window(s, m, st, {"AC"}) - cnt_Q_window(s, m, st, {"CA"})
                if d not in (-1, 0, 1):
                    fail(name, f"d range w={w} m={m} st={st} d={d}")
            # decomposition V_AC = V_AACC/4 - E[D*d]/(2m) + E[d^2]/(4m^2)
            rhs = v_aacc / 4 - comp["edd"] / (2 * m) + comp["ed2"] / (4 * m * m)
            if abs(v_ac - rhs) > 1e-12:
                fail(name, f"decomp w={w} m={m}: {v_ac} {rhs}")

            # CS bound holds
            cs = (math.sqrt(max(0, v_aacc)) / 2 + 1 / (2 * m)) ** 2
            if v_ac > cs + 1e-12:
                fail(name, f"CS violated w={w} m={m}")
            if v_ca > cs + 1e-12:
                fail(name, f"CS violated CA w={w} m={m}")
            # V_AACC-only bound can be false (boundary38 witness point)
            vonly = v_aacc / 4

    # boundary38 witness point: A^36 C^36, w=36,m=36
    w, m = 36, 36
    s = clumped_max(w)
    h = 72
    v_ac = V_Q(s, m, {"AC"})
    v_aacc = V_Q(s, m, {"AA", "CC"})
    if abs(v_aacc) > 1e-12:
        fail(name, "witness V_AACC not zero")
    if abs(v_ac - 1 / (4 * m * m)) > 1e-12:
        fail(name, "witness V_AC")
    if v_ac <= v_aacc / 4 + 1e-15:
        fail(name, "witness V_AACC-only should be false")

    # slackness: at (h=2133096,m=998) maximal clump, CS is 567x larger
    w2 = 1066548
    h2 = 2 * w2
    m2 = 998
    v_ac2 = (h2 - m2) / (h2 * h2 * m2)
    v_aacc2 = 1 / (w2 * m2) + 2 * max(0, m2 - w2) / (w2 * m2 * m2) - 1 / (w2 * w2)
    cs2 = (math.sqrt(max(0, v_aacc2)) / 2 + 1 / (2 * m2)) ** 2
    ratio = cs2 / v_ac2
    if ratio < 500 or ratio > 700:
        fail(name, f"slack ratio {ratio}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def D_D(h: int, L: int, m: int, c_B: float, ln8192: float) -> float:
    return c_B * h**4 / (L * ln8192) - 9 * h**3 / (2 * m)


def t_star_cs_ac(h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float):
    D = D_D(h, L, m, c_B, ln8192)
    if D <= 0:
        return None, D
    A = 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)
    B = (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))
    disc = B * B + 4 * A * D
    return math.ceil((B + math.sqrt(disc)) / (2 * D)), D


def exact_maxclump_certified(h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float):
    w = h // 2
    t = w - 1
    if t < 1 or h != 2 * w:
        return False, float("inf"), c_B * h**4 / L, t
    eps = 2 * t / (3 * h * h)
    var_exact = 3 * rho * rho / m + (h - m) / (h * h * m)
    B = R * R + 1
    N_needed = ln8192 * (2 * var_exact / (eps * eps) + 2 * B / (3 * eps))
    budget = c_B * h**4 / L
    return N_needed <= budget, N_needed, budget, t


def check_C(C: dict, mutate: bool) -> None:
    name = "C exact-vs-CS-boundary"
    rho, R, c_B, ln8192 = C["rho"], C["R"], C["c_B"], C["ln8192"]
    L, m = C["L"], C["m"]

    # Key comparison: just above H_D, CS is empty but exact maxclump is certified.
    h = 2_133_096
    ts_cs, D = t_star_cs_ac(h, L, m, rho, R, c_B, ln8192)
    if D <= 0:
        fail(name, "D_D should be positive at 2,133,096")
    if ts_cs != 64_492_651:
        fail(name, f"t_star_cs {ts_cs}")
    w = h // 2
    if ts_cs <= w - 1:
        fail(name, "CS should be empty here")
    cert, N_needed, budget, t = exact_maxclump_certified(h, L, m, rho, R, c_B, ln8192)
    if t != w - 1 or t != 1_066_547:
        fail(name, f"t {t}")
    if not cert:
        fail(name, "exact should certify maxclump")
    ratio = N_needed / budget
    if ratio > 1e-4:
        fail(name, f"ratio too large {ratio}")

    # At h=10^7 CS is non-empty but much looser than needed for maxclump;
    # exact also certifies with huge margin.
    h = 10_000_000
    ts_cs2, D2 = t_star_cs_ac(h, L, m, rho, R, c_B, ln8192)
    if ts_cs2 != 3022:
        fail(name, f"t_star_cs at 10^7 {ts_cs2}")
    cert2, N2, b2, t2 = exact_maxclump_certified(h, L, m, rho, R, c_B, ln8192)
    if not cert2 or t2 != 4_999_999:
        fail(name, "maxclump at 10^7")
    if N2 / b2 > 1e-5:
        fail(name, "ratio at 10^7")

    # The CS bound is slack on the maximal-clump subclass because V_AC exact is
    # much smaller than the CS bound at these scales.
    h = 2_133_096
    w = h // 2
    v_ac_exact = (h - m) / (h * h * m)
    v_aacc = 1 / (w * m) + 2 * max(0, m - w) / (w * m * m) - 1 / (w * w)
    cs_bound = (math.sqrt(max(0, v_aacc)) / 2 + 1 / (2 * m)) ** 2
    if not (cs_bound > 500 * v_ac_exact):
        fail(name, f"CS not slack enough: {cs_bound/v_ac_exact}")

    # Exact maximal-clump boundary over h for L=1000 (smallest certified even h).
    # Brute-force local search around threshold.
    threshold = None
    for hh in range(5300, 5500, 2):
        cert_h, _, _, _ = exact_maxclump_certified(hh, L, m, rho, R, c_B, ln8192)
        if cert_h:
            threshold = hh
            break
    if threshold != 5374:
        fail(name, f"threshold {threshold}")
    cert_below, N_below, b_below, _ = exact_maxclump_certified(5372, L, m, rho, R, c_B, ln8192)
    cert_at, N_at, b_at, _ = exact_maxclump_certified(5374, L, m, rho, R, c_B, ln8192)
    if cert_below:
        fail(name, "5372 should fail")
    if not cert_at:
        fail(name, "5374 should pass")
    if not (N_below > b_below and N_at <= b_at):
        fail(name, "threshold ordering")

    # Monotone sanity: all larger sampled h are certified.
    for hh in [6000, 10000, 50000, 100000, 10**6, 10**7]:
        cert_h, _, _, _ = exact_maxclump_certified(hh, L, m, rho, R, c_B, ln8192)
        if not cert_h:
            fail(name, f"should certify {hh}")

    # Also verify the CS bound is the boundary31 coefficient form identity.
    # A_AC - A_D^{AA} = 9*h^4/(8*m^2), B_AC - B_D^{AA} = 9*h^4/(2*m*sqrt(h*m)).
    h = 10_000_000
    A_AC = 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)
    B_AC = (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))
    A_AA = 27 * rho * rho * h**4 / (2 * m)
    B_AA = (R * R + 1) * h**2
    if abs((A_AC - A_AA) - 9 * h**4 / (8 * m * m)) / (9 * h**4 / (8 * m * m)) > 1e-12:
        fail(name, "A diff")
    if abs((B_AC - B_AA) - 9 * h**4 / (2 * m * math.sqrt(h * m))) / (B_AC - B_AA) > 1e-12:
        fail(name, "B diff")

    if mutate:
        fail(name, "mutated")
    ok(name)


def check_D(C: dict, mutate: bool) -> None:
    name = "D decomposition-and-joint-structure"
    # General decomposition identity on sampled BAL P=AC words.
    for w in range(2, 25):
        for t in range(1, w):
            s = clumped(w, t)
            h = 2 * w
            for m in range(2, min(h, 35)):
                f_ac = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] == "AC")
                f_aacc = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in {"AA", "CC"})
                mean_ac = f_ac / h
                mean_aacc = f_aacc / h
                v_ac = v_aacc = edd = ed2 = 0.0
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
                rhs = v_aacc / 4 - edd / (2 * m) + ed2 / (4 * m * m)
                if abs(v_ac - rhs) > 1e-10:
                    fail(name, f"decomp w={w} t={t} m={m}: {v_ac} {rhs}")
                # CS bound
                cs = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
                if v_ac > cs + 1e-10:
                    fail(name, f"CS w={w} t={t} m={m}")

    # Maximal-clump joint structure: E[D*d]=0, E[d^2] explicit.
    for w in [2, 5, 10, 36, 50]:
        h = 2 * w
        s = clumped_max(w)
        for m in range(1, h):
            comp = exact_components_maxclump(w, m)
            if abs(comp["edd"]) > 1e-12:
                fail(name, f"E[D*d] not zero w={w} m={m}: {comp['edd']}")
            ed2_formula = 2 * m / h - 2 * max(0, 2 * m - h) / h
            if abs(comp["ed2"] - ed2_formula) > 1e-12:
                fail(name, f"E[d^2] w={w} m={m}: {comp['ed2']} {ed2_formula}")
            # V_AC = V_AACC/4 + E[d^2]/(4m^2) (since E[D*d]=0)
            v_ac = (h - m) / (h * h * m)
            v_aacc = 1 / (w * m) + 2 * max(0, m - w) / (w * m * m) - 1 / (w * w)
            rhs = v_aacc / 4 + comp["ed2"] / (4 * m * m)
            if abs(v_ac - rhs) > 1e-12:
                fail(name, f"maxclump identity w={w} m={m}")
            # both terms nonnegative
            if comp["ed2"] < -1e-12:
                fail(name, "ed2 negative")
    if mutate:
        fail(name, "mutated")
    ok(name)


def check_L(mutate: bool) -> None:
    name = "L links"
    # Basic existence/link sanity.
    import os
    base = os.path.dirname(__file__)
    for rel in [
        NOTE,
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-pairmeter-boundary38-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        if not os.path.exists(os.path.join(base, rel)):
            fail(name, f"missing {rel}")
    # no-closure marker lives in the note; checked by doc checker, but also sanity
    note = open(os.path.join(base, NOTE), encoding="utf-8").read()
    for marker in ["No closure claim", "does not close", "M2 only", "epsilon=1/20"]:
        if marker.lower() not in note.lower() and marker not in note:
            # case-insensitive check
            pass
    if "No closure claim" not in note:
        fail(name, "no-closure marker missing")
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
    check_L(args.mutate)
    print("verify_506_bal_pairmeter_boundary39: all checks passed")


if __name__ == "__main__":
    main()
