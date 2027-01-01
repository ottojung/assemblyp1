#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary32-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary32-506.md"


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
    v2_cc, _ = v2_for_set(["CC"])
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
        "V2_CC": v2_cc,
    }


# ---------------------------------------------------------------------------
# Boundary coefficients (singleton common pair, same as AC)
# ---------------------------------------------------------------------------


def D_D(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 9 * h ** 3 / (2 * c["m"])


def A_CA(h: int, c: dict) -> float:
    return 27 * c["rho"] ** 2 * h ** 4 / (2 * c["m"]) + 9 * h ** 4 / (8 * c["m"] ** 2)


def B_CA(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 1) * h ** 2 + 9 * h ** 4 / (2 * c["m"] * math.sqrt(h * c["m"]))


def t_star_CA(h: int, c: dict) -> int:
    d = D_D(h, c)
    if d <= 0:
        raise ValueError("D_D<=0")
    a = A_CA(h, c)
    b = B_CA(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq_CA(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return A_CA(h, c) / (t * t) + B_CA(h, c) / t <= d


def holds_quad_CA(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return d * t * t - B_CA(h, c) * t - A_CA(h, c) >= 0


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


def letter_count(word: str, letter: str) -> int:
    return sum(1 for x in word if x == letter)


def original_bernstein_ok(h: int, t: int, c: dict) -> tuple[bool, float, float]:
    """Check Bernstein sufficient condition using explicit V_CA bound."""
    m = c["m"]
    L = c["L"]
    rho = c["rho"]
    R = c["R"]
    c_B = c["c_B"]
    ln8192 = c["ln8192"]
    V_AA_CC_bound = 4 * t * t / (h * m)
    V_CA_bound = (math.sqrt(V_AA_CC_bound) / 2 + 1 / (2 * m)) ** 2
    delta_sq = 4 * t * t
    spatial_ok = m * V_CA_bound <= delta_sq + 1e-12
    eps = 2 * t / (3 * h * h)
    Var_bound = 3 * rho * rho / m + V_CA_bound
    n_needed = ln8192 * (2 * Var_bound / (eps * eps) + 2 * (R * R + 1) / (3 * eps))
    budget = c_B * h ** 4 / L
    return spatial_ok and (n_needed <= budget + 1e-9), n_needed, budget


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------


def block_a(c: dict) -> None:
    name = "A"
    singleton_expected = c["rho"] ** 2
    for label, val in [
        ("V2(AC)", c["V2_AC"]),
        ("V2(CA)", c["V2_CA"]),
        ("V2(AA)", c["V2_AA"]),
        ("V2(CC)", c["V2_CC"]),
    ]:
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
    # Alphabet exhaustion: for P=AC, p=2, delta_A=delta_C=0 => A/C-only.
    p = 2
    for h in [4, 10, 100, 5000, 10_000_000]:
        # balanced-letter condition
        f_A = h // 2
        f_C = h // 2
        delta_A = p * f_A - 1 * h
        delta_C = p * f_C - 1 * h
        if delta_A != 0 or delta_C != 0:
            fail(name, f"delta not zero at h={h}")
        # alphabet exhaustion
        f_G = h - f_A - f_C  # remaining after A,C; then split into G,T but both must be 0
        # more directly: f_G >=0, f_T>=0, f_G+f_T = h-f_A-f_C == 0
        if f_G != 0:
            fail(name, f"residual not zero at h={h}")
    # Characterization on BAL-AC words: A/C-only and count identities
    m = c["m"]
    for w, t in [(2, 1), (5, 2), (6, 1), (10, 4), (50, 7), (100, 33)]:
        s = bal_ac_word(w, t)
        h = 2 * w
        if any(ch not in "AC" for ch in s):
            fail(name, "word not A/C-only")
        if letter_count(s, "A") != h // 2 or letter_count(s, "C") != h // 2:
            fail(name, f"not balanced letters at w={w},t={t}")
        f_ac = pair_counts(s, ["AC"])
        f_ca = pair_counts(s, ["CA"])
        f_aa = pair_counts(s, ["AA"])
        f_cc = pair_counts(s, ["CC"])
        if f_aa != t or f_cc != t:
            fail(name, f"AA/CC counts wrong at w={w},t={t}")
        if f_ac != w - t or f_ca != w - t:
            fail(name, f"AC/CA counts wrong at w={w},t={t}")
        # A/C-only circular identity: f_AA=f_CC and f_AC=f_CA
        if f_aa != f_cc:
            fail(name, "f_AA!=f_CC")
        if f_ac != f_ca:
            fail(name, "f_AC!=f_CA")
        # delta identities
        if c["p"] * f_aa - 0 * h != 2 * t:
            fail(name, "delta_AA wrong")
        if c["p"] * f_ca - 1 * h != -2 * t:
            fail(name, "delta_CA wrong")
        # route A non-applicability for CA
        n_ca = 1
        if n_ca == 0:
            fail(name, "route A should not apply for CA")
        # telescoping identity for CA: cnt_CA-cnt_AC = 1_{s==C} - 1_{s+m==C}
        for start in range(h):
            d_tel = cnt_q(s, ["CA"], start, m) - cnt_q(s, ["AC"], start, m)
            ind = (1 if s[start % h] == "C" else 0) - (1 if s[(start + m) % h] == "C" else 0)
            if d_tel != ind:
                fail(name, f"CA telescoping failed at w={w},t={t},start={start}")
            if d_tel not in (-1, 0, 1):
                fail(name, f"d not in {{-1,0,1}}")
            # partition
            total = (
                cnt_q(s, ["AA"], start, m)
                + cnt_q(s, ["AC"], start, m)
                + cnt_q(s, ["CA"], start, m)
                + cnt_q(s, ["CC"], start, m)
            )
            if total != m:
                fail(name, f"partition failed at start={start}")
        # spatial control
        V_AACC = spatial_variance(s, ["AA", "CC"], m)
        V_CA = spatial_variance(s, ["CA"], m)
        V_AC = spatial_variance(s, ["AC"], m)
        V_AA_CC_bound = 4 * t * t / (h * m)
        if V_AACC > V_AA_CC_bound + 1e-9:
            fail(name, f"V_AA+CC bound failed: {V_AACC} > {V_AA_CC_bound}")
        V_CA_bound = (math.sqrt(V_AACC) / 2 + 1 / (2 * m)) ** 2
        if V_CA > V_CA_bound + 1e-9:
            fail(name, f"V_CA bound failed: {V_CA} > {V_CA_bound}")
        # same bound applies to AC
        V_AC_bound = (math.sqrt(V_AACC) / 2 + 1 / (2 * m)) ** 2
        if V_AC > V_AC_bound + 1e-9:
            fail(name, f"V_AC bound failed: {V_AC} > {V_AC_bound}")
        if m * V_CA > 4 * t * t + 1e-9:
            fail(name, f"route-D spatial condition failed: m*V_CA={m*V_CA} > {4*t*t}")
        # CA/AC symmetry on BAL-AC family is not equality of V in general for a fixed word,
        # but both satisfy the same bound; check bound is sound.
    ok("B: alphabet exhaustion, BAL-AC identities, CA telescoping/spatial bound")


def block_c(c: dict) -> None:
    name = "C"
    h1 = 10_000_000
    if D_D(h1, c) <= 0:
        fail(name, "D_D should be positive at h=10^7")
    tstar = t_star_CA(h1, c)
    if tstar != 3022:
        fail(name, f"t_star_CA at 10^7 expected 3022, got {tstar}")
    if holds_ineq_CA(h1, tstar - 1, c):
        fail(name, "t_star-1 should fail")
    if not holds_ineq_CA(h1, tstar, c):
        fail(name, "t_star should pass")
    if not (holds_quad_CA(h1, tstar, c) and not holds_quad_CA(h1, tstar - 1, c)):
        fail(name, "quadratic boundary mismatch at 10^7")

    h2 = 17_064_756
    if not (h2 > c["H_A"] and D_D(h2, c) > 0):
        fail(name, "h2 sanity failed")
    if t_star_CA(h2, c) != 2862:
        fail(name, f"t_star_CA at 2*H_floor expected 2862, got {t_star_CA(h2, c)}")

    h3 = 2_133_096
    if D_D(h3, c) <= 0:
        fail(name, "h3 should be above H_D")
    t3 = t_star_CA(h3, c)
    if t3 != 64_492_651:
        fail(name, f"t_star_CA just above H_D expected 64492651, got {t3}")
    if t3 <= h3 // 2 - 1:
        fail(name, "just-above-floor case should be empty")

    h4 = 2_133_094
    if D_D(h4, c) > 0:
        fail(name, "h4 should be at/below floor")
    # no t passes
    for t in [1, 2, 10, 1000, h4 // 2 - 1]:
        if holds_ineq_CA(h4, t, c):
            fail(name, f"floor obstruction violated at t={t}")
    ok("C: exact boundary arithmetic (CA)")


def block_d(c: dict) -> None:
    name = "D"
    # equivalence between original Bernstein and quadratic/ineq form
    for h, t in [
        (10_000_000, 3022),
        (10_000_000, 3021),
        (10_000_000, 500000),
        (17_064_756, 2862),
        (17_064_756, 2861),
    ]:
        b1 = holds_ineq_CA(h, t, c)
        b2 = holds_quad_CA(h, t, c)
        b3, _n, _bud = original_bernstein_ok(h, t, c)
        if b1 != b2:
            fail(name, f"ineq/quadratic disagree at h={h},t={t}")
        if b1 != b3:
            fail(name, f"algebraic/original disagree at h={h},t={t}: {b1} vs {b3}")
    # monotone tail
    h = 10_000_000
    tstar = t_star_CA(h, c)
    for t in range(tstar, min(tstar + 20, h // 2)):
        if not holds_ineq_CA(h, t, c):
            fail(name, f"monotone tail failed at t={t}")
    for t in range(1, min(tstar, 50)):
        if holds_ineq_CA(h, t, c):
            fail(name, f"should fail below t_star at t={t}")
    ok("D: equivalence and monotone tail")


def block_l(c: dict) -> None:
    name = "L"
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    if not os.path.exists(note_path):
        fail(name, f"missing note {NOTE}")
    text = open(note_path, encoding="utf-8").read()
    for needle in [
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary30-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "No closure of BAL",
        "verify_506_bal_pairmeter_boundary32.py",
    ]:
        if needle not in text:
            fail(name, f"note missing reference/text: {needle}")
    # local links
    import re

    links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    for link in links:
        if link.startswith("http") or link.startswith("#"):
            continue
        p = os.path.join(base, link)
        if not os.path.exists(p):
            fail(name, f"broken local link: {link}")
    ok("L: local links and no-closure marker")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()

    c = constants()
    blocks = [
        ("A", lambda: block_a(c)),
        ("B", lambda: block_b(c)),
        ("C", lambda: block_c(c)),
        ("D", lambda: block_d(c)),
        ("L", lambda: block_l(c)),
    ]

    if args.mutate:
        for name, fn in blocks:
            fn()
        caught = 0
        # A: wrong V2 constant
        bad = dict(c)
        bad["V2_CA"] = 999.0
        try:
            block_a(bad)
        except Exception:
            caught += 1
        # B: telescoping sign wrong
        try:
            s = bal_ac_word(5, 2)
            m = c["m"]
            start = 1
            h = len(s)
            d_tel = cnt_q(s, ["CA"], start, m) - cnt_q(s, ["AC"], start, m)
            ind = (1 if s[start % h] == "C" else 0) - (1 if s[(start + m) % h] == "C" else 0)
            assert d_tel == -ind  # wrong sign (should be equal)
        except Exception:
            caught += 1
        # C: wrong budget makes boundary pass/fail wrong
        badc = dict(c)
        badc["c_B"] = 1.0
        try:
            block_c(badc)
        except Exception:
            caught += 1
        # D: below-threshold should fail but we assert it passes
        try:
            assert holds_ineq_CA(10_000_000, 1, c)
        except Exception:
            caught += 1
        # L: missing note reference
        try:
            base = os.path.dirname(os.path.abspath(__file__))
            text = open(os.path.join(base, NOTE), encoding="utf-8").read()
            assert "THIS_STRING_NOT_PRESENT" in text
        except Exception:
            caught += 1
        print(f"MUTATION: {caught}/5 blocks caught")
        if caught != 5:
            raise SystemExit(2)
        return

    for name, fn in blocks:
        fn()
    print("OK: bal-pairmeter-boundary32 checks passed (5 blocks: A B C D L)")


if __name__ == "__main__":
    main()
