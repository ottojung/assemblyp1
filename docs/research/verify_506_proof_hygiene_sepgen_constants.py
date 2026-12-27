#!/usr/bin/env python3
"""Factual arithmetic verifier for 506-proof-hygiene-sepgen-constants-506.md.

Checks the explicit per-comparison / per-group constant table for the
separated-alignment generator (sepgen, separated-alignment-506.md §§1-2).
No mathematical claim is verified beyond exact arithmetic identities /
inequalities stated in that note; no closure claim.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F


from pathlib import Path

ROOT = Path(__file__).resolve().parent

REQUIRED_FILES = [
    "506-proof-hygiene-sepgen-constants-506.md",
    "separated-alignment-506.md",
    "joint-input-linear-goal-506.md",
]

MUST_CONTAIN = {
    "506-proof-hygiene-sepgen-constants-506.md": [
        "No closure claim for milestone 2",
        "per-comparison bound",
        "32*lambda^4 = 1229312/50625 >= 24",
        "L*2^(-24*b)",
        "32*L^(-22)",
        "96*h^(-22)",
        "F6",
        "N4",
    ],
    "separated-alignment-506.md": [
        "lambda^4 D(S)^2/(2L)",
        "32 (14/15)^4 b >= 24 b",
        "96 h^(-22) + h^(-15) <= 1/(16 h^2)",
    ],
}


def check() -> list[str]:
    errors: list[str] = []
    for name in REQUIRED_FILES:
        if not (ROOT / name).is_file():
            errors.append(f"missing file: {name}")
    for name, needles in MUST_CONTAIN.items():
        p = ROOT / name
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8")
        for needle in needles:
            if needle not in text:
                errors.append(f"{name}: missing string: {needle!r}")

    # --- §1 full-length channel constants ---
    lam = F(14, 15)
    p0 = F(29, 300)
    # p0 definition
    p0_def = 1 - ((F(19, 20)) ** 2 + 3 * (F(1, 60)) ** 2)
    if p0_def != p0:
        errors.append(f"p0: {p0_def} != {p0}")
    # row form K_a = (1/60)1 + lambda e_a
    # diagonal: 1/60 + 14/15 = 19/20
    if F(1, 60) + lam != F(19, 20):
        errors.append("row diagonal mismatch")
    # off-diagonal: 1/60
    if F(1, 60) != F(1, 60):
        errors.append("impossible")
    # distinct-vs-identical mismatch difference = lambda^2
    if lam ** 2 != F(196, 225):
        errors.append(f"lambda^2: {lam**2}")
    # explicit channel-row check (same as existing verifier)
    K = tuple(
        tuple(F(19, 20) if a == y else F(1, 60) for y in range(4))
        for a in range(4)
    )
    for a in range(4):
        for c in range(4):
            p = sum(
                K[a][y] * K[c][z]
                for y in range(4)
                for z in range(4)
                if y != z
            )
            want = p0 + (lam ** 2 if a != c else 0)
            if p != want:
                errors.append(f"channel mismatch a={a} c={c}: {p} != {want}")

    # --- §1 per-comparison Hoeffding exponent algebra ---
    # For L indicators, mean gap lambda^2*D, midpoint t = lambda^2*D/2:
    # Hoeffding: exp(-2*t^2/L) = exp(-2*(lambda^2*D/2)^2/L) = exp(-lambda^4*D^2/(2L))
    # Check the algebraic identity symbolically via representative rational values.
    for Dval, Lval in [(F(2, 1), F(5, 1)), (F(7, 3), F(11, 2)), (F(13, 1), F(100, 1))]:
        t = lam ** 2 * Dval / 2
        hoeffding = -2 * t ** 2 / Lval
        simplified = -(lam ** 4) * Dval ** 2 / (2 * Lval)
        if hoeffding != simplified:
            errors.append(f"Hoeffding algebra mismatch: {Dval},{Lval}")

    # --- §1 exponent margin ---
    # 32*lambda^4 = 32*(14/15)^4 = 1229312/50625
    val_32_lam4 = 32 * lam ** 4
    if val_32_lam4 != F(1229312, 50625):
        errors.append(f"32*lambda^4: {val_32_lam4}")
    if not (val_32_lam4 >= 24):
        errors.append("32*lambda^4 < 24")
    # integer certificate
    if not (32 * 14 ** 4 == 1229312):
        errors.append("32*14^4")
    if not (24 * 15 ** 4 == 1215000):
        errors.append("24*15^4")
    if not (1229312 >= 1215000):
        errors.append("integer margin")
    # using e >= 2: exp(-24*b) <= 2^(-24*b) is the logical step (not numeric here),
    # but we record the margin value.
    if not (val_32_lam4 > F(24, 1)):
        errors.append("margin not strict")

    # --- §1 per-comparison / per-group bounds (symbolic inequalities) ---
    # Under (1): D(S)^2 >= 64*L*b, so lambda^4*D(S)^2/(2L) >= 32*lambda^4*b >= 24*b.
    # per-comparison (wrong minimizer, union over L shifts): <= L * exp(-...) <= L*2^(-24b)
    # group: (m-1)*L*2^(-24b) <= m*L*2^(-24b) = 32*b*L*2^(-24b)
    # and b <= L, 2^b >= L => 32*b*L*2^(-24b) <= 32*L*L*L^(-24) = 32*L^(-22)
    for L in range(2, 257):
        b = (L - 1).bit_length()
        m = 32 * b
        # b, 2^b bounds
        if not (b >= 1 and 2 ** (b - 1) < L <= 2 ** b):
            errors.append(f"b definition L={L}")
        if not (b <= L):
            errors.append(f"b<=L L={L}")
        if not (2 ** b >= L):
            errors.append(f"2^b>=L L={L}")
        # separation premise implies exponent >= 24*b
        # D^2 >= 64*L*b => lambda^4*D^2/(2L) >= 32*lambda^4*b
        # check the coefficient: 64/2 = 32
        if 64 / 2 != 32:
            errors.append("coefficient 64/2")
        # per-group alignment bound
        # 32*b*L / 2^(24*b) <= 32*L*L / L^24 = 32/L^22
        # equivalently 32*b*L*L^24 <= 32*L*L*2^(24*b) i.e. b*L^23 <= L*2^(24*b) i.e. b*L^22 <= 2^(24*b)
        # stronger: b <= L and L <= 2^b => b*L^22 <= L*L^22 = L^23 <= (2^b)^23 = 2^(23*b) <= 2^(24*b)
        lhs_group = F(32 * b * L, 2 ** (24 * b))
        rhs_group = F(32, L ** 22)
        if not (lhs_group <= rhs_group):
            errors.append(f"group alignment bound L={L}: {lhs_group} > {rhs_group}")
        # also the note's stated intermediate: <= 32*L^(-22)
        # consensus
        # exp(-2*m*(1/2-1/20)^2) = exp(-(81/200)*m)
        margin_cons = 2 * m * (F(1, 2) - F(1, 20)) ** 2
        if margin_cons != F(81, 200) * m:
            errors.append(f"consensus margin L={L}")
        if not (F(81, 200) * 32 >= 12):
            errors.append("81/200*32")
        # >= 12.96*b
        if margin_cons != F(81, 200) * 32 * b:
            errors.append(f"consensus margin scaled L={L}")
        # per-position failure <= 2^(-12b) (since exp(-12.96*b) <= 2^(-12.96*b) <= 2^(-12b))
        # union over L positions: <= L * 2^(-12b) <= L * L^(-12) = L^(-11)
        cons_union = F(L, 2 ** (12 * b))
        if not (cons_union <= F(1, L ** 11)):
            errors.append(f"consensus union L={L}")
        # per-group total
        group_total = F(32, L ** 22) + F(1, L ** 11)
        if not (group_total <= F(1, 16 * L * L)):
            errors.append(f"per-group total L={L}: {group_total}")
        # monotonicity note: equivalent form 32/L^20 + 1/L^9 <= 1/16
        equiv = F(32, L ** 20) + F(1, L ** 9)
        if not (equiv <= F(1, 16)):
            errors.append(f"equiv form L={L}")

    # --- §1 amplification ---
    # 2^g * p^(g/2) <= (4p)^(g/2); with p <= 1/(16*L^2), 4p <= 1/(4*L^2) <= 1/(2L)^? Wait.
    # Note says: "2^g p^(g/2) <= (1/(2L))^g <= 2^(-b g) <= 2^(-t), using 2L >= 2^b."
    # Check: (1/(2L))^g = 1/((2L)^g). And 2^g * p^(g/2) = (2*sqrt(p))^g? Or = (4p)^(g/2).
    # Also (1/(2L))^g means 2*sqrt(p) <= 1/(2L) i.e. sqrt(p) <= 1/(4L) i.e. p <= 1/(16L^2). Yes.
    # And (1/(2L))^g <= 2^(-b*g) because 2L >= 2^b => 1/(2L) <= 1/2^b = 2^(-b). Yes.
    # And b*g >= t. Yes.
    for L in range(2, 257):
        b = (L - 1).bit_length()
        p_group = F(1, 16 * L * L)
        # 2*sqrt(p) <= 1/(2L)
        # equivalent p <= 1/(16L^2) which is exact
        if not (p_group <= F(1, 16 * L * L)):
            errors.append("p_group")
        # (1/(2L)) <= 2^(-b)
        if not (F(1, 2 * L) <= F(1, 2 ** b)):
            errors.append(f"2L>=2^b L={L}")
        if not (2 * L >= 2 ** b):
            errors.append(f"2L>=2^b int L={L}")
        for t in (3, 4, 5, 10, 31, 32, 63, 64, 127, 256, 4096):
            g = (t + b - 1) // b
            if not (b * g >= t):
                errors.append(f"b*g>=t L={L} t={t}")
            if not (g >= 1):
                errors.append(f"g>=1 L={L} t={t}")

    # --- §2 near-full constants ---
    if not (F(5, 6) * F(19, 20) == F(19, 24)):
        errors.append("coverage rate")
    cov_margin = 2 * (F(19, 24) - F(1, 2)) ** 2
    if cov_margin != F(49, 288):
        errors.append(f"coverage margin {cov_margin}")
    if not (96 * F(49, 288) >= 16):
        errors.append("96*49/288 >= 16")
    if not (96 * F(49, 288) == F(49, 3)):
        errors.append("96*49/288 exact")
    # per-position consensus: exp(-2*m_cov*(19/24-1/2)^2) = exp(-(49/288)*m_cov), m_cov=96*b_h
    # >= 16*b_h, so <= 2^(-16*b_h)
    # per-group alignment: m*h*2^(-24*b_h) <= 96*b_h*h*2^(-24*b_h) <= 96*h*h*h^(-24)=96*h^(-22)
    for h in range(2, 257):
        bh = (h - 1).bit_length()
        m_cov = 96 * bh
        margin_cov = 2 * m_cov * (F(19, 24) - F(1, 2)) ** 2
        if margin_cov != F(49, 288) * 96 * bh:
            errors.append(f"near-full consensus margin h={h}")
        if not (margin_cov >= 16 * bh):
            errors.append(f"near-full consensus >=16*bh h={h}")
        cons_union_h = F(h, 2 ** (16 * bh))
        if not (cons_union_h <= F(1, h ** 15)):
            errors.append(f"near-full consensus union h={h}")
        align_union_h = F(96 * bh * h, 2 ** (24 * bh))
        if not (align_union_h <= F(96, h ** 22)):
            errors.append(f"near-full alignment union h={h}")
        total_h = F(96, h ** 22) + F(1, h ** 15)
        if not (total_h <= F(1, 16 * h * h)):
            errors.append(f"near-full per-group total h={h}: {total_h}")
        equiv_h = F(96, h ** 20) + F(1, h ** 13)
        if not (equiv_h <= F(1, 16)):
            errors.append(f"near-full equiv h={h}")

    # --- §2 Hoeffding exponent algebra ---
    # exp(-2V [lambda^2 (D-2k)/(2h)]^2) <= exp(-lambda^4 (D-2k)^2/(3h)) when V>=2h/3
    for Dmk, h, V in [(F(5, 1), F(12, 1), F(9, 1)), (F(10, 1), F(30, 1), F(21, 1))]:
        # V >= 2h/3
        if not (V >= 2 * h / 3):
            errors.append("V bound")
        exponent = -2 * V * (lam ** 2 * Dmk / (2 * h)) ** 2
        bound = -(lam ** 4) * Dmk ** 2 / (3 * h)
        # exponent <= bound? (more negative means smaller probability)
        # -2*V*lambda^4*Dmk^2/(4*h^2) = -V*lambda^4*Dmk^2/(2*h^2)
        # want <= -lambda^4*Dmk^2/(3*h)  iff V/(2*h^2) >= 1/(3*h) iff V >= 2h/3. Yes.
        simp = -V * (lam ** 4) * Dmk ** 2 / (2 * h ** 2)
        if exponent != simp:
            errors.append(f"near-full exponent algebra {Dmk},{h},{V}")
        if not (exponent <= bound):
            errors.append(f"near-full exponent bound {Dmk},{h},{V}")

    # --- §2 overlap bound ---
    # V >= h-2k and 5h < 6L => k=h-L < h/6 => 2k < h/3 => h-2k > 2h/3
    for h in range(2, 500):
        for L in range(2, h + 1):
            if 5 * h < 6 * L:
                k = h - L
                Vmin = h - 2 * k
                # actual checks
                if not (k < F(h, 6)):
                    # 5h < 6L => 5h-6L < 0 => 6k = 6h-6L < h
                    errors.append(f"k<h/6 h={h} L={L}")
                if not (2 * k < F(h, 3)):
                    errors.append(f"2k<h/3 h={h} L={L}")
                if not (Vmin > 2 * h / 3):
                    # integer: Vmin = h-2k >= h - 2*((h-1) - ...) but use strict
                    # 5h < 6L means 6L >= 5h+1 => L >= (5h+1)/6
                    # Vmin = h-2(h-L)=2L-h >= 2*(5h+1)/6 - h = (5h+1)/3 - h = (2h+1)/3 > 2h/3
                    errors.append(f"Vmin>2h/3 h={h} L={L}")
                # integer form
                if not (3 * Vmin > 2 * h):
                    errors.append(f"3Vmin>2h h={h} L={L}")

    # --- §2 guard arithmetic ---
    # sum_{h in H} (m+1) g_h h^2 <= 388 L^3 (t + 2b) <= nL under (B): n >= 400 L^2 (t + 2b)
    for L in range(2, 60):
        H = [h for h in range(L, 2 * L) if 5 * h < 6 * L]
        b = (L - 1).bit_length()
        for t in (3, 4, 7, 16, 63, 4096):
            total = 0
            for h in H:
                bh = (h - 1).bit_length()
                m = 96 * bh
                g = (t + bh - 1) // bh
                if not ((m + 1) * g <= 97 * (t + 2 * b)):
                    errors.append(f"guard per-h L={L} h={h} t={t}")
                total += (m + 1) * g * h * h
            if not (total <= 388 * L ** 3 * (t + 2 * b)):
                errors.append(f"guard sum L={L} t={t}: {total}")
            if not (388 * L ** 3 * (t + 2 * b) <= 400 * L ** 3 * (t + 2 * b)):
                errors.append("388<=400")
            if not (t + 2 * b <= 2 * L * t):
                errors.append(f"t+2b<=2Lt L={L} t={t}")

    return errors


def mutate() -> list[str]:
    """Mutations that must be caught."""
    lam = F(14, 15)
    val_32_lam4 = 32 * lam ** 4
    # Mutation 1: wrongly claim exponent margin >= 25*b (truth is ~24.282*b).
    if val_32_lam4 >= 25:
        return ["MUTATION NOT CAUGHT: wrong margin 32*lambda^4 >= 25 was accepted"]
    # Mutation 2: true margin must still hold.
    if not (val_32_lam4 >= 24):
        return ["MUTATION NOT CAUGHT: true margin 24 was rejected"]
    # Mutation 3: an absurdly tight near-full total bound must be rejected.
    # actual at h=2 is 7/131072 = 0.0000534...
    absurd_tight = F(96, 2 ** 22) + F(1, 2 ** 15) <= F(1, 400000)
    if absurd_tight:
        return ["MUTATION NOT CAUGHT: absurdly tight near-full total bound accepted"]
    return []


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        errs = mutate()
        if errs:
            print("MUTATION NOT CAUGHT")
            for e in errs:
                print(" -", e)
            raise SystemExit(1)
        print("MUTATION FAIL: wrong sepgen constant/margin rejected")
        raise SystemExit(1)
    errs = check()
    if errs:
        print("FAIL")
        for e in errs:
            print(" -", e)
        raise SystemExit(1)
    print("OK: sepgen per-comparison constant table checks passed")
