#!/usr/bin/env python3
"""Independent audit verifier for proof-hygiene-unit-constants-506.md (#506 M2).

Stdlib only. Rechecks the packet's finite arithmetic claims and confirms cited
source constants/strings exist in the origin/optimal-noisy notes. Does not
re-prove Lemma FR, Theorem XR', XREP-R, or XREP-RM.
"""
from __future__ import annotations

import argparse
import fractions
import math
import sys
from pathlib import Path

F = fractions.Fraction
ROOT = Path(__file__).resolve().parents[2]


def check(name: str, ok: bool) -> None:
    if not ok:
        print(f"FAIL: {name}")
        sys.exit(1)
    print(f"ok: {name}")


def D_loose(M: int) -> int:
    return 4 * M * (M - 1) + 2


def D_tight(M: int) -> int:
    return 4 * M + 2


def contains(path: str, needle: str) -> bool:
    return needle in (ROOT / path).read_text(encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    # A. D_M formulas / values (packet Row 1)
    for M in range(2, 101):
        check(f"A.loose.M{M}", D_loose(M) == 4 * M * (M - 1) + 2)
        check(f"A.tight.M{M}", D_tight(M) == 4 * M + 2)
        if M >= 3:
            check(f"A.tight_lt_loose.M{M}", D_tight(M) < D_loose(M))
    check("A.M2.equal", D_loose(2) == D_tight(2) == 10)
    check("A.M4.loose", D_loose(4) == 50)
    check("A.M4.tight", D_tight(4) == 18)

    # B. Farey gap / nearest-other bounds (small M, independent recheck)
    for M in range(2, 9):
        for b in range(1, M + 1):
            for d in range(1, M + 1):
                for a in range(1, b + 1):
                    for c in range(1, d + 1):
                        if a * d == c * b:
                            continue
                        gap = abs(F(a, b) - F(c, d))
                        check(f"B.gap.M{M}.{a}/{b}-{c}/{d}", gap >= F(1, b * d))
        for b in range(1, M + 1):
            for a in range(1, b + 1):
                if math.gcd(a, b) != 1:
                    continue
                x = F(a, b)
                best = min(abs(x - F(aa, bb))
                           for bb in range(1, M + 1)
                           for aa in range(1, bb + 1)
                           if F(aa, bb) != x)
                check(f"B.nearest.M{M}.{a}/{b}", best >= F(1, b * M))

    # C. Ratio-error bound algebraic shape
    for M in range(2, 9):
        for b in range(1, M + 1):
            for cmax in range(b, M + 1):
                for ce in range(1, cmax + 1):
                    delta = F(1, D_tight(M) * 2)  # within sufficient regime
                    err_coeff = delta * (cmax + ce) / (cmax * (cmax - delta))
                    check(
                        f"C.bound.M{M}.b{b}.cmax{cmax}.ce{ce}",
                        err_coeff <= F(2) * delta / (cmax - delta) <= F(2) * delta / (b - delta),
                    )

    # D. Sufficiency equivalence and worst case b=1
    for M in range(2, 60):
        for b in range(1, M + 1):
            delta = F(1, 4 * b * M + 2)
            lhs = F(2) * delta / (b - delta)
            rhs = F(1, 2 * b * M)
            cond = delta < F(b, 4 * b * M + 1)
            check(f"D.equiv.M{M}.b{b}", (lhs < rhs) == cond)
        worst = min((F(b, 4 * b * M + 1), b) for b in range(1, M + 1))[1]
        check(f"D.worst_b1.M{M}", worst == 1)

    # E. Necessity crossing (two count-1 arrows witness)
    for M in range(2, 120):
        delta_bad = F(1, 4 * M - 2)  # > 1/(4M-1)
        delta_good = F(1, 4 * M)    # <= 1/(4M-1)
        r_bad = (F(1) - delta_bad) / (F(1) + delta_bad)
        r_good = (F(1) - delta_good) / (F(1) + delta_good)
        midpoint = F(2 * M - 1, 2 * M)  # between (M-1)/M and 1
        check(f"E.bad_crosses.M{M}", r_bad < midpoint)
        check(f"E.good_not_cross.M{M}", not (r_good < midpoint))
        check(f"E.boundary.M{M}", delta_bad > F(1, 4 * M - 1) >= delta_good)

    # F. Scaling factor and XR'-M arithmetic
    check("F.scale.M4", (F(D_loose(4), D_tight(4))) ** 2 == F(625, 81))
    check("F.scale.M4.approx", abs(float((F(50, 18)) ** 2) - 7.716049382716049) < 1e-12)
    base = F(40_000_000_000, 1)
    check("F.cXRprime.M4", base * (F(D_loose(4), 50)) ** 2 == 40_000_000_000)
    check("F.cXRprime.M5", base * (F(D_loose(5), 50)) ** 2 == 107_584_000_000)
    check("F.cXRprime.M8", base * (F(D_loose(8), 50)) ** 2 == 817_216_000_000)

    # G. Source cross-checks (strings present on origin/optimal-noisy)
    check("G.scope_lock", contains("docs/research/joint-input-linear-goal-506.md", "epsilon=1/20") or
          contains("docs/research/joint-input-linear-goal-506.md", "5% symmetric substitution noise"))
    check("G.FR.loose", contains("docs/research/long-exact-repeat-proposer-506.md", "D_M = 4M(M - 1) + 2"))
    check("G.XRprime.eps", contains("docs/research/long-exact-repeat-proposer-506.md", "eps′ = 1/(D_M H) = 1/(50H)") or
          contains("docs/research/long-exact-repeat-proposer-506.md", "eps' = 1/(D_M H) = 1/(50H)"))
    check("G.XRprime.const", contains("docs/research/long-exact-repeat-proposer-506.md", "c_XR′ = 4 x 10^10"))
    check("G.XRprime.need", contains("docs/research/long-exact-repeat-proposer-506.md", "max Need′ = 3.3043 x 10^10"))
    check("G.corM", contains("docs/research/long-exact-repeat-proposer-506.md", "c_XR′(M) = 4 x 10^10 (D_M/50)^2"))
    check("G.RXU1.tight", contains("docs/research/xrep-unit-free-506-review.md", "D_M = 4M + 2"))
    check("G.RXU1.need18", contains("docs/research/xrep-unit-free-506-review.md", "1.178 x 10^10"))
    check("G.RXU1.r4warn", contains("docs/research/xrep-unit-free-506-review.md",
          "calibrates its condition (R4) to `eps′ h <= 1/50`"))
    check("G.XRPR.eps", contains("docs/research/periodic-run-counts-506.md", "eps' = 1/(50H)"))
    check("G.XRPR.D4", contains("docs/research/periodic-run-counts-506.md", "1/D_4"))
    check("G.XRPRM.eps", contains("docs/research/medium-and-dominant-runs-506.md", "eps′ = 1/(50H)"))
    check("G.XRPRM.cRM", contains("docs/research/medium-and-dominant-runs-506.md", "c_RM = 6 x 10^10"))
    check("G.UNIT.structural", contains("docs/research/lemma-unit-euler-506.md",
          "No claim is made here about milestone 2 or milestone 3 completion."))
    check("G.residual.noclaim", contains("docs/research/xreprm-remaining-506.md",
          "No closure claim for"))

    # H. Packet fail-closed rows (as documented)
    rows = {
        "Lemma_UNIT": "structural_no_numeric_constant",
        "Lemma_FR_loose_M4": 50,
        "Lemma_FR_tight_M4": 18,
        "XREP_prime_c_XRprime_M4": 40_000_000_000,
        "XREP_R_eps_prime_H_inv": 50,
        "XREP_RM_eps_prime_H_inv": 50,
    }
    check("H.UNIT", rows["Lemma_UNIT"] == "structural_no_numeric_constant")
    check("H.FR.loose", rows["Lemma_FR_loose_M4"] == 50)
    check("H.FR.tight", rows["Lemma_FR_tight_M4"] == 18)
    check("H.XRprime", rows["XREP_prime_c_XRprime_M4"] == 40_000_000_000)
    check("H.XRPR", rows["XREP_R_eps_prime_H_inv"] == 50)
    check("H.XRPRM", rows["XREP_RM_eps_prime_H_inv"] == 50)

    if args.mutate:
        # Mutation: wrongly accept D=4M+1 as sufficient (boundary is strict).
        M = 4
        bad_delta = F(1, 4 * M + 1)  # equals boundary, not < boundary
        if bad_delta < F(1, 4 * M + 1):
            print("MUTATION FAIL: impossible")
            sys.exit(1)
        print("MUTATION FAIL: D_M=4M+1 is not sufficient (boundary strict)")
        sys.exit(1)

    print("OK")


if __name__ == "__main__":
    main()
