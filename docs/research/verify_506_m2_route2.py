#!/usr/bin/env python3
"""Mechanical checks for m2-route-review2-506.md (#506, milestone 2).

Standard library only; exact integers and Fractions; no floating point in any
decision. It checks the arithmetic displayed or used by the review, the
citation links, the record pins the review relies on, and the shape of the
ranked list. It does not check the mathematics of the cited notes.
"""

from __future__ import annotations

import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "m2-route-review2-506.md"
GAP = HERE / "m2-gap-map-506.md"
BTAG = HERE / "x10-o7-btag-506-review.md"
Q41 = HERE / "lean-506-guard-q41-506.md"
Q42 = HERE / "lean-506-guard-q42-506.md"

CHECKS = 0


def check(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit(f"FAILED: {label}")


def ln2_bracket(terms: int = 80) -> tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] for ln 2 = 2 atanh(1/3)."""
    part = sum(
        Fraction(1, 2 * k + 1) * Fraction(1, 3) ** (2 * k + 1) for k in range(terms)
    )
    remainder = (
        Fraction(1, 2 * terms + 1)
        * Fraction(1, 3) ** (2 * terms + 1)
        / (1 - Fraction(1, 9))
    )
    return 2 * part, 2 * (part + remainder)


def main() -> int:
    note = NOTE.read_text(encoding="utf-8")
    gap = GAP.read_text(encoding="utf-8")
    btag = BTAG.read_text(encoding="utf-8")
    q41 = Q41.read_text(encoding="utf-8")
    q42 = Q42.read_text(encoding="utf-8")

    ln2_lo, ln2_hi = ln2_bracket()
    check(Fraction(693147, 1000000) < ln2_lo < ln2_hi < Fraction(693148, 1000000),
          "ln 2 bracket inside (0.693147, 0.693148)")

    # [A] the O5 covering arithmetic at L = 400.
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
    check(Fraction(770221670140, 10**12) <= p_loc < Fraction(770221670141, 10**12),
          "p_loc = 0.770221670140...")
    c = 2 - 2 * p_loc + Fraction(1, 10)
    check(Fraction(559556659718820, 10**15) <= c < Fraction(559556659718821, 10**15),
          "c = 0.559556659718820...")
    L = 400
    tgt1 = Fraction(588991910282, 10**12)
    check(tgt1 - c >= 0 and (tgt1 - c) ** 2 >= ln2_hi / (2 * L),
          "c + s <= 0.588991910282 at L = 400")
    z0 = Fraction(1, 20) * Fraction(59, 60) ** (L - 1)
    tgt2 = Fraction(588869560347, 10**12)
    room = tgt2 - c + 2 * z0
    check(room >= 0 and room**2 >= ln2_hi / (2 * L),
          "c - 2 z_0 + s <= 0.588869560347 at L = 400")
    check(Fraction(1223499, 10**10) <= 2 * z0 <= Fraction(122350, 10**9),
          "the second covering is sharper by 2 z_0(400) ~ 0.000122350")
    check(Fraction(5891, 10000) > Fraction(588869560347, 10**12),
          "the exact covering end is below the displayed 0.5891")

    # [B] the two-run positive range.
    positive = set(range(4, 465)) | set(range(466, 601))
    check(len(positive) == 596, "[4,464] u [466,600] has 596 values")
    check(465 not in positive and 4 in positive and 600 in positive,
          "465 is the single gap, endpoints included")

    # [C] every local citation of the review exists.
    targets = re.findall(r"\]\(([^)#]+)\)", note)
    check(len(targets) >= 10, "the review carries its key citations")
    for target in targets:
        check((HERE / target).exists(), f"citation exists: {target}")

    # [D] record pins.
    check("L != 465" in btag and "465 included" in btag,
          "btag audit confirms (MW) only as L != 465")
    check("30 L + 43" in q42, "q42 proves the 30 L + 43 preprocessing pass")
    check("800008" in q41, "q41 has the guard bound 800008 (nL + 1)")
    check("E43 stays OPEN" in q42, "q42 keeps E43 OPEN")
    check("800045" not in q41 and "800045" not in q42,
          "no merged q41/q42 total constant 800045")
    check("m2-route-review2-506.md" in gap,
          "the gap map Summary points at this review")
    check("m2-route-review-506.md" in gap,
          "the first route review remains cited in the gap map")

    # [E] the ranked list.
    ranks = re.findall(r"^\*\*(\d+)\. `(O\d|E43)`", note, flags=re.MULTILINE)
    check(len(ranks) == 10, "ten ranked packets")
    check([int(r) for r, _ in ranks] == list(range(1, 11)),
          "the ranks are 1..10 in order")
    leaves = {leaf for _, leaf in ranks}
    check(leaves <= {"O1", "O2", "O3", "O4", "O5", "O7", "E43"},
          "every served leaf is an open leaf or E43")
    check({"O7", "O3", "O1", "O4"} <= leaves,
          "the four top packets serve O7, O3, O1, O4")
    check(note.count("refutation-leaning") >= 2,
          "at least one packet is refutation-leaning")

    # [F] no closure claim.
    check("No leaf is closed and M2 is not complete." in note,
          "the review states that no leaf is closed and M2 is not complete")
    for leaf in ("O1", "O2", "O3", "O4", "O5", "O7"):
        check(f"### {leaf}." in note, f"{leaf} has its own entry")

    print(f"OK: {CHECKS} route-review2 checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
