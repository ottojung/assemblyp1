#!/usr/bin/env python3
"""Mechanical checks for m2-route-review2-506.md (#506, milestone 2).

Standard library only; exact integers and Fractions; no floating point in any
decision. It checks the arithmetic displayed or used by the review, the
citation links, the record pins the review relies on, and the shape of the
ranked list. It does not check the mathematics of the cited notes.

Repaired 2026-12-20 by the independent audit m2-route-review2-506-audit.md
(R-M2R2-5): the O5 constants and the two-run range are now parsed from the
review instead of being hardcoded, the stale first-review target
`0.588991910282` (which this review does not state) is no longer checked as
if it were this review's claim, the rank check pins the order of the four top
packets, and the record pins are longer exact quotes.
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


def flat(text: str) -> str:
    """Markdown line wrapping as a single space."""
    return " ".join(text.split())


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


def displayed(note: str, pattern: str, label: str) -> Fraction:
    match = re.search(pattern, note)
    check(match is not None, label)
    return Fraction(match.group(1))


def main() -> int:
    note = NOTE.read_text(encoding="utf-8")
    gap = GAP.read_text(encoding="utf-8")
    btag = BTAG.read_text(encoding="utf-8")
    q41 = Q41.read_text(encoding="utf-8")
    q42 = Q42.read_text(encoding="utf-8")

    ln2_lo, ln2_hi = ln2_bracket()
    check(Fraction(693147, 1000000) < ln2_lo < ln2_hi < Fraction(693148, 1000000),
          "ln 2 bracket inside (0.693147, 0.693148)")

    # [A] the O5 constants displayed by the review, parsed from it, at L = 400.
    L = 400
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
    p_dec = displayed(note, r"`p_loc = (0\.\d+)\.\.\.`", "the review displays p_loc")
    check(p_dec <= p_loc < p_dec + Fraction(1, 10**12),
          "p_loc = 0.770221670140...")
    c = 2 - 2 * p_loc + Fraction(1, 10)
    c_dec = displayed(note, r"`c = 2 - 2 p_loc \+ 1/10 = (0\.\d+)\.\.\.`",
                      "the review displays c")
    check(c_dec <= c < c_dec + Fraction(1, 10**15),
          "c = 0.559556659718820...")
    s_dec = displayed(note, r"`s = sqrt\(ln 2/\(2L\)\) <= (0\.\d+)\.\.\.`",
                      "the review displays s")
    check(s_dec**2 <= ln2_lo / (2 * L),
          "the displayed s is at most the true s")
    check(ln2_hi / (2 * L) < (s_dec + Fraction(1, 10**9)) ** 2,
          "the displayed s is sharp to its last displayed digit")
    z0 = Fraction(1, 20) * Fraction(59, 60) ** (L - 1)
    cover = displayed(note, r"\{P <= (0\.\d+)\.\.\.\}", "the review displays the O5 covering end")
    room = cover - c + 2 * z0
    check(room >= 0 and room**2 >= ln2_hi / (2 * L),
          "c - 2 z_0 + s <= 0.588869560347 at L = 400")
    check((cover - Fraction(1, 10**12) - c + 2 * z0) ** 2 <= ln2_lo / (2 * L),
          "the covering end is sharp at 12 digits")
    z_need_dec = displayed(note, r"z_need = (0\.\d+)\.\.\.", "the review displays z_need")
    low = 2 * z_need_dec + Fraction(1, 3) - c
    check(low >= 0 and low**2 <= ln2_lo / (2 * L),
          "z_need = (c+s-1/3)/2 is at least the displayed 0.127829288...")
    high = 2 * (z_need_dec + Fraction(1, 10**9)) + Fraction(1, 3) - c
    check(high >= 0 and high**2 >= ln2_hi / (2 * L),
          "z_need is below the next displayed digit")

    # [B] the two-run positive range, parsed from every occurrence in the review.
    ranges = re.findall(r"\[(\d+),(\d+)\] u \[(\d+),(\d+)\]", note)
    check(len(ranges) >= 2, "the review states the two-run range at least twice")
    for a, b, c2, d in ranges:
        check((int(a), int(b), int(c2), int(d)) == (4, 464, 466, 600),
              "the two-run positive range is [4,464] u [466,600]")
    positive = set(range(4, 465)) | set(range(466, 601))
    check(len(positive) == 596, "[4,464] u [466,600] has 596 values")
    check(465 not in positive, "465 is the single gap")

    # [C] every local citation of the review exists.
    targets = re.findall(r"\]\(([^)#]+)\)", note)
    check(len(targets) >= 10, "the review carries its key citations")
    for target in targets:
        check((HERE / target).exists(), f"citation exists: {target}")

    # [D] record pins, as exact quotes of the cited notes.
    check("is confirmed only as `L != 465`" in flat(btag),
          "btag audit confirms (MW) only as L != 465")
    check('Any wording saying "(465 included)" is **narrowed to "(465 excluded)"**'
          in flat(btag),
          "btag audit narrows any 465-included wording")
    check("`K <= 800008 (nL + 1)`" in flat(q41),
          "q41 has the guard bound K <= 800008 (nL + 1)")
    check("`preCodeW_runs` composes them: `30 L + 43` steps in total" in flat(q42),
          "q42 proves the 30 L + 43 preprocessing pass")
    check("E43 stays OPEN" in flat(q42), "q42 keeps E43 OPEN")
    check("800045" not in flat(q41) and "800045" not in flat(q42),
          "no merged q41/q42 total constant 800045")
    check("NOTE (2026-12-20): the second route review "
          "[m2-route-review2-506.md](m2-route-review2-506.md) updates the ranking "
          "after the first review's ranks 1-8 were served; it changes no label."
          in flat(gap),
          "the gap map Summary points at this review with its exact NOTE")
    check("m2-route-review-506.md" in gap,
          "the first route review remains cited in the gap map")

    # [E] the ranked list, with the order of the four top packets.
    ranks = re.findall(r"^\*\*(\d+)\. `(O\d|E43)`", note, flags=re.MULTILINE)
    check(len(ranks) == 10, "ten ranked packets")
    check([int(r) for r, _ in ranks] == list(range(1, 11)),
          "the ranks are 1..10 in order")
    leaves = [leaf for _, leaf in ranks]
    check(leaves[:4] == ["O7", "O3", "O1", "O4"],
          "ranks 1-4 serve exactly O7, O3, O1, O4 in this order")
    check(set(leaves) <= {"O1", "O2", "O3", "O4", "O5", "O7", "E43"},
          "every served leaf is an open leaf or E43")
    lines = [line for line in note.splitlines() if re.match(r"^\*\*\d+\. `", line)]
    check("fixed-order blindness" in lines[0], "rank 1 is the fixed-order blindness packet")
    check("E-FORCE" in lines[1], "rank 2 is the E-FORCE short-end packet")
    check("`TB`" in lines[2], "rank 3 is the TB packet")
    check(note.count("refutation-leaning") >= 2,
          "at least one packet is refutation-leaning")

    # [F] no closure claim.
    check("No leaf is closed and M2 is not complete." in note,
          "the review states that no leaf is closed and M2 is not complete")
    for leaf in ("O1", "O2", "O3", "O4", "O5", "O7"):
        check(f"### {leaf}." in note, f"{leaf} has its own entry")
    for leaf in ("O8", "E43"):
        check(f"### {leaf}." in note, f"{leaf} has its own entry")

    print(f"OK: {CHECKS} route-review2 checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
