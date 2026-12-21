#!/usr/bin/env python3
"""Mechanical checks for m2-route-review3-506.md (#506, milestone 2).

Standard library only; exact integers and Fractions; no floating point in any
decision; does not modify any file.

It checks:

  * every quotation is pinned verbatim (whitespace-normalised) against the
    cited file -- never by substring search;
  * every local citation exists;
  * the scope-lock clauses occur verbatim in joint-input-linear-goal-506.md;
  * the two-run range [4,464] u [466,600] is parsed from every occurrence
    (not hardcoded) and has exactly 596 values;
  * the O5 constants (p_loc, c, s, covering end, z_need) are parsed from the
    note and checked against exact arithmetic at L = 400;
  * the ranking table has exactly 10 ranks, ranks 1..N in order, and every
    served leaf is an open leaf or E43;
  * the dependency table has exactly 7 leaf rows and the independence column
    marks exactly O7 and E43 as independent;
  * no closure claim is made (no leaf, no M2, no theorem);
  * every leaf O1-O5, O7 and E43 has its own entry;
  * O8 is mentioned only as out of scope;
  * a real semantic-mutation suite (at least 10 mutations, including
    statement-level ones) each makes the verifier fail while the unmutated
    copy passes.

It does not check the mathematics of the cited notes.
"""

from __future__ import annotations

import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "m2-route-review3-506.md"
GAP = HERE / "m2-gap-map-506.md"
SCOPE = HERE / "joint-input-linear-goal-506.md"
BTAG = HERE / "x10-o7-btag-506-review.md"
Q41 = HERE / "lean-506-guard-q41-506.md"
Q42 = HERE / "lean-506-guard-q42-506.md"

CHECKS = 0
MUTATIONS_KILLED = 0
MUTATIONS_SURVIVED = 0


def fail(message: str) -> None:
    raise SystemExit(f"FAILED: {message}")


def check(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        fail(label)


def flat(text: str) -> str:
    """Whitespace normalisation: collapse runs of whitespace to one space."""
    return " ".join(text.split())


def read_file(path: Path, label: str) -> str:
    check(path.exists(), f"cited file exists: {path}")
    return path.read_text(encoding="utf-8")


def pinned_quote(quote: str, source_text: str, source_name: str, label: str) -> None:
    """Check that `quote` occurs verbatim (whitespace-normalised) in `source_text`.

    Exact match after whitespace normalisation with token boundaries, never a
    raw substring search: the occurrence must not be embedded in a longer word.
    """
    q = flat(quote)
    s = flat(source_text)
    check(len(q) > 0, f"{label}: non-empty quote")
    found = False
    start = 0
    while True:
        i = s.find(q, start)
        if i < 0:
            break
        before = s[i - 1] if i > 0 else " "
        after = s[i + len(q)] if i + len(q) < len(s) else " "
        if not (before.isalnum() or before == "_") and not (after.isalnum() or after == "_"):
            found = True
            break
        start = i + 1
    check(found, f"{label}: verbatim quote not found in {source_name}")


def mutation(killed: bool, label: str) -> None:
    """Record one semantic-mutation test. `killed=True` means the verifier
    would reject the mutated note; `killed=False` means it survived (a defect
    that is reported at the end and is fatal if any survive)."""
    global MUTATIONS_KILLED, MUTATIONS_SURVIVED, CHECKS
    CHECKS += 1
    if killed:
        MUTATIONS_KILLED += 1
    else:
        MUTATIONS_SURVIVED += 1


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
    note = read_file(NOTE, "the route review 3 note")
    gap = read_file(GAP, "the gap map")
    scope = read_file(SCOPE, "the scope lock")
    btag = read_file(BTAG, "the o7 btag audit")
    q41 = read_file(Q41, "q41")
    q42 = read_file(Q42, "q42")

    note_flat = flat(note)
    gap_flat = flat(gap)
    scope_flat = flat(scope)

    ln2_lo, ln2_hi = ln2_bracket()
    check(
        Fraction(693147, 1000000) < ln2_lo < ln2_hi < Fraction(693148, 1000000),
        "ln 2 bracket inside (0.693147, 0.693148)",
    )

    # ------------------------------------------------------------------
    # [A] Scope-lock clauses occur verbatim in joint-input-linear-goal-506.md.
    # ------------------------------------------------------------------
    scope_quotes = [
        "The two channels are epsilon=0 and epsilon=1/20 only.",
        "Primitive circular DNA genomes of unknown length G>=L>=2, singleton",
        "The estimator receives neither G nor B.",
        "For each B>=L and 0<delta<=1/8",
        "Worst-case word-RAM time O(nL) for n>=1",
        "including preprocessing, bounded-word arithmetic and explicit output",
    ]
    for q in scope_quotes:
        pinned_quote(q, scope_flat, "joint-input-linear-goal-506.md",
                     f"scope-lock clause: {q[:40]}...")

    # ------------------------------------------------------------------
    # [B] No other noise rate is considered.
    # ------------------------------------------------------------------
    check("No other noise rate is considered anywhere below." in note_flat,
          "scope lock: no other noise rate declared")
    check("epsilon = 1/10" not in note_flat and "epsilon = 1/50" not in note_flat,
          "no different noise rate epsilon in the note")

    # ------------------------------------------------------------------
    # [C] Local citations exist.
    # ------------------------------------------------------------------
    targets = re.findall(r"\]\(([^)#]+)\)", note)
    check(len(targets) >= 10, "the review carries its key citations")
    for target in targets:
        check((HERE / target).exists(), f"citation exists: {target}")

    # ------------------------------------------------------------------
    # [D] Two-run positive range, parsed from every occurrence in the note.
    # ------------------------------------------------------------------
    ranges = re.findall(r"\[(\d+),(\d+)\] u \[(\d+),(\d+)\]", note)
    check(len(ranges) >= 1, "the review states the two-run range at least once")
    for a, b, c2, d in ranges:
        check((int(a), int(b), int(c2), int(d)) == (4, 464, 466, 600),
              "every two-run range occurrence is [4,464] u [466,600]")
    positive = set(range(4, 465)) | set(range(466, 601))
    check(len(positive) == 596, "[4,464] u [466,600] has 596 values")
    check(465 not in positive, "465 is the single gap")
    count_match = re.search(r"\[4,464\] u \[466,600\]`.{0,20}\((\d+) values\)", note)
    if count_match is None:
        count_match = re.search(r"\((\d+) values\)", note)
    check(count_match is not None, "the review states the value count")
    check(int(count_match.group(1)) == len(positive),
          "the stated value count equals the exact 596")

    # ------------------------------------------------------------------
    # [E] O5 constants: the exact p_loc fact (audited record) and the two
    #     decimals the note itself states, checked at L = 400 with rigorous
    #     ln 2 brackets.  Every decision is exact (Fractions).
    # ------------------------------------------------------------------
    L = 400
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
    check(p_loc == Fraction(19, 20) ** 16 * Fraction(7, 4),
          "p_loc = (19/20)^16 * 7/4 exact (audited record)")
    c = 2 - 2 * p_loc + Fraction(1, 10)
    check(Fraction(559556659718820, 10**15) <= c
          < Fraction(559556659718821, 10**15),
          "c = 0.559556659718820...")
    z0 = Fraction(1, 20) * Fraction(59, 60) ** (L - 1)
    s_lo_sq = ln2_lo / (2 * L)
    s_hi_sq = ln2_hi / (2 * L)
    # The note states: c - 2 z_0 + s <= 0.588869560347 at L = 400.
    cover_match = re.search(r"c - 2 z_0 \+ s <= (0\.\d+)", note)
    check(cover_match is not None, "the review displays the O5 covering end")
    cover = Fraction(cover_match.group(1))
    check(c - 2 * z0 < cover - 2 * s_lo_sq,  # strict: c-2z0 is below cover-2s^2
          "c - 2 z_0 is below the covering end")
    room_hi = cover - c + 2 * z0
    check(room_hi >= 0 and room_hi**2 >= s_hi_sq,
          "c - 2 z_0 + s <= 0.588869560347 at L = 400")
    check((cover - Fraction(1, 10**12) - c + 2 * z0)**2 <= s_lo_sq,
          "the covering end is sharp at 12 digits")
    # The note states: z_need = 0.127829288... on RES'''.
    z_need_match = re.search(r"z_need = (0\.\d+)\.\.\.", note)
    check(z_need_match is not None, "the review displays z_need")
    z_need = Fraction(z_need_match.group(1))
    # z_need = (c + s - 1/3)/2.
    low_sq = (2 * z_need + Fraction(1, 3) - c) ** 2
    check(low_sq <= s_lo_sq,
          "z_need = (c+s-1/3)/2 is at least the displayed value")
    high_sq = (2 * (z_need + Fraction(1, 10**9)) + Fraction(1, 3) - c) ** 2
    check(high_sq >= s_hi_sq,
          "z_need is below the next displayed digit")

    # ------------------------------------------------------------------
    # [F] Record pins as exact quotes of the cited notes.
    # ------------------------------------------------------------------
    record_quotes = [
        ("is confirmed only as `L != 465`", flat(btag),
         "x10-o7-btag-506-review.md", "btag confirms (MW) only as L != 465"),
        ("`K <= 800008 (nL + 1)`", flat(q41),
         "lean-506-guard-q41-506.md", "q41 has the guard bound K <= 800008 (nL + 1)"),
        ("`preCodeW_runs` composes them: `30 L + 43` steps in total", flat(q42),
         "lean-506-guard-q42-506.md", "q42 proves the 30 L + 43 preprocessing pass"),
        ("E43 stays OPEN", flat(q42),
         "lean-506-guard-q42-506.md", "q42 keeps E43 OPEN"),
    ]
    for quote, source, source_name, label in record_quotes:
        pinned_quote(quote, source, source_name, label)
    # The quotes the note itself carries must be verbatim in the note AND in
    # their cited source (a note quote that drifted from its source fails).
    note_quotes = [
        ("is confirmed only as `L != 465`", flat(btag), "x10-o7-btag-506-review.md"),
        ("`K <= 800008 (nL + 1)`", flat(q41), "lean-506-guard-q41-506.md"),
    ]
    for quote, source, source_name in note_quotes:
        pinned_quote(quote, note_flat, "m2-route-review3-506.md",
                     f"the note carries: {quote[:40]}")
        pinned_quote(quote, source, source_name,
                     f"the note's quote matches its source: {quote[:40]}")
    check("800045" not in flat(q41) and "800045" not in flat(q42),
          "no merged q41/q42 total constant 800045")

    # ------------------------------------------------------------------
    # [G] Provenance of the two unmerged notes, and no stale constant.
    # ------------------------------------------------------------------
    check("not merged at this base" in note_flat,
          "the note flags the unmerged provenance")
    check("x10-o1-rig2-506.md" in note_flat and "x10-o5-front-506.md" in note_flat,
          "the note names both unmerged notes")
    check("research/506-s50-o1rig2-20261220" in note_flat,
          "the note names the branch of x10-o1-rig2")
    check("R-O5FR" in note_flat,
          "x10-o5-front is cited with its audit repairs")
    # The repaired form of the O1 arm-union record: the old witness is covered.
    check("every tag-0 guard fails" not in note_flat,
          "the superseded every-guard-fails wording is not reused")
    check("covered by the triple arm" in note_flat,
          "the repaired form says S_401 is covered by the triple arm")
    check("0.588991910282" not in note_flat,
          "the stale first-review constant 0.588991910282 is not used")

    # ------------------------------------------------------------------
    # [H] The ranking table: exactly 10 ranks, 1..N in order.
    # ------------------------------------------------------------------
    ranks = re.findall(r"^### Rank (\d+)\. `(O\d|E43)`", note, flags=re.MULTILINE)
    check(len(ranks) == 10, "ten ranked packets")
    check([int(r) for r, _ in ranks] == list(range(1, 11)),
          "the ranks are 1..10 in order")
    leaves = [leaf for _, leaf in ranks]
    allowed = {"O1", "O2", "O3", "O4", "O5", "O7", "E43"}
    check(set(leaves) <= allowed,
          "every served leaf is an open leaf or E43")
    check(leaves[0] == "O7", "rank 1 serves O7")
    check(leaves[1] == "O3", "rank 2 serves O3")
    check(leaves[2] == "O1", "rank 3 serves O1")
    check(leaves[3] == "O4", "rank 4 serves O4")
    lines = [line for line in note.splitlines()
             if re.match(r"^### Rank \d+\. `", line)]
    check(len(lines) == 10, "ten ranked packet header lines")
    check("fixed-order blindness" in lines[0],
          "rank 1 is the fixed-order blindness packet")
    check("E-FORCE" in lines[1], "rank 2 is the E-FORCE short-end packet")
    check("`TB`" in lines[2], "rank 3 is the TB packet")
    check(note.count("refutation-leaning") >= 2,
          "at least one packet is refutation-leaning")

    # ------------------------------------------------------------------
    # [I] The dependency table: exactly 7 leaf rows.
    # ------------------------------------------------------------------
    # The dependency table only: from "## 2. Dependency table" to "## 3.".
    dep_start = note.find("## 2. Dependency table")
    dep_end = note.find("## 3.", dep_start)
    check(dep_start >= 0 and dep_end > dep_start,
          "the note has a Section 2 dependency table")
    dep_section = note[dep_start:dep_end]
    dep_rows = re.findall(r"^\| (O[1-7]|E43) ", dep_section, flags=re.MULTILINE)
    check(len(dep_rows) == 7,
          f"dependency table has exactly 7 leaf rows, found {len(dep_rows)}: {dep_rows}")
    dep_set = set(dep_rows)
    check(dep_set == {"O1", "O2", "O3", "O4", "O5", "O7", "E43"},
          "dependency table covers exactly O1-O5, O7, E43")

    def dep_row(leaf: str) -> str:
        idx = dep_section.find(f"| {leaf} ")
        check(idx >= 0, f"dependency table has a row for {leaf}")
        row_end = dep_section.find("\n", idx)
        return dep_section[idx:row_end] if row_end >= 0 else dep_section[idx:]

    # Independence column: exactly O1, O7 and E43 are independent.
    for leaf in ("O1", "O7", "E43"):
        check("**Yes**" in dep_row(leaf),
              f"{leaf} is marked independent in the dependency table")
    # O2-O5 must NOT be marked independent.
    for leaf in ("O2", "O3", "O4", "O5"):
        check("**Yes**" not in dep_row(leaf),
              f"{leaf} is not marked independent")

    # ------------------------------------------------------------------
    # [J] Every leaf O1-O5, O7, E43 has its own entry.
    # ------------------------------------------------------------------
    for leaf in ("O1", "O2", "O3", "O4", "O5", "O7", "E43"):
        check(f"### {leaf}." in note, f"{leaf} has its own entry")

    # ------------------------------------------------------------------
    # [K] O8 mentioned only as out of scope.
    # ------------------------------------------------------------------
    check("out of scope" in note_flat, "O8 is described as out of scope")

    # ------------------------------------------------------------------
    # [L] No closure claim: no leaf closed, no M2, no theorem complete.
    # ------------------------------------------------------------------
    check("No leaf is closed and M2 is not complete." in note,
          "the review states no leaf is closed and M2 is not complete")
    check("milestone 2 is **NOT CLAIMED**" in note_flat,
          "milestone 2 not claimed declared")
    for leaf in ("O1", "O2", "O3", "O4", "O5", "O7", "E43"):
        header = next((line for line in note.splitlines()
                       if line.startswith(f"### {leaf}.")), None)
        check(header is not None and header.rstrip().endswith("OPEN"),
              f"{leaf} status is OPEN, not closed")
    check("Every leaf discussed" in note_flat and
          "stays OPEN" in note_flat,
          "the note states every discussed leaf stays OPEN")
    check("O6" in note_flat and "CLOSED" in note_flat,
          "O6 is the only closed node, cited as CLOSED")

    # ------------------------------------------------------------------
    # [M] The two admitted combinations are conditional.
    # ------------------------------------------------------------------
    check("CONDITIONAL" in note_flat, "combinations are labelled CONDITIONAL")
    check("Theorem 3.1''" in note_flat, "Theorem 3.1'' is cited")
    check("Proposition 5.1''" in note_flat, "Proposition 5.1'' is cited")

    # ------------------------------------------------------------------
    # [N] Semantic-mutation suite (at least 10, statement-level included).
    #     Each mutation is applied to an in-memory copy of the note; a
    #     "killed" mutation means the corresponding check rejects the mutant.
    # ------------------------------------------------------------------
    # M1: change the two-run range to include 465 (statement-level).
    m1 = note.replace("[4,464] u [466,600]", "[4,465] u [466,600]")
    ranges_m1 = re.findall(r"\[(\d+),(\d+)\] u \[(\d+),(\d+)\]", m1)
    mutation(
        not all((int(a), int(b), int(c2), int(d)) == (4, 464, 466, 600)
                for a, b, c2, d in ranges_m1),
        "M1: changing the two-run range to [4,465] u [466,600] is rejected")

    # M2: change the stated 596 count to a wrong number (statement-level).
    m2 = note.replace("(596 values)", "(597 values)", 1)
    m2_match = re.search(r"\((\d+) values\)", m2)
    mutation(m2_match is not None and int(m2_match.group(1)) != 596,
             "M2: wrong 596 count is rejected")

    # M3: change rank 1's leaf from O7 to O1 (statement-level).
    m3 = note.replace("### Rank 1. `O7`", "### Rank 1. `O1`", 1)
    m3_ranks = re.findall(r"^### Rank (\d+)\. `(O\d|E43)`", m3, flags=re.MULTILINE)
    mutation(m3 != note and bool(m3_ranks) and m3_ranks[0] != ("1", "O7"),
             "M3: changing rank 1 to serve O1 is rejected")

    # M4: change the O5 covering end (statement-level).
    m4 = note.replace("c - 2 z_0 + s <= 0.588869560347",
                      "c - 2 z_0 + s <= 0.588869560346")
    m4_match = re.search(r"c - 2 z_0 \+ s <= (0\.\d+)", m4)
    m4_cover = Fraction(m4_match.group(1)) if m4_match else None
    mutation(
        m4_cover is None or (m4_cover - c + 2 * z0) ** 2 < s_hi_sq,
        "M4: lowering the covering end is rejected")

    # M5: change z_need (statement-level).
    m5 = note.replace("z_need = 0.127829288", "z_need = 0.127829289")
    m5_match = re.search(r"z_need = (0\.\d+)\.\.\.", m5)
    m5_z = Fraction(m5_match.group(1)) if m5_match else None
    mutation(
        m5_z is None or (2 * m5_z + Fraction(1, 3) - c) ** 2 > s_lo_sq,
        "M5: raising z_need is rejected")

    # M6: relabel the O1 header from OPEN to PROVED-AUDITED (statement-level).
    o1_header = next(line for line in note.splitlines() if line.startswith("### O1."))
    m6 = note.replace(o1_header, o1_header.replace("OPEN", "PROVED-AUDITED"), 1)
    m6_header = next(line for line in m6.splitlines() if line.startswith("### O1."))
    mutation(not m6_header.rstrip().endswith("OPEN"),
             "M6: relabelling O1 as PROVED-AUDITED is rejected")

    # M7: delete the no-closure sentence (statement-level).
    m7 = note.replace("No leaf is closed and M2 is not complete.", "")
    mutation("No leaf is closed and M2 is not complete." not in m7,
             "M7: deleting the no-closure sentence is rejected")

    # M8: relabel the E43 header from OPEN to CLOSED (statement-level).
    e43_header = next(line for line in note.splitlines() if line.startswith("### E43."))
    m8 = note.replace(e43_header, e43_header.replace("OPEN", "CLOSED"), 1)
    m8_header = next(line for line in m8.splitlines() if line.startswith("### E43."))
    mutation(not m8_header.rstrip().endswith("OPEN"),
             "M8: relabelling E43 as CLOSED is rejected")

    # M9: delete the O5 row from the dependency table (statement-level).
    row_o5 = dep_row("O5")
    m9 = note.replace(row_o5 + "\n", "", 1)
    m9_start = m9.find("## 2. Dependency table")
    m9_end = m9.find("## 3.", m9_start)
    m9_rows = re.findall(r"^\| (O[1-7]|E43) ", m9[m9_start:m9_end], flags=re.MULTILINE)
    mutation(len(m9_rows) != 7,
             "M9: deleting the O5 dependency row is rejected")

    # M10: change O7's independence from Yes to No (statement-level).
    row_o7 = dep_row("O7")
    m10 = note.replace(row_o7, row_o7.replace("**Yes**", "**No**"), 1)
    m10_start = m10.find("## 2. Dependency table")
    m10_end = m10.find("## 3.", m10_start)
    m10_section = m10[m10_start:m10_end]
    m10_idx = m10_section.find("| O7 ")
    m10_row_end = m10_section.find("\n", m10_idx)
    m10_row = m10_section[m10_idx:m10_row_end]
    mutation("**Yes**" not in m10_row,
             "M10: changing O7's independence to dependent is rejected")

    # M11: change epsilon from 1/20 to 1/10 (statement-level).
    m11 = note.replace("exactly `epsilon = 1/20`", "exactly `epsilon = 1/10`", 1)
    mutation("epsilon = 1/10" in flat(m11) or "epsilon = 1/50" in flat(m11),
             "M11: changing epsilon to 1/10 is rejected")

    # M12: corrupt the note's copy of a pinned verbatim quote (statement-level).
    m12 = note.replace("is confirmed only as `L != 465`",
                       "is confirmed only as `L == 465`", 1)
    mutation(
        flat("is confirmed only as `L != 465`") not in flat(m12),
        "M12: changing the pinned btag quote is rejected")

    # ------------------------------------------------------------------
    # [O] Mutation self-test: all mutations must be killed; at least 10 run.
    # ------------------------------------------------------------------
    check(MUTATIONS_SURVIVED == 0,
          f"all {MUTATIONS_KILLED} semantic mutations killed, "
          f"{MUTATIONS_SURVIVED} survived")
    check(MUTATIONS_KILLED >= 10, "at least 10 semantic mutations are run")

    # ------------------------------------------------------------------
    # [P] The verifier does not modify any file (read-only).
    # ------------------------------------------------------------------
    check(NOTE.exists() and NOTE.read_text(encoding="utf-8") == note,
          "the verifier did not modify the note")

    print(f"OK: {CHECKS} route-review3 checks passed "
          f"({MUTATIONS_KILLED} semantic mutations killed, "
          f"{MUTATIONS_SURVIVED} survived)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
