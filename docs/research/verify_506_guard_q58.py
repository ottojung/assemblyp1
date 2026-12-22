#!/usr/bin/env python3
"""Finite structural and statement-level checks for q58 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

The script does not identify the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised)
and compares each statement exactly:

  * every declaration (``theorem`` or ``lemma``) of ``Noisy5BLGuardLayout``
    is pinned by its exact normalised statement (binders and type up to the
    proof), with a completeness check that rejects a new unpinned declaration
    and a duplicate-name check;
  * the six registered endpoints are pinned in order in ``AssemblyP1.lean``
    and the module import is pinned;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``AUDIT``/``AUDIT-STATUS`` pair quotes
    this packet's review verdict, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note, and the label is
    still ``OPEN``;
  * the note says E43 stays OPEN, records the exact cost
    ``803843 * (n * L + 1)``, the sample-size choice ``2^200 N``, the four
    endpoint names and a complete Ledger;
  * the cross-reference to the source theorem ``e43_global_runsW_all`` in
    ``Noisy5BLGuardRAM52``: its parsed statement is pinned exactly (the
    program ``.seq setupCode49 (globalCode n L)``, the cost bound
    ``803843 * (n * L + 1)`` and the ``GuardIn20Pre50`` input);
  * a statement-level mutation suite (statements, registrations, gap map,
    note) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LAYOUT = ROOT / "AssemblyP1" / "Noisy5BLGuardLayout.lean"
RAM52 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM52.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q58-506.md"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------------------
# source handling
# ---------------------------------------------------------------------------

def strip_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def norm(s: str) -> str:
    return " ".join(s.split())


NAME_END = r"(?![A-Za-z0-9_'])"  # a name may end in an apostrophe: no \b


def declarations(code: str):
    """Yield (name, normalised statement) for every `theorem` or `lemma` at
    line start.

    The statement is the text from the keyword to the first top-level ``:=``
    (inclusive of the keyword and the name), with balanced brackets.
    """
    result = []
    for m in re.finditer(r"^(theorem|lemma)\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
        keyword, name = m.group(1), m.group(2)
        i = m.end()
        depth = 0
        while i < len(code):
            c = code[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and code.startswith(":=", i):
                break
            i += 1
        result.append((name, norm(keyword + " " + name + code[m.end():i])))
    return result


# ---------------------------------------------------------------------------
# exact expected statements of the new module
# ---------------------------------------------------------------------------

EXPECTED = {
    "guardIn20Pre50_at":
        "theorem guardIn20Pre50_at {n L u : ℕ} (hF : GateFacts n L u) "
        "(hL2 : 2 ≤ L) {g : DNARead L} {rr : Fin n → DNARead L} : "
        "GuardIn20Pre50 (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) "
        "(gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) "
        "L n u g rr",
    "gateFacts_witness":
        "theorem gateFacts_witness : GateFacts 140000000 2 3",
    "exists_guardIn20Pre50":
        "theorem exists_guardIn20Pre50 {n L u : ℕ} (hF : GateFacts n L u) "
        "(hL2 : 2 ≤ L) (g : DNARead L) (rr : Fin n → DNARead L) : "
        "∃ st : State (width n L), GuardIn20Pre50 st L n u g rr",
    "e43_global_runsW_all_layout":
        "theorem e43_global_runsW_all_layout {n L u : ℕ} (hF : GateFacts n L u) "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) "
        "(hgate : gate L u n = true) {g : DNARead L} "
        "{rr : Fin n → DNARead L} : ∃ t K, "
        "Runs (.seq setupCode49 (globalCode n L)) "
        "(guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW "
        "(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧ "
        "K ≤ 803843 * (n * L + 1) ∧ "
        "regVal t outOK = "
        "(if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
    "e43_global_runsW_all_from_sample":
        "theorem e43_global_runsW_all_from_sample {N n L u : ℕ} "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) "
        "(hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N "
        "((1 / 2 : ℝ) ^ u)) (hn : 2 ^ 200 * N ≤ n) (g : DNARead L) "
        "(rr : Fin n → DNARead L) : ∃ t K, "
        "Runs (.seq setupCode49 (globalCode n L)) "
        "(guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW "
        "(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧ "
        "K ≤ 803843 * (n * L + 1) ∧ "
        "regVal t outOK = "
        "(if psiOK (AssemblyP1.Noisy5BLGuardGateFromSample."
        "gateFacts_of_feasible_sample hL2 hu3 hN hn).hn0 "
        "(by omega) hL2 u g rr then 1 else 0)",
    "gate_of_feasible_sample_general":
        "theorem gate_of_feasible_sample_general {B N n L : ℕ} {δ : ℝ} "
        "(hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) "
        "(hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 B L N δ) "
        "(hn : 2 ^ 205 * N ≤ n) : "
        "gate L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) n = true",
    "gateFacts_of_feasible_sample_general":
        "theorem gateFacts_of_feasible_sample_general {B N n L : ℕ} {δ : ℝ} "
        "(hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) "
        "(hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 B L N δ) "
        "(hn : 2 ^ 205 * N ≤ n) : "
        "GateFacts n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)",
}

REG = [
    "guardIn20Pre50_at",
    "exists_guardIn20Pre50",
    "e43_global_runsW_all_layout",
    "e43_global_runsW_all_from_sample",
    "gate_of_feasible_sample_general",
    "gateFacts_of_feasible_sample_general",
]

# The review cited by the E43 AUDIT line and its Overall verdict.
REVIEW = "[lean-506-guard-q58-review-506.md](lean-506-guard-q58-review-506.md) §Overall"

REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q58-1..4, E43 stays OPEN**")

# The parsed statement of the source theorem in Noisy5BLGuardRAM52.
RAM52_STATEMENT = (
    "theorem e43_global_runsW_all {n L u : ℕ} (hF : GateFacts n L u) "
    "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) "
    "{g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} "
    "(hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, "
    "Runs (.seq setupCode49 (globalCode n L)) st t K ∧ "
    "K ≤ 803843 * (n * L + 1) ∧ "
    "regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)")

BANNED = re.compile(
    r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom|constant|native_decide|"
    r"implemented_by|unsafe|partial|extern|opaque)(?![A-Za-z0-9_'])")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_layout(text: str) -> None:
    code = strip_comments(text)
    decls = declarations(code)
    names = [name for name, _ in decls]
    check(len(names) == len(set(names)), "duplicate declaration name")
    check(set(names) == set(EXPECTED),
          "declaration set differs: " + repr(sorted(set(names) ^ set(EXPECTED))))
    for name, stmt in decls:
        check(stmt == EXPECTED[name], "statement changed: " + name)
    check("import AssemblyP1.Noisy5BLGuardRAM52\n"
          "import AssemblyP1.Noisy5BLGuardGateFromSample" in code,
          "imports changed")
    check(not BANNED.search(code), "banned keyword in the module")
    # the proof bodies really use the constructed layout / the source theorem
    check("guardIn20Pre50_at hF hL2" in code,
          "the runtime wrapper no longer applies the layout construction")
    check("e43_global_runsW_all hF hL2 hu3 hu6 hgate" in code,
          "the runtime wrapper no longer applies e43_global_runsW_all")


def verify_ram52(text: str) -> None:
    code = strip_comments(text)
    stmts = dict(declarations(code))
    check("e43_global_runsW_all" in stmts, "RAM52 has no e43_global_runsW_all")
    check(stmts["e43_global_runsW_all"] == RAM52_STATEMENT,
          "the RAM52 source statement changed")


def verify_main(text: str) -> None:
    code = strip_comments(text)
    check(code.count("import AssemblyP1.Noisy5BLGuardLayout") == 1,
          "layout import missing or duplicated")
    regs = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardLayout\.([A-Za-z0-9_']+)$",
        code, re.M)
    check(regs == REG, "registration list changed: " + repr(regs))


def map_entry(text: str) -> dict:
    fields: dict[str, list[str]] = {}
    inside = False
    for line in text.splitlines():
        if line.startswith("ENTRY "):
            if inside:
                break
            inside = line.strip() == "ENTRY E43"
            continue
        if inside and re.match(r"^[A-Z][A-Z-]*: ", line):
            key, value = line.split(": ", 1)
            fields.setdefault(key, []).append(value)
    return fields


def note_status(text: str) -> str:
    lines = [line for line in text.splitlines() if line.startswith("STATUS: ")]
    check(len(lines) == 1, "note must have exactly one STATUS line")
    value = lines[0][len("STATUS: "):]
    if value.startswith("<<") and value.endswith(">>"):
        value = value[2:-2]
    return norm(value)


def verify_map(text: str) -> None:
    fields = map_entry(text)
    for key in ("NODE", "LABEL", "AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(key in fields, "E43 missing " + key)
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(fields[key]) == 1, "E43 has %d %s lines" % (len(fields[key]), key))
    check(fields["LABEL"][0] == "OPEN", "E43 label is no longer OPEN")
    check(fields["AUDIT"][0] == REVIEW,
          "E43 AUDIT does not cite the q58 review")
    check(fields["AUDIT-STATUS"][0].strip("<>") == REVIEW_VERDICT,
          "E43 AUDIT-STATUS is not the q58 review verdict")
    check(fields["NOTE"][0] ==
          "[lean-506-guard-q58-506.md](lean-506-guard-q58-506.md) §3. E43",
          "E43 NOTE does not cite the q58 note")
    note = NOTE.read_text()
    status = note_status(note)
    check(norm(fields["STATUS"][0]).strip("<>") == status,
          "E43 STATUS is not the note's STATUS")
    body = section_text(note, "3")
    check(status in body, "E43 STATUS not found in note section 3")


def section_text(text: str, number: str) -> str:
    lines = text.splitlines()
    start = None
    level = None
    for index, line in enumerate(lines):
        m = re.match(r"^ {0,3}(#{1,6})\s+(.*)$", line)
        if m and (norm(m.group(2)) == number or
                  norm(m.group(2)).startswith(number + ". ")):
            start, level = index, len(m.group(1))
            break
    if start is None:
        return ""
    end = len(lines)
    for index in range(start + 1, len(lines)):
        m = re.match(r"^ {0,3}(#{1,6})\s+", lines[index])
        if m and len(m.group(1)) <= level:
            end = index
            break
    return norm("\n".join(lines[start + 1:end]))


def verify_note(text: str) -> None:
    check("E43 stays OPEN" in text, "note does not say E43 stays OPEN")
    check("803843 * (n * L + 1)" in text, "note misses the cost bound")
    check("2^200 N" in text, "note misses the sample-size choice")
    check("2^205 N" in text, "note misses the general-delta sample size")
    check("2^205" in text, "note misses the general-delta constant")
    for name in REG:
        check(name in text, "note misses endpoint " + name)
    check("## Ledger" in text, "note has no Ledger")
    ledger = text.split("## Ledger", 1)[1]
    for field in ("Question.", "Result.", "Epistemic class.", "Assumptions.",
                  "Evidence.", "Failed approaches.", "Recommended next packet.",
                  "Branch and commit."):
        check(field in ledger, "ledger misses " + field)


# ---------------------------------------------------------------------------
# mutation suite
# ---------------------------------------------------------------------------

def mutated(text: str, old: str, new: str) -> str:
    check(text.count(old) >= 1, "mutation target missing: " + old)
    return text.replace(old, new)


def reject(verify, text: str, msg: str) -> None:
    global CHECKS, MUTATIONS
    saved = CHECKS
    try:
        verify(text)
    except Fail:
        MUTATIONS += 1
    else:
        raise Fail("mutation survived: " + msg)
    finally:
        CHECKS = saved


def mutations() -> None:
    layout = LAYOUT.read_text()
    main = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()

    # statement-level mutations of the new module
    reject(verify_layout, mutated(layout, "K ≤ 803843 * (n * L + 1)",
                                  "K ≤ 803844 * (n * L + 1)"),
           "cost constant")
    reject(verify_layout, mutated(layout, "2 ^ 200 * N ≤ n", "2 ^ 201 * N ≤ n"),
           "sample-size exponent")
    reject(verify_layout, mutated(layout, "Feasible5 L L N", "Feasible5 L (L + 1) N"),
           "Feasible5 parameters")
    reject(verify_layout, mutated(layout, "2 ^ 205 * N ≤ n", "2 ^ 204 * N ≤ n"),
           "general-delta exponent")
    reject(verify_layout, mutated(layout, "(hBL : L ≤ B)", "(hBL : B ≤ L)"),
           "general-delta B hypothesis")
    reject(verify_layout,
           mutated(layout, "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2",
                   "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1"),
           "general-delta exponent shift")
    reject(verify_layout, mutated(layout, "(hL2 : 2 ≤ L)", "(hL2 : 3 ≤ L)"),
           "weakened length hypothesis")
    reject(verify_layout, mutated(layout, "(2 * 56 ^ (L - 1))", "(2 * 56 ^ L)"),
           "B2 exponent")
    reject(verify_layout, mutated(layout, "GuardIn20Pre50 st L n u g rr",
                                  "GuardIn20Pre50 st L n (u + 1) g rr"),
           "layout parameters")
    reject(verify_layout, mutated(layout, "theorem gateFacts_witness : GateFacts 140000000 2 3",
                                  "theorem gateFacts_witness : GateFacts 140000000 2 4"),
           "witness")
    reject(verify_layout, mutated(layout, "theorem exists_guardIn20Pre50",
                                  "theorem exists_guardIn20Pre50'"),
           "renamed declaration")
    reject(verify_layout, layout.replace(
        "theorem exists_guardIn20Pre50",
        "theorem extra_endpoint : True := by trivial\n\ntheorem exists_guardIn20Pre50", 1),
        "unpinned declaration")
    reject(verify_layout, mutated(layout, "  e43_global_runsW_all hF hL2 hu3 hu6 hgate",
                                  "  e43_global_runsW52 hF hL2 hu3 hu6 hgate 18"), 
           "wrong source theorem")
    reject(verify_layout, mutated(layout, "import AssemblyP1.Noisy5BLGuardRAM52\n",
                                  "import AssemblyP1.Noisy5BLGuardRAM51\n"),
           "import")
    reject(verify_layout, layout.replace(
        "theorem exists_guardIn20Pre50",
        "lemma extra_lemma : True := trivial\n\ntheorem exists_guardIn20Pre50", 1),
        "unpinned lemma")

    # the source statement in RAM52 is pinned exactly
    ram52 = RAM52.read_text()
    reject(verify_ram52, mutated(ram52, "(hF : GateFacts n L u)",
                                 "(hF : GateFacts n L (u + 1))"),
           "RAM52 statement parameters")

    # registration mutations
    reject(verify_main, mutated(main,
        "#print axioms AssemblyP1.Noisy5BLGuardLayout.guardIn20Pre50_at\n", ""),
        "missing registration")
    reject(verify_main, mutated(main,
        "#print axioms AssemblyP1.Noisy5BLGuardLayout.exists_guardIn20Pre50\n",
        "#print axioms AssemblyP1.Noisy5BLGuardLayout.exists_guardIn20Pre50\n"
        "#print axioms AssemblyP1.Noisy5BLGuardLayout.exists_guardIn20Pre50\n"),
        "duplicated registration")
    reject(verify_main, mutated(main,
        "#print axioms AssemblyP1.Noisy5BLGuardLayout.exists_guardIn20Pre50",
        "#print axioms AssemblyP1.Noisy5BLGuardLayout.gateFacts_witness"),
        "wrong registration")
    reject(verify_main, mutated(main, "import AssemblyP1.Noisy5BLGuardLayout\n", ""),
           "missing import")

    # gap-map mutations
    reject(verify_map, mutated(gap, "STATUS: <<E43 stays OPEN,",
                               "STATUS: <<E43 is proved,"),
           "STATUS changed to proved")
    reject(verify_map, mutated(gap, "NOTE: [lean-506-guard-q58-506.md]",
                               "NOTE: [lean-506-guard-q57-506.md]"),
           "NOTE re-pointed")
    reject(verify_map, mutated(gap, "AUDIT: " + REVIEW,
                               "AUDIT: [lean-506-guard-q57-review-506.md]"
                               "(lean-506-guard-q57-review-506.md) §Overall"),
           "AUDIT re-pointed")
    reject(verify_map, mutated(gap, "E43 stays OPEN**>>", "E43 is proved**>>"),
           "AUDIT-STATUS weakened")
    reject(verify_map, mutated(gap, "LABEL: OPEN\n", "LABEL: CONDITIONAL\n"),
           "label")

    # note mutations
    reject(verify_note, mutated(note, "803843 * (n * L + 1)",
                                "803844 * (n * L + 1)"), "note cost")
    reject(verify_note, mutated(note, "E43 stays OPEN", "E43 is closed"),
           "note status")
    reject(verify_note, mutated(note, "## Ledger", "## Appendix"), "note ledger")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    try:
        verify_layout(LAYOUT.read_text())
        verify_ram52(RAM52.read_text())
        verify_main(MAIN.read_text())
        verify_map(MAP.read_text())
        verify_note(NOTE.read_text())
        mutations()
    except Fail as exc:
        print("FAIL: " + str(exc))
        return 1
    print("OK: %d checks, %d mutations rejected" % (CHECKS, MUTATIONS))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
