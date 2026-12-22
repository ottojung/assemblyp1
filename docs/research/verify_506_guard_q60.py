#!/usr/bin/env python3
"""Finite structural and statement-level checks for q60 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

The script does not identify the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised)
and compares each declaration exactly:

  * both theorems of ``Noisy5BLGuardCapstone`` are pinned by their exact
    normalised statements, with a completeness check that rejects a new
    unpinned declaration and a duplicate-name check;
  * the source statements this packet reads are pinned exactly:
    ``Noisy5BLGuardSampleSize.feasible5_sampleSize`` and the capstone
    ``Noisy5BLGuardSampleSize.e43_global_runsW_all_general``, plus the
    ``sampleSize`` definition;
  * the registered endpoint is pinned in ``AssemblyP1.lean`` and the module
    import is pinned;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line; the ``AUDIT``/``AUDIT-STATUS`` pair is the
    q59 review's, the ``NOTE`` cites this packet's note Section 3, the
    ``STATUS`` is the one in the note, and the label is still ``OPEN``;
  * the note says E43 stays OPEN, records the endpoint, the runtime bound,
    the ``2^205`` sample-size choice and the ``u - 3`` obstruction, and has a
    complete Ledger;
  * a statement-level mutation suite (module, source statements,
    registration, gap map, note) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardCapstone.lean"
SAMPLE = ROOT / "AssemblyP1" / "Noisy5BLGuardSampleSize.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q60-506.md"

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


def definitions(code: str):
    """Yield (name, normalised full text) for every `def` at line start."""
    result = []
    for m in re.finditer(r"^(?:noncomputable )?def\s+([A-Za-z0-9_']+)" + NAME_END,
                         code, re.M):
        j = code.find("\n\n", m.end())
        end = len(code) if j < 0 else j
        result.append((m.group(1), norm(code[m.start():end])))
    return result


# ---------------------------------------------------------------------------
# exact expected statements
# ---------------------------------------------------------------------------

EXPECTED = {
    "e43_guardSampleSize_general":
        "theorem e43_guardSampleSize_general {n L : ℕ} {δ : ℝ} (hL2 : 2 ≤ L) (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hn : 2 ^ 205 * sampleSize L δ ≤ n) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) (guardState n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) (2 * 56 ^ (L - 1)) (rbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) (gbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) cbW (gBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) (qBaseW n L) (bndBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) g rr) t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK (gateFacts_of_feasible_sample_general hL2 le_rfl hδ0 (le_of_lt hδ8) (feasible5_sampleSize hL2 hδ0 (le_of_lt hδ8)) hn).hn0 (by omega) hL2 (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) g rr then 1 else 0)",
    "vumFits_at_u34_of_gateSmall_any":
        "theorem vumFits_at_u34_of_gateSmall_any {n L u : ℕ} (hgate : gateSmall L (u + 34) n = true) (hL : 2 ≤ L) (r : Fin n → DNARead L) (g : DNARead L) : VumFits n L (u + 34) r g",
}

EXPECTED_SOURCE = {
    "feasible5_sampleSize":
        "theorem feasible5_sampleSize {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) : Feasible5 L L (sampleSize L δ) δ",
    "e43_global_runsW_all_general":
        "theorem e43_global_runsW_all_general {B N n L : ℕ} {δ : ℝ} (hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hN : Feasible5 B L N δ) (hn : 2 ^ 205 * N ≤ n) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) (guardState n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) (2 * 56 ^ (L - 1)) (rbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) (gbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) cbW (gBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) (qBaseW n L) (bndBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) g rr) t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK (gateFacts_of_feasible_sample_general hL2 hBL hδ0 (le_of_lt hδ8) hN hn).hn0 (by omega) hL2 (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) g rr then 1 else 0)",
}

EXPECTED_DEFS = {
    "sampleSize":
        "noncomputable def sampleSize (L : ℕ) (δ : ℝ) : ℕ := Nat.ceil (14000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)))",
}

REG = ["e43_guardSampleSize_general"]

# The review cited by the E43 AUDIT line and its Overall verdict (q60).
REVIEW = "[lean-506-guard-q60-review-506.md](lean-506-guard-q60-review-506.md) §Overall"

REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q60-1..3, E43 stays OPEN**")

# The q60 note citation of the E43 NOTE line.
NOTE_CITATION = "[lean-506-guard-q60-506.md](lean-506-guard-q60-506.md) §3. E43"

BANNED = re.compile(
    r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom|constant|native_decide|"
    r"implemented_by|unsafe|partial|extern|opaque)(?![A-Za-z0-9_'])")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_module(text: str) -> None:
    code = strip_comments(text)
    decls = declarations(code)
    names = [name for name, _ in decls]
    check(len(names) == len(set(names)), "duplicate declaration name")
    check(set(names) == set(EXPECTED),
          "declaration set differs: " + repr(sorted(set(names) ^ set(EXPECTED))))
    for name, stmt in decls:
        check(stmt == EXPECTED[name], "statement changed: " + name)
    defs = definitions(code)
    check(defs == [], "unexpected definition in the module")
    extra = re.findall(
        r"^(?:@\[[^\n]*\]\s*)?(?:private |protected |noncomputable )*"
        r"(instance|structure|class|inductive|abbrev|example)\b", code, re.M)
    check(extra == [], "unexpected declaration: " + repr(extra))
    check(code.count("import AssemblyP1.Noisy5BLGuardSampleSize") == 1,
          "import missing or duplicated")
    check(not BANNED.search(code), "banned keyword in the module")
    # the proofs really use the sources they claim
    check("e43_global_runsW_all_general hL2 le_rfl hδ0 hδ8" in code,
          "the endpoint no longer applies the general capstone at B = L")
    check("feasible5_sampleSize hL2 hδ0 (le_of_lt hδ8)" in code,
          "the endpoint no longer discharges Feasible5 with sampleSize")
    check("vumFits_of_gateSmall hgate hL (by omega)" in code,
          "the diagnostic no longer applies vumFits_of_gateSmall")


def verify_source(text: str) -> None:
    code = strip_comments(text)
    stmts = dict(declarations(code))
    for name, expected in EXPECTED_SOURCE.items():
        check(name in stmts, "sample-size module has no " + name)
        check(stmts[name] == expected, "source statement changed: " + name)
    defs = dict(definitions(code))
    check(defs.get("sampleSize") == EXPECTED_DEFS["sampleSize"],
          "the sampleSize definition changed")


def verify_main(text: str) -> None:
    code = strip_comments(text)
    check(code.count("import AssemblyP1.Noisy5BLGuardCapstone") == 1,
          "capstone import missing or duplicated")
    regs = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardCapstone\.([A-Za-z0-9_']+)$",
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


def verify_map(text: str) -> None:
    fields = map_entry(text)
    for key in ("NODE", "LABEL", "AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(key in fields, "E43 missing " + key)
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(fields[key]) == 1, "E43 has %d %s lines" % (len(fields[key]), key))
    check(fields["LABEL"][0] == "OPEN", "E43 label is no longer OPEN")
    check(fields["AUDIT"][0] == REVIEW, "E43 AUDIT does not cite the q59 review")
    check(fields["AUDIT-STATUS"][0].strip("<>") == REVIEW_VERDICT,
          "E43 AUDIT-STATUS is not the q59 review verdict")
    check(fields["NOTE"][0] == NOTE_CITATION,
          "E43 NOTE does not cite the q60 note")
    note = NOTE.read_text()
    status = note_status(note)
    check(norm(fields["STATUS"][0]).strip("<>") == status,
          "E43 STATUS is not the note's STATUS")
    body = section_text(note, "3")
    check(status in body, "E43 STATUS not found in note section 3")


def verify_note(text: str) -> None:
    check("E43 stays OPEN" in text, "note does not say E43 stays OPEN")
    check("e43_guardSampleSize_general" in text,
          "note misses the registered endpoint")
    check("803843 (n L + 1)" in text, "note misses the runtime bound")
    check("2^205" in text, "note misses the general sample size")
    check("sampleSize" in text, "note misses the sampleSize definition")
    check("umSmallStage_runs" in text, "note misses the obstruction stage")
    check("u - 3" in text, "note misses the obstruction exponent")
    check("vumPre_runs" in text and "vumLoop_runs" in text,
          "note misses the stage theorems")
    check(re.search(r"^## Ledger$", text, re.M) is not None,
          "note has no Ledger")
    ledger = re.split(r"^## Ledger$", text, maxsplit=1, flags=re.M)[1]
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
    module = MODULE.read_text()
    sample = SAMPLE.read_text()
    main = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()

    # statement-level mutations of the new module
    reject(verify_module,
           mutated(module, "K ≤ 803843 * (n * L + 1)",
                   "K ≤ 803844 * (n * L + 1)"),
           "cost constant")
    reject(verify_module, mutated(module, "(hδ8 : δ < 1 / 8)",
                                  "(hδ8 : δ ≤ 1 / 8)"),
           "strict delta bound weakened")
    reject(verify_module, mutated(module, "2 ^ 205 * sampleSize L δ ≤ n",
                                  "2 ^ 204 * sampleSize L δ ≤ n"),
           "general-delta exponent")
    reject(verify_module,
           mutated(module, "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2",
                   "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1"),
           "general-delta exponent shift")
    reject(verify_module, mutated(module, "(hL2 : 2 ≤ L)", "(hL2 : 1 ≤ L)"),
           "length hypothesis weakened")
    reject(verify_module, mutated(module, "(hδ0 : 0 < δ)", "(hδ0 : 0 ≤ δ)"),
           "positivity weakened")
    reject(verify_module, mutated(module, "sampleSize L δ ≤ n", "N ≤ n"),
           "sample size replaced by an abstract N")
    reject(verify_module,
           mutated(module, "gateSmall L (u + 34) n = true",
                   "gate L (u + 34) n = true"),
           "weak gate replaced by the strong one")
    reject(verify_module, mutated(module, "VumFits n L (u + 34) r g",
                                  "VumFits n L (u + 33) r g"),
           "diagnostic exponent")
    reject(verify_module,
           mutated(module, "theorem e43_guardSampleSize_general",
                   "theorem e43_guardSampleSize_general'"),
           "theorem renamed")
    reject(verify_module,
           module + "\naxiom q60_extra : True\n",
           "appended axiom")
    reject(verify_module,
           module.replace("end AssemblyP1.Noisy5BLGuardCapstone",
                          "instance q60Extra : Inhabited True := ⟨trivial⟩\n\n"
                          "end AssemblyP1.Noisy5BLGuardCapstone"),
           "appended instance")

    # source statements
    reject(verify_source,
           mutated(sample, "(hδ : δ ≤ 1 / 8)", "(hδ : δ < 1 / 8)"),
           "source feasible bound")
    reject(verify_source,
           mutated(sample, "(hδ8 : δ < 1 / 8)", "(hδ8 : δ ≤ 1 / 8)"),
           "source capstone bound")
    reject(verify_source, mutated(sample, "14000 * (L : ℝ)", "14001 * (L : ℝ)"),
           "source sampleSize constant")

    # registrations
    reject(verify_main,
           mutated(main, "#print axioms AssemblyP1.Noisy5BLGuardCapstone.e43_guardSampleSize_general",
                   "#print axioms AssemblyP1.Noisy5BLGuardCapstone.e43_guardSampleSize_generalX"),
           "registration renamed")
    reject(verify_main,
           main + "\n#print axioms AssemblyP1.Noisy5BLGuardCapstone.vumFits_at_u34_of_gateSmall_any\n",
           "extra registration")
    reject(verify_main,
           mutated(main, "import AssemblyP1.Noisy5BLGuardCapstone\n", ""),
           "import removed")

    # gap map
    reject(verify_map,
           mutated(gap, NOTE_CITATION,
                   "[lean-506-guard-q59-506.md](lean-506-guard-q59-506.md) §3. E43"),
           "NOTE points at the q59 note")
    reject(verify_map, mutated(gap, "2^205 sampleSize L delta",
                               "2^204 sampleSize L delta"),
           "STATUS number")
    reject(verify_map,
           mutated(gap, "AUDIT: [lean-506-guard-q60-review-506.md]",
                   "AUDIT: [lean-506-guard-q59-review-506.md]"),
           "AUDIT points at the q59 review")

    # note
    reject(verify_note, mutated(note, "E43 stays OPEN", "E43 is CLOSED"),
           "note closes E43")
    reject(verify_note, mutated(note, "e43_guardSampleSize_general", "some_other_endpoint"),
           "note endpoint renamed")
    reject(verify_note, mutated(note, "803843 (n L + 1)", "803844 (n L + 1)"),
           "note cost constant")
    reject(verify_note, mutated(note, "Recommended next packet.", "Next."),
           "ledger field renamed")
    reject(verify_note, mutated(note, "## Ledger", "## Ledger notes"),
           "ledger heading renamed")


def main() -> int:
    try:
        verify_module(MODULE.read_text())
        verify_source(SAMPLE.read_text())
        verify_main(MAIN.read_text())
        verify_map(MAP.read_text())
        verify_note(NOTE.read_text())
    except Fail as error:
        print("FAILED: " + str(error))
        return 1
    accepted = CHECKS
    mutations()
    print("OK: %d checks, %d mutations rejected" % (accepted, MUTATIONS))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
