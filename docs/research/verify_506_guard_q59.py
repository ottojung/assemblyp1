#!/usr/bin/env python3
"""Finite structural and statement-level checks for q59 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

The script does not identify the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised)
and compares each declaration exactly:

  * every theorem of ``Noisy5BLGuardSampleSize`` is pinned by its exact
    normalised statement, and the two definitions (``sampleSize``,
    ``guardSample``) by their exact normalised text, with a completeness
    check that rejects a new unpinned declaration and a duplicate-name
    check;
  * the source statements this packet reads are pinned exactly:
    ``Noisy5BLDecoder.feasible5_estimator_unconditional`` (the feasible
    ``N``) and ``Noisy5BLGuardGateFromSample.gate_of_sample_bound_53`` (the
    least shift);
  * the ten registered endpoints are pinned in order in ``AssemblyP1.lean``
    and the module import is pinned;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line; the ``AUDIT``/``AUDIT-STATUS`` pair is the
    q59 review's, the ``NOTE`` cites this packet's note Section 3, the
    ``STATUS`` is the one in the note, and the label is still ``OPEN``;
  * the note says E43 stays OPEN, records the runtime chain, the constants
    ``2^200``, ``2^53`` and ``2^205``, the ten endpoint names and a complete
    Ledger;
  * a statement-level mutation suite (module, definitions, source
    statements, registrations, gap map, note) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardSampleSize.lean"
DECODER = ROOT / "AssemblyP1" / "Noisy5BLDecoder.lean"
GATE = ROOT / "AssemblyP1" / "Noisy5BLGuardGateFromSample.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q59-506.md"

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
# exact expected statements of the new module
# ---------------------------------------------------------------------------

EXPECTED = {
    "sampleSize_lower":
        "theorem sampleSize_lower (L : ℕ) (δ : ℝ) : 14000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (sampleSize L δ : ℝ)",
    "feasible5_sampleSize":
        "theorem feasible5_sampleSize {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) : Feasible5 L L (sampleSize L δ) δ",
    "exists_feasible5":
        "theorem exists_feasible5 {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) : ∃ N, Feasible5 L L N δ",
    "sampleSize_le_upper":
        "theorem sampleSize_le_upper {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) : (sampleSize L δ : ℝ) ≤ 15000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))",
    "pow_half_le_eighth":
        "theorem pow_half_le_eighth {u : ℕ} (hu : 3 ≤ u) : (1 / 2 : ℝ) ^ u ≤ 1 / 8",
    "gate_guardSample":
        "theorem gate_guardSample {L u : ℕ} (hL : 2 ≤ L) (hu3 : 3 ≤ u) : gate L u (guardSample L u) = true",
    "gateFacts_guardSample":
        "theorem gateFacts_guardSample {L u : ℕ} (hL : 2 ≤ L) (hu3 : 3 ≤ u) : GateFacts (guardSample L u) L u",
    "e43_guardSample":
        "theorem e43_guardSample {L u : ℕ} (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (g : DNARead L) (rr : Fin (guardSample L u) → DNARead L) : ∃ t K, Runs (.seq setupCode49 (globalCode (guardSample L u) L)) (guardState (guardSample L u) L u (2 * 56 ^ (L - 1)) (rbW (guardSample L u) L u) (gbW (guardSample L u) L u) cbW (gBaseW (guardSample L u) L u) (qBaseW (guardSample L u) L) (bndBaseW (guardSample L u) L u) g rr) t K ∧ K ≤ 803843 * (guardSample L u * L + 1) ∧ regVal t outOK = (if psiOK (gateFacts_guardSample hL2 (by omega)).hn0 (by omega) hL2 u g rr then 1 else 0)",
    "log2_inv_pow_two":
        "theorem log2_inv_pow_two (u : ℕ) : Real.log (1 / (1 / 2 : ℝ) ^ u) / Real.log 2 = u",
    "gate_of_feasible_sample_53":
        "theorem gate_of_feasible_sample_53 {N n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hN : Feasible5 L L N ((1 / 2 : ℝ) ^ u)) (hn : 2 ^ 53 * N ≤ n) : gate L u n = true",
    "sampleSize_le_const_mul_Nstar5":
        "theorem sampleSize_le_const_mul_Nstar5 {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hex : ∃ N, Feasible5 L L N δ) : (sampleSize L δ : ℝ) ≤ 15000 * 10 ^ 8 * ((Nstar5 L L δ hex : ℕ) : ℝ)",
    "guardSample_le_const_mul_Nstar5":
        "theorem guardSample_le_const_mul_Nstar5 {L u : ℕ} (hL : 2 ≤ L) (hu3 : 3 ≤ u) (hex : ∃ N, Feasible5 L L N ((1 / 2 : ℝ) ^ u)) : (guardSample L u : ℝ) ≤ 2 ^ 200 * (15000 * 10 ^ 8) * ((Nstar5 L L ((1 / 2 : ℝ) ^ u) hex : ℕ) : ℝ)",
    "e43_global_runsW_all_general":
        "theorem e43_global_runsW_all_general {B N n L : ℕ} {δ : ℝ} (hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hN : Feasible5 B L N δ) (hn : 2 ^ 205 * N ≤ n) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) (guardState n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) (2 * 56 ^ (L - 1)) (rbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) (gbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) cbW (gBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) (qBaseW n L) (bndBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) g rr) t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK (gateFacts_of_feasible_sample_general hL2 hBL hδ0 (le_of_lt hδ8) hN hn).hn0 (by omega) hL2 (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) g rr then 1 else 0)",
}

EXPECTED_DEFS = {
    "sampleSize":
        "noncomputable def sampleSize (L : ℕ) (δ : ℝ) : ℕ := Nat.ceil (14000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)))",
    "guardSample":
        "noncomputable def guardSample (L u : ℕ) : ℕ := 2 ^ 200 * sampleSize L ((1 / 2 : ℝ) ^ u)",
}

REG = [
    "feasible5_sampleSize",
    "exists_feasible5",
    "sampleSize_le_upper",
    "gate_guardSample",
    "gateFacts_guardSample",
    "e43_guardSample",
    "gate_of_feasible_sample_53",
    "sampleSize_le_const_mul_Nstar5",
    "guardSample_le_const_mul_Nstar5",
    "e43_global_runsW_all_general",
]

# The review cited by the E43 AUDIT line and its Overall verdict (q59).
REVIEW = "[lean-506-guard-q59-review-506.md](lean-506-guard-q59-review-506.md) §Overall"

REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q59-1..4, E43 stays OPEN**")

# The q59 note citation of the E43 NOTE line.
NOTE_CITATION = "[lean-506-guard-q59-506.md](lean-506-guard-q59-506.md) §3. E43"

# The parsed source statements this packet reads.
DECODER_STATEMENT = (
    "theorem feasible5_estimator_unconditional (hL : 2 ≤ L) (δ : ℝ) "
    "(hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ) "
    "(hn : 14000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ)) "
    ": Feasible5 L L n δ")

GATE53_STATEMENT = (
    "theorem gate_of_sample_bound_53 {n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) "
    "(h : 2 ^ 53 * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤ (n : ℝ)) "
    ": gate L u n = true")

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
    dnames = [name for name, _ in defs]
    check(len(dnames) == len(set(dnames)), "duplicate definition name")
    check(set(dnames) == set(EXPECTED_DEFS),
          "definition set differs: " + repr(sorted(set(dnames) ^ set(EXPECTED_DEFS))))
    for name, body in defs:
        check(body == EXPECTED_DEFS[name], "definition changed: " + name)
    check("import AssemblyP1.Noisy5BLGuardLayout\n"
          "import AssemblyP1.Noisy5BLDecoder" in code,
          "imports changed")
    check(not BANNED.search(code), "banned keyword in the module")
    # the proofs really use the sources they claim
    check("feasible5_estimator_unconditional hL δ hδ0 hδ" in code,
          "feasible5_sampleSize no longer applies the decoder bound")
    check("gate_of_sample_bound_53 hL hu" in code,
          "gate_of_feasible_sample_53 no longer applies the least shift")
    check("e43_global_runsW_all_layout" in code,
          "the runtime endpoint no longer applies the layout theorem")
    check("gateFacts_of_feasible_sample_general" in code and
          "gate_of_feasible_sample_general" in code,
          "the general capstone no longer composes the general gate")


def verify_decoder(text: str) -> None:
    stmts = dict(declarations(strip_comments(text)))
    check("feasible5_estimator_unconditional" in stmts,
          "decoder has no feasible5_estimator_unconditional")
    check(stmts["feasible5_estimator_unconditional"] == DECODER_STATEMENT,
          "the decoder source statement changed")


def verify_gate(text: str) -> None:
    stmts = dict(declarations(strip_comments(text)))
    check("gate_of_sample_bound_53" in stmts,
          "gate module has no gate_of_sample_bound_53")
    check(stmts["gate_of_sample_bound_53"] == GATE53_STATEMENT,
          "the gate source statement changed")


def verify_main(text: str) -> None:
    code = strip_comments(text)
    check(code.count("import AssemblyP1.Noisy5BLGuardSampleSize") == 1,
          "sample-size import missing or duplicated")
    regs = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardSampleSize\.([A-Za-z0-9_']+)$",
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
    check(fields["AUDIT"][0] == REVIEW,
          "E43 AUDIT does not cite the q58 review")
    check(fields["AUDIT-STATUS"][0].strip("<>") == REVIEW_VERDICT,
          "E43 AUDIT-STATUS is not the q58 review verdict")
    check(fields["NOTE"][0] == NOTE_CITATION,
          "E43 NOTE does not cite the q59 note")
    note = NOTE.read_text()
    status = note_status(note)
    check(norm(fields["STATUS"][0]).strip("<>") == status,
          "E43 STATUS is not the note's STATUS")
    body = section_text(note, "3")
    check(status in body, "E43 STATUS not found in note section 3")


def verify_note(text: str) -> None:
    check("E43 stays OPEN" in text, "note does not say E43 stays OPEN")
    check("803843 (n L + 1)" in text, "note misses the runtime bound")
    check("2^200 N" in text, "note misses the sample-size choice")
    check("2^53 N" in text, "note misses the least shift")
    check("2^205 N" in text, "note misses the general-delta sample size")
    check("sampleSize" in text and "guardSample" in text,
          "note misses the two definitions")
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
    module = MODULE.read_text()
    main = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()

    # statement-level mutations of the new module
    reject(verify_module,
           mutated(module, "K ≤ 803843 * (guardSample L u * L + 1)",
                   "K ≤ 803844 * (guardSample L u * L + 1)"),
           "cost constant")
    reject(verify_module, mutated(module, "(hu6 : 6 ≤ u)", "(hu6 : 5 ≤ u)"),
           "admissibility weakened")
    reject(verify_module,
           mutated(module, "K ≤ 803843 * (n * L + 1)",
                   "K ≤ 803844 * (n * L + 1)"),
           "general cost constant")
    reject(verify_module, mutated(module, "2 ^ 53 * N ≤ n", "2 ^ 52 * N ≤ n"),
           "least shift weakened")
    reject(verify_module,
           mutated(module, "δ < 1 / 8", "δ ≤ 1 / 8"),
           "strict delta bound weakened")
    reject(verify_module,
           mutated(module, "2 ^ 205 * N ≤ n", "2 ^ 204 * N ≤ n"),
           "general-delta exponent")
    reject(verify_module,
           mutated(module, "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2",
                   "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1"),
           "general-delta exponent shift")
    reject(verify_module,
           mutated(module, "Feasible5 B L N δ", "Feasible5 B (L + 1) N δ"),
           "general Feasible5 parameters")
    reject(verify_module, mutated(module, "(hBL : L ≤ B)", "(hBL : B ≤ L)"),
           "general B hypothesis")
    reject(verify_module,
           mutated(module, "15000 * 10 ^ 8", "15000 * 10 ^ 7"),
           "competitiveness constant")
    reject(verify_module, mutated(module, "theorem log2_inv_pow_two",
                                  "theorem log2_inv_pow_two'"),
           "renamed declaration")
    reject(verify_module,
           mutated(module, "theorem sampleSize_lower",
                   "lemma extra_lemma : True := trivial\n\ntheorem sampleSize_lower"),
           "unpinned lemma")

    # definition bodies
    reject(verify_module,
           mutated(module, "Nat.ceil (14000 * (L : ℝ) *",
                   "Nat.ceil (15000 * (L : ℝ) *"),
           "sampleSize body")
    reject(verify_module,
           mutated(module, "2 ^ 200 * sampleSize", "2 ^ 205 * sampleSize"),
           "guardSample body")

    # the source statements are pinned exactly
    decoder = DECODER.read_text()
    reject(verify_decoder,
           mutated(decoder, "theorem feasible5_estimator_unconditional (hL : 2 ≤ L)",
                   "theorem feasible5_estimator_unconditional (hL : 3 ≤ L)"),
           "decoder statement parameters")
    gate = GATE.read_text()
    reject(verify_gate,
           mutated(gate, "theorem gate_of_sample_bound_53 {n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)",
                   "theorem gate_of_sample_bound_53 {n L u : ℕ} (hL : 2 ≤ L) (hu : 4 ≤ u)"),
           "gate statement parameters")

    # registration mutations
    reject(verify_main, mutated(main,
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.feasible5_sampleSize\n", ""),
        "missing registration")
    reject(verify_main, mutated(main,
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.exists_feasible5\n",
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.exists_feasible5\n"
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.exists_feasible5\n"),
        "duplicated registration")
    reject(verify_main, mutated(main,
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.exists_feasible5",
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.sampleSize_lower"),
        "wrong registration")
    reject(verify_main,
           mutated(main, "import AssemblyP1.Noisy5BLGuardSampleSize\n", ""),
           "missing import")

    # gap-map mutations
    reject(verify_map, mutated(gap, "STATUS: <<E43 stays OPEN.",
                               "STATUS: <<E43 is proved."),
           "STATUS changed to proved")
    reject(verify_map, mutated(gap, "NOTE: " + NOTE_CITATION,
                               "NOTE: [lean-506-guard-q58-506.md]"
                               "(lean-506-guard-q58-506.md) §3. E43"),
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
    reject(verify_note, mutated(note, "803843 (n L + 1)",
                                "803844 (n L + 1)"), "note cost")
    reject(verify_note, mutated(note, "2^53 N", "2^52 N"), "note least shift")
    reject(verify_note, mutated(note, "E43 stays OPEN", "E43 is closed"),
           "note status")
    reject(verify_note, mutated(note, "## Ledger", "## Appendix"), "note ledger")
    reject(verify_note, mutated(note, "e43_global_runsW_all_general",
                                "e43_global_runsW_all_gen"), "note endpoint")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    try:
        verify_module(MODULE.read_text())
        verify_decoder(DECODER.read_text())
        verify_gate(GATE.read_text())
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
