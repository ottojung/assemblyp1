#!/usr/bin/env python3
"""Finite structural and statement-level checks for q61 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

The script does not identify the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised)
and compares each declaration exactly:

  * every theorem of the three q61 modules (``Noisy5BLGuardVUM``,
    ``Noisy5BLGuardVUMChain``, ``Noisy5BLGuardVUMChain21``) is pinned by its
    exact normalised statement, with a completeness check that rejects a new
    unpinned declaration and a duplicate-name check;
  * the modules define nothing (no ``def``/``instance``/``structure``) and
    import exactly their pinned sources;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line; the ``AUDIT``/``AUDIT-STATUS`` pair is the
    q61 review's, the ``NOTE`` cites this packet's note Section 3, the
    ``STATUS`` is the one in the note, and the label is still ``OPEN``;
  * the note says E43 stays OPEN, records the every-exponent stage, the
    re-threaded links, the exact costs and the remaining ``6 <= u`` sites,
    and has a complete Ledger;
  * a statement-level mutation suite (each module, gap map, note) is
    rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q61-506.md"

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
    """(name, normalised statement) for every `theorem`/`lemma` at line start.

    Any attribute or `private`/`protected`/`noncomputable` modifier is kept in
    the statement, and declarations indented inside a namespace or section are
    found too, so none can be added without changing the pinned set.
    """
    result = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
            r"(theorem|lemma)\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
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
        result.append((name, norm(code[m.start():i])))
    return result


def definitions(code: str):
    result = []
    for m in re.finditer(
            r"^[ \t]*(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
            r"def\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
        j = code.find("\n\n", m.end())
        end = len(code) if j < 0 else j
        result.append((m.group(1), norm(code[m.start():end])))
    return result


MODULES = {
    "AssemblyP1/Noisy5BLGuardVUM.lean":
        ("import AssemblyP1.Noisy5BLGuardRAM11", "EXPECTED_VUM"),
    "AssemblyP1/Noisy5BLGuardVUMChain.lean":
        ("import AssemblyP1.Noisy5BLGuardRAM19", "EXPECTED_CHAIN"),
    "AssemblyP1/Noisy5BLGuardVUMChain21.lean":
        ("import AssemblyP1.Noisy5BLGuardRAM21\nimport AssemblyP1.Noisy5BLGuardVUMChain",
         "EXPECTED_CHAIN21"),
}

EXPECTED_VUM = {
    'gate_facts_any':
        'theorem gate_facts_any {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) : 35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧ u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L',
    'vumFits_of_gate_any':
        'theorem vumFits_of_gate_any {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (r : Fin n → DNARead L) (g : DNARead L) : VumFits n L u r g',
    'umCode_runs_any':
        'theorem umCode_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (a : DNA) (hn : 0 < n) (hL : 2 ≤ L) (hfits : VumFits n L u r g) (hS : regVal s rS = letterSum r a) (hC : regVal s rC = readCount g a) (hN : regVal s rN = n) (hLr : regVal s rL = L) (hNL : regVal s rNL = n * L) (hRHSu : regVal s rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2) (hOKV : regVal s rOKV ≤ 1) (hOKU : regVal s rOKU ≤ 1) (hT1 : regVal s rT1 ≤ 1) : ∃ t, Runs umCode s t 41 ∧ regVal t rOKV = regVal s rOKV * regVal s rT1 ∧ regVal t rOKU = regVal s rOKU * (if umOK hn (by omega : 0 < L) u g r a then 1 else 0) ∧ (∀ rr, rr ≠ rOKV → rr ≠ rOKU → rr ≠ rT1 → rr ≠ rT2 → rr ≠ rP → rr ≠ rM → rr ≠ rD → regVal t rr = regVal s rr) ∧ t.mem = s.mem',
    'vumBody_runs_any':
        'theorem vumBody_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (a : DNA) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hfits : VumFits n L u r g) (hA2 : regVal s rA2 = a.val + 1) (hN : regVal s rN = n) (hLr : regVal s rL = L) (h5N : regVal s r5N = 5 * n) (h59L : regVal s r59L = 59 * L) (hNL : regVal s rNL = n * L) (hRHSv : regVal s rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2) (hRHSu : regVal s rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2) (hOKV : regVal s rOKV ≤ 1) (hOKU : regVal s rOKU ≤ 1) (hOne : regVal s rOne = 1) (hSumB : regVal s rSumBase = n * L + 4) (hSqB : regVal s rSqBase = n * L + 8) (hCntG : regVal s rCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hCnt : CntMem s cb (fun a => readCount g a)) (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) : ∃ t, Runs vumBody s t 115 ∧ regVal t rA2 = a.val ∧ regVal t rOKV = regVal s rOKV * (if varOK hn (u + 2) g r a then 1 else 0) ∧ regVal t rOKU = regVal s rOKU * (if umOK hn (by omega) u g r a then 1 else 0) ∧ regVal t rOKV ≤ 1 ∧ regVal t rOKU ≤ 1 ∧ AgreeExcept s t [rOKV, rOKU, rT1, rT2, rP, rM, rD, rS, rQ, rC, rA2, rAdr2] ∧ t.mem = s.mem',
    'vumBody_inv_any':
        'theorem vumBody_inv_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (a : DNA) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hfits : VumFits n L u r g) (hA2 : regVal s rA2 = a.val + 1) (inv : VumInv L n u s g r cb) : ∃ t, Runs vumBody s t 115 ∧ regVal t rA2 = a.val ∧ regVal t rOKV = regVal s rOKV * (if varOK hn (u + 2) g r a then 1 else 0) ∧ regVal t rOKU = regVal s rOKU * (if umOK hn (by omega) u g r a then 1 else 0) ∧ VumInv L n u t g r cb ∧ AgreeExcept s t [rOKV, rOKU, rT1, rT2, rP, rM, rD, rS, rQ, rC, rA2, rAdr2] ∧ t.mem = s.mem',
    'vumLoop_runs_any':
        'theorem vumLoop_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hfits : VumFits n L u r g) (hA2 : regVal s rA2 = 4) (hOKV : regVal s rOKV = 1) (hOKU : regVal s rOKU = 1) (inv : VumInv L n u s g r cb) : ∃ t, Runs vumLoop s t 465 ∧ regVal t rOKV = (if vConjOK hn (u + 2) g r then 1 else 0) ∧ regVal t rOKU = (if umConjOK hn (by omega) u g r then 1 else 0) ∧ regVal t rA2 = 0 ∧ AgreeExcept s t [rOKV, rOKU, rT1, rT2, rP, rM, rD, rS, rQ, rC, rA2, rAdr2] ∧ t.mem = s.mem',
    'vumPre_runs_any':
        'theorem vumPre_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hfits : VumFits n L u r g) (hN : regVal s rN = n) (hLr : regVal s rL = L) (hV : regVal s rV = u + 2) (hOne : regVal s rOne = 1) (hSumB : regVal s rSumBase = n * L + 4) (hSqB : regVal s rSqBase = n * L + 8) (hCntG : regVal s rCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hCnt : CntMem s cb (fun a => readCount g a)) (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) : ∃ t, Runs (block vumPre) s t 53 ∧ regVal t rA2 = 4 ∧ regVal t rOKV = 1 ∧ regVal t rOKU = 1 ∧ VumInv L n u t g r cb',
    'vumCode_runs_any':
        'theorem vumCode_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hgate : gate L u n = true) (hN : regVal s rN = n) (hLr : regVal s rL = L) (hV : regVal s rV = u + 2) (hOne : regVal s rOne = 1) (hSumB : regVal s rSumBase = n * L + 4) (hSqB : regVal s rSqBase = n * L + 8) (hCntG : regVal s rCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hCnt : CntMem s cb (fun a => readCount g a)) (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) : ∃ t, Runs vumCode s t 525 ∧ regVal t rOKV = (if vConjOK hn (u + 2) g r then 1 else 0) ∧ regVal t rOKU = (if umConjOK hn (by omega : 0 < L) u g r then 1 else 0) ∧ 525 ≤ 256 * (n * L) + 64',
    'umSmallStage_runs_any':
        'theorem umSmallStage_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L) (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u) (hfits : VumFits n L u r g) (hN : regVal s uN = n) (hLr : regVal s uL = L) (hV : regVal s uV = u - 1) (hOne : regVal s uOne = 1) (hSumB : regVal s uSumBase = n * L + 4) (hSqB : regVal s uSqBase = n * L + 8) (hCntG : regVal s uCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hCnt : CntMem s cb (fun a => readCount g a)) (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) : ∃ t, Runs (.seq (block vumPre) vumLoop) s t 519 ∧ regVal t uOKU = (if umSmallConjOK hn (by omega : 0 < L) u g r then 1 else 0)',
}

EXPECTED_CHAIN = {
    'afterQ_runs_any':
        'theorem afterQ_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ) (hgate : gate L u n = true) (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u) (hQBase : memVal st (SB + 2) = qbase) (hQw : qbase + 9 * GQ u < 2 ^ width n L) (hQTab : QTabMem st qbase n L u rr) (hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1) (hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8) (hCb : memVal st (SB + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hGBase : memVal st (SB + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : ∃ t K, Runs afterQ st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧ regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
    'guardMid_runs_any':
        'theorem guardMid_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (B2 rb gb cb gBase qbase : ℕ) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) : ∃ t K, Runs guardMidCode st t K ∧ K ≤ 4000 * (n * L + 1) ∧ regVal t outOK = (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
}

EXPECTED_CHAIN21 = {
    'tail_runs_any':
        'theorem tail_runs_any {L n u B2 rb gb cb gBase qbase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd) (hiff : regVal st wOK = 1 ↔ hbnd = true) : ∃ t K, Runs tailCode st t K ∧ K ≤ 4006 * (n * L + 1) ∧ regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0)',
    'bndGuard_runs_any':
        'theorem bndGuard_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (hgate : gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) : ∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧ regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0)',
}


REG = [
    "AssemblyP1.Noisy5BLGuardVUM.gate_facts_any",
    "AssemblyP1.Noisy5BLGuardVUM.vumFits_of_gate_any",
    "AssemblyP1.Noisy5BLGuardVUM.umCode_runs_any",
    "AssemblyP1.Noisy5BLGuardVUM.vumBody_runs_any",
    "AssemblyP1.Noisy5BLGuardVUM.vumBody_inv_any",
    "AssemblyP1.Noisy5BLGuardVUM.vumLoop_runs_any",
    "AssemblyP1.Noisy5BLGuardVUM.vumPre_runs_any",
    "AssemblyP1.Noisy5BLGuardVUM.vumCode_runs_any",
    "AssemblyP1.Noisy5BLGuardVUM.umSmallStage_runs_any",
    "AssemblyP1.Noisy5BLGuardVUMChain.afterQ_runs_any",
    "AssemblyP1.Noisy5BLGuardVUMChain.guardMid_runs_any",
    "AssemblyP1.Noisy5BLGuardVUMChain21.tail_runs_any",
    "AssemblyP1.Noisy5BLGuardVUMChain21.bndGuard_runs_any",
]

# The review cited by the E43 AUDIT line and its Overall verdict (q61).
REVIEW = "[lean-506-guard-q61-review-506.md](lean-506-guard-q61-review-506.md) §Overall"

REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q61-1..3, E43 stays OPEN**")

# The q61 note citation of the E43 NOTE line.
NOTE_CITATION = "[lean-506-guard-q61-506.md](lean-506-guard-q61-506.md) §3. E43"

BANNED = re.compile(
    r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom|constant|native_decide|"
    r"implemented_by|unsafe|partial|extern|opaque)(?![A-Za-z0-9_'])")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def expected_for(path: str) -> dict:
    name = MODULES[path][1]
    return globals()[name]


def verify_module(path: str, text: str) -> None:
    expected = expected_for(path)
    code = strip_comments(text)
    decls = declarations(code)
    names = [name for name, _ in decls]
    check(len(names) == len(set(names)), path + ": duplicate declaration name")
    check(set(names) == set(expected),
          path + ": declaration set differs: " + repr(sorted(set(names) ^ set(expected))))
    for name, stmt in decls:
        check(stmt == expected[name], path + ": statement changed: " + name)
    check(definitions(code) == [], path + ": unexpected definition")
    extra = re.findall(
        r"^[ \t]*(?:@\[[^\n]*\]\s*)?"
        r"(?:private |protected |noncomputable |local |scoped )*"
        r"(instance|structure|class|inductive|abbrev|example)\b", code, re.M)
    check(extra == [], path + ": unexpected declaration: " + repr(extra))
    imp = MODULES[path][0]
    check(code.count(imp + "\n") == 1, path + ": import missing or duplicated")
    check(not BANNED.search(code), path + ": banned keyword")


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
    check(fields["AUDIT"][0] == REVIEW, "E43 AUDIT does not cite the q60 review")
    check(fields["AUDIT-STATUS"][0].strip("<>") == REVIEW_VERDICT,
          "E43 AUDIT-STATUS is not the q60 review verdict")
    check(fields["NOTE"][0] == NOTE_CITATION,
          "E43 NOTE does not cite the q61 note")
    note = NOTE.read_text()
    status = note_status(note)
    check(norm(fields["STATUS"][0]).strip("<>") == status,
          "E43 STATUS is not the note's STATUS")
    body = section_text(note, "3")
    check(status in body, "E43 STATUS not found in note section 3")


def verify_note(text: str) -> None:
    check("E43 stays OPEN" in text, "note does not say E43 stays OPEN")
    check("E43 is CLOSED" not in text, "note claims E43 is closed")
    check(note_status(text).startswith("E43 stays OPEN"),
          "note STATUS does not start with E43 stays OPEN")
    check("Noisy5BLGuardVUM.lean" in text, "note misses the stage module")
    check("Noisy5BLGuardVUMChain.lean" in text, "note misses the chain module")
    check("Noisy5BLGuardVUMChain21.lean" in text, "note misses the RAM21 module")
    for name in ("umCode_runs_any", "vumBody_runs_any", "vumBody_inv_any",
                 "vumLoop_runs_any", "vumPre_runs_any", "vumCode_runs_any",
                 "umSmallStage_runs_any", "afterQ_runs_any", "guardMid_runs_any",
                 "tail_runs_any", "bndGuard_runs_any"):
        check(name in text, "note misses " + name)
    for cost in ("41", "115", "465", "53", "525", "519"):
        check(re.search(r"(?<![0-9])" + cost + r"(?![0-9])", text) is not None,
              "note misses cost " + cost)
    for row in ("| `umCode_runs_any` | 41 |", "| `vumBody_runs_any` | 115 |",
                "| `vumBody_inv_any` | 115 |", "| `vumLoop_runs_any` | 465 |",
                "| `vumPre_runs_any` | 53 |", "| `vumCode_runs_any` | 525 |"):
        check(row in text, "note cost table row missing: " + row)
    check("3 ≤ u" in text or "3 <= u" in text, "note misses the 3 <= u admissibility")
    check("Cost `519`" in text, "note misses the exact small-stage cost 519")
    check("6" in text and "u" in text, "note misses the remaining exponent")
    check(re.search(r"^## Ledger$", text, re.M) is not None, "note has no Ledger")
    ledger = re.split(r"^## Ledger$", text, maxsplit=1, flags=re.M)[1]
    for field in ("Question.", "Result.", "Epistemic class.", "Assumptions.",
                  "Evidence.", "Failed approaches.", "Recommended next packet.",
                  "Branch and commit."):
        check(field in ledger, "ledger misses " + field)


def verify_main(text: str) -> None:
    code = strip_comments(text)
    regs = re.findall(
        r"^#print axioms (AssemblyP1\.Noisy5BLGuardVUM(?:Chain21|Chain)?\.[A-Za-z0-9_']+)$",
        code, re.M)
    check(regs == REG, "registration list changed: " + repr(regs))
    for path in MODULES:
        module = path[:-len(".lean")].replace("/", ".")
        check(code.count("import " + module + "\n") == 1,
              "import missing or duplicated in the root: " + path)


# ---------------------------------------------------------------------------
# mutation suite
# ---------------------------------------------------------------------------

def mutated(text: str, old: str, new: str) -> str:
    check(text.count(old) >= 1, "mutation target missing: " + old)
    return text.replace(old, new, 1)


def reject(verify, *args) -> None:
    global CHECKS, MUTATIONS
    saved = CHECKS
    try:
        verify(*args)
    except Fail:
        MUTATIONS += 1
    else:
        raise Fail("mutation survived")
    finally:
        CHECKS = saved


def mutations() -> None:
    paths = list(MODULES)
    texts = {p: (ROOT / p).read_text() for p in paths}
    gap = MAP.read_text()
    note = NOTE.read_text()
    main = (ROOT / "AssemblyP1.lean").read_text()

    v, c, c21 = (texts["AssemblyP1/Noisy5BLGuardVUM.lean"],
                 texts["AssemblyP1/Noisy5BLGuardVUMChain.lean"],
                 texts["AssemblyP1/Noisy5BLGuardVUMChain21.lean"])

    # statement-level mutations of the stage module
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "Runs umCode s t 41", "Runs umCode s t 42"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "Runs vumBody s t 115", "Runs vumBody s t 116"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "Runs vumLoop s t 465", "Runs vumLoop s t 466"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "Runs (block vumPre) s t 53", "Runs (block vumPre) s t 54"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "Runs vumCode s t 525", "Runs vumCode s t 526"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "Runs (.seq (block vumPre) vumLoop) s t 519",
                  "Runs (.seq (block vumPre) vumLoop) s t 520"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "theorem vumLoop_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)",
                  "theorem vumLoop_runs_any {L n u : ℕ} (hu : 3 ≤ u) (s : State (width n L)) (g : DNARead L)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "theorem vumPre_runs_any", "theorem vumPre_runs_any'"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "VumFits n L u r g :=\n", "VumFits n L (u + 1) r g :=\n") if
           "VumFits n L u r g :=\n" in v else
           mutated(v, "(r : Fin n → DNARead L) (g : DNARead L) : VumFits n L u r g",
                  "(r : Fin n → DNARead L) (g : DNARead L) : VumFits n L (u + 1) r g"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "theorem gate_facts_any {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)",
                  "theorem gate_facts_any {n L u : ℕ} (hgate : gate L u n = true) (hL : 1 ≤ L)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v + "\naxiom q61_extra : True\n")
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v.replace("end AssemblyP1.Noisy5BLGuardVUM",
                     "instance q61Extra : Inhabited True := ⟨trivial⟩\n\nend AssemblyP1.Noisy5BLGuardVUM"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           mutated(v, "import AssemblyP1.Noisy5BLGuardRAM11",
                   "import AssemblyP1.Noisy5BLGuardRAM2"))
    # review R-Q61-2: declarations hiding behind modifiers, attributes or indentation
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v + "\nprivate theorem q61_private : True := trivial\n")
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v + "\nprivate def q61_private_def : ℕ := 0\n")
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v + "\nlocal instance q61_local : Inhabited True := ⟨trivial⟩\n")
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v + "\n@[simp] theorem q61_attr : True := trivial\n")
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean",
           v.replace("end AssemblyP1.Noisy5BLGuardVUM",
                     "namespace Q61Hidden\n  theorem q61_indented : True := trivial\n"
                     "end Q61Hidden\n\nend AssemblyP1.Noisy5BLGuardVUM"))

    # statement-level mutations of the chain modules
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean",
           mutated(c, "K ≤ 3400 * (n * L) + 4000", "K ≤ 3401 * (n * L) + 4000"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean",
           mutated(c, "K ≤ 4000 * (n * L + 1)", "K ≤ 4001 * (n * L + 1)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean",
           mutated(c, "(hu : 3 ≤ u)", "(hu : 6 ≤ u)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean",
           mutated(c, "theorem afterQ_runs_any", "theorem afterQ_runs_any'"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain21.lean",
           mutated(c21, "K ≤ 4006 * (n * L + 1)", "K ≤ 4007 * (n * L + 1)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain21.lean",
           mutated(c21, "K ≤ 7000 * (n * L + 1)", "K ≤ 7001 * (n * L + 1)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain21.lean",
           mutated(c21, "(hu : 3 ≤ u)", "(hu : 6 ≤ u)"))
    reject(verify_module, "AssemblyP1/Noisy5BLGuardVUMChain21.lean",
           c21 + "\ntheorem q61_extra : True := trivial\n")

    # registration in the root
    reject(verify_main,
           main.replace("#print axioms AssemblyP1.Noisy5BLGuardVUM.vumCode_runs_any",
                        "#print axioms AssemblyP1.Noisy5BLGuardVUM.vumCode_runs"))
    reject(verify_main,
           main.replace("#print axioms AssemblyP1.Noisy5BLGuardVUMChain21.bndGuard_runs_any\n", ""))
    reject(verify_main,
           main + "\n#print axioms AssemblyP1.Noisy5BLGuardVUM.gate_facts_any\n")
    reject(verify_main,
           main.replace("import AssemblyP1.Noisy5BLGuardVUM\n", ""))

    # gap map
    reject(verify_map,
           mutated(gap, NOTE_CITATION,
                   "[lean-506-guard-q60-506.md](lean-506-guard-q60-506.md) §3. E43"))
    reject(verify_map, mutated(gap, "2^205 sampleSize L delta",
                               "2^204 sampleSize L delta"))
    reject(verify_map,
           mutated(gap, "AUDIT: [lean-506-guard-q61-review-506.md]",
                   "AUDIT: [lean-506-guard-q60-review-506.md]"))
    reject(verify_map, mutated(gap, "ENTRY E43\nNODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: OPEN",
                               "ENTRY E43\nNODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: PROVED"))
    reject(verify_map, mutated(gap, "STATUS: <<E43 stays OPEN. q61",
                               "STATUS: <<E43 stays OPEN. q61\nNOTE: duplicate"))

    # note
    reject(verify_note, note.replace("E43 stays OPEN", "E43 is CLOSED"))
    reject(verify_note, note.replace("vumCode_runs_any", "vumCode_runs"))
    reject(verify_note, mutated(note, "| `vumLoop_runs_any` | 465 |", "| `vumLoop_runs_any` | 466 |"))
    reject(verify_note, mutated(note, "Cost `519`", "Cost `520`"))
    reject(verify_note, mutated(note, "Recommended next packet.", "Next."))
    reject(verify_note, mutated(note, "## Ledger", "## Ledger notes"))
    reject(verify_note, mutated(note, "STATUS: <<E43 stays OPEN.", "STATUS: <<E43 is CLOSED."))


def main() -> int:
    try:
        for path in MODULES:
            verify_module(path, (ROOT / path).read_text())
        verify_map(MAP.read_text())
        verify_note(NOTE.read_text())
        verify_main((ROOT / "AssemblyP1.lean").read_text())
    except Fail as error:
        print("FAILED: " + str(error))
        return 1
    accepted = CHECKS
    mutations()
    print("OK: %d checks, %d mutations rejected" % (accepted, MUTATIONS))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
