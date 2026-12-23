#!/usr/bin/env python3
"""Finite structural and statement-level checks for q62 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

It parses declarations (comments stripped, whitespace normalised) and compares
each declaration exactly:
  * every theorem of Noisy5BLGuardVUMChain18/22/24 is pinned by exact
    normalised statement, with completeness and duplicate-name checks;
  * the modules define nothing (no def/instance/structure/...) and import
    exactly their pinned sources;
  * no sorry/admit/axiom/constant/native_decide/unsafe/partial/extern/
    implemented_by/opaque;
  * E43 gap-map entry has exactly one AUDIT/AUDIT-STATUS/NOTE/STATUS line;
    AUDIT/STATUS pair is the q61 review's, NOTE cites this note Section 3,
    STATUS is the one in the note, and label is still OPEN;
  * note says E43 stays OPEN, records costs and remaining 6 <= u sites, and
    has a complete Ledger;
  * a statement-level mutation suite is rejected.

The printed check count covers accepted verification only.
It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q62-506.md"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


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


NAME_END = r"(?![A-Za-z0-9_'])"


def declarations(code: str):
    result = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
            r"(theorem|lemma)\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
        name = m.group(2)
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
        else:
            raise Fail(f"unterminated declaration {name}")
        result.append((name, norm(code[m.start():i])))
    return result


def definitions(code: str):
    # reject any other declaration-like keyword at line start (after attrs/mods),
    # including unnamed instances/examples.
    bad = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
            r"(def|instance|structure|class|inductive|abbrev|example|axiom|constant|opaque)\b",
            code, re.M):
        # capture name if present
        rest = code[m.end():].lstrip()
        name = rest.split(None, 1)[0] if rest else "<unnamed>"
        bad.append(name)
    return bad


def load(path: Path) -> str:
    check(path.exists(), f"missing file: {path}")
    return path.read_text()


def module_decls(path: Path):
    src = load(path)
    code = strip_comments(src)
    decls = declarations(code)
    names = [n for n, _ in decls]
    check(len(names) == len(set(names)), f"duplicate declaration names in {path}")
    check(definitions(code) == [], f"unexpected non-theorem declarations in {path}: {definitions(code)}")
    for bad in ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe", "partial", "extern", "implemented_by"]:
        # word-boundary-ish check
        check(re.search(rf"\b{re.escape(bad)}\b", code) is None, f"banned token {bad!r} in {path}")
    return src, code, decls


def expect_exact(decls, expected):
    got_names = [n for n, _ in decls]
    exp_names = [n for n, _ in expected]
    check(got_names == exp_names, f"declaration name list mismatch: got {got_names}, expected {exp_names}")
    for (gn, gs), (en, es) in zip(decls, expected):
        check(gn == en, f"name mismatch {gn} != {en}")
        check(gs == norm(es), f"statement mismatch for {en}:\nGOT: {gs}\nEXP: {norm(es)}")


# ---- pinned statements ----

M18 = [
    ("sUMYes_runsW_any", """theorem sUMYes_runsW_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin1 : SupIn t1 L n u B2 rb gb g rr)
    (hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u)
    (hsave1 : regVal t1 rSave = cb)
    (hCnt1 : CntMem t1 cb (fun a => readCount g a))
    (hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧
      regVal t outOK =
        (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ("sConj_runsW_any", """theorem sConj_runsW_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st uN = n) (hUr : regVal st uV = u) (hCntG : regVal st uCntG = cb)
    (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0)"""),
    ("sUMYes_runs_any", """theorem sUMYes_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin1 : SupIn t1 L n u B2 rb gb g rr)
    (hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u)
    (hsave1 : regVal t1 rSave = cb)
    (hCnt1 : CntMem t1 cb (fun a => readCount g a))
    (hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧
      regVal t outOK =
        (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ("sConj_runs_any", """theorem sConj_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st uN = n) (hUr : regVal st uV = u) (hCntG : regVal st uCntG = cb)
    (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0)"""),
]

M22 = [
    ("sBranch_runs_any", """theorem sBranch_runs_any {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17)
    (hgate34 : gate L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st 0 = n)
    (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs sBranchCode st t K ∧ K ≤ 200000 * (n * L + 1) ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"""),
    ("lGuard_runs_any", """theorem lGuard_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (hgate : gate L u n = true) (hgate34 : gate L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0))"""),
]

M24 = [
    ("sBranch_runsW_any", """theorem sBranch_runsW_any {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st 0 = n)
    (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs sBranchCode st t K ∧ K ≤ 200000 * (n * L + 1) ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"""),
    ("lGuard_runsW_any", """theorem lGuard_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0))"""),
]

MODULES = [
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain18.lean", M18, [
        "import AssemblyP1.Noisy5BLGuardRAM18",
        "import AssemblyP1.Noisy5BLGuardVUM",
    ]),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain22.lean", M22, [
        "import AssemblyP1.Noisy5BLGuardRAM22",
        "import AssemblyP1.Noisy5BLGuardVUMChain18",
        "import AssemblyP1.Noisy5BLGuardVUMChain21",
    ]),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain24.lean", M24, [
        "import AssemblyP1.Noisy5BLGuardRAM24",
        "import AssemblyP1.Noisy5BLGuardVUMChain18",
        "import AssemblyP1.Noisy5BLGuardVUMChain21",
        "import AssemblyP1.Noisy5BLGuardCapstone",
    ]),
]

REG_LINES = [
    "import AssemblyP1.Noisy5BLGuardVUMChain18",
    "import AssemblyP1.Noisy5BLGuardVUMChain22",
    "import AssemblyP1.Noisy5BLGuardVUMChain24",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sUMYes_runsW_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sConj_runsW_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sUMYes_runs_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sConj_runs_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain22.sBranch_runs_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain22.lGuard_runs_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain24.sBranch_runsW_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain24.lGuard_runsW_any",
]

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe", "partial", "extern", "implemented_by"]


def extract_e43(map_text: str) -> dict:
    # find ENTRY E43 block
    m = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", map_text)
    check(m is not None, "E43 entry not found")
    block = m.group(1)
    fields = {}
    for key in ["NODE", "LABEL", "NOTE", "AUDIT", "AUDIT-STATUS", "STATUS"]:
        pat = re.compile(rf"(?m)^{key}:\s*(.*)$")
        matches = pat.findall(block)
        check(len(matches) == 1, f"E43 has {len(matches)} {key} lines (expected 1)")
        fields[key] = matches[0].strip()
    return fields


def run_checks() -> None:
    # modules
    for path, expected, imports in MODULES:
        src, code, decls = module_decls(path)
        expect_exact(decls, expected)
        for imp in imports:
            check(imp in code, f"{path.name} missing import {imp}")
        # must not mention 6 <= u as a binder/hypothesis except in comments text? no, code is comment-stripped
        check("6 ≤ u" not in code and "6 <= u" not in code, f"{path.name} still contains 6 <= u in code")
        # must use 3 <= u
        check("3 ≤ u" in code or "3 <= u" in code, f"{path.name} missing 3 <= u")
        # specific cost pins
        if path.name.endswith("VUMChain18.lean"):
            check("L * (974 * n + 7222) + 560" in code, f"{path.name} missing 560 cost")
            check("L * (974 * n + 7222) + 669" in code, f"{path.name} missing 669 cost")
            check("umSmallStage_runs_any" in code, f"{path.name} missing umSmallStage_runs_any call")
        if path.name.endswith("VUMChain22.lean"):
            check("200000 * (n * L + 1)" in code, f"{path.name} missing 200000 cost")
            check("400000 * (n * L + 1)" in code, f"{path.name} missing 400000 cost")
            check("bndGuard_runs_any" in code, f"{path.name} missing bndGuard_runs_any")
            check("sConj_runs_any" in code, f"{path.name} missing sConj_runs_any")
        if path.name.endswith("VUMChain24.lean"):
            check("200000 * (n * L + 1)" in code, f"{path.name} missing 200000 cost")
            check("400000 * (n * L + 1)" in code, f"{path.name} missing 400000 cost")
            check("bndGuard_runs_any" in code, f"{path.name} missing bndGuard_runs_any")
            check("sConj_runsW_any" in code, f"{path.name} missing sConj_runsW_any")
            check("vumFits_at_u34_of_gateSmall_any" in code, f"{path.name} missing vumFits_at_u34_of_gateSmall_any")

    # registration
    asm = load(ROOT / "AssemblyP1.lean")
    for line in REG_LINES:
        check(line in asm, f"AssemblyP1.lean missing registration line: {line}")

    # note
    note = load(NOTE)
    check("E43 stays OPEN" in note, "note must say E43 stays OPEN")
    for heading in ["## 0. Result", "## 1. The `RAM18` `(S)`-chain links at `3 <= u`", "## 2. Re-threading `3 <= u`: `RAM22` and `RAM24`", "## 3. E43", "## 4. Environment and checks", "## Ledger"]:
        check(re.search(rf"(?m)^{re.escape(heading)}$", note) is not None, f"note missing heading: {heading}")
    for s in ["sUMYes_runsW_any", "sConj_runsW_any", "sUMYes_runs_any", "sConj_runs_any",
              "sBranch_runs_any", "lGuard_runs_any", "sBranch_runsW_any", "lGuard_runsW_any",
              "L (974 n + 7222) + 560", "L (974 n + 7222) + 669",
              "200000 * (n * L + 1)", "400000 * (n * L + 1)",
              "Noisy5BLGuardVUMChain18.lean", "Noisy5BLGuardVUMChain22.lean", "Noisy5BLGuardVUMChain24.lean",
              "umSmallStage_runs_any", "bndGuard_runs_any", "vumFits_at_u34_of_gateSmall_any",
              "59 binder sites in 19 modules",
              "RAM18, RAM22, RAM24, RAM25, RAM26, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37, RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize",
              "RAM23's two are width diagnostics at u + 34"]:
        check(s in note, f"note missing required string: {s}")
    # ledger fields
    for field in ["- **Question.**", "- **Result.**", "- **Epistemic class.**", "- **Assumptions.**", "- **Evidence.**", "- **Failed approaches.**", "- **Recommended next packet.**", "- **Branch and commit.**"]:
        check(field in note, f"note missing ledger field: {field}")

    # gap map
    gmap = load(MAP)
    e43 = extract_e43(gmap)
    check(e43["LABEL"] == "OPEN", f"E43 label is not OPEN: {e43['LABEL']}")
    check("lean-506-guard-q61-review-506.md" in e43["AUDIT"], "E43 AUDIT should cite q61 review")
    check("PASS with repairs R-Q61-1..3, E43 stays OPEN" in e43["AUDIT-STATUS"], "E43 AUDIT-STATUS mismatch")
    check("lean-506-guard-q62-506.md" in e43["NOTE"], "E43 NOTE should cite q62 note")
    check("§3. E43" in e43["NOTE"] or "§3" in e43["NOTE"], "E43 NOTE should cite section 3")
    # STATUS must match note's STATUS line exactly
    note_status_m = re.search(r'(?m)^STATUS:\s*(<<.*?>>)\s*$', note)
    check(note_status_m is not None, "note missing STATUS line")
    note_status = note_status_m.group(1)
    check(e43["STATUS"] == note_status, "E43 STATUS does not match note STATUS")
    check("E43 stays OPEN" in e43["STATUS"], "E43 STATUS must say stays OPEN")
    check("q62 re-threads RAM18/RAM22/RAM24 at 3 <= u" in e43["STATUS"], "E43 STATUS missing q62 summary")


def mutation(name: str, mutate, should_fail: bool = True) -> None:
    global MUTATIONS
    MUTATIONS += 1
    try:
        run_mutated(mutate)
    except Fail:
        return
    if should_fail:
        raise Fail(f"mutation survived: {name}")


# For mutations we re-run a small subset against mutated text via monkeypatch-like approach.
# Simpler: inline targeted checks.

def run_mutated(mutate):
    # mutate is a callable that returns (modules_texts dict path->text, note_text, map_text, asm_text)
    # We do a lightweight re-check on the mutated artifacts.
    mod_texts, note_text, map_text, asm_text = mutate()
    # module checks
    for path, expected, imports in MODULES:
        src = mod_texts.get(path, load(path))
        code = strip_comments(src)
        decls = declarations(code)
        names = [n for n, _ in decls]
        check(len(names) == len(set(names)), "dup names")
        check(definitions(code) == [], "unexpected defs")
        for bad in BANNED:
            check(re.search(rf"\b{re.escape(bad)}\b", code) is None, f"banned {bad}")
        expect_exact(decls, expected)
        for imp in imports:
            check(imp in code, f"missing import {imp}")
        check("6 ≤ u" not in code and "6 <= u" not in code, "still has 6 <= u")
        if path.name.endswith("VUMChain18.lean"):
            check("L * (974 * n + 7222) + 560" in code, "missing 560")
            check("L * (974 * n + 7222) + 669" in code, "missing 669")
        if path.name.endswith("VUMChain22.lean") or path.name.endswith("VUMChain24.lean"):
            check("200000 * (n * L + 1)" in code, "missing 200000")
            check("400000 * (n * L + 1)" in code, "missing 400000")
    for line in REG_LINES:
        check(line in asm_text, f"missing reg {line}")
    e43 = extract_e43(map_text)
    check(e43["LABEL"] == "OPEN", "label not OPEN")
    check("q61 review" in e43["AUDIT"] or "lean-506-guard-q61-review-506.md" in e43["AUDIT"], "audit")
    check("PASS with repairs R-Q61-1..3, E43 stays OPEN" in e43["AUDIT-STATUS"], "audit status")
    check("lean-506-guard-q62-506.md" in e43["NOTE"], "note ref")
    note_status_m = re.search(r'(?m)^STATUS:\s*(<<.*?>>)\s*$', note_text)
    check(note_status_m is not None, "note status")
    check(e43["STATUS"] == note_status_m.group(1), "status mismatch")
    check("E43 stays OPEN" in e43["STATUS"], "status not OPEN")
    check("q62 re-threads RAM18/RAM22/RAM24 at 3 <= u" in e43["STATUS"], "status missing q62")
    check("E43 stays OPEN" in note_text, "note open")
    check("59 binder sites in 19 modules" in note_text, "note count")
    check(re.search(r"(?m)^## Ledger$", note_text) is not None, "ledger")


def main() -> None:
    run_checks()
    accepted = CHECKS

    base = {p: load(p) for p, _, _ in MODULES}
    note = load(NOTE)
    gmap = load(MAP)
    asm = load(ROOT / "AssemblyP1.lean")

    def m(mods=None, note_t=None, map_t=None, asm_t=None):
        d = dict(base)
        if mods:
            d.update(mods)
        return d, note_t if note_t is not None else note, map_t if map_t is not None else gmap, asm_t if asm_t is not None else asm

    # statement/cost mutations
    p18 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain18.lean"
    p22 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain22.lean"
    p24 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain24.lean"

    mutation("18 cost 560->559", lambda: m({p18: base[p18].replace("L * (974 * n + 7222) + 560", "L * (974 * n + 7222) + 559", 1)}))
    mutation("18 cost 669->668", lambda: m({p18: base[p18].replace("L * (974 * n + 7222) + 669", "L * (974 * n + 7222) + 668", 1)}))
    mutation("18 weaken 3<=u to 2<=u", lambda: m({p18: base[p18].replace("(hu : 3 ≤ u)", "(hu : 2 ≤ u)")}))
    mutation("18 change output register", lambda: m({p18: base[p18].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("18 add private def", lambda: m({p18: base[p18] + "\nprivate def sneaky : Nat := 1\n"}))
    mutation("22 cost 200000->199999", lambda: m({p22: base[p22].replace("200000 * (n * L + 1)", "199999 * (n * L + 1)")}))
    mutation("22 cost 400000->400001", lambda: m({p22: base[p22].replace("400000 * (n * L + 1)", "400001 * (n * L + 1)")}))
    mutation("22 weaken 3<=u to 2<=u", lambda: m({p22: base[p22].replace("(hu : 3 ≤ u)", "(hu : 2 ≤ u)")}))
    mutation("22 change output register", lambda: m({p22: base[p22].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("24 weaken 3<=u to 2<=u", lambda: m({p24: base[p24].replace("(hu : 3 ≤ u)", "(hu : 2 ≤ u)")}))
    mutation("24 change output register", lambda: m({p24: base[p24].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("24 drop gateSmall hypothesis", lambda: m({p24: base[p24].replace("(hgateS : gateSmall L (u + 34) n = true)", "(hgateS : gateSmall L (u + 34) n = false)", 1)}))
    mutation("24 add local instance", lambda: m({p24: base[p24] + "\nlocal instance : Inhabited Nat := ⟨0⟩\n"}))

    # registration mutations
    mutation("missing reg line", lambda: m(asm_t=asm.replace("#print axioms AssemblyP1.Noisy5BLGuardVUMChain24.lGuard_runsW_any\n", "")))
    mutation("missing import", lambda: m(asm_t=asm.replace("import AssemblyP1.Noisy5BLGuardVUMChain22\n", "")))

    # gap map / note mutations
    mutation("E43 label PROVED", lambda: m(map_t=gmap.replace("ENTRY E43\nNODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: OPEN", "ENTRY E43\nNODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: PROVED-AUDITED", 1)))
    mutation("E43 status loses OPEN", lambda: m(map_t=gmap.replace("E43 stays OPEN. q62", "E43 closed. q62", 1), note_t=note.replace("E43 stays OPEN. q62", "E43 closed. q62", 1)))
    mutation("note loses 59 count", lambda: m(note_t=note.replace("59 binder sites in 19 modules", "58 binder sites in 19 modules")))
    mutation("note loses ledger", lambda: m(note_t=note.replace("## Ledger", "## Ledger notes")))
    mutation("note loses cost 560", lambda: m(note_t=note.replace("L (974 n + 7222) + 560", "L (974 n + 7222) + 559")))
    mutation("audit status changed", lambda: m(map_t=gmap.replace("PASS with repairs R-Q61-1..3, E43 stays OPEN", "PASS, E43 stays OPEN")))
    mutation("note status removed", lambda: m(note_t=re.sub(r'(?m)^STATUS:.*\n', '', note, count=1)))

    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
