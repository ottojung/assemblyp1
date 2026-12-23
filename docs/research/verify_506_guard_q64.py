#!/usr/bin/env python3
"""Finite structural and statement-level checks for q64 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

It parses declarations (comments stripped, whitespace normalised) and compares
each declaration exactly:
  * every theorem of the six new Noisy5BLGuardVUMChain modules is pinned by
    exact normalised statement, with completeness and duplicate-name checks;
  * the modules define nothing (no def/instance/structure/...) and their
    import lists are pinned exactly;
  * no sorry/admit/axiom/constant/native_decide/unsafe/partial/extern/
    implemented_by/opaque, no private/protected/local/scoped/attributed or
    indented declarations;
  * no `6 <= u` anywhere in the code of the new modules;
  * the cost constants of every module are pinned exactly (by the statements
    themselves) and the chain-link dependencies are present;
  * the raw `6 <= u` source census equals the pinned census, the remaining
    (no `_any` counterpart) sites are the pinned 22 in 9 modules, and the note
    states them;
  * E43 gap-map entry has exactly one AUDIT/AUDIT-STATUS/NOTE/STATUS line;
    AUDIT/AUDIT-STATUS is the q63 review's, NOTE cites this note Section 6,
    STATUS is the one in the note, and label is still OPEN;
  * note says E43 stays OPEN and has a complete Ledger;
  * AssemblyP1.lean carries the six imports and the 21 `#print axioms`
    registration lines;
  * a statement-level mutation suite is rejected (each mutation is re-run
    through the same pin set).

The printed check count covers accepted verification only.
It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q64-506.md"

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
DECL_MODIFIERS = r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
INDENTED_DECL = re.compile(
    rf"(?m)^[ \t]+(?:@\[[^\n]*\]\s*)?{DECL_MODIFIERS}(?:theorem|lemma|def|instance|structure|class|inductive|abbrev|example)\b")
MODIFIED_DECL = re.compile(
    rf"(?m)^(?:@\[[^\n]*\]\s*)?(?:private|protected|noncomputable|local|scoped)\s+(?:theorem|lemma|def)\b")


def declarations(code: str):
    result = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?" + DECL_MODIFIERS
            + r"(theorem|lemma)\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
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
    bad = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?" + DECL_MODIFIERS
            + r"(def|instance|structure|class|inductive|abbrev|example|axiom|constant|opaque)\b",
            code, re.M):
        rest = code[m.end():].lstrip()
        name = rest.split(None, 1)[0] if rest else "<unnamed>"
        bad.append(name)
    return bad


def load(path: Path) -> str:
    check(path.exists(), f"missing file: {path}")
    return path.read_text()


def expect_exact(decls, expected):
    got_names = [n for n, _ in decls]
    exp_names = [n for n, _ in expected]
    check(got_names == exp_names, f"declaration name list mismatch: got {got_names}, expected {exp_names}")
    for (gn, gs), (en, es) in zip(decls, expected):
        check(gn == en, f"name mismatch {gn} != {en}")
        check(gs == norm(es), f"statement mismatch for {en}:\nGOT: {gs}\nEXP: {norm(es)}")


# ---- pinned statements (exact, from the built modules) ----

NOISY5BLGUARDVUMCHAIN29 = [
    ('restore_sBranch_runs_any', """theorem restore_sBranch_runs_any {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hsup : SupIn st L n u B2 rb gb g rr) (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (restoreCode.seq sBranchCode) st t K ∧ K ≤ 200000 * (n * L + 1) + 14 ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"""),
    ('uThenS_runs_any', """theorem uThenS_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs uThenSCode st t K ∧ K ≤ 200000 * (n * L + 1) + 200 ∧ (regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) ∧ regVal t 1 = L ∧ memVal t (SB + 1) = gBase ∧ GMem t gBase g"""),
    ('uSPrim_runs_any', """theorem uSPrim_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs uSPrimCode st t K ∧ K ≤ 200300 * (n * L + 1) ∧ regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0)"""),
    ('vThen_runs_any', """theorem vThen_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (vThenCode (restoreCode.seq uSPrimCode)) st t K ∧ K ≤ 200500 * (n * L + 1) ∧ regVal t outOK = (if vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g) then 1 else 0)"""),
    ('gThen_runs_any', """theorem gThen_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if gate L u n && (vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0)"""),
    ('smallCode_runs_any', """theorem smallCode_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
]

NOISY5BLGUARDVUMCHAIN31 = [
    ('e43_runs_any', """theorem e43_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
]

NOISY5BLGUARDVUMCHAIN33 = [
    ('afterQ_runsW_any', """theorem afterQ_runsW_any {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ) (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true) (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u) (hQBase : memVal st (SBw n L + 2) = qbase) (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L) (hQTab : QTabMem st qbase n L u rr) (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1) (hNL4 : memVal st (SBw n L + 3) = n * L + 4) (hNL8 : memVal st (SBw n L + 4) = n * L + 8) (hCb : memVal st (SBw n L + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : ∃ t K, Runs (afterQW n L) st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧ regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)"""),
    ('guardMid_runsW_any', """theorem guardMid_runsW_any {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (B2 rb gb cb gBase qbase : ℕ) (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) : ∃ t K, Runs (guardMidCodeW n L) st t K ∧ K ≤ 4000 * (n * L + 1) ∧ regVal t outOK = (if (AssemblyP1.Noisy5BLGuardPsi.gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)"""),
    ('tail_runsW_any', """theorem tail_runsW_any {L n u B2 rb gb cb gBase qbase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) (hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd) (hiff : regVal st wOK = 1 ↔ hbnd = true) : ∃ t K, Runs (tailCodeW n L) st t K ∧ K ≤ 4006 * (n * L + 1) ∧ regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0)"""),
    ('bndGuard_runsW_any', """theorem bndGuard_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) : ∃ t K, Runs (bndGuardCodeW n L) st t K ∧ K ≤ 7000 * (n * L + 1) ∧ regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0)"""),
    ('sBranch_runsW_any', """theorem sBranch_runsW_any {L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr) (hNr : regVal st 0 = n) (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (sBranchCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"""),
    ('lGuard_runsW_any', """theorem lGuard_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧ regVal t outOK = (if L ≤ 17 then (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) else (if allOK L n u hn hL0 g rr then 1 else 0))"""),
    ('bigCode_runsW_any', """theorem bigCode_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) : ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧ regVal t outOK = (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
]

NOISY5BLGUARDVUMCHAIN34 = [
    ('restore_sBranch_runsW_any', """theorem restore_sBranch_runsW_any {L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hsup : SupIn st L n u B2 rb gb g rr) (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs ((restoreCodeW n L).seq (sBranchCodeW n L)) st t K ∧ K ≤ 200000 * (n * L + 1) + 14 ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"""),
    ('uThenS_runsW_any', """theorem uThenS_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (uThenSCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) + 200 ∧ (regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) ∧ regVal t 1 = L ∧ memVal t (SBw n L + 1) = gBase ∧ GMem t gBase g"""),
    ('uSPrim_runsW_any', """theorem uSPrim_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (uSPrimCodeW n L) st t K ∧ K ≤ 200300 * (n * L + 1) ∧ regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0)"""),
    ('vThen_runsW_any', """theorem vThen_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (vThenCodeW n L ((restoreCodeW n L).seq (uSPrimCodeW n L))) st t K ∧ K ≤ 200500 * (n * L + 1) ∧ regVal t outOK = (if vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g) then 1 else 0)"""),
    ('gThen_runsW_any', """theorem gThen_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (smallCodeW n L) st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if gate L u n && (vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0)"""),
    ('smallCode_runsW_any', """theorem smallCode_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (smallCodeW n L) st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ('e43_runsW_any', """theorem e43_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ('e43_runsW_at_any', """theorem e43_runsW_at_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ t K, Runs (e43CodeW n L) (AssemblyP1.Noisy5BLGuardRAM30.guardState n L u (2 * 56 ^ (L - 1)) (AssemblyP1.Noisy5BLGuardRAM30.rbW n L u) (AssemblyP1.Noisy5BLGuardRAM30.gbW n L u) cbW (gBaseW n L u) (AssemblyP1.Noisy5BLGuardRAM30.qBaseW n L) (AssemblyP1.Noisy5BLGuardRAM30.bndBaseW n L u) g rr) t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('smallCode_runs_fixed_any', """theorem smallCode_runs_fixed_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : AssemblyP1.Noisy5BLGuardRAM19.GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : AssemblyP1.Noisy5BLGuardRAM20.GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs AssemblyP1.Noisy5BLGuardRAM29.smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ('e43_runs_fixed_any', """theorem e43_runs_fixed_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : AssemblyP1.Noisy5BLGuardRAM19.GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : AssemblyP1.Noisy5BLGuardRAM20.GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs AssemblyP1.Noisy5BLGuardRAM31.e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
]

NOISY5BLGUARDVUMCHAIN35 = [
    ('e43_after_pre_runs_any', """theorem e43_after_pre_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true) (hgateS : AssemblyP1.Noisy5BLGuardQ7.gateSmall L (u + 34) n = true) {g : DNARead L} {rr : Fin n → DNARead L} (hB2def : B2 = 2 * 56 ^ (L - 1)) (pre : Code) (st mid : State (width n L)) (Kpre : ℕ) (hpre : Runs pre st mid Kpre) (hbin : AssemblyP1.Noisy5BLGuardRAM30.GuardIn20W mid L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn mid L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K) ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t AssemblyP1.Noisy5BLGuardRAM19.outOK = (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
]

NOISY5BLGUARDVUMCHAIN37 = [
    ('e43_total_runsW_any', """theorem e43_total_runsW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) : ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t (1 + (30 * L + 43) + K) ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_total_boundW_any', """theorem e43_total_boundW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) : ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t K ∧ K ≤ 800045 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_total_runsW_at_any', """theorem e43_total_runsW_at_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧ K ≤ 800045 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]

MODULES = [
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain29.lean", NOISY5BLGUARDVUMCHAIN29, ['import AssemblyP1.Noisy5BLGuardRAM29', 'import AssemblyP1.Noisy5BLGuardVUMChain24']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain31.lean", NOISY5BLGUARDVUMCHAIN31, ['import AssemblyP1.Noisy5BLGuardRAM31', 'import AssemblyP1.Noisy5BLGuardVUMChain26', 'import AssemblyP1.Noisy5BLGuardVUMChain29']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain33.lean", NOISY5BLGUARDVUMCHAIN33, ['import AssemblyP1.Noisy5BLGuardRAM33', 'import AssemblyP1.Noisy5BLGuardVUMChain18', 'import AssemblyP1.Noisy5BLGuardCapstone']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain34.lean", NOISY5BLGUARDVUMCHAIN34, ['import AssemblyP1.Noisy5BLGuardRAM34', 'import AssemblyP1.Noisy5BLGuardVUMChain29', 'import AssemblyP1.Noisy5BLGuardVUMChain31', 'import AssemblyP1.Noisy5BLGuardVUMChain33']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain35.lean", NOISY5BLGUARDVUMCHAIN35, ['import AssemblyP1.Noisy5BLGuardRAM35', 'import AssemblyP1.Noisy5BLGuardVUMChain34']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain37.lean", NOISY5BLGUARDVUMCHAIN37, ['import AssemblyP1.Noisy5BLGuardRAM37', 'import AssemblyP1.Noisy5BLGuardVUMChain35']),

]

REMAINING = {
    "Noisy5BLGuardRAM23": 2,
    "Noisy5BLGuardRAM40": 2,
    "Noisy5BLGuardRAM45": 1,
    "Noisy5BLGuardRAM49": 1,
    "Noisy5BLGuardRAM50": 2,
    "Noisy5BLGuardRAM51": 4,
    "Noisy5BLGuardRAM52": 6,
    "Noisy5BLGuardLayout": 2,
    "Noisy5BLGuardSampleSize": 2,
}

CENSUS = {
    "Noisy5BLGuardRAM11": 1,
    "Noisy5BLGuardRAM18": 4,
    "Noisy5BLGuardRAM19": 2,
    "Noisy5BLGuardRAM21": 2,
    "Noisy5BLGuardRAM22": 2,
    "Noisy5BLGuardRAM23": 2,
    "Noisy5BLGuardRAM24": 2,
    "Noisy5BLGuardRAM25": 2,
    "Noisy5BLGuardRAM26": 1,
    "Noisy5BLGuardRAM29": 6,
    "Noisy5BLGuardRAM31": 1,
    "Noisy5BLGuardRAM33": 7,
    "Noisy5BLGuardRAM34": 10,
    "Noisy5BLGuardRAM35": 1,
    "Noisy5BLGuardRAM37": 3,
    "Noisy5BLGuardRAM40": 2,
    "Noisy5BLGuardRAM45": 1,
    "Noisy5BLGuardRAM49": 1,
    "Noisy5BLGuardRAM50": 2,
    "Noisy5BLGuardRAM51": 4,
    "Noisy5BLGuardRAM52": 6,
    "Noisy5BLGuardCost": 1,
    "Noisy5BLGuardLayout": 2,
    "Noisy5BLGuardSampleSize": 2,
}

REG_LINES = REG_LINES = [
    'import AssemblyP1.Noisy5BLGuardVUMChain29',
    'import AssemblyP1.Noisy5BLGuardVUMChain31',
    'import AssemblyP1.Noisy5BLGuardVUMChain33',
    'import AssemblyP1.Noisy5BLGuardVUMChain34',
    'import AssemblyP1.Noisy5BLGuardVUMChain35',
    'import AssemblyP1.Noisy5BLGuardVUMChain37',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain29.restore_sBranch_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain29.uThenS_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain29.uSPrim_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain29.vThen_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain29.gThen_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain29.smallCode_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain31.e43_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.afterQ_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.guardMid_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.tail_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.bndGuard_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.sBranch_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.lGuard_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain33.bigCode_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.restore_sBranch_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.uThenS_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.uSPrim_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.vThen_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.gThen_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.smallCode_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.e43_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.e43_runsW_at_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.smallCode_runs_fixed_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain34.e43_runs_fixed_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain35.e43_after_pre_runs_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain37.e43_total_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain37.e43_total_boundW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain37.e43_total_runsW_at_any',
]

NOTE_HEADINGS = [
    "## 0. Result",
    "## 1. Re-threading `3 <= u`: `RAM29`",
    "## 2. Re-threading `3 <= u`: `RAM31`",
    "## 3. Re-threading `3 <= u`: `RAM33`",
    "## 4. Re-threading `3 <= u`: `RAM34`",
    "## 5. Re-threading `3 <= u`: `RAM35` and `RAM37`",
    "## 6. E43",
    "## 7. Environment and checks",
    "## Ledger",
]

NOTE_STRINGS = [
    "Noisy5BLGuardVUMChain29.lean", "Noisy5BLGuardVUMChain31.lean",
    "Noisy5BLGuardVUMChain33.lean", "Noisy5BLGuardVUMChain34.lean",
    "Noisy5BLGuardVUMChain35.lean", "Noisy5BLGuardVUMChain37.lean",
    "E43 stays OPEN", "67 occurrences in 24 guard modules",
    "200000 * (n * L + 1) + 14", "200000 * (n * L + 1) + 200",
    "200300 * (n * L + 1)", "200500 * (n * L + 1)", "200600 * (n * L + 1)",
    "800008 * (n * L + 1)", "800045 * (n * L + 1)", "3400 * (n * L) + 4000",
    "4000 * (n * L + 1)", "4006 * (n * L + 1)", "7000 * (n * L + 1)",
    "400000 * (n * L + 1)", "800000 * (n * L + 1)",
    "22 in 9", "RAM23's two are width diagnostics" if False else "width diagnostics at `u + 34`",
    "verify_506_guard_q64.py", "m2-gap-map-506.md",
    "Build completed successfully (10121 jobs)",
    "gap-map checks passed", "research documentation integrity checks passed",
]

LEDGER_FIELDS = [
    "- **Question.**", "- **Result.**", "- **Epistemic class.**", "- **Assumptions.**",
    "- **Evidence.**", "- **Failed approaches.**", "- **Recommended next packet.**",
    "- **Branch and commit.**",
]

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe", "partial", "extern", "implemented_by"]

LINKS = {
    "Noisy5BLGuardVUMChain29.lean": ["sBranch_runsW_any"],
    "Noisy5BLGuardVUMChain31.lean": ["smallCode_runs_any", "bigCode_runs_any"],
    "Noisy5BLGuardVUMChain33.lean": ["sConj_runsW_any", "vumFits_at_u34_of_gateSmall_any"],
    "Noisy5BLGuardVUMChain34.lean": ["sBranch_runsW_any", "bigCode_runsW_any", "smallCode_runs_any", "e43_runs_any"],
    "Noisy5BLGuardVUMChain35.lean": ["e43_runsW_any"],
    "Noisy5BLGuardVUMChain37.lean": ["e43_after_pre_runs_any"],
}


# ---- artifact-level checks (shared by the accepted run and every mutation) ----

def module_checks(mod_texts: dict) -> None:
    for path, expected, imports in MODULES:
        src = mod_texts.get(path, "")
        code = strip_comments(src)
        decls = declarations(code)
        names = [n for n, _ in decls]
        check(len(names) == len(set(names)), f"duplicate declaration names in {path}")
        check(definitions(code) == [], f"unexpected non-theorem declarations in {path}: {definitions(code)}")
        for bad in BANNED:
            check(re.search(rf"\b{re.escape(bad)}\b", code) is None, f"banned token {bad!r} in {path}")
        check(INDENTED_DECL.search(code) is None, f"indented declaration in {path}")
        check(MODIFIED_DECL.search(code) is None, f"modified declaration in {path}")
        expect_exact(decls, expected)
        got_imports = [l.strip() for l in code.splitlines() if l.strip().startswith("import ")]
        check(got_imports == imports, f"{path.name} import list mismatch: {got_imports}")
        check("6 ≤ u" not in code and "6 <= u" not in code, f"{path.name} still contains 6 <= u in code")
        check("3 ≤ u" in code or "3 <= u" in code, f"{path.name} missing 3 <= u")
        for link in LINKS[path.name]:
            check(link in code, f"{path.name} missing chain link {link}")


def census_checks() -> None:
    got = {}
    for p in sorted((ROOT / "AssemblyP1").glob("Noisy5BLGuardRAM*.lean")):
        c = p.read_text().count("6 ≤ u")
        if c:
            got[p.stem] = c
    for extra in ["Noisy5BLGuardLayout", "Noisy5BLGuardSampleSize", "Noisy5BLGuardCost"]:
        c = (ROOT / f"AssemblyP1/{extra}.lean").read_text().count("6 ≤ u")
        if c:
            got[extra] = c
    check(got == CENSUS, f"6 <= u census mismatch: {got}")
    check(sum(CENSUS.values()) == 67, "census total is not 67")
    check(sum(REMAINING.values()) == 22, "remaining total is not 22")
    check(set(REMAINING) <= set(CENSUS), "remaining modules are not in the census")


def assembly_checks(asm_text: str) -> None:
    for line in REG_LINES:
        check(line in asm_text, f"AssemblyP1.lean missing registration line: {line}")


def note_checks(note_text: str) -> None:
    check("E43 stays OPEN" in note_text, "note must say E43 stays OPEN")
    for heading in NOTE_HEADINGS:
        check(re.search(rf"(?m)^{re.escape(heading)}$", note_text) is not None,
              f"note missing heading: {heading}")
    for s in NOTE_STRINGS:
        check(s in note_text, f"note missing required string: {s}")
    for field in LEDGER_FIELDS:
        check(field in note_text, f"note missing ledger field: {field}")
    for mod, count in REMAINING.items():
        check(f"`{mod.replace('Noisy5BLGuard', '')}` {count}" in note_text,
              f"note missing remaining site {mod} {count}")


def extract_e43(map_text: str) -> dict:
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


def map_checks(map_text: str, note_text: str) -> None:
    e43 = extract_e43(map_text)
    check(e43["LABEL"] == "OPEN", f"E43 label is not OPEN: {e43['LABEL']}")
    check("lean-506-guard-q63-review-506.md" in e43["AUDIT"], "E43 AUDIT should cite q63 review")
    check("PASS with repairs R-Q63-1..3, E43 stays OPEN" in e43["AUDIT-STATUS"], "E43 AUDIT-STATUS mismatch")
    check("lean-506-guard-q64-506.md" in e43["NOTE"], "E43 NOTE should cite q64 note")
    check("§6" in e43["NOTE"], "E43 NOTE should cite section 6")
    note_status_m = re.search(r'(?m)^STATUS:\s*(<<.*?>>)\s*$', note_text)
    check(note_status_m is not None, "note missing STATUS line")
    note_status = note_status_m.group(1)
    check(e43["STATUS"] == note_status, "E43 STATUS does not match note STATUS")
    check("E43 stays OPEN" in e43["STATUS"], "E43 STATUS must say stays OPEN")
    check("q64 re-threads RAM29-RAM37 at 3 <= u" in e43["STATUS"], "E43 STATUS missing q64 summary")


def run_checks() -> None:
    module_checks({p: load(p) for p, _, _ in MODULES})
    census_checks()
    assembly_checks(load(ROOT / "AssemblyP1.lean"))
    note_checks(load(NOTE))
    map_checks(load(MAP), load(NOTE))


def mutation(name: str, mutate) -> None:
    global MUTATIONS
    MUTATIONS += 1
    try:
        mod_texts, note_text, map_text, asm_text = mutate()
        module_checks(mod_texts)
        census_checks()
        assembly_checks(asm_text)
        note_checks(note_text)
        map_checks(map_text, note_text)
    except Fail:
        return
    raise Fail(f"mutation survived: {name}")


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
        return (d,
                note_t if note_t is not None else note,
                map_t if map_t is not None else gmap,
                asm_t if asm_t is not None else asm)

    def mut_e43(field: str, new: str) -> str:
        m43 = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", gmap)
        assert m43
        block = m43.group(0)
        new_block, count = re.subn(rf"(?m)^{field}: .*$", f"{field}: {new}", block, count=1)
        assert count == 1
        return gmap[:m43.start()] + new_block + gmap[m43.end():]

    def mut_status(new_status: str) -> str:
        return re.sub(r'(?m)^STATUS: <<.*?>>$', f'STATUS: {new_status}', note, count=1)

    paths = {p.name: p for p, _, _ in MODULES}
    p29 = paths["Noisy5BLGuardVUMChain29.lean"]
    p31 = paths["Noisy5BLGuardVUMChain31.lean"]
    p33 = paths["Noisy5BLGuardVUMChain33.lean"]
    p34 = paths["Noisy5BLGuardVUMChain34.lean"]
    p37 = paths["Noisy5BLGuardVUMChain37.lean"]

    mutation("29 cost 200600->200599", lambda: m({p29: base[p29].replace("K ≤ 200600 * (n * L + 1)", "K ≤ 200599 * (n * L + 1)", 1)}))
    mutation("29 weaken 3<=u to 2<=u", lambda: m({p29: base[p29].replace("(hu3 : 3 ≤ u)", "(hu3 : 2 ≤ u)")}))
    mutation("29 drop sBranch_runsW_any call", lambda: m({p29: base[p29].replace("sBranch_runsW_any", "sBranch_runsW")}))
    mutation("31 reintroduce 6<=u binder", lambda: m({p31: base[p31].replace("(hu3 : 3 ≤ u)", "(hu3 : 3 ≤ u) (hu6 : 6 ≤ u)")}))
    mutation("31 cost 800008->800007", lambda: m({p31: base[p31].replace("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", 1)}))
    mutation("33 change output register", lambda: m({p33: base[p33].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("33 drop sConj_runsW_any call", lambda: m({p33: base[p33].replace("sConj_runsW_any", "sConj_runsW")}))
    mutation("33 gateSmall argument", lambda: m({p33: base[p33].replace("gateSmall L (u + 34) n = true", "gateSmall L (u + 4) n = true")}))
    mutation("34 cost 800008->800007", lambda: m({p34: base[p34].replace("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", 1)}))
    mutation("34 drop bigCode_runsW_any call", lambda: m({p34: base[p34].replace("bigCode_runsW_any", "bigCode_runsW")}))
    mutation("37 cost 800045->800044", lambda: m({p37: base[p37].replace("K ≤ 800045 * (n * L + 1)", "K ≤ 800044 * (n * L + 1)", 1)}))
    mutation("37 weaken 3<=u to 2<=u", lambda: m({p37: base[p37].replace("(hu3 : 3 ≤ u)", "(hu3 : 2 ≤ u)")}))
    mutation("29 add private def", lambda: m({p29: base[p29] + "\nprivate def sneaky : Nat := 1\n"}))
    mutation("29 add attributed theorem", lambda: m({p29: base[p29] + "\n@[simp] theorem sneaky2 : True := trivial\n"}))
    mutation("29 add indented theorem", lambda: m({p29: base[p29] + "\n  theorem sneaky3 : True := trivial\n"}))
    mutation("29 add local instance", lambda: m({p29: base[p29] + "\nlocal instance : Inhabited Nat := ⟨0⟩\n"}))
    mutation("29 add extra import", lambda: m({p29: "import AssemblyP1.Noisy5BLGuardRAM1\n" + base[p29]}))
    mutation("missing reg line", lambda: m(asm_t=asm.replace("#print axioms AssemblyP1.Noisy5BLGuardVUMChain37.e43_total_runsW_at_any\n", "")))
    mutation("missing import", lambda: m(asm_t=asm.replace("import AssemblyP1.Noisy5BLGuardVUMChain35\n", "")))
    mutation("E43 label PROVED", lambda: m(map_t=mut_e43("LABEL", "PROVED-AUDITED")))
    mutation("E43 status loses OPEN", lambda: m(map_t=gmap.replace("E43 stays OPEN. q64", "E43 closed. q64", 1),
                                             note_t=note.replace("E43 stays OPEN. q64", "E43 closed. q64", 1)))
    mutation("E43 audit swapped to q62 review", lambda: m(map_t=mut_e43("AUDIT", "[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md) §Overall")))
    mutation("note loses census count", lambda: m(note_t=note.replace("67 occurrences in 24 guard modules", "66 occurrences in 24 guard modules")))
    mutation("note loses ledger", lambda: m(note_t=note.replace("## Ledger", "## Ledger notes")))
    mutation("note loses cost 200600", lambda: m(note_t=note.replace("200600 * (n * L + 1)", "200599 * (n * L + 1)")))
    mutation("note status removed", lambda: m(note_t=re.sub(r'(?m)^STATUS:.*\n', '', note, count=1)))
    mutation("note status diverges from map", lambda: m(note_t=mut_status("<<E43 stays OPEN. divergent.>>")))

    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
