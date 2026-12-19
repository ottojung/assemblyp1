#!/usr/bin/env python3
"""Finite structural and statement-level checks for q40 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact bodies of the `SBw` definitions ``restoreLdW``,
    ``restoreCodeW``, ``primTailCodeW``, ``uThenSCodeW``, ``uSPrimCodeW``,
    ``vThenCodeW``, ``gThenCodeW``, ``smallCodeW`` and ``e43CodeW`` (the `W`
    assembly must use the `W` blocks);
  * the exact cost expression parsed out of ``K <= <cost>`` and the exact
    output tail parsed out of ``regVal t outOK = <tail>`` of every new
    `Runs` endpoint;
  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of every theorem of the module, and the
    exact bodies of every definition (a completeness check rejects a new
    unpinned theorem or definition);
  * that every bundled endpoint carries exactly one
    ``hLa : LayoutW n L u`` and that the module never mentions the fixed
    ``SB`` (only ``SBw``);
  * the exact ordered registration list of the ``RAM34`` lines in
    ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 4, and the ``STATUS`` quote is the one in the note;
  * a mutation suite (cost, constant, definition, bundle, hypothesis,
    registration, gap-map and note mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM34 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM34.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q40-506.md"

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


def signature(src: str, name: str, kind: str = "theorem") -> str:
    """The normalised binders-and-type part of a declaration, without proof."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    depth = 0
    i = 0
    while i < len(rest) - 1:
        ch = rest[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and rest.startswith(":=", i):
            break
        i += 1
    return norm(rest[:i])


def definition(src: str, name: str) -> str:
    """The normalised body of ``def name ...`` up to the next declaration."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"def {name} not found")
    rest = src[m.end():]
    j = rest.find(":=")
    if j < 0:
        raise Fail(f"def {name} has no body")
    body = rest[j + 2:]
    lines = body.splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if ln.startswith(("theorem", "def ", "lemma", "structure", "abbrev",
                          "instance", "end ", "namespace", "set_option",
                          "open ", "section")):
            break
        if ln.strip() == "":
            break
        out.append(ln)
    return norm("\n".join(out))


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

DEFS = {
    "restoreLdW": "[(0, cellN), (2, cellU), (17, SBw n L + 0)]",
    "restoreCodeW": "block (ldList (restoreLdW n L))",
    "primTailCodeW": ".branch outOK (.seq (block (ldList (primSetupW n L))) "
                     "(.seq primCode (.branch pOK succCode failCode))) failCode",
    "uThenSCodeW": ".seq (block (ldList (uSetupW n L))) "
                   "(.seq uCode (.branch rOK ((restoreCodeW n L).seq "
                   "(sBranchCodeW n L)) failCode))",
    "uSPrimCodeW": ".seq (uThenSCodeW n L) (primTailCodeW n L)",
    "vThenCodeW": ".seq (block (ldList (vumSetupW n L))) "
                  "(.seq vumCode (.branch vOK k failCode))",
    "gThenCodeW": ".seq (block (ldList gateSetup)) "
                  "(.seq gateCode (.branch gOK k failCode))",
    "smallCodeW": "gThenCodeW n L (vThenCodeW n L ((restoreCodeW n L).seq "
                  "(uSPrimCodeW n L)))",
    "e43CodeW": ".seq (block testL17) (.branch rLt (smallCodeW n L) (bigCodeW n L))",
}

# endpoint -> (exact cost expression, exact output tail)
RUNS = {
    "restore_sBranch_runsW": (
        "200000 * (n * L + 1) + 14",
        "(if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"),
    "primTail_runsW": (
        "64 * (n * L) + 80",
        "(if b && primOK g then 1 else 0)"),
    "uThenS_runsW": (
        "200000 * (n * L + 1) + 200",
        "(if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) "
        "∧ regVal t 1 = L ∧ memVal t (SBw n L + 1) = gBase ∧ GMem t gBase g"),
    "uSPrim_runsW": (
        "200300 * (n * L + 1)",
        "(if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0)"),
    "vThen_runsW": (
        "200500 * (n * L + 1)",
        "(if vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) "
        "n g rr && primOK g) then 1 else 0)"),
    "gThen_runsW": (
        "200600 * (n * L + 1)",
        "(if gate L u n && (vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall "
        "hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0)"),
    "smallCode_runsW": (
        "200600 * (n * L + 1)",
        "(if psiOK hn hL0 hL2 u g rr then 1 else 0)"),
    "e43_runsW": (
        "800008 * (n * L + 1)",
        "(if psiOK hn hL0 hL2 u g rr then 1 else 0)"),
    "e43_runsW_at": (
        "800008 * (n * L + 1)",
        "(if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"),
}

# exact whole statements (binders and type), for every theorem of the module
WHOLE = {
    "restoreLdW_length":
        "{n L : ℕ} : (restoreLdW n L).length = 3",
    "restore_runsW":
        "{L n : ℕ} (st : State (width n L)) : Runs (restoreCodeW n L) st (execBlock (ldList (restoreLdW n L)) st) 13",
    "restore_preserves_oneW":
        "{L n : ℕ} (st : State (width n L)) : regVal (execBlock (ldList (restoreLdW n L)) st) 1 = regVal st 1",
    "restore_specW":
        "{L n u cb : ℕ} (hLa : LayoutW n L u) (st : State (width n L)) (hN : memVal st cellN = n) (hU : memVal st cellU = u) (hCb : memVal st (SBw n L + 0) = cb) : regVal (execBlock (ldList (restoreLdW n L)) st) 0 = n ∧ regVal (execBlock (ldList (restoreLdW n L)) st) 2 = u ∧ regVal (execBlock (ldList (restoreLdW n L)) st) 17 = cb ∧ (execBlock (ldList (restoreLdW n L)) st).mem = st.mem",
    "sBranchCodeW_writesOnly":
        "(n L : ℕ) : CodeWritesOnly ({1, 5} : Finset ℕ) (sBranchCodeW n L)",
    "sBranchW_mem_frame":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs (sBranchCodeW n L) s t k) : ∀ a, a < 2 ^ width n L → a ∉ ({1, 5} : Finset ℕ) → memVal t a = memVal s a",
    "sBranchW_memVal_of_six":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs (sBranchCodeW n L) s t k) {a : ℕ} (ha : a < 2 ^ width n L) (h6 : 6 ≤ a) : memVal t a = memVal s a",
    "sBranchW_mem_addr":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs (sBranchCodeW n L) s t k) {a : ℕ} (ha : a < 2 ^ width n L) (haA : a ∉ ({1, 5} : Finset ℕ)) : t.mem (encode (width n L) a) = s.mem (encode (width n L) a)",
    "sBranchW_GMem":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs (sBranchCodeW n L) s t k) {gBase : ℕ} {g : DNARead L} (h6 : 6 ≤ gBase) (hw : gBase + L < 2 ^ width n L) (hm : GMem s gBase g) : GMem t gBase g",
    "restore_sBranch_runsW":
        "{L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hsup : SupIn st L n u B2 rb gb g rr) (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs ((restoreCodeW n L).seq (sBranchCodeW n L)) st t K ∧ K ≤ 200000 * (n * L + 1) + 14 ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)",
    "primTail_runsW":
        "{L n u gBase : ℕ} (hLa : LayoutW n L u) (hn : 1 ≤ n) (hL2 : 2 ≤ L) (st : State (width n L)) (g : DNARead L) (b : Bool) (hOut : regVal st outOK = (if b then 1 else 0)) (hLr : regVal st 1 = L) (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : ∃ t K, Runs (primTailCodeW n L) st t K ∧ K ≤ 64 * (n * L) + 80 ∧ regVal t outOK = (if b && primOK g then 1 else 0)",
    "uThenS_runsW":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (uThenSCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) + 200 ∧ (regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) ∧ regVal t 1 = L ∧ memVal t (SBw n L + 1) = gBase ∧ GMem t gBase g",
    "uSPrim_runsW":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (uSPrimCodeW n L) st t K ∧ K ≤ 200300 * (n * L + 1) ∧ regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0)",
    "vThen_runsW":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (vThenCodeW n L ((restoreCodeW n L).seq (uSPrimCodeW n L))) st t K ∧ K ≤ 200500 * (n * L + 1) ∧ regVal t outOK = (if vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g) then 1 else 0)",
    "gThen_runsW":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (smallCodeW n L) st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if gate L u n && (vConjOK hn (u + 2) g rr && (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0)",
    "smallCode_runsW":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (smallCodeW n L) st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
    "e43_runsW":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
    "e43_runsW_at":
        "{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ t K, Runs (e43CodeW n L) (AssemblyP1.Noisy5BLGuardRAM30.guardState n L u (2 * 56 ^ (L - 1)) (AssemblyP1.Noisy5BLGuardRAM30.rbW n L u) (AssemblyP1.Noisy5BLGuardRAM30.gbW n L u) cbW (gBaseW n L u) (AssemblyP1.Noisy5BLGuardRAM30.qBaseW n L) (AssemblyP1.Noisy5BLGuardRAM30.bndBaseW n L u) g rr) t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
    "smallCode_runs_fixed":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : AssemblyP1.Noisy5BLGuardRAM19.GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : AssemblyP1.Noisy5BLGuardRAM20.GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs AssemblyP1.Noisy5BLGuardRAM29.smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
    "e43_runs_fixed":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : AssemblyP1.Noisy5BLGuardRAM19.GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : AssemblyP1.Noisy5BLGuardRAM20.GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs AssemblyP1.Noisy5BLGuardRAM31.e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
}

BUNDLED = ["restore_sBranch_runsW", "uThenS_runsW", "uSPrim_runsW",
           "vThen_runsW", "gThen_runsW", "smallCode_runsW", "e43_runsW"]

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.restore_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.restore_preserves_oneW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.restore_specW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.sBranchCodeW_writesOnly",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.sBranchW_mem_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.sBranchW_memVal_of_six",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.sBranchW_GMem",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.restore_sBranch_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.primTail_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.uThenS_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.uSPrim_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.vThen_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.gThen_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.smallCode_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.e43_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.e43_runsW_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.smallCode_runs_fixed",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM34.e43_runs_fixed",
    "#print AssemblyP1.Noisy5BLGuardRAM34.smallCodeW",
    "#print AssemblyP1.Noisy5BLGuardRAM34.e43CodeW",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]

# the fixed scratch base, not its width-dependent namesake SBw
FIXED_SB = re.compile(r"(?<![\w.])SB(?![\w])")


# ---------------------------------------------------------------------------
# extraction
# ---------------------------------------------------------------------------

def cost_of(sig: str) -> str:
    m = re.search(r"K ≤ (.*?) ∧", sig)
    if not m:
        raise Fail("no cost expression in " + sig)
    return norm(m.group(1))


def output_of(sig: str) -> str:
    m = re.search(r"regVal t outOK = (.*)$", sig)
    if not m:
        raise Fail("no output bit in " + sig)
    return norm(m.group(1))


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram34: str, main: str, gap: str, note: str) -> None:
    r34 = strip_comments(ram34)

    # -- the W definitions --
    for name, body in DEFS.items():
        check(definition(r34, name) == body, f"definition {name} changed")

    # -- the Runs endpoints: exact cost and exact output tail --
    for name, (cost, output) in RUNS.items():
        sig = signature(r34, name)
        check(cost_of(sig) == cost, f"{name} cost changed")
        check(output_of(sig) == output, f"{name} output tail changed")

    # -- every bundled endpoint has exactly one LayoutW hypothesis --
    for name in BUNDLED:
        sig = signature(r34, name)
        check(sig.count("(hLa : LayoutW n L u)") == 1,
              f"{name} does not take exactly one LayoutW hypothesis")

    # -- exact whole statements --
    for name, sig in WHOLE.items():
        check(signature(r34, name) == sig, f"declaration {name} changed")

    # -- every theorem and every definition of the module is pinned above --
    check(set(re.findall(r"^theorem\s+([A-Za-z0-9_']+)", r34, re.M)) == set(WHOLE),
          "not every theorem of the module is pinned")
    check(set(re.findall(r"^def\s+([A-Za-z0-9_']+)", r34, re.M)) == set(DEFS),
          "not every definition of the module is pinned")

    # -- the module never mentions the fixed SB --
    check(not FIXED_SB.search(r34), "the module mentions the fixed SB")

    # -- registration --
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM34\.", ln)]
    check(reg == REG_BLOCK, "the RAM34 registration list changed")
    check("import AssemblyP1.Noisy5BLGuardRAM34" in main,
          "RAM34 is not imported by the library root")

    # -- no forbidden constructs --
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r34), f"forbidden {tok} in RAM34")

    # -- the gap-map entry and the note --
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block, re.M)
    check("lean-506-guard-q40-506.md" in mnote.group(1) and "§4" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note §4")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram34: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new34, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new34, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    # cost mutation of the central theorem
    expect_fail(sub("K ≤ 800008 * (n * L + 1)", "K ≤ 800009 * (n * L + 1)", ram34),
                main, gap, note, "e43 cost changed")
    # cost mutation of the small branch
    expect_fail(sub("K ≤ 200600 * (n * L + 1)", "K ≤ 200601 * (n * L + 1)", ram34),
                main, gap, note, "small branch cost changed")
    # definition mutation: the dispatch swapped
    expect_fail(sub("def e43CodeW (n L : ℕ) : Code := .seq (block testL17) "
                    "(.branch rLt (smallCodeW n L) (bigCodeW n L))",
                    "def e43CodeW (n L : ℕ) : Code := .seq (block testL17) "
                    "(.branch rLt (bigCodeW n L) (smallCodeW n L))", ram34),
                main, gap, note, "e43 dispatch changed")
    # fixed-SB mutation
    expect_fail(sub("def restoreLdW (n L : ℕ) : List (Reg × ℕ) := "
                    "[(0, cellN), (2, cellU), (17, SBw n L + 0)]",
                    "def restoreLdW (n L : ℕ) : List (Reg × ℕ) := "
                    "[(0, cellN), (2, cellU), (17, SB + 0)]", ram34),
                main, gap, note, "fixed SB introduced")
    # bundle mutation
    expect_fail(sub("(hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) "
                    "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
                    "(hUw : u + 34 < 2 ^ width n L) :\n    ∃ t K, Runs (e43CodeW n L)",
                    "(hbin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) "
                    "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
                    "(hUw : u + 34 < 2 ^ width n L) :\n    ∃ t K, Runs (e43CodeW n L)", ram34),
                main, gap, note, "e43 bundle changed")
    # hypothesis mutation: LayoutW removed
    expect_fail(sub("{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) "
                    "(hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) "
                    "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
                    "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
                    "(hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W",
                    "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} "
                    "(hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) "
                    "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
                    "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
                    "(hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W", ram34),
                main, gap, note, "e43 LayoutW hypothesis removed")
    # statement-level mutations of endpoints outside the old whole-statement set
    expect_fail(sub("(hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17)",
                    "(hF : GateFacts n L u) (hL2 : 2 ≤ L)", ram34),
                main, gap, note, "e43_runsW_at h17 removed")
    expect_fail(sub("(hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17)",
                    "(hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17) (hx : 0 < u)",
                    ram34), main, gap, note, "e43_runsW_at extra hypothesis")
    expect_fail(sub("(h6 : 6 ≤ a)", "(h6 : 5 ≤ a)", ram34),
                main, gap, note, "sBranchW_memVal_of_six threshold changed")
    expect_fail(sub("theorem sBranchCodeW_writesOnly (n L : ℕ) :\n"
                    "    CodeWritesOnly ({1, 5} : Finset ℕ) (sBranchCodeW n L)",
                    "theorem sBranchCodeW_writesOnly (n L : ℕ) :\n"
                    "    CodeWritesOnly ({1, 6} : Finset ℕ) (sBranchCodeW n L)", ram34),
                main, gap, note, "sBranchCodeW_writesOnly footprint changed")
    expect_fail(sub("(hUw : u + 34 < 2 ^ width n L)", "(hUw : u + 34 ≤ 2 ^ width n L)", ram34),
                main, gap, note, "hUw strictness changed")
    # registration mutations
    expect_fail(ram34, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram34, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram34, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "X", 1), gap, note,
                "registration renamed")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram34, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram34, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram34, main, gap.replace(
        "[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md) §4. E43",
        "[lean-506-guard-q39-506.md](lean-506-guard-q39-506.md) §4. E43", 1),
        note, "NOTE cites the wrong note")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram34, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram34 = RAM34.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram34, main, gap, note)
        run_mutations(ram34, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
