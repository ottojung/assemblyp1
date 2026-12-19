#!/usr/bin/env python3
"""Finite structural and statement-level checks for q39 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact bodies of the `SBw` setup lists ``qSetupW``, ``vumSetupW``,
    ``primSetupW``, ``bndLdW``, ``guardLdW``, ``uSetupW`` and ``bumpUW``;
  * the exact bodies of the `SBw` code definitions (the `W` assembly must
    use the `W` setup blocks);
  * for the nine `Runs` endpoints, the exact whole declaration (binders and
    type, so an added or removed hypothesis is caught), the exact cost
    expression parsed out of ``K <= <cost>`` and the exact output bit parsed
    out of ``regVal t outOK = <bit>``, plus the input bundle (`GuardInW` or
    `GuardIn20W`) each one consumes;
  * that every ported endpoint carries exactly one
    ``hLa : LayoutW n L u`` and that the module never mentions the fixed
    ``SB`` (only ``SBw``);
  * the exact whole-statement declarations of the seven setup specs and
    ``bumpUW_spec``;
  * the exact ordered registration list of the ``RAM33`` lines in
    ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 4, and the ``STATUS`` quote is the one in the note;
  * a mutation suite (cost, address, bundle, code-definition, registration,
    gap-map and note mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM33 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM33.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q39-506.md"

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

SETUP_LISTS = {
    "qSetupW": "[(10, SBw n L + 2)]",
    "vumSetupW": "[(2, SBw n L + 5), (10, SBw n L + 7), (15, SBw n L + 3), "
                 "(16, SBw n L + 4), (17, SBw n L + 0)]",
    "primSetupW": "[(2, SBw n L + 1)]",
    "bndLdW": "[(0, cellN), (1, SBw n L + 16), (2, SBw n L + 15), "
              "(3, SBw n L + 14), (8, SBw n L + 9), (9, SBw n L + 10), "
              "(23, SBw n L + 8), (24, cellRb), (25, cellGb), "
              "(29, SBw n L + 11), (7, SBw n L + 12), (31, cellU), "
              "(28, SBw n L + 14), (26, SBw n L + 8), (27, SBw n L + 13)]",
    "guardLdW": "[(0, cellN), (1, SBw n L + 16)]",
    "uSetupW": "[(AssemblyP1.Noisy5BLGuardRAM.rOne, SBw n L + 7), "
               "(AssemblyP1.Noisy5BLGuardRAM.rSumBase, SBw n L + 3), "
               "(AssemblyP1.Noisy5BLGuardRAM.rSqBase, SBw n L + 4)]",
    "bumpUW": "[.imm rSetA 1, .load rSetV rSetA, .imm rSetB 34, "
              ".bin .add rSetV rSetV rSetB, .store rSetA rSetV, "
              ".mov 2 rSetV, .imm rSetB (SBw n L + 0), .load 17 rSetB]",
}

CODE_DEFS = {
    "qSetupWCode": "ldList (qSetupW n L)",
    "vumSetupWCode": "ldList (vumSetupW n L)",
    "primSetupWCode": "ldList (primSetupW n L)",
    "afterPrimW": ".seq (block (primSetupWCode n L)) "
                  "(.seq AssemblyP1.Noisy5BLGuardRAM3.primCode bPrim)",
    "bQW": ".branch AssemblyP1.Noisy5BLGuardRAM19.qOK (afterVumW n L) failCode",
    "guardMidCodeW": ".seq (block gateSetupCode) "
                     "(.seq AssemblyP1.Noisy5BLGuardRAM4.gateCode (bGateW n L))",
    "tailCodeW": ".seq (block bndEqTest) "
                 "(.branch 7 (guardMidCodeW n L) (block [.imm outOK 0]))",
    "bndGuardCodeW": ".seq (block (bndSetup20W n L)) "
                     "(.seq bndStage (.seq (block (ldList (guardLdW n L))) "
                     "(tailCodeW n L)))",
    "sBranchCodeW": "(block (bumpUW n L)).seq sConjCode",
    "lGuardCodeW": "(block testL17).seq "
                   "(.branch rLt (sBranchCodeW n L) (bndGuardCodeW n L))",
    "bigCodeW": ".seq (block (ldList (uSetupW n L))) "
                "(.seq AssemblyP1.Noisy5BLGuardRAM.uCode "
                "(.branch outOK (lGuardCodeW n L) failCode))",
}

# endpoint -> (exact cost expression, exact output bit, input bundle or None)
RUNS = {
    "afterPrim_runsW": ("64 * (n * L) + 200",
                        "(if primOK g then 1 else 0)", None),
    "afterVum_runsW": ("64 * (n * L) + 800",
                       "(if (vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && "
                       "primOK g) then 1 else 0)", None),
    "afterQ_runsW": ("3400 * (n * L) + 4000",
                     "(if (qConjOK hn u rr && vConjOK hn (u + 2) g rr && "
                     "umConjOK hn hL0 u g rr && primOK g) then 1 else 0)", None),
    "guardMid_runsW": ("4000 * (n * L + 1)",
                       "(if (AssemblyP1.Noisy5BLGuardPsi.gate L u n && "
                       "qConjOK hn u rr && vConjOK hn (u + 2) g rr && "
                       "umConjOK hn hL0 u g rr && primOK g) then 1 else 0)",
                       "GuardInW"),
    "tail_runsW": ("4006 * (n * L + 1)",
                   "(if midOK L n u hn hL0 g rr && hbnd then 1 else 0)",
                   "GuardInW"),
    "bndGuard_runsW": ("7000 * (n * L + 1)",
                       "(if allOK L n u hn hL0 g rr then 1 else 0)",
                       "GuardIn20W"),
    "sBranch_runsW": ("200000 * (n * L + 1)",
                      "(if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)",
                      "AssemblyP1.Noisy5BLGuardRAM15.SupIn"),
    "lGuard_runsW": ("400000 * (n * L + 1)",
                     "(if L ≤ 17 then (if SconjSmall hL0 hL2 (u + 34) n g rr "
                     "then 1 else 0) else (if allOK L n u hn hL0 g rr then 1 "
                     "else 0))", "GuardIn20W"),
    "bigCode_runsW": ("800000 * (n * L + 1)",
                      "(if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr "
                      "then 1 else 0)", "GuardIn20W"),
}

SETUP_SPECS = {
    "qSetupW_spec":
        "{L n u qbase : ℕ} (hLa : LayoutW n L u) (st : State (width n L)) "
        "(hQ : memVal st (SBw n L + 2) = qbase) : "
        "regVal (execBlock (ldList (qSetupW n L)) st) 10 = qbase ∧ "
        "(execBlock (ldList (qSetupW n L)) st).mem = st.mem",
    "vumSetupW_spec":
        "{L n u cb : ℕ} (hLa : LayoutW n L u) (st : State (width n L)) "
        "(hU2 : memVal st (SBw n L + 5) = u + 2) "
        "(hOne : memVal st (SBw n L + 7) = 1) "
        "(hNL4 : memVal st (SBw n L + 3) = n * L + 4) "
        "(hNL8 : memVal st (SBw n L + 4) = n * L + 8) "
        "(hCb : memVal st (SBw n L + 0) = cb) : "
        "regVal (execBlock (ldList (vumSetupW n L)) st) 2 = u + 2 ∧ "
        "regVal (execBlock (ldList (vumSetupW n L)) st) 10 = 1 ∧ "
        "regVal (execBlock (ldList (vumSetupW n L)) st) 15 = n * L + 4 ∧ "
        "regVal (execBlock (ldList (vumSetupW n L)) st) 16 = n * L + 8 ∧ "
        "regVal (execBlock (ldList (vumSetupW n L)) st) 17 = cb ∧ "
        "(execBlock (ldList (vumSetupW n L)) st).mem = st.mem",
    "primSetupW_spec":
        "{L n u gBase : ℕ} (hLa : LayoutW n L u) (st : State (width n L)) "
        "(hG : memVal st (SBw n L + 1) = gBase) : "
        "regVal (execBlock (ldList (primSetupW n L)) st) 2 = gBase ∧ "
        "(execBlock (ldList (primSetupW n L)) st).mem = st.mem",
    "bumpUW_spec":
        "{L n u cb : ℕ} (hLa : LayoutW n L u) (st : State (width n L)) "
        "(hU : memVal st 1 = u) (hUw : u + 34 < 2 ^ width n L) "
        "(hCb : memVal st (SBw n L + 0) = cb) "
        "(hCbW : cb < 2 ^ width n L) : "
        "memVal (execBlock (bumpUW n L) st) 1 = u + 34 ∧ "
        "regVal (execBlock (bumpUW n L) st) 2 = u + 34 ∧ "
        "regVal (execBlock (bumpUW n L) st) 17 = cb ∧ "
        "regVal (execBlock (bumpUW n L) st) 1 = regVal st 1 ∧ "
        "regVal (execBlock (bumpUW n L) st) 0 = regVal st 0 ∧ "
        "(∀ β, β < 2 ^ width n L → β ≠ 1 → "
        "memVal (execBlock (bumpUW n L) st) β = memVal st β)",
}

# the exact whole statements (binders and type) of the nine `Runs` endpoints
RUNS_SPECS = {
    "afterPrim_runsW":
        '{L n u : ℕ} (hLa : LayoutW n L u) (hL : 2 ≤ L) (hn : 1 ≤ n) (st : State (width n L)) (g : DNARead L) (gBase : ℕ) (hLr : regVal st 1 = L) (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : ∃ t K, Runs (afterPrimW n L) st t K ∧ K ≤ 64 * (n * L) + 200 ∧ regVal t outOK = (if primOK g then 1 else 0)',
    "afterVum_runsW":
        '{L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase : ℕ) (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true) (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1) (hNL4 : memVal st (SBw n L + 3) = n * L + 4) (hNL8 : memVal st (SBw n L + 4) = n * L + 8) (hCb : memVal st (SBw n L + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : ∃ t K, Runs (afterVumW n L) st t K ∧ K ≤ 64 * (n * L) + 800 ∧ regVal t outOK = (if (vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
    "afterQ_runsW":
        '{L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ) (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true) (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u) (hQBase : memVal st (SBw n L + 2) = qbase) (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L) (hQTab : QTabMem st qbase n L u rr) (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1) (hNL4 : memVal st (SBw n L + 3) = n * L + 4) (hNL8 : memVal st (SBw n L + 4) = n * L + 8) (hCb : memVal st (SBw n L + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : ∃ t K, Runs (afterQW n L) st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧ regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
    "guardMid_runsW":
        '{L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (B2 rb gb cb gBase qbase : ℕ) (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) : ∃ t K, Runs (guardMidCodeW n L) st t K ∧ K ≤ 4000 * (n * L + 1) ∧ regVal t outOK = (if (AssemblyP1.Noisy5BLGuardPsi.gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
    "tail_runsW":
        '{L n u B2 rb gb cb gBase qbase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) (hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd) (hiff : regVal st wOK = 1 ↔ hbnd = true) : ∃ t K, Runs (tailCodeW n L) st t K ∧ K ≤ 4006 * (n * L + 1) ∧ regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0)',
    "bndGuard_runsW":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) : ∃ t K, Runs (bndGuardCodeW n L) st t K ∧ K ≤ 7000 * (n * L + 1) ∧ regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0)',
    "sBranch_runsW":
        '{L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr) (hNr : regVal st 0 = n) (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (sBranchCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)',
    "lGuard_runsW":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧ regVal t outOK = (if L ≤ 17 then (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) else (if allOK L n u hn hL0 g rr then 1 else 0))',
    "bigCode_runsW":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) : ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧ regVal t outOK = (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0)',
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.GuardInW.of_mem_eq",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.GuardIn20W.of_mem_eq",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.GuardInW.of_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.qSetupW_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.vumSetupW_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.primSetupW_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.bndSetup20W_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.guardLdW_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.afterPrim_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.afterVum_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.afterQ_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.guardMid_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.tail_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.bndGuard_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.bumpUW_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.sBranch_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.lGuard_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.uSetupW_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM33.bigCode_runsW",
    "#print AssemblyP1.Noisy5BLGuardRAM33.guardMidCodeW",
    "#print AssemblyP1.Noisy5BLGuardRAM33.bndGuardCodeW",
    "#print AssemblyP1.Noisy5BLGuardRAM33.lGuardCodeW",
    "#print AssemblyP1.Noisy5BLGuardRAM33.bigCodeW",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]

# the fixed scratch base, not its width-dependent namesake SBw
FIXED_SB = re.compile(r"(?<![\w.])SB(?![\w])")


# ---------------------------------------------------------------------------
# extraction
# ---------------------------------------------------------------------------

def cost_of(sig: str) -> str:
    m = re.search(r"K ≤ (.*?) ∧ regVal t outOK", sig)
    if not m:
        raise Fail("no cost expression in " + sig)
    return norm(m.group(1))


def output_of(sig: str) -> str:
    m = re.search(r"regVal t outOK = (.*)$", sig)
    if not m:
        raise Fail("no output bit in " + sig)
    return norm(m.group(1))


def bundle_of(sig: str) -> str | None:
    m = re.search(r"\((?:hin|hbin) : (\S+) st ", sig)
    return m.group(1) if m else None


def setup_addresses(body: str) -> list[str]:
    """The address expressions of a parsed setup list, in order."""
    return re.findall(r"\((?:[A-Za-z0-9_.]+, )?([^,()]+(?:\([^()]*\))?[^,()]*)\)",
                      body)[0:]


def addresses_of(body: str) -> list[str]:
    out = []
    for m in re.finditer(r"\(([^(),]+), ([^()]+(?:\([^()]*\))?)\)", body):
        out.append(norm(m.group(2)))
    return out


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram33: str, main: str, gap: str, note: str) -> None:
    r33 = strip_comments(ram33)

    # -- the setup lists --
    for name, body in SETUP_LISTS.items():
        check(definition(r33, name) == body, f"setup list {name} changed")

    # -- every setup address is a low cell or SBw n L + k with k <= 16 --
    for name in SETUP_LISTS:
        body = definition(r33, name)
        if name == "bumpUW":
            m = re.search(r"\.imm rSetB \((.*?)\)", body)
            check(m is not None and m.group(1) == "SBw n L + 0",
                  "bumpUW does not reload from SBw n L")
            continue
        for addr in addresses_of(body):
            if addr.startswith("SBw n L + "):
                k = int(addr[len("SBw n L + "):])
                check(0 <= k <= 16, f"{name} address SBw + {k} out of range")
            else:
                check(addr in ("cellN", "cellRb", "cellGb", "cellU",
                               "AssemblyP1.Noisy5BLGuardRAM.rOne",
                               "AssemblyP1.Noisy5BLGuardRAM.rSumBase",
                               "AssemblyP1.Noisy5BLGuardRAM.rSqBase"),
                      f"{name} has an unexpected address {addr}")

    # -- the code definitions use the SBw setup blocks --
    for name, body in CODE_DEFS.items():
        check(definition(r33, name) == body, f"code definition {name} changed")

    # -- the Runs endpoints: exact cost, exact output, exact input bundle --
    for name, (cost, output, bundle) in RUNS.items():
        sig = signature(r33, name)
        check(cost_of(sig) == cost, f"{name} cost changed")
        check(output_of(sig) == output, f"{name} output bit changed")
        if bundle is not None:
            check(bundle_of(sig) == bundle, f"{name} input bundle changed")
        check(sig.count("(hLa : LayoutW n L u)") == 1,
              f"{name} does not take exactly one LayoutW hypothesis")
        if bundle is None:
            check("SBw n L" in sig, f"{name} does not mention SBw")

    # -- exact whole-statement setup specs --
    for name, sig in SETUP_SPECS.items():
        check(signature(r33, name) == sig, f"setup spec {name} changed")

    # -- exact whole-statement Runs endpoints --
    for name, sig in RUNS_SPECS.items():
        check(signature(r33, name) == sig, f"Runs endpoint {name} changed")

    # -- the module never mentions the fixed SB --
    check(not FIXED_SB.search(r33), "the module mentions the fixed SB")

    # -- registration --
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM33\.", ln)]
    check(reg == REG_BLOCK, "the RAM33 registration list changed")
    check("import AssemblyP1.Noisy5BLGuardRAM33" in main,
          "RAM33 is not imported by the library root")

    # -- no forbidden constructs --
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r33), f"forbidden {tok} in RAM33")

    # -- the gap-map entry and the note --
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block, re.M)
    check("lean-506-guard-q39-506.md" in mnote.group(1) and "§4" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note §4")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram33: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new33, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new33, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    # cost mutation
    expect_fail(sub("K ≤ 4000 * (n * L + 1)", "K ≤ 4001 * (n * L + 1)", ram33),
                main, gap, note, "guardMid cost changed")
    # address mutation
    expect_fail(sub("def qSetupW (n L : ℕ) : List (Reg × ℕ) := [(10, SBw n L + 2)]",
                    "def qSetupW (n L : ℕ) : List (Reg × ℕ) := [(10, SBw n L + 3)]",
                    ram33), main, gap, note, "qSetupW address changed")
    # fixed-SB mutation
    expect_fail(sub("def qSetupW (n L : ℕ) : List (Reg × ℕ) := [(10, SBw n L + 2)]",
                    "def qSetupW (n L : ℕ) : List (Reg × ℕ) := [(10, SB + 2)]",
                    ram33), main, gap, note, "fixed SB introduced")
    # bundle mutation
    expect_fail(sub("(hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) :\n    ∃ t K, "
                    "Runs (guardMidCodeW n L)",
                    "(hin : GuardIn20W st L n u B2 rb gb cb gBase qbase 0 g rr) :\n    ∃ t K, "
                    "Runs (guardMidCodeW n L)", ram33),
                main, gap, note, "guardMid bundle changed")
    # code-definition mutation
    expect_fail(sub("def afterPrimW (n L : ℕ) : Code :=",
                    "def afterPrimW (n L : ℕ) : Code :=\n  .seq (block (ldList (qSetupW n L)))",
                    ram33), main, gap, note, "afterPrim code changed")
    # registration mutations
    expect_fail(ram33, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram33, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram33, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "X", 1), gap, note,
                "registration renamed")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram33, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram33, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram33, main, gap.replace(
        "[lean-506-guard-q39-506.md](lean-506-guard-q39-506.md) §4. E43",
        "[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md) §4. E43", 1),
        note, "NOTE cites the wrong note")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram33, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram33 = RAM33.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram33, main, gap, note)
        run_mutations(ram33, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
