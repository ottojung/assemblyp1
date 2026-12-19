#!/usr/bin/env python3
"""Finite structural and statement-level checks for q37 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact definition of the program ``e43Code``;
  * the exact declaration (binders and type) of ``e43_runs``, compared
    whole-statement;
  * the cost constant ``C = 800008`` parsed out of ``e43_runs``, and the
    consistency ``C >= 7 + max(cost smallCode_runs, cost bigCode_runs)`` with
    the two branch costs parsed out of their own statements;
  * the exact field lists of ``GuardInW`` and ``GuardIn20W`` (names and
    types, in order, ``GuardIn20W`` extending ``GuardInW``), the exact
    definition of ``guardMem`` and the exact layout functions
    ``bndBaseW``, ``rbW``, ``gbW``, ``cbW``, ``qBaseW``, ``gBaseW``;
  * the exact signatures of the six registered ``RAM30`` endpoints;
  * the exact ordered registration list of the ``RAM30``/``RAM31`` lines in
    ``AssemblyP1.lean``, appended after the unchanged ``RAM29`` block;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in either module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note, and
    the ``STATUS`` quote is the one in the note's §4;
  * a mutation suite (statement-level, cost, program, field-list, layout and
    registration mutations) is rejected.

It checks no proof term; those are checked by ``lake build --wfail``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM30 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM30.lean"
RAM31 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM31.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q37-506.md"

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


DECL_START = ("theorem", "def ", "lemma", "structure", "abbrev", "instance",
              "end ", "namespace", "set_option", "open ", "section", "/-!")


def structure_header(src: str, name: str) -> str:
    """The normalised header of a structure (binders, sort, extends)."""
    m = re.search(r"^structure\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"structure {name} not found")
    rest = src[m.end():]
    j = rest.find("where")
    if j < 0:
        raise Fail(f"structure {name} has no body")
    return norm(rest[:j])


def structure_fields(src: str, name: str) -> list[str]:
    """The field lines (``name : type``) of a structure, in order."""
    m = re.search(r"^structure\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"structure {name} not found")
    rest = src[m.end():]
    lines = rest.splitlines()
    out = []
    started = False
    for ln in lines:
        if not started:
            if "where" in ln:
                started = True
            continue
        if ln.strip() == "":
            break
        if ln.startswith("  ") and not ln.startswith("   "):
            out.append(norm(ln))
        else:
            break
    return out


# ---------------------------------------------------------------------------
# golden declarations
# ---------------------------------------------------------------------------

E43CODE = ".seq (block testL17) (.branch rLt smallCode bigCode)"

E43SIG = """{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""

GUARDMEM = """region rb (n * L) (readsVal rr) (region gb L (genomeVal g) (region cb 4 (cntVal g) (region (n * L + 4) 4 (sumVal rr) (region (n * L + 8) 4 (sqVal rr) (region qbase (9 * GQ u) (qOff u rr) (region gBase L (gVal g) (scratchVal n L u B2 rb gb cb gBase qbase bndBase))))))) x"""

LAYOUTS = {
    "bndBaseW": "SBw n L + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u)",
    "rbW": "bndBaseW n L u + 2 * GB L",
    "gbW": "rbW n L u + n * L",
    "cbW": "17",
    "qBaseW": "n * L + 16",
    "gBaseW": "n * L + 16 + 9 * GQ u",
}

GUARDINW = [
    "hN : regVal st 0 = n",
    "hL : regVal st 1 = L",
    "hU : memVal st 1 = u",
    "hCb : memVal st (SBw n L + 0) = cb",
    "hGBase : memVal st (SBw n L + 1) = gBase",
    "hQBase : memVal st (SBw n L + 2) = qbase",
    "hNL4 : memVal st (SBw n L + 3) = n * L + 4",
    "hNL8 : memVal st (SBw n L + 4) = n * L + 8",
    "hU2 : memVal st (SBw n L + 5) = u + 2",
    "hOne : memVal st (SBw n L + 7) = 1",
    "hReads : ReadsFlat st rb rr",
    "hGenome : GenomeFlat st gb g",
    "hGMem : GMem st gBase g",
    "hCnt : CntMem st cb (fun a => readCount g a)",
    "hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
    "hQTab : QTabMem st qbase n L u rr",
    "hCb4 : cb + 4 ≤ 2 ^ width n L",
    "hQw : qbase + 9 * GQ u < 2 ^ width n L",
    "hGw : gBase + 2 * L < 2 ^ width n L",
]

GUARDIN20W = [
    "hMem0 : memVal st cellN = n",
    "hMemRb : memVal st cellRb = rb",
    "hMemGb : memVal st cellGb = gb",
    "hMemL : memVal st (SBw n L + 16) = L",
    "hBndBase : memVal st (SBw n L + 8) = bndBase",
    "hC0v : memVal st (SBw n L + 9) = 3481 * L",
    "hL59v : memVal st (SBw n L + 10) = 59 * L",
    "hBTv : memVal st (SBw n L + 11) = bT L u",
    "hBDenv : memVal st (SBw n L + 12) = bDen n L",
    "hGBv : memVal st (SBw n L + 13) = GB L",
    "hZero : memVal st (SBw n L + 14) = 0",
    "hOnev : memVal st (SBw n L + 15) = 1",
    "hBndDisjR : bndBase + 2 * GB L ≤ rb",
    "hDisjG : rb + n * L ≤ gb",
    "hBndW : bndBase + 2 * GB L < 2 ^ width n L",
    "hRbW : rb + n * L + L < 2 ^ width n L",
    "hGbW : gb + L ≤ 2 ^ width n L",
    "hLow : 17 ≤ bndBase",
    "hSB : SBw n L + 32 ≤ bndBase",
    "hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb",
    "hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4",
    "hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8",
    "hAccW : n * L + 12 < 2 ^ width n L",
    "hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase",
    "hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase",
]

RAM30_ENDPOINTS = {
    "readsVal_read": "{L n : ℕ} (rr : Fin n → DNARead L) (hL0 : 0 < L) (i : Fin n) (j : Fin L) : readsVal rr (i.val * L + j.val) = (rr i j).val",
    "mem_guardState": "{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} {x v : ℕ} (hx : x < 2 ^ width n L) (h : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr x = v) : (guardState n L u B2 rb gb cb gBase qbase bndBase g rr).mem (encode (width n L) x) = encode (width n L) v",
    "guardMem_reads": "{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} {i : ℕ} (hi : i < n * L) : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (rb + i) = readsVal rr i",
    "guardMem_q": "{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} {j off : ℕ} (hj : j < GQ u) (hoff : off < 9) (h1 : qbase + 9 * GQ u ≤ rb) (h2 : qbase + 9 * GQ u ≤ gb) (h3 : n * L + 12 ≤ qbase) (_h4 : qbase + 9 * GQ u ≤ gBase) (h5 : cb + 4 ≤ qbase) : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (qbase + (9 * j + off)) = qOff u rr (9 * j + off)",
    "guardMem_scratch": "{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} {x : ℕ} (h1 : x < rb) (h2 : x < gb) (h3 : x < cb ∨ cb + 4 ≤ x) (h4 : x < n * L + 4 ∨ n * L + 12 ≤ x) (h5 : x < qbase ∨ qbase + 9 * GQ u ≤ x) (h6 : x < gBase ∨ gBase + L ≤ x) : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr x = scratchVal n L u B2 rb gb cb gBase qbase bndBase x",
    "qOff_card": "{L n u : ℕ} (rr : Fin n → DNARead L) (j : ℕ) : qOff u rr (9 * j + 0) = (qGroup n (GQ u) j).card",
}

RAM29_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_preserves_one",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_sBranch_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.primTail_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.uThenS_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.uSPrim_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.vThen_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.gThen_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM29.smallCode_runs",
]

NEW_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM30.readsVal_read",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM30.mem_guardState",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM30.guardMem_reads",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM30.guardMem_q",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM30.guardMem_scratch",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM30.qOff_card",
    "#print AssemblyP1.Noisy5BLGuardRAM31.e43Code",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM31.e43_runs",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# the checks
# ---------------------------------------------------------------------------

def cost_of(sig: str) -> int:
    """The constant C in ``K ≤ C * (n * L + 1)``, parsed out of a statement."""
    m = re.search(r"K ≤ (\d+) \* \(n \* L \+ 1\)", sig)
    if not m:
        raise Fail("no cost bound K <= C * (n * L + 1) in the statement")
    return int(m.group(1))


def registrations(main: str, module: str) -> list[str]:
    return [norm(ln) for ln in main.splitlines()
            if re.match(r"^#print( axioms)? AssemblyP1\." + module + r"\.", ln)]


GAP_STATUS = None


def verify(ram30: str, ram31: str, main: str, gap: str, note: str) -> None:
    global GAP_STATUS
    r30 = strip_comments(ram30)
    r31 = strip_comments(ram31)

    # -- the E43 program and its theorem (RAM31) --
    check(definition(r31, "e43Code") == E43CODE,
          "e43Code is not the L-conditional assembly")
    sig = signature(r31, "e43_runs")
    check(sig == E43SIG, "e43_runs statement changed")
    c = cost_of(sig)
    cost_small = cost_of(signature(strip_comments(
        (ROOT / "AssemblyP1" / "Noisy5BLGuardRAM29.lean").read_text()), "smallCode_runs"))
    cost_big = cost_of(signature(strip_comments(
        (ROOT / "AssemblyP1" / "Noisy5BLGuardRAM26.lean").read_text()), "bigCode_runs"))
    check(cost_small == 200600, "smallCode_runs cost changed")
    check(cost_big == 800000, "bigCode_runs cost changed")
    # sequence 1 + testL17 5 + dispatch 1 = 7, plus the more expensive branch
    check(c >= 7 + max(cost_small, cost_big), "C does not dominate the assembled cost")
    check(c == 800008, "C is not the stated explicit constant")

    # -- the width-dependent bundles (RAM30) --
    check(structure_fields(r30, "GuardInW") == GUARDINW, "GuardInW fields changed")
    check(structure_fields(r30, "GuardIn20W") == GUARDIN20W, "GuardIn20W fields changed")
    check(structure_header(r30, "GuardIn20W") ==
          "{w : ℕ} (st : State w) (L n u : ℕ) (B2 rb gb cb gBase qbase bndBase : ℕ) "
          "(g : DNARead L) (rr : Fin n → DNARead L) : Prop "
          "extends GuardInW st L n u B2 rb gb cb gBase qbase g rr",
          "GuardIn20W header changed")
    check(definition(r30, "guardMem") == GUARDMEM, "guardMem regions changed")
    for name, body in LAYOUTS.items():
        check(definition(r30, name) == body, f"layout {name} changed")

    # -- the registered endpoints --
    for name, sig30 in RAM30_ENDPOINTS.items():
        check(signature(r30, name) == sig30, f"RAM30 endpoint {name} changed")

    # -- registration --
    check(registrations(main, "Noisy5BLGuardRAM29") == RAM29_BLOCK,
          "the RAM29 registration block changed")
    check(registrations(main, "Noisy5BLGuardRAM3[01]") == NEW_BLOCK,
          "the RAM30/RAM31 registration list changed")
    check(f"import AssemblyP1.Noisy5BLGuardRAM30" in main and
          f"import AssemblyP1.Noisy5BLGuardRAM31" in main,
          "RAM30/RAM31 are not imported by the library root")

    # -- no forbidden constructs --
    for tok in FORBIDDEN:
        for nm, txt in (("RAM30", r30), ("RAM31", r31)):
            if tok in ("axiom", "unsafe", "partial", "opaque", "extern"):
                pat = re.compile(r"\b" + tok + r"\b")
            else:
                pat = re.compile(r"\b" + tok + r"\b")
            check(not pat.search(txt), f"forbidden {tok} in {nm}")

    # -- the gap map entry and the note --
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        found = re.findall(r"^" + key + r":", block, re.M)
        check(len(found) == 1, f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block, re.M)
    check("lean-506-guard-q37-506.md" in mnote.group(1) and "§4" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note §4")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    GAP_STATUS = norm(mstat.group(1)) if mstat else None
    check(GAP_STATUS is not None and GAP_STATUS == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram30: str, ram31: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new30, new31, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new30, new31, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, where):
        if where == 31 and old not in ram31:
            raise Fail("mutation source not found: " + old)
        if where == 30 and old not in ram30:
            raise Fail("mutation source not found: " + old)
        if where == "main" and old not in main:
            raise Fail("mutation source not found: " + old)
        if where == "gap" and old not in gap:
            raise Fail("mutation source not found: " + old)
        return {"31": ram31, "30": ram30, "main": main, "gap": gap}[str(where)].replace(old, new, 1)

    # statement-level: the cost constant
    expect_fail(ram30, sub("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", 31),
                main, gap, note, "cost off by one")
    # program: swap the branches
    expect_fail(ram30, sub("(.branch rLt smallCode bigCode)", "(.branch rLt bigCode smallCode)", 31),
                main, gap, note, "swapped branches")
    # program: branch on the wrong register
    expect_fail(ram30, sub("(.branch rLt smallCode bigCode)", "(.branch 1 smallCode bigCode)", 31),
                main, gap, note, "branch on register 1")
    # hypothesis dropped
    expect_fail(ram30, sub("(hG6 : 6 ≤ gBase) ", "", 31), main, gap, note, "dropped hG6")
    # hypothesis weakened
    expect_fail(ram30, sub("(hL2 : 2 ≤ L)", "(hL2 : 1 ≤ L)", 31), main, gap, note, "weakened hL2")
    # conclusion strengthened
    expect_fail(ram30, sub("regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
                          "regVal t outOK = 1", 31), main, gap, note, "conclusion changed")
    # field-list mutations
    expect_fail(sub("  hMemL : memVal st (SBw n L + 16) = L\n",
                    "  hMemL : memVal st (SBw n L + 15) = L\n", 30),
                ram31, main, gap, note, "high cell 16 -> 15")
    expect_fail(sub("  hOne : memVal st (SBw n L + 7) = 1\n", "", 30),
                ram31, main, gap, note, "GuardInW field removed")
    # layout mutation
    expect_fail(sub("def qBaseW (n L : ℕ) : ℕ := n * L + 16",
                    "def qBaseW (n L : ℕ) : ℕ := n * L + 12", 30),
                ram31, main, gap, note, "qBaseW moved")
    # memory region order
    expect_fail(sub("(region qbase (9 * GQ u) (qOff u rr)\n              (region gBase L (gVal g)",
                    "(region gBase L (gVal g)\n              (region qbase (9 * GQ u) (qOff u rr)", 30),
                ram31, main, gap, note, "region order")
    # registration mutations
    expect_fail(ram30, ram31, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM31.e43_runs\n", "", 1), gap, note,
        "registration removed")
    expect_fail(ram30, ram31, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM31.e43_runs",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM31.e43_runs\n#print axioms AssemblyP1.Noisy5BLGuardRAM31.e43_runs", 1),
        gap, note, "registration duplicated")
    expect_fail(ram30, ram31, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM30.qOff_card",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM30.qOff_cardX", 1), gap, note,
        "registration renamed")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram30, ram31, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1),
                note, "E43 STATUS text changed")
    expect_fail(ram30, ram31, main,
                gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1), note,
                "duplicate STATUS")
    expect_fail(ram30, ram31, main,
                gap.replace("[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md) §4. E43",
                            "[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md) §7. E43", 1),
                note, "NOTE cites the wrong note")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram30, ram31, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram30 = RAM30.read_text()
        ram31 = RAM31.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram30, ram31, main, gap, note)
        run_mutations(ram30, ram31, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
