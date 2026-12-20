#!/usr/bin/env python3
"""Finite structural and statement-level checks for q42 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact bodies of the programs ``preTailW``, ``preSetupW``,
    ``preCopyBodyW`` and ``preCodeW``, and the exact fields of the
    ``CopyInv`` structure;
  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of every theorem of
    ``Noisy5BLGuardRAM36``, with a completeness check that rejects any new
    unpinned declaration (theorem, lemma, definition, abbreviation,
    structure, instance or example, whatever its modifiers, attributes or
    indentation);
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``13`` for one copy iteration, ``14 * (L - k) + 1`` for the copy loop,
    ``30 * L + 43`` for the assembled pass) and the exact table conclusions
    of ``preCodeW_runs``;
  * that ``preCodeW`` ends in the library loop ``innerCode`` (the count
    table is the proved library loop);
  * that the module never mentions the fixed ``SB`` (only ``SBw``);
  * the exact ordered registration list of the ``RAM36`` lines in
    ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, and the ``STATUS`` quote is the one in the note;
  * a mutation suite (statement, definition, structure, registration,
    gap-map and note mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM36 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM36.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q42-506.md"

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


def block(src: str, name: str, kind: str = "def") -> str:
    """The normalised full text of a declaration up to the next top-level line.

    A continuation line is indented (Lean's layout rule for a command starting
    at column 0), so a blank line does not end the declaration: stopping at the
    next non-blank column-0 line also catches a term continued after a blank
    line.
    """
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    lines = rest.splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if ln.strip() and not ln[0].isspace():
            break
        out.append(ln)
    return norm("\n".join(out))


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

DEFS = {
    "preTailW":
        ": List Instr := [.imm rOne 1, .imm rTmp 0, .store rCnt rTmp,"
        " .bin .add rAdr rCnt rOne, .store rAdr rTmp, .bin .add rAdr rAdr rOne,"
        " .store rAdr rTmp, .bin .add rAdr rAdr rOne, .store rAdr rTmp, .imm rJ 0,"
        " .mov rK AssemblyP1.Noisy5BLGuardRAM14.rL]",
    "preSetupW":
        "(n L : ℕ) : List Instr := ldList [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1),"
        " (rBase, cellGb)] ++ preTailW",
    "preCopyBodyW":
        ": List Instr := [.bin .add rAdr rBase rJ, .load rA rAdr,"
        " .bin .add rAdr2 rPtr rJ, .store rAdr2 rA, .bin .add rJ rJ rOne,"
        " .bin .sub rK rK rOne]",
    "preCodeW":
        "(n L : ℕ) : Code := .seq (block (preSetupW n L))"
        " (.seq (.loop rK (block preCopyBodyW))"
        " (.seq (block [.mov rPtr rBase]) AssemblyP1.Noisy5BLGuardRAM.innerCode))",
}

ABBREVS = {
    "rK": ": Reg := 21",
    "rT": ": Reg := 12",
}

STRUCTS = {
    "CopyInv":
        "{w : ℕ} (st0 st : State w) (L gb cb gBase : ℕ) (g : DNARead L) (k : ℕ) :"
        " Prop where hk : k ≤ L hJ : regVal st rJ = k hK : regVal st rK = L - k"
        " hBase : regVal st rBase = gb hPtr : regVal st rPtr = gBase"
        " hOne : regVal st rOne = 1 hCnt : regVal st rCnt = cb"
        " hGenome : GenomeFlat st gb g"
        " hG : ∀ j : Fin L, j.val < k → memVal st (gBase + j.val) = (g j).val"
        " hFrame : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + k) →"
        " st.mem (encode w x) = st0.mem (encode w x)",
}

WHOLE = {
    "preTailW_length":
        ": preTailW.length = 11",
    "preSetupW_length":
        "(n L : ℕ) : (preSetupW n L).length = 17",
    "preCopyBodyW_length":
        ": preCopyBodyW.length = 6",
    "mem_put":
        "{w : ℕ} (s : State w) (r : Reg) (v : Word w) (β : Word w) :"
        " (s.put r v).mem β = s.mem β",
    "memVal_put":
        "{w : ℕ} (s : State w) (r : Reg) (v : Word w) (β : ℕ) :"
        " memVal (s.put r v) β = memVal s β",
    "memVal_exec_of_not_store":
        "{w : ℕ} (s : State w) (β : ℕ) (i : Instr) (h : ∀ a r, i ≠ .store a r) :"
        " memVal (i.exec s) β = memVal s β",
    "mem_store":
        "{w : ℕ} (s : State w) (a r : Reg) (α x : ℕ) (ha : regVal s a = α)"
        " (hr : regVal s r = x) : ((Instr.store a r).exec s).mem ="
        " Function.update s.mem (encode w α) (encode w x)",
    "preSetupW_runs":
        "{n L cb gBase gb : ℕ} {g : DNARead L} (st : State (width n L))"
        " (hL : regVal st AssemblyP1.Noisy5BLGuardRAM14.rL = L)"
        " (hCb : memVal st (SBw n L + 0) = cb) (hGBase : memVal st (SBw n L + 1) = gBase)"
        " (hGb : memVal st cellGb = gb) (hCb4 : cb + 4 ≤ 2 ^ width n L)"
        " (_hGBaseW : gBase < 2 ^ width n L) (_hLw : L < 2 ^ width n L)"
        " (hGb2 : cb + 4 ≤ gb) (hGenW : gb + L ≤ 2 ^ width n L)"
        " (hGenome : GenomeFlat st gb g) :"
        " ∃ t, Runs (block (preSetupW n L)) st t 35 ∧ regVal t rJ = 0 ∧"
        " regVal t rK = L ∧ regVal t rBase = gb ∧ regVal t rPtr = gBase ∧"
        " regVal t rCnt = cb ∧ regVal t rOne = 1 ∧"
        " (∀ a : DNA, memVal t (cb + a.val) = 0) ∧"
        " OutFrame st.mem t.mem gBase 0 cb 4 ∧ GenomeFlat t gb g",
    "copyInv_init":
        "{n L gb cb gBase : ℕ} (st0 st : State (width n L)) (g : DNARead L)"
        " (hGenome : GenomeFlat st gb g) (hOne : regVal st rOne = 1)"
        " (hJ : regVal st rJ = 0) (hK : regVal st rK = L)"
        " (hBase : regVal st rBase = gb) (hCnt : regVal st rCnt = cb)"
        " (hPtr : regVal st rPtr = gBase)"
        " (hFrame : ∀ x : ℕ, x < 2 ^ width n L → ¬(gBase ≤ x ∧ x < gBase + 0) →"
        " st.mem (encode (width n L) x) = st0.mem (encode (width n L) x)) :"
        " CopyInv st0 st L gb cb gBase g 0",
    "regVal_execBlock_of_preservesB":
        "{w : ℕ} (is : List Instr) (s : State w) (r : Reg)"
        " (h : is.all (AssemblyP1.Noisy5BLGuardRAM35.preservesB r) = true) :"
        " regVal (execBlock is s) r = regVal s r",
    "execBlock_one":
        "{w : ℕ} (i : Instr) (s : State w) : execBlock [i] s = i.exec s",
    "preCopy_step":
        "{n L gb cb gBase : ℕ} (st0 st : State (width n L)) (g : DNARead L) {k : ℕ}"
        " (hGenW : gb + L ≤ 2 ^ width n L) (hGw : gBase + L ≤ 2 ^ width n L)"
        " (hLw : L < 2 ^ width n L)"
        " (hDisj : gBase + L ≤ gb ∨ gb + L ≤ gBase)"
        " (inv : CopyInv st0 st L gb cb gBase g k) (hk : k < L) :"
        " ∃ t, Runs (block preCopyBodyW) st t 13 ∧"
        " CopyInv st0 t L gb cb gBase g (k + 1)",
    "copyLoop_runs":
        "{n L gb cb gBase : ℕ} (st0 st : State (width n L)) (g : DNARead L)"
        " (hGenW : gb + L ≤ 2 ^ width n L) (hGw : gBase + L ≤ 2 ^ width n L)"
        " (hLw : L < 2 ^ width n L)"
        " (hDisj : gBase + L ≤ gb ∨ gb + L ≤ gBase) {k : ℕ}"
        " (inv : CopyInv st0 st L gb cb gBase g k) :"
        " ∃ t K, Runs (.loop rK (block preCopyBodyW)) st t K ∧"
        " K = 14 * (L - k) + 1 ∧ CopyInv st0 t L gb cb gBase g L ∧"
        " regVal t rK = 0",
    "memVal_eq_of_mem":
        "{w : ℕ} {s t : State w} (h : s.mem = t.mem) (a : ℕ) :"
        " memVal s a = memVal t a",
    "gMem_of_memVal":
        "{w L : ℕ} {s : State w} {gBase : ℕ} (g : DNARead L) (h4 : 4 ≤ 2 ^ w)"
        " (h : ∀ j : Fin L, memVal s (gBase + j.val) = (g j).val) :"
        " AssemblyP1.Noisy5BLGuardRAM3.GMem s gBase g",
    "preCodeW_runs":
        "{n L u _rb gb cb gBase _qbase _bndBase : ℕ} {g : DNARead L}"
        " {rr : Fin n → DNARead L}"
        " (hLa : AssemblyP1.Noisy5BLGuardRAM30.LayoutW n L u) (hL0 : 0 < L)"
        " (_h17 : 17 ≤ n * L) (hCbNL : cb ≤ n * L) (hCbGBase : cb + 4 ≤ gBase)"
        " (hGBaseGb : gBase + L ≤ gb) (hGenLt : gb + L < 2 ^ width n L)"
        " (hAccGBase : n * L + 12 ≤ gBase) (st : State (width n L))"
        " (hLreg : regVal st AssemblyP1.Noisy5BLGuardRAM14.rL = L)"
        " (hCbCell : memVal st (SBw n L + 0) = cb)"
        " (hGBaseCell : memVal st (SBw n L + 1) = gBase)"
        " (hGbCell : memVal st cellGb = gb) (hGenome : GenomeFlat st gb g)"
        " (hAcc : AssemblyP1.Noisy5BLGuardRAM.AccMem st (n * L + 4) (n * L + 8)"
        " (letterSum rr) (letterSqSum rr)) :"
        " ∃ t K, Runs (preCodeW n L) st t K ∧ K = 30 * L + 43 ∧"
        " AssemblyP1.Noisy5BLGuardRAM3.GMem t gBase g ∧"
        " CntMem t cb (fun a => readCount g a) ∧ GenomeFlat t gb g ∧"
        " AssemblyP1.Noisy5BLGuardRAM.AccMem t (n * L + 4) (n * L + 8)"
        " (letterSum rr) (letterSqSum rr) ∧"
        " (∀ x : ℕ, x < 2 ^ width n L → ¬(gBase ≤ x ∧ x < gBase + L) →"
        " ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal st x)",
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM36.preSetupW_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM36.preCopy_step",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM36.copyLoop_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM36.preCodeW_runs",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]

# the fixed scratch base, not its width-dependent namesake SBw
FIXED_SB = re.compile(r"(?<![\w.])SB(?![\w])")

# every top-level declaration form (with attributes, modifiers and leading
# whitespace), so a new declaration cannot hide behind a different keyword
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|example)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)


# ---------------------------------------------------------------------------
# extraction
# ---------------------------------------------------------------------------

def runs_cost(sig: str) -> str:
    m = re.search(r"Runs \(block preCopyBodyW\) st t (.*?) ∧", sig)
    if not m:
        raise Fail("no Runs cost in " + sig)
    return norm(m.group(1))


def loop_cost(sig: str) -> str:
    m = re.search(r"K = (.*?) ∧", sig)
    if not m:
        raise Fail("no loop cost in " + sig)
    return norm(m.group(1))


def pass_cost(sig: str) -> str:
    m = re.search(r"t K ∧ K = (.*?) ∧", sig)
    if not m:
        raise Fail("no pass cost in " + sig)
    return norm(m.group(1))


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram36: str, main: str, gap: str, note: str) -> None:
    r36 = strip_comments(ram36)

    for name, body in DEFS.items():
        check(block(r36, name) == norm(body), f"definition {name} changed")

    for name, body in STRUCTS.items():
        check(block(r36, name, kind="structure") == norm(body),
              f"structure {name} changed")

    for name, body in ABBREVS.items():
        check(block(r36, name, kind="abbrev") == norm(body),
              f"abbreviation {name} changed")

    for name, sig in WHOLE.items():
        check(signature(r36, name) == sig, f"declaration {name} changed")

    check(runs_cost(signature(r36, "preCopy_step")) == "13",
          "preCopy_step cost changed")
    check(loop_cost(signature(r36, "copyLoop_runs")) == "14 * (L - k) + 1",
          "copyLoop_runs cost changed")
    check(pass_cost(signature(r36, "preCodeW_runs")) == "30 * L + 43",
          "preCodeW_runs cost changed")
    check("AssemblyP1.Noisy5BLGuardRAM.innerCode" in block(r36, "preCodeW"),
          "preCodeW no longer ends in the library loop innerCode")

    # every declaration of the module is pinned above, whatever its keyword,
    # modifiers, attributes or indentation
    found = [name if name else f"<anonymous {kind}>"
             for kind, name in DECL.findall(r36)]
    check(len(found) == len(set(found)), "duplicate declaration name in the module")
    check(set(found) == set(WHOLE) | set(DEFS) | set(STRUCTS) | set(ABBREVS),
          "not every declaration of the module is pinned")

    # the module never mentions the fixed SB
    check(not FIXED_SB.search(r36), "the module mentions the fixed SB")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM36\.", ln)]
    check(reg == REG_BLOCK, "the RAM36 registration list changed")
    check("import AssemblyP1.Noisy5BLGuardRAM36" in main,
          "RAM36 is not imported by the library root")

    # no forbidden constructs
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r36), f"forbidden {tok} in RAM36")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check("lean-506-guard-q42-506.md" in mnote.group(1) and "§3" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN (a label was upgraded or changed)")
    check(re.search(r"^## 3\.", note, re.M) is not None,
          "the note has no section 3 for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram36: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new36, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new36, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    # statement-level mutations
    expect_fail(sub("t K ∧ K = 30 * L + 43", "t K ∧ K = 30 * L + 42", ram36),
                main, gap, note, "pass cost changed")
    expect_fail(sub("K = 14 * (L - k) + 1", "K = 13 * (L - k) + 1", ram36),
                main, gap, note, "loop cost changed")
    expect_fail(sub("Runs (block preCopyBodyW) st t 13",
                    "Runs (block preCopyBodyW) st t 12", ram36),
                main, gap, note, "copy step cost changed")
    expect_fail(sub(".bin .add rJ rJ rOne, .bin .sub rK rK rOne",
                    ".bin .sub rK rK rOne, .bin .add rJ rJ rOne", ram36),
                main, gap, note, "copy body reordered")
    expect_fail(sub(".seq (block [.mov rPtr rBase])",
                    ".seq (block [.mov rPtr rCnt])", ram36),
                main, gap, note, "pointer reload changed")
    expect_fail(sub(".seq (.loop rK (block preCopyBodyW))",
                    ".seq (.loop rJ (block preCopyBodyW))", ram36),
                main, gap, note, "loop register changed")
    expect_fail(sub("CntMem t cb (fun a => readCount g a)",
                    "CntMem t cb (fun a => prefixCount g L a)", ram36),
                main, gap, note, "count-table conclusion changed")
    expect_fail(sub("(_h17 : 17 ≤ n * L) ", "", ram36),
                main, gap, note, "pass hypothesis removed")
    expect_fail(sub("(hCbGBase : cb + 4 ≤ gBase)", "(hCbGBase : cb + 3 ≤ gBase)", ram36),
                main, gap, note, "address disjointness weakened")
    expect_fail(sub("hG : ∀ j : Fin L, j.val < k →", "hG : ∀ j : Fin L, j.val ≤ k →",
                    ram36), main, gap, note, "CopyInv hG changed")
    expect_fail(sub("hFrame : ∀ x : ℕ, x < 2 ^ w →", "hFrame : ∀ x : ℕ, x < 2 ^ w + 1 →",
                    ram36), main, gap, note, "CopyInv frame changed")
    expect_fail(sub(".imm rJ 0, .mov rK AssemblyP1.Noisy5BLGuardRAM14.rL]",
                    ".imm rJ 0, .mov rK AssemblyP1.Noisy5BLGuardRAM14.rL]\n\n  ++ [.imm rOne 1]",
                    ram36), main, gap, note, "definition continued after a blank line")
    expect_fail(ram36.replace("abbrev rK : Reg := 21", "abbrev rK : Reg := 22", 1),
                main, gap, note, "scratch register changed")
    expect_fail(ram36 + "\nlemma sneaky : True := trivial\n", main, gap, note,
                "unpinned lemma added")
    # registration mutations
    expect_fail(ram36, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram36, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram36, main.replace(REG_BLOCK[0] + "\n" + REG_BLOCK[1],
                                   REG_BLOCK[1] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration reordered")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram36, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram36, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram36, main, gap.replace(
        "[lean-506-guard-q42-506.md](lean-506-guard-q42-506.md) §3. E43",
        "[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md) §4. E43", 1),
        note, "NOTE cites the wrong note")
    expect_fail(ram36, main, gap.replace(e43, e43.replace(
        "LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), 1), note, "E43 label upgraded")
    # note mutation: section 3 renumbered
    expect_fail(ram36, main, gap, note.replace("## 3. E43", "## 5. E43", 1),
                "note section 3 renumbered")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram36, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram36 = RAM36.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram36, main, gap, note)
        run_mutations(ram36, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
