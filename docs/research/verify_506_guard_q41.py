#!/usr/bin/env python3
"""Finite structural and statement-level checks for q41 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of every theorem of
    ``Noisy5BLGuardRAM35``;
  * the exact bodies of every definition and the exact fields of the
    ``PreInv`` structure, with a completeness check that rejects a new
    unpinned theorem, definition or structure;
  * the exact cost expression parsed out of ``K <= <cost>`` and the exact
    output tail parsed out of ``regVal t outOK = <tail>`` of
    ``e43_after_pre_runs``, and its ``Runs`` total ``1 + Kpre + K``;
  * that the module never mentions the fixed ``SB`` (only ``SBw``);
  * the exact ordered registration list of the ``RAM35`` lines in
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
RAM35 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM35.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q41-506.md"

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
    """The normalised full text of a declaration up to the next blank line."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    lines = rest.splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if ln.strip() == "":
            break
        out.append(ln)
    return norm("\n".join(out))


def structure_fields(src: str, name: str) -> list[str]:
    """The normalised field declarations of a structure, in order."""
    text = block(src, name, kind="structure")
    fields = re.findall(r"(\w+ : .*?)(?= \w+ : |$)", text)
    return [f for f in fields if f]


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

DEFS = {
    "OutFrame":
        "{w : ℕ} (s t : Word w → Word w) (A k B m : ℕ) : Prop := ∀ x : ℕ, x < 2 ^ w →"
        " (x < A ∨ A + k ≤ x) → (x < B ∨ B + m ≤ x) → t (encode w x) = s (encode w x)",
    "preSetup":
        "(n L : ℕ) : List Instr := [.imm rAdr (SBw n L + 0), .load rAdr rAdr, .imm rTmp 0,"
        " .imm rOne 1, .store rAdr rTmp, .bin .add rAdr rAdr rOne, .imm rTmp 0, .imm rOne 1,"
        " .store rAdr rTmp, .bin .add rAdr rAdr rOne, .imm rTmp 0, .imm rOne 1, .store rAdr rTmp,"
        " .bin .add rAdr rAdr rOne, .imm rTmp 0, .imm rOne 1, .store rAdr rTmp, .imm rAdr cellGb,"
        " .load rBase rAdr, .imm rAdr (SBw n L + 0), .load rCnt rAdr, .imm rAdr (SBw n L + 1),"
        " .load rPtr rAdr, .imm rJ 0, .imm rOne 1]",
    "preBody":
        ": List Instr := [.bin .add rAdr rBase rJ, .load rA rAdr, .bin .add rAdr2 rPtr rJ,"
        " .store rAdr2 rA, .bin .add rAdr rCnt rA, .load rTmp rAdr, .bin .add rTmp rTmp rOne,"
        " .store rAdr rTmp, .bin .add rJ rJ rOne]",
    "preCode":
        "(n L : ℕ) : Code := .seq (block (preSetup n L)) (.loop rJ (block preBody))",
    "preservesB":
        "(r : Reg) : Instr → Bool | .imm d _ => r != d | .mov d _ => r != d |"
        " .bin _ d _ _ => r != d | .load d _ => r != d | .store _ _ => true |"
        " .readBit d ok => r != d && r != ok",
}

WHOLE = {
    "encode_zero":
        "(w : ℕ) : encode w 0 = (0 : Word w)",
    "OutFrame_refl":
        "{w : ℕ} (s : Word w → Word w) (A k B m : ℕ) : OutFrame s s A k B m",
    "OutFrame_step":
        "{w : ℕ} {s t : Word w → Word w} {A k B m a : ℕ} (h : OutFrame s t A k B m)"
        " (hA : A + k < 2 ^ w) (hB : B + a < 2 ^ w) (ha : a < m) (u v : Word w) :"
        " OutFrame s (Function.update (Function.update t (encode w (A + k)) u)"
        " (encode w (B + a)) v) A (k + 1) B m",
    "decide_ne_bne":
        "{α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b : α) :"
        " decide (a ≠ b) = (a != b)",
    "decide_preservesInstr":
        "(r : Reg) (i : Instr) : decide (preservesInstr r i) = preservesB r i",
    "all_decide_preserves_eq":
        "{is : List Instr} {r : Reg} :"
        " is.all (fun i => decide (preservesInstr r i)) = is.all (preservesB r)",
    "all_preserves_take_drop":
        "{is : List Instr} {r : Reg}"
        " (h : is.all (fun i => decide (preservesInstr r i)) = true) (j k : ℕ) :"
        " ((is.take k).drop j).all (fun i => decide (preservesInstr r i)) = true",
    "preSetup_length":
        "(n L : ℕ) : (preSetup n L).length = 25",
    "preBody_length":
        ": preBody.length = 9",
    "prefixCount_le":
        "{L : ℕ} (g : DNARead L) (k : ℕ) (a : DNA) : prefixCount g k a ≤ k",
    "update4_zero":
        "{w : ℕ} (m : Word w → Word w) (b x : ℕ) (hb : b + 4 ≤ 2 ^ w)"
        " (hx : x < 2 ^ w) (h1 : b ≤ x) (h2 : x < b + 4) :"
        " Function.update (Function.update (Function.update (Function.update m"
        " (encode w b) 0) (encode w (b + 1)) 0) (encode w (b + 2)) 0)"
        " (encode w (b + 3)) 0 (encode w x) = 0",
    "update4_zero_other":
        "{w : ℕ} (m : Word w → Word w) (b x : ℕ) (hb : b + 4 ≤ 2 ^ w)"
        " (hx : x < 2 ^ w) (h : ¬ (b ≤ x ∧ x < b + 4)) :"
        " Function.update (Function.update (Function.update (Function.update m"
        " (encode w b) 0) (encode w (b + 1)) 0) (encode w (b + 2)) 0)"
        " (encode w (b + 3)) 0 (encode w x) = m (encode w x)",
    "e43_after_pre_runs":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u)"
        " (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)"
        " (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)"
        " (hgateS : AssemblyP1.Noisy5BLGuardQ7.gateSmall L (u + 34) n = true)"
        " {g : DNARead L} {rr : Fin n → DNARead L}"
        " (hB2def : B2 = 2 * 56 ^ (L - 1)) (pre : Code)"
        " (st mid : State (width n L)) (Kpre : ℕ) (hpre : Runs pre st mid Kpre)"
        " (hbin : AssemblyP1.Noisy5BLGuardRAM30.GuardIn20W mid L n u B2 rb gb cb"
        " gBase qbase bndBase g rr)"
        " (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn mid L n u B2 rb gb g rr)"
        " (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :"
        " ∃ t K, Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K) ∧"
        " K ≤ 800008 * (n * L + 1) ∧"
        " regVal t AssemblyP1.Noisy5BLGuardRAM19.outOK ="
        " (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0)",
}

STRUCTS = {
    "PreInv":
        "{w : ℕ} (st0 st : State w) (L : ℕ) (gb cb gBase : ℕ) (g : DNARead L)"
        " (k : ℕ) : Prop where hk : k ≤ L hJ : regVal st rJ = k"
        " hBase : regVal st rBase = gb hCnt : regVal st rCnt = cb"
        " hPtr : regVal st rPtr = gBase hOne : regVal st rOne = 1"
        " hGenome : GenomeFlat st0 gb g"
        " hG : ∀ j : Fin L, j.val < k → memVal st (gBase + j.val) = (g j).val"
        " hC : ∀ a : DNA, memVal st (cb + a.val) = prefixCount g k a"
        " hFrame : OutFrame st0.mem st.mem gBase k cb 4",
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM35.OutFrame_step",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM35.all_decide_preserves_eq",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM35.update4_zero",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM35.prefixCount_le",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM35.e43_after_pre_runs",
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
    m = re.search(r"regVal t [\w.]+ = (.*)$", sig)
    if not m:
        raise Fail("no output bit in " + sig)
    return norm(m.group(1))


def total_of(sig: str) -> str:
    m = re.search(r"Runs \(\.seq pre \(e43CodeW n L\)\) st t (.*?) ∧", sig)
    if not m:
        raise Fail("no Runs total in " + sig)
    return norm(m.group(1))


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram35: str, main: str, gap: str, note: str) -> None:
    r35 = strip_comments(ram35)

    for name, body in DEFS.items():
        check(block(r35, name) == norm(body), f"definition {name} changed")

    for name, body in STRUCTS.items():
        check(block(r35, name, kind="structure") == norm(body),
              f"structure {name} changed")

    for name, sig in WHOLE.items():
        check(signature(r35, name) == sig, f"declaration {name} changed")

    sig = signature(r35, "e43_after_pre_runs")
    check(cost_of(sig) == "800008 * (n * L + 1)", "e43_after_pre_runs cost changed")
    check(total_of(sig) == "(1 + Kpre + K)", "e43_after_pre_runs total changed")
    check(output_of(sig) ==
          "(if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0)",
          "e43_after_pre_runs output tail changed")

    # every theorem, definition and structure of the module is pinned above
    check(set(re.findall(r"^theorem\s+([A-Za-z0-9_']+)", r35, re.M)) == set(WHOLE),
          "not every theorem of the module is pinned")
    check(set(re.findall(r"^def\s+([A-Za-z0-9_']+)", r35, re.M)) == set(DEFS),
          "not every definition of the module is pinned")
    check(set(re.findall(r"^structure\s+([A-Za-z0-9_']+)", r35, re.M)) == set(STRUCTS),
          "not every structure of the module is pinned")

    # the module never mentions the fixed SB
    check(not FIXED_SB.search(r35), "the module mentions the fixed SB")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM35\.", ln)]
    check(reg == REG_BLOCK, "the RAM35 registration list changed")
    check("import AssemblyP1.Noisy5BLGuardRAM35" in main,
          "RAM35 is not imported by the library root")

    # no forbidden constructs
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r35), f"forbidden {tok} in RAM35")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check("lean-506-guard-q41-506.md" in mnote.group(1) and "§3" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note Section 3")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram35: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new35, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new35, newmain, newgap, newnote)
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
    expect_fail(sub("Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K)",
                    "Runs (.seq pre (e43CodeW n L)) st t (Kpre + K)", ram35),
                main, gap, note, "e43 total changed")
    expect_fail(sub("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", ram35),
                main, gap, note, "e43 constant changed")
    expect_fail(sub("(hCb1 : 1 < cb)", "", ram35),
                main, gap, note, "e43 hypothesis removed")
    expect_fail(sub("(hUw : u + 34 < 2 ^ width n L)", "(hUw : u + 34 ≤ 2 ^ width n L)",
                    ram35), main, gap, note, "hUw strictness changed")
    expect_fail(sub("(hpre : Runs pre st mid Kpre)",
                    "(hpre : Runs pre st mid Kpre) (hx : 0 < u)", ram35),
                main, gap, note, "e43 extra hypothesis")
    expect_fail(sub("A (k + 1) B m", "A k B m", ram35),
                main, gap, note, "OutFrame_step extension changed")
    expect_fail(sub("(hb : b + 4 ≤ 2 ^ w) (hx : x < 2 ^ w) (h1 : b ≤ x)",
                    "(hb : b + 3 ≤ 2 ^ w) (hx : x < 2 ^ w) (h1 : b ≤ x)", ram35),
                main, gap, note, "update4_zero bound changed")
    expect_fail(sub("prefixCount g k a ≤ k", "prefixCount g k a ≤ L", ram35),
                main, gap, note, "prefixCount_le conclusion changed")
    expect_fail(sub("| .readBit d ok => r != d && r != ok",
                    "| .readBit d ok => r != d || r != ok", ram35),
                main, gap, note, "preservesB readBit changed")
    expect_fail(sub(".bin .add rAdr rBase rJ, .load rA rAdr",
                    ".load rA rAdr, .bin .add rAdr rBase rJ", ram35),
                main, gap, note, "preBody reordered")
    expect_fail(sub(".seq (block (preSetup n L)) (.loop rJ (block preBody))",
                    ".seq (block (preSetup n L)) (.loop rI (block preBody))", ram35),
                main, gap, note, "preCode loop register changed")
    expect_fail(sub("hG : ∀ j : Fin L, j.val < k → memVal st (gBase + j.val) = (g j).val",
                    "hG : ∀ j : Fin L, j.val ≤ k → memVal st (gBase + j.val) = (g j).val",
                    ram35), main, gap, note, "PreInv hG changed")
    # registration mutations
    expect_fail(ram35, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram35, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram35, main.replace(REG_BLOCK[0] + "\n" + REG_BLOCK[1],
                                   REG_BLOCK[1] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration reordered")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram35, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram35, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram35, main, gap.replace(
        "[lean-506-guard-q41-506.md](lean-506-guard-q41-506.md) §3. E43",
        "[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md) §4. E43", 1),
        note, "NOTE cites the wrong note")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram35, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram35 = RAM35.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram35, main, gap, note)
        run_mutations(ram35, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
