#!/usr/bin/env python3
"""Finite structural and statement-level checks for q44 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of every theorem of
    ``Noisy5BLGuardRAM38`` and the exact body of ``zero4``, with a
    completeness check that rejects any new unpinned declaration
    (theorem, lemma, definition, abbreviation, structure, inductive, class,
    instance or example, macro, syntax, notation, elaboration rule,
    attribute or mutual block, whatever its modifiers, attributes or
    indentation);
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``16 * (n * L) + 136 * n + 13`` for the letter pass, ``15`` for the
    zeroing block);
  * the disjunctive read/count arrangement in ``outerBody_runs_disj`` and
    the three disjunctions of ``letterPassAt_runs``;
  * the concrete bases ``17``, ``n * L + 4`` and ``n * L + 8`` in
    ``letterPassAt_concrete`` and its ``AccMem`` conclusion;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM38`` lines in
    ``AssemblyP1.lean``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * the note still marks the unfinished pieces as not done (the four result
    rows, the ``ldList`` prefix, the zeroing composition and the assembly);
  * a mutation suite (statement, cost, base, definition, registration,
    gap-map and note mutations) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM38 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM38.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q44-506.md"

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
    """The normalised full text of a declaration up to the next top-level line."""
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


def groups(sig: str) -> list[str]:
    """The top-level bracketed groups of a normalised signature, verbatim."""
    out = []
    i = 0
    while i < len(sig):
        if sig[i] in "({":
            depth = 0
            j = i
            while j < len(sig):
                if sig[j] in "({":
                    depth += 1
                elif sig[j] in ")}":
                    depth -= 1
                if depth == 0:
                    break
                j += 1
            out.append(sig[i:j + 1])
            i = j + 1
        else:
            i += 1
    return out


def group_of(sig: str, name: str) -> str | None:
    """The unique top-level group `(name : ...)`, or None."""
    found = [g for g in groups(sig) if g.startswith("(" + name + " :")]
    return found[0] if len(found) == 1 else None


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

DEFS = {
    "zero4":
        ": List Instr := [.store rAdr rTmp, .bin .add rAdr rAdr rOne,"
        " .store rAdr rTmp, .bin .add rAdr rAdr rOne, .store rAdr rTmp,"
        " .bin .add rAdr rAdr rOne, .store rAdr rTmp]",
}

WHOLE = {
    "outerBody_runs_disj":
        "{w L : ℕ} (s : State w) (Y : DNARead L)"
        " (start cb sb qb i nn : ℕ) (sums sqs : DNA → ℕ)"
        " (hLw : L < 2 ^ w) (hstart : start + L < 2 ^ w)"
        " (hdisjRead : start + L ≤ cb ∨ cb + 4 ≤ start)"
        " (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)"
        " (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)"
        " (hLr : regVal s rL = L) (hNreg : regVal s rN = nn)"
        " (hPtr : regVal s rPtr = start) (hI : regVal s rI = i)"
        " (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)"
        " (hSqB : regVal s rSqBase = qb) (hOne : regVal s rOne = 1)"
        " (hCnt0 : CntMem s cb (fun _ => 0)) (hAcc : AccMem s sb qb sums sqs)"
        " (hRead : ∀ t : Fin L, s.mem (encode w (start + t.val)) = encode w (Y t).val)"
        " (hcsB : ∀ b : DNA, sums b + readCount Y b < 2 ^ w)"
        " (hqsB : ∀ b : DNA, sqs b + (readCount Y b) ^ 2 < 2 ^ w)"
        " (hc2 : L * L < 2 ^ w) (h4w : 4 < 2 ^ w) :"
        " ∃ t, Runs outerBody s t (16 * L + 135) ∧ regVal t rI = i - 1 ∧"
        " regVal t rPtr = start + L ∧"
        " AccMem t sb qb (fun b => sums b + readCount Y b)"
        " (fun b => sqs b + (readCount Y b) ^ 2) ∧"
        " CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧"
        " regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧"
        " regVal t rL = L ∧ regVal t rN = nn ∧"
        " (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →"
        " (∀ b : DNA, x ≠ encode w (sb + b.val)) →"
        " (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x)",
    "ReadsMem_frame_disj":
        "{w L : ℕ} {s t : State w} {cb sb qb : ℕ}"
        " (hframe : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →"
        " (∀ b : DNA, x ≠ encode w (sb + b.val)) →"
        " (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x)"
        " (hcb : ∀ b : DNA, cb + b.val < 2 ^ w)"
        " (hsb : ∀ b : DNA, sb + b.val < 2 ^ w)"
        " (hqb : ∀ b : DNA, qb + b.val < 2 ^ w) :"
        " ∀ {rs : List (DNARead L)} {start : ℕ},"
        " (start + rs.length * L ≤ cb ∨ cb + 4 ≤ start) →"
        " (start + rs.length * L ≤ sb ∨ sb + 4 ≤ start) →"
        " (start + rs.length * L ≤ qb ∨ qb + 4 ≤ start) →"
        " start + rs.length * L < 2 ^ w → ReadsMem s start rs → ReadsMem t start rs"
        " | [], _, _, _, _, _, _ => trivial"
        " | Y :: rs, start, hle, hse, hqe, hlt, hRead => by obtain ⟨hY, hRest⟩",
    "letterPassAt_runs":
        "{w L n : ℕ} (s : State w) (r : Fin n → DNARead L) (rb cb sb qb : ℕ)"
        " (hLw : L < 2 ^ w) (hstartAll : rb + n * L + L < 2 ^ w)"
        " (h4w : 4 < 2 ^ w) (hfitS : n * L + L < 2 ^ w)"
        " (hfitQ : n * (L * L) + L * L < 2 ^ w) (hfit2 : L * L < 2 ^ w)"
        " (hw1 : 1 < 2 ^ w)"
        " (hdisjC : rb + n * L ≤ cb ∨ cb + 4 ≤ rb)"
        " (hdisjS : rb + n * L ≤ sb ∨ sb + 4 ≤ rb)"
        " (hdisjQ : rb + n * L ≤ qb ∨ qb + 4 ≤ rb)"
        " (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)"
        " (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)"
        " (hN : regVal s rN = n) (hLr : regVal s rL = L)"
        " (hBase : regVal s rBase = rb) (hCntR : regVal s rCnt = cb)"
        " (hSumB : regVal s rSumBase = sb) (hSqB : regVal s rSqBase = qb)"
        " (hReads : ReadsFlat s rb r) (hCnt0 : CntMem s cb (fun _ => 0))"
        " (hAcc0 : AccMem s sb qb (fun _ => 0) (fun _ => 0)) :"
        " ∃ t, Runs letterPass s t (16 * (n * L) + 136 * n + 13) ∧"
        " AccMem t sb qb (letterSum r) (letterSqSum r) ∧"
        " CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧"
        " regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧"
        " regVal t rL = L ∧ regVal t rI = 0 ∧ regVal t rN = n",
    "zero4_length":
        ": zero4.length = 7",
    "zero4_runs":
        "{w : ℕ} (s : State w) (b : ℕ) (hAdr : regVal s rAdr = b)"
        " (hOne : regVal s rOne = 1) (hTmp : regVal s rTmp = 0)"
        " (hb4 : b + 4 ≤ 2 ^ w) :"
        " ∃ t, Runs (block zero4) s t 15 ∧"
        " (∀ a : DNA, memVal t (b + a.val) = 0) ∧"
        " regVal t rAdr = b + 3 ∧ regVal t rOne = 1 ∧ regVal t rTmp = 0 ∧"
        " (∀ x, x < 2 ^ w → ¬(b ≤ x ∧ x < b + 4) → memVal t x = memVal s x)",
    "letterPassAt_concrete":
        "{n L u : ℕ} (hLa : LayoutW n L u) (hF : UWordFits n L)"
        " (hnL : 17 ≤ n * L) (s : State (width n L))"
        " (rr : Fin n → DNARead L) (rb : ℕ) (hSb : SBw n L + 32 ≤ rb)"
        " (hRbW : rb + n * L + L < 2 ^ width n L)"
        " (hN : regVal s rN = n) (hLr : regVal s rL = L)"
        " (hBase : regVal s rBase = rb) (hCntR : regVal s rCnt = 17)"
        " (hSumB : regVal s rSumBase = n * L + 4)"
        " (hSqB : regVal s rSqBase = n * L + 8)"
        " (hReads : ReadsFlat s rb rr) (hCnt0 : CntMem s 17 (fun _ => 0))"
        " (hAcc0 : AccMem s (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0)) :"
        " ∃ t, Runs letterPass s t (16 * (n * L) + 136 * n + 13) ∧"
        " AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) ∧"
        " CntMem t 17 (fun _ => 0) ∧ regVal t rOne = 1 ∧"
        " regVal t rCnt = 17 ∧ regVal t rSumBase = n * L + 4 ∧"
        " regVal t rSqBase = n * L + 8 ∧ regVal t rL = L ∧ regVal t rI = 0 ∧"
        " regVal t rN = n",
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM38.outerBody_runs_disj",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM38.ReadsMem_frame_disj",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM38.letterPassAt_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM38.zero4_length",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM38.zero4_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM38.letterPassAt_concrete",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

# every top-level declaration form (with attributes, modifiers and leading
# whitespace), so a new declaration cannot hide behind a different keyword
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro|syntax|notation|elab|macro_rules|attribute|mutual)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)


# ---------------------------------------------------------------------------
# extraction
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram38: str, main: str, gap: str, note: str) -> None:
    r38 = strip_comments(ram38)

    for name, body in DEFS.items():
        check(block(r38, name) == norm(body), f"definition {name} changed")

    for name, sig in WHOLE.items():
        check(signature(r38, name) == sig, f"declaration {name} changed")

    # the exact costs parsed out of the statements
    at_sig = signature(r38, "letterPassAt_runs")
    m = re.search(r"Runs letterPass s t \((.*?)\) ∧", at_sig)
    check(m is not None and norm(m.group(1)) == "16 * (n * L) + 136 * n + 13",
          "the letter-pass cost changed")
    conc_sig = signature(r38, "letterPassAt_concrete")
    m = re.search(r"Runs letterPass s t \((.*?)\) ∧", conc_sig)
    check(m is not None and norm(m.group(1)) == "16 * (n * L) + 136 * n + 13",
          "the concrete letter-pass cost changed")
    z_sig = signature(r38, "zero4_runs")
    m = re.search(r"Runs \(block zero4\) s t (.*?) ∧", z_sig)
    check(m is not None and norm(m.group(1)) == "15", "the zeroing cost changed")

    # the arrangement is disjunctive, not one-sided: each hypothesis is
    # parsed as a whole top-level group and compared exactly
    ob_sig = signature(r38, "outerBody_runs_disj")
    check(group_of(ob_sig, "hdisjRead") ==
          "(hdisjRead : start + L ≤ cb ∨ cb + 4 ≤ start)",
          "the one-read arrangement is not disjunctive")
    for base in ("cb", "sb", "qb"):
        name = "hdisj" + base[0].upper()
        check(group_of(at_sig, name) ==
              f"({name} : rb + n * L ≤ {base} ∨ {base} + 4 ≤ rb)",
              f"the {base} arrangement is not disjunctive")

    # the concrete bases and the accumulator conclusion, parsed exactly
    for name, reg, value in (("hCntR", "rCnt", "17"),
                             ("hSumB", "rSumBase", "n * L + 4"),
                             ("hSqB", "rSqBase", "n * L + 8")):
        check(group_of(conc_sig, name) == f"({name} : regVal s {reg} = {value})",
              f"the concrete base {name} changed")
    m = re.search(r"∧ AccMem t (.*?) ∧ CntMem", conc_sig)
    check(m is not None and norm(m.group(1)) ==
          "(n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
          "the concrete accumulator conclusion changed")

    # every declaration of the module is pinned above, whatever its keyword,
    # modifiers, attributes or indentation
    found = [name if name else f"<anonymous {kind}>"
             for kind, name in DECL.findall(r38)]
    check(len(found) == len(set(found)), "duplicate declaration name in the module")
    check(set(found) == set(WHOLE) | set(DEFS),
          "not every declaration of the module is pinned")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM38\.", ln)]
    check(reg == REG_BLOCK, "the RAM38 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM38"
              for ln in main.splitlines()),
          "RAM38 is not imported by the library root")

    # no forbidden constructs
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r38), f"forbidden {tok} in RAM38")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check("lean-506-guard-q44-506.md" in mnote.group(1) and "§3" in mnote.group(1),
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
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still marks the unfinished pieces as not done (no overclaim)
    noted = norm(note)
    for marker in [
        "| (1) Build the letter accumulators at `n L + 4` with `Runs`/spec | **PARTIAL.**",
        "| (2) The `(Q)` table in-program | Not done; still a prepared input. |",
        "| (3) The scratch constants with the `56^(L-1)` loop | Not done; still prepared inputs. |",
        "| (4) Close E43 | Not done: E43 stays OPEN. |",
        "that prefix is not yet written",
        "the composition is not yet proved",
        "That assembly is not yet written",
        "The register setup (loading the bases from the bundle cells), the "
        "zeroing of the scratch cells and the assembly with `preCodeW` are "
        "not yet done (Section 2).",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)


def run_mutations(ram38: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new38, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        # checks performed on a rejected mutant are not part of the accepted
        # verification, so they are not counted in the printed total
        saved = CHECKS
        try:
            verify(new38, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            CHECKS = saved
            return
        CHECKS = saved
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    # statement-level mutations
    expect_fail(sub("Runs letterPass s t (16 * (n * L) + 136 * n + 13)",
                    "Runs letterPass s t (16 * (n * L) + 136 * n + 12)", ram38),
                main, gap, note, "letter-pass cost changed")
    expect_fail(sub("Runs (block zero4) s t 15", "Runs (block zero4) s t 14", ram38),
                main, gap, note, "zeroing cost changed")
    expect_fail(sub("(hdisjRead : start + L ≤ cb ∨ cb + 4 ≤ start)",
                    "(hdisjRead : start + L ≤ cb)", ram38),
                main, gap, note, "one-read arrangement made one-sided")
    expect_fail(sub("(hdisjC : rb + n * L ≤ cb ∨ cb + 4 ≤ rb)",
                    "(hdisjC : rb + n * L ≤ cb)", ram38),
                main, gap, note, "count arrangement made one-sided")
    expect_fail(sub("(hdisjS : rb + n * L ≤ sb ∨ sb + 4 ≤ rb)",
                    "(hdisjS : rb + n * L ≤ sb)", ram38),
                main, gap, note, "sum arrangement made one-sided")
    expect_fail(sub("(hdisjQ : rb + n * L ≤ qb ∨ qb + 4 ≤ rb)",
                    "(hdisjQ : rb + n * L ≤ qb)", ram38),
                main, gap, note, "square arrangement made one-sided")
    expect_fail(sub("(hCntR : regVal s rCnt = 17)",
                    "(hCntR : regVal s rCnt = 16)", ram38),
                main, gap, note, "concrete count base changed")
    expect_fail(sub("AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
                    "AccMem t (n * L + 8) (n * L + 4) (letterSum rr) (letterSqSum rr)",
                    ram38), main, gap, note, "accumulator bases swapped")
    expect_fail(sub("(h4w : 4 < 2 ^ w)", "(h4w : 4 ≤ 2 ^ w)", ram38),
                main, gap, note, "word-size bound weakened")
    expect_fail(sub("regVal t rAdr = b + 3", "regVal t rAdr = b + 2", ram38),
                main, gap, note, "address conclusion changed")
    expect_fail(sub("(hb4 : b + 4 ≤ 2 ^ w)", "(hb4 : b + 3 ≤ 2 ^ w)", ram38),
                main, gap, note, "zeroing bound weakened")
    expect_fail(sub("(hCS : cb + 4 ≤ sb)", "(hCS : cb + 3 ≤ sb)", ram38),
                main, gap, note, "ordering bound weakened")
    # definition mutation
    expect_fail(sub(".bin .add rAdr rAdr rOne, .store rAdr rTmp]",
                    ".bin .add rAdr rAdr rOne, .store rAdr rTmp, .store rAdr rTmp]",
                    ram38), main, gap, note, "zeroing block extended")
    expect_fail(ram38 + "\nlemma sneaky : True := trivial\n", main, gap, note,
                "unpinned lemma added")
    expect_fail(ram38 + "\nconstant sneaky : False\n", main, gap, note,
                "unpinned constant added")
    expect_fail(ram38 + "\ninductive Sneaky : Type where | mk : Sneaky\n", main, gap, note,
                "unpinned inductive added")
    expect_fail(ram38 + "\nnotation \"Ψ\" => 1\n", main, gap, note,
                "unpinned notation added")
    # registration mutations
    expect_fail(ram38, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram38, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram38, main.replace(REG_BLOCK[0] + "\n" + REG_BLOCK[1],
                                   REG_BLOCK[1] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration reordered")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram38, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram38, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram38, main, gap.replace(
        "[lean-506-guard-q44-506.md](lean-506-guard-q44-506.md) §3. E43",
        "[lean-506-guard-q43-506.md](lean-506-guard-q43-506.md) §3. E43", 1),
        note, "NOTE cites the wrong note")
    expect_fail(ram38, main, gap.replace(e43, e43.replace(
        "LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), 1), note, "E43 label upgraded")
    expect_fail(ram38, main, gap.replace(e43, re.sub(
        r"^AUDIT: .*\n", "", e43, count=1, flags=re.M), 1), note, "E43 AUDIT removed")
    # note mutations
    expect_fail(ram38, main, gap, note.replace("## 3. E43", "## 5. E43", 1),
                "note section 3 renumbered")
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram38, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")
    # further statement and note-overclaim mutations
    expect_fail(sub("regVal t rI = 0", "regVal t rI = 1", ram38),
                main, gap, note, "letter-pass rI conclusion changed")
    expect_fail(sub("(hfitQ : n * (L * L) + L * L < 2 ^ w)",
                    "(hfitQ : n * (L * L) < 2 ^ w)", ram38),
                main, gap, note, "square-sum fit weakened")
    expect_fail(ram38, main, gap, sub("**PARTIAL.**", "**DONE.**", note),
                "note claims the accumulators done")
    expect_fail(ram38, main, gap, sub(
        "| (2) The `(Q)` table in-program | Not done; still a prepared input. |",
        "| (2) The `(Q)` table in-program | Done in-program. |", note),
        "note claims the (Q) table done")
    expect_fail(ram38, main, gap, sub(
        "| (4) Close E43 | Not done: E43 stays OPEN. |",
        "| (4) Close E43 | Done: E43 is closed. |", note),
        "note claims E43 closed")
    expect_fail(ram38, main, gap, sub("that prefix is not yet written",
                                     "that prefix is written", note),
                "note claims the ldList setup written")
    expect_fail(ram38, main, gap, sub("the composition is not yet proved",
                                     "the composition is proved", note),
                "note claims the zeroing composition proved")
    expect_fail(ram38, main, gap, sub("That assembly is not yet written",
                                     "That assembly is written", note),
                "note claims the assembly written")
    expect_fail(ram38, main, gap, sub(
        "The register setup (loading the bases from the bundle cells), the "
        "zeroing of the scratch cells and the assembly with `preCodeW` are "
        "not yet done (Section 2).",
        "The register setup, the zeroing and the assembly are done.", note),
        "note summary claims the remaining pieces done")


def main_run() -> int:
    try:
        ram38 = RAM38.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram38, main, gap, note)
        run_mutations(ram38, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
