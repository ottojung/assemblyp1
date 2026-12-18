#!/usr/bin/env python3
"""Finite structural and statement-level checks for the q35 (S)-branch
footprint (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source:

  * the exact definitions of ``scanBlock``, ``codeScan``, ``writesOnly`` and
    ``CodeWritesOnly`` (so the store rule, the two-arm branch rule and the
    from-empty loop rule are compared as a whole);
  * the exact definitions of the footprint's subject ``bumpU`` and
    ``sBranchCode`` in ``RAM22`` (so a redefined, vacuous branch is rejected);
  * the exact declarations (binders and type) of ``scanBlock_frame``,
    ``Runs.mem_frame``, ``sBranchCode_writesOnly``, ``sBranch_mem_frame``,
    ``sBranch_memVal_SB16``, ``sBranch_memVal_zero``,
    ``sBranch_memVal_of_six``, ``encode_val``, ``read_index_lt``,
    ``Runs.get_frame``, ``sBranch_get_one``, ``sBranch_dests_zero``,
    ``sBranch_mem_addr``, ``sBranch_CntMem``, ``sBranch_AccMem``,
    ``sBranch_GMem``, ``sBranch_ReadsFlat`` and ``sBranch_GenomeFlat``,
    compared whole-statement after whitespace normalisation;
  * that the instantiated footprint set is exactly ``{1, 5}`` and that the
    transfer lemmas conclude with the predicate they assume;
  * the exact ordered registration list of
    ``#print axioms AssemblyP1.Noisy5BLGuardRAM28.*`` in
    ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in ``RAM28``;
  * a mutation suite (statement-level, definition-level, registration and
    forbidden-token mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM28 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM28.lean"
RAM22 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM22.lean"
MAIN = ROOT / "AssemblyP1.lean"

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


def read(path: Path) -> str:
    return strip_comments(path.read_text(encoding="utf-8"))


def norm(s: str) -> str:
    return " ".join(s.split())


# ---------------------------------------------------------------------------
# statement and definition parsing
# ---------------------------------------------------------------------------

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


DECL = re.compile(r"^(theorem|def|lemma|structure|abbrev|instance|end|namespace)\b")


def definition(src: str, name: str) -> str:
    """The normalised body of ``def name ...`` (equation-style or ``:=``)."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"def {name} not found")
    lines = src[m.end():].splitlines()
    body = [lines[0]]
    for line in lines[1:]:
        if DECL.match(line):
            break
        body.append(line)
    txt = "\n".join(body)
    j = txt.find(":=")
    return norm(txt[j + 2:] if j >= 0 else txt)


# ---------------------------------------------------------------------------
# exact expected data
# ---------------------------------------------------------------------------

EXPECTED_DEFS = {
    "scanBlock": (
        "(A : Finset ℕ) : (Reg → Option ℕ) → List Instr → Option (Reg → Option ℕ) "
        "| kn, [] => some kn "
        "| kn, .imm d k :: is => scanBlock A (Function.update kn d (some k)) is "
        "| kn, .mov d src :: is => scanBlock A (Function.update kn d (kn src)) is "
        "| kn, .bin _ d _ _ :: is => scanBlock A (Function.update kn d none) is "
        "| kn, .load d _ :: is => scanBlock A (Function.update kn d none) is "
        "| kn, .store a _ :: is => match kn a with "
        "| some v => if v ∈ A then scanBlock A kn is else none | none => none "
        "| kn, .readBit d ok :: is => "
        "scanBlock A (Function.update (Function.update kn d none) ok none) is"),
    "codeScan": (
        "(A : Finset ℕ) : (Reg → Option ℕ) → Code → Option (Reg → Option ℕ) "
        "| kn, .skip => some kn "
        "| kn, .prim i => scanBlock A kn [i] "
        "| kn, .seq a b => match codeScan A kn a with "
        "| some kn1 => codeScan A kn1 b | none => none "
        "| kn, .branch _ a b => match codeScan A kn a, codeScan A kn b with "
        "| some _, some _ => some (fun _ => none) | _, _ => none "
        "| _kn, .loop _ body => match codeScan A (fun _ => none) body with "
        "| some _ => some (fun _ => none) | none => none"),
    "writesOnly": "(codeScan A (fun _ => none) c).isSome",
    "CodeWritesOnly": "writesOnly A c = true",
}

# The subject of the footprint lives in RAM22: pin it so that a redefinition of
# the `(S)` branch (e.g. to `.skip`, which would make every footprint statement
# vacuous) is rejected rather than silently passing every RAM28 check.
EXPECTED_DEFS22 = {
    "bumpU":
        "[.imm rSetA 1, .load rSetV rSetA, .imm rSetB 34, "
        ".bin .add rSetV rSetV rSetB, .store rSetA rSetV, .mov 2 rSetV, "
        ".imm rSetB (SB + 0), .load 17 rSetB]",
    "sBranchCode": "(block bumpU).seq sConjCode",
}

EXPECTED_DECLS = {
    "scanBlock_frame":
        "{w : ℕ} (A : Finset ℕ) (hA : ∀ v ∈ A, v < 2 ^ w) : "
        "∀ (is : List Instr) (kn kn' : Reg → Option ℕ) (s : State w), "
        "scanBlock A kn is = some kn' → "
        "(∀ (r : Reg) (v : ℕ), kn r = some v → v ∈ A → regVal s r = v) → "
        "(∀ (r : Reg) (v : ℕ), kn' r = some v → v ∈ A → regVal (execBlock is s) r = v) ∧ "
        "(∀ a, a < 2 ^ w → a ∉ A → memVal (execBlock is s) a = memVal s a)",
    "Runs.mem_frame":
        "{w : ℕ} {c : Code} {s t : State w} {k : ℕ} (h : Runs c s t k) "
        "(A : Finset ℕ) (hA : ∀ v ∈ A, v < 2 ^ w) (hc : CodeWritesOnly A c) : "
        "∀ a, a < 2 ^ w → a ∉ A → memVal t a = memVal s a",
    "sBranchCode_writesOnly":
        ": CodeWritesOnly ({1, 5} : Finset ℕ) sBranchCode",
    "sBranch_mem_frame":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) : "
        "∀ a, a < 2 ^ width n L → a ∉ ({1, 5} : Finset ℕ) → memVal t a = memVal s a",
    "sBranch_memVal_SB16":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) : "
        "memVal t (SB + 16) = memVal s (SB + 16)",
    "sBranch_memVal_zero":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) : "
        "memVal t 0 = memVal s 0",
    "sBranch_memVal_of_six":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{a : ℕ} (ha : a < 2 ^ width n L) (h6 : 6 ≤ a) : memVal t a = memVal s a",
    "encode_val": "{w : ℕ} (x : Word w) : encode w x.val = x",
    "read_index_lt": "{n L : ℕ} (i : Fin n) (j : Fin L) : i.val * L + j.val < n * L",
    "Runs.get_frame":
        "{w : ℕ} {c : Code} {s t : State w} {k : ℕ} (h : Runs c s t k) : "
        "∀ r, r ∉ codeDests c → t.get r = s.get r",
    "sBranch_get_one":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) : "
        "t.get 1 = s.get 1",
    "sBranch_dests_zero": ": (0 : Reg) ∈ codeDests sBranchCode",
    "sBranch_preserved_regs":
        ": (List.finRange 32).filter (fun r => !(codeDests sBranchCode).contains r) = [1]",
    "sBranch_mem_addr":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{a : ℕ} (ha : a < 2 ^ width n L) (haA : a ∉ ({1, 5} : Finset ℕ)) : "
        "t.mem (encode (width n L) a) = s.mem (encode (width n L) a)",
    "sBranch_CntMem":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{base : ℕ} {c' : DNA → ℕ} (h6 : ∀ a : DNA, 6 ≤ base + a.val) "
        "(hw : ∀ a : DNA, base + a.val < 2 ^ width n L) (hm : CntMem s base c') : "
        "CntMem t base c'",
    "sBranch_AccMem":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{sumBase sqBase : ℕ} {sums sqs : DNA → ℕ} "
        "(h6s : ∀ a : DNA, 6 ≤ sumBase + a.val) "
        "(hws : ∀ a : DNA, sumBase + a.val < 2 ^ width n L) "
        "(h6q : ∀ a : DNA, 6 ≤ sqBase + a.val) "
        "(hwq : ∀ a : DNA, sqBase + a.val < 2 ^ width n L) "
        "(hm : AccMem s sumBase sqBase sums sqs) : AccMem t sumBase sqBase sums sqs",
    "sBranch_GMem":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{gBase : ℕ} {g : DNARead L} (h6 : 6 ≤ gBase) (hw : gBase + L < 2 ^ width n L) "
        "(hm : GMem s gBase g) : GMem t gBase g",
    "sBranch_ReadsFlat":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{rb : ℕ} {rr : Fin n → DNARead L} (h6 : 6 ≤ rb) "
        "(hw : rb + n * L < 2 ^ width n L) (hm : ReadsFlat s rb rr) : ReadsFlat t rb rr",
    "sBranch_GenomeFlat":
        "{L n : ℕ} {s t : State (width n L)} {k : ℕ} (h : Runs sBranchCode s t k) "
        "{gb : ℕ} {g : DNARead L} (h6 : 6 ≤ gb) (hw : gb + L < 2 ^ width n L) "
        "(hm : GenomeFlat s gb g) : GenomeFlat t gb g",
}

EXPECTED_REGISTRATIONS = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.scanBlock_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.Runs.mem_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranchCode_writesOnly",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_mem_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_memVal_SB16",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_memVal_zero",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_memVal_of_six",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.encode_val",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.read_index_lt",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.Runs.get_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_get_one",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_dests_zero",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_preserved_regs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_mem_addr",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_CntMem",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_AccMem",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_GMem",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_ReadsFlat",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM28.sBranch_GenomeFlat",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def check_definitions():
    src = read(RAM28)
    for name, expected in EXPECTED_DEFS.items():
        check(definition(src, name) == expected, f"definition {name} differs")
    src22 = read(RAM22)
    for name, expected in EXPECTED_DEFS22.items():
        check(definition(src22, name) == expected, f"definition RAM22 {name} differs")


def check_store_rule():
    src = read(RAM28)
    scan = definition(src, "scanBlock")
    check("if v ∈ A then scanBlock A kn is else none" in scan,
          "scanBlock does not accept exactly the known addresses in A")
    code = definition(src, "codeScan")
    check("| kn, .branch _ a b => match codeScan A kn a, codeScan A kn b with" in code,
          "codeScan does not scan both branch arms")
    check("| _kn, .loop _ body => match codeScan A (fun _ => none) body with" in code,
          "codeScan does not scan a loop body from the empty environment")


def check_statements():
    src = read(RAM28)
    for name, expected in EXPECTED_DECLS.items():
        check(signature(src, name) == expected, f"{name} statement differs")


def check_content():
    src = read(RAM28)
    sig = signature(src, "sBranch_mem_frame")
    check("a ∉ ({1, 5} : Finset ℕ)" in sig, "the footprint set is not exactly {1, 5}")
    check("Runs sBranchCode s t k" in sig, "the footprint is not stated for the (S) branch")
    for name in ("sBranch_CntMem", "sBranch_AccMem", "sBranch_GMem",
                 "sBranch_ReadsFlat", "sBranch_GenomeFlat"):
        sig = signature(src, name)
        concl = sig.rsplit(":", 1)[-1].strip()
        head = concl.split(" ")[0]
        check("(hm : " + head + " s " in sig and concl.startswith(head + " t "),
              f"{name} does not conclude the predicate it assumes")


def registration_lines() -> list[str]:
    lines = [l.strip() for l in MAIN.read_text(encoding="utf-8").splitlines()]
    return [l for l in lines if l.startswith("#print axioms AssemblyP1.Noisy5BLGuardRAM28.")]


def check_registrations():
    lines = [l.strip() for l in MAIN.read_text(encoding="utf-8").splitlines()]
    found = registration_lines()
    check(found == EXPECTED_REGISTRATIONS, "registration list differs: %r" % (found,))
    check("import AssemblyP1.Noisy5BLGuardRAM28" in lines,
          "RAM28 is not imported by AssemblyP1.lean")


def check_forbidden():
    src = read(RAM28)
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src), f"RAM28 contains {token}")


# ---------------------------------------------------------------------------
# mutation suite: each mutation of the real parsed data must be rejected
# ---------------------------------------------------------------------------

def mutation_tests():
    global MUTATIONS

    def must_fail(name, fn):
        global MUTATIONS
        try:
            fn()
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation not rejected: " + name)

    src = read(RAM28)

    # definition-level
    must_fail("scanBlock accepts any store", lambda: check(
        definition(src, "scanBlock").replace(
            "if v ∈ A then scanBlock A kn is else none", "scanBlock A kn is") ==
        EXPECTED_DEFS["scanBlock"], "scan"))
    must_fail("scanBlock forgets nothing on load", lambda: check(
        definition(src, "scanBlock").replace(
            "| kn, .load d _ :: is => scanBlock A (Function.update kn d none) is",
            "| kn, .load d _ :: is => scanBlock A kn is") ==
        EXPECTED_DEFS["scanBlock"], "scan"))
    must_fail("codeScan branch one arm", lambda: check(
        definition(src, "codeScan").replace(
            "match codeScan A kn a, codeScan A kn b with",
            "match codeScan A kn a, some kn with") == EXPECTED_DEFS["codeScan"], "scan"))
    must_fail("codeScan loop trusts entry", lambda: check(
        definition(src, "codeScan").replace(
            "match codeScan A (fun _ => none) body with",
            "match codeScan A kn body with") == EXPECTED_DEFS["codeScan"], "scan"))
    must_fail("writesOnly body", lambda: check(
        definition(src, "writesOnly").replace("isSome", "isNone") ==
        EXPECTED_DEFS["writesOnly"], "scan"))
    must_fail("CodeWritesOnly body", lambda: check(
        definition(src, "CodeWritesOnly").replace("= true", "= false") ==
        EXPECTED_DEFS["CodeWritesOnly"], "scan"))

    # statement-level
    for name in ("Runs.mem_frame", "scanBlock_frame"):
        sig = signature(src, name)
        for mut in (sig.replace("a ∉ A", "a ∉ (∅ : Finset ℕ)"),
                    sig.replace("a < 2 ^ w", "a < 2 ^ w + 1"),
                    sig.replace("hA : ∀ v ∈ A, v < 2 ^ w", "hA : ∀ v, v < 2 ^ w")):
            must_fail(name + " " + mut[:40], lambda m=mut, nm=name: check(
                m == EXPECTED_DECLS[nm], "sig"))

    sig = signature(src, "sBranchCode_writesOnly")
    for mut in (sig.replace("{1, 5}", "{1, 6}"), sig.replace("{1, 5}", "{5}")):
        must_fail("writesOnly " + mut[:40], lambda m=mut: check(
            m == EXPECTED_DECLS["sBranchCode_writesOnly"], "sig"))

    sig = signature(src, "sBranch_mem_frame")
    for mut in (sig.replace("{1, 5}", "{1, 6}"),
                sig.replace("Runs sBranchCode", "Runs lGuardCode"),
                sig.replace("a < 2 ^ width n L", "a < 2 ^ width n L + 1")):
        must_fail("mem_frame " + mut[:40], lambda m=mut: check(
            m == EXPECTED_DECLS["sBranch_mem_frame"], "sig"))

    sig = signature(src, "sBranch_memVal_SB16")
    for mut in (sig.replace("SB + 16", "SB + 17"),
                sig.replace("memVal t", "memVal s", 1)):
        must_fail("SB16 " + mut[:40], lambda m=mut: check(
            m == EXPECTED_DECLS["sBranch_memVal_SB16"], "sig"))

    sig = signature(src, "sBranch_dests_zero")
    must_fail("dests zero", lambda: check(
        sig.replace("0", "1") == EXPECTED_DECLS["sBranch_dests_zero"], "sig"))

    sig = signature(src, "sBranch_preserved_regs")
    must_fail("preserved regs", lambda: check(
        sig.replace("= [1]", "= [0, 1]") == EXPECTED_DECLS["sBranch_preserved_regs"], "sig"))

    sig = signature(src, "sBranch_get_one")
    must_fail("get one", lambda: check(
        sig.replace("1", "0") == EXPECTED_DECLS["sBranch_get_one"], "sig"))

    for name in ("sBranch_CntMem", "sBranch_AccMem", "sBranch_GMem",
                 "sBranch_ReadsFlat", "sBranch_GenomeFlat"):
        sig = signature(src, name)
        concl = sig.rsplit(":", 1)[-1].strip()
        head = concl.split(" ")[0]
        mut = sig.replace("(hm : " + head + " s ", "(hm : " + head + " t ")
        must_fail(name + " assumption", lambda m=mut, nm=name: check(
            m == EXPECTED_DECLS[nm], "sig"))

    # the subject of the footprint, parsed from RAM22
    src22 = read(RAM22)
    must_fail("sBranchCode emptied", lambda: check(
        definition(src22, "sBranchCode").replace(
            "(block bumpU).seq sConjCode", ".skip") ==
        EXPECTED_DEFS22["sBranchCode"], "def"))
    must_fail("bumpU store moved", lambda: check(
        definition(src22, "bumpU").replace(
            ".store rSetA rSetV", ".store rSetB rSetV") ==
        EXPECTED_DEFS22["bumpU"], "def"))

    # registrations: mutate the list actually parsed from AssemblyP1.lean
    regs = registration_lines()
    must_fail("registrations drop", lambda: check(
        regs[:-1] == EXPECTED_REGISTRATIONS, "regs"))
    must_fail("registrations rename", lambda: check(
        regs[:-1] + [regs[-1].replace("sBranch_GenomeFlat", "sBranch_Genome")] ==
        EXPECTED_REGISTRATIONS, "regs"))

    # forbidden token injection into the real source
    must_fail("forbidden", lambda: check(
        not re.search(r"\b" + "sorry" + r"\b",
                      src + "\ntheorem injected : True := sorry"), "sorry"))


# ---------------------------------------------------------------------------

def main() -> int:
    try:
        check_definitions()
        check_store_rule()
        check_statements()
        check_content()
        check_registrations()
        check_forbidden()
        mutation_tests()
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK ({CHECKS} checks, {MUTATIONS} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
