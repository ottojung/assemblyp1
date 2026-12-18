#!/usr/bin/env python3
"""Finite structural and statement-level checks for the q34 large-L assembly
(#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source:

  * the exact declaration (binders and type) of ``uSetup_spec``,
    ``uCode_preserves_zero_one``, ``gateSmall_at_u34_of_gate`` and
    ``bigCode_runs``, compared whole-statement after whitespace
    normalisation;
  * the exact programs ``uSetup`` and ``bigCode`` (the three loaded cells and
    the code tree);
  * that ``bigCode_runs`` bounds the cost by ``800000 * (n * L + 1)``,
    outputs ``psiOK`` and assumes ``18 <= L`` (not ``L <= 17``);
  * the exact ordered registration list of
    ``#print axioms AssemblyP1.Noisy5BLGuardRAM26.*`` in ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in ``RAM26``;
  * a mutation suite (statement-level, cost, branch, program and
    registration mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM26 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM26.lean"
RAM27 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM27.lean"
RAM24 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM24.lean"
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
# statement parsing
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


def definition(src: str, name: str) -> str:
    """The normalised right-hand side of ``def name ... := rhs``."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\b.*?:=", src, re.M | re.S)
    if not m:
        raise Fail(f"def {name} not found")
    rest = src[m.end():]
    end = rest.find("\n\n")
    body = rest if end < 0 else rest[:end]
    return norm(body)


# ---------------------------------------------------------------------------
# exact expected data
# ---------------------------------------------------------------------------

EXPECTED_USETUP = "[(rOne, SB + 7), (rSumBase, SB + 3), (rSqBase, SB + 4)]"

EXPECTED_BIGCODE = ".seq (block (ldList uSetup)) (.seq uCode (.branch rOK lGuardCode failCode))"

EXPECTED_USETUP_SPEC = (
    "{L n u B2 rb gb cb gBase qbase : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} "
    "(st : State (width n L)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) : "
    "regVal (execBlock (ldList uSetup) st) rOne = 1 ∧ "
    "regVal (execBlock (ldList uSetup) st) rSumBase = n * L + 4 ∧ "
    "regVal (execBlock (ldList uSetup) st) rSqBase = n * L + 8 ∧ "
    "(execBlock (ldList uSetup) st).mem = st.mem")

EXPECTED_PRESERVES = ": preserves rN uCode ∧ preserves rL uCode"

EXPECTED_GATESMALL = (
    "{L u n : ℕ} (h : gate L u n = true) (hL2 : 2 ≤ L) : "
    "gateSmall L (u + 34) n = true")

EXPECTED_BIGCODE_RUNS = (
    "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) "
    "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) "
    "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
    "(hB2def : B2 = 2 * 56 ^ (L - 1)) "
    "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) "
    "(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) "
    "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) "
    "(hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) : "
    "∃ t K, Runs bigCode st t K ∧ K ≤ 800000 * (n * L + 1) ∧ "
    "regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)")

EXPECTED_REGISTRATIONS = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM26.uSetup_spec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM26.bigCode_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM27.nL_lt_SBw",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM27.SBw_ne_acc",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM27.fixed_SB_clash_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM27.SBw_add_lt_width",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM27.exists_scratchBelowLayoutW",
]

EXPECTED_SBW = "def SBw (n L : ℕ) : ℕ := Pw n L ^ 2"

EXPECTED_SBW_DECLS = {
    "nL_lt_SBw": "(n L : ℕ) : n * L + 4 < SBw n L",
    "SBw_ne_acc": "(n L : ℕ) : SBw n L + 3 ≠ n * L + 4",
    "fixed_SB_clash_at": ": AssemblyP1.Noisy5BLGuardRAM19.SB + 3 = 1 * (2 ^ 100 - 1) + 4",
    "SBw_add_lt_width": "(n L k : ℕ) (hk : k < 32) : SBw n L + k < 2 ^ width n L",
    "exists_scratchBelowLayoutW": "{n L u : ℕ} (hF : GateFacts n L u) : "
        "∃ bndBase rb gb cb qbase gBase : ℕ, "
        "ScratchBelowLayoutW n L u bndBase rb gb cb qbase gBase",
}

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def check_programs():
    src = read(RAM26)
    check(definition(src, "uSetup") == EXPECTED_USETUP, "uSetup program differs")
    check(definition(src, "bigCode") == EXPECTED_BIGCODE, "bigCode program differs")


def check_statements():
    src = read(RAM26)
    check(signature(src, "uSetup_spec") == EXPECTED_USETUP_SPEC,
          "uSetup_spec statement differs")
    check(signature(src, "uCode_preserves_zero_one") == EXPECTED_PRESERVES,
          "uCode_preserves_zero_one statement differs")
    check(signature(src, "gateSmall_at_u34_of_gate") == EXPECTED_GATESMALL,
          "gateSmall_at_u34_of_gate statement differs")
    check(signature(src, "bigCode_runs") == EXPECTED_BIGCODE_RUNS,
          "bigCode_runs statement differs")


def check_bigcode_content():
    sig = signature(read(RAM26), "bigCode_runs")
    check("K ≤ 800000 * (n * L + 1)" in sig, "bigCode_runs does not bound the cost")
    check("(h18 : 18 ≤ L)" in sig, "bigCode_runs does not assume 18 <= L")
    check("(h17 : L ≤ 17)" not in sig, "bigCode_runs assumes the small branch")
    check(sig.endswith(
        "regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"),
        "bigCode_runs does not output psiOK exactly")
    check("Runs bigCode" in sig, "bigCode_runs does not run bigCode")


def registration_lines() -> list[str]:
    lines = [l.strip() for l in MAIN.read_text(encoding="utf-8").splitlines()]
    return [l for l in lines
            if l.startswith("#print axioms AssemblyP1.Noisy5BLGuardRAM26.")
            or l.startswith("#print axioms AssemblyP1.Noisy5BLGuardRAM27.")]


def check_registrations():
    lines = [l.strip() for l in MAIN.read_text(encoding="utf-8").splitlines()]
    found = registration_lines()
    check(found == EXPECTED_REGISTRATIONS,
          "registration list differs: %r" % (found,))
    for module in ("RAM26", "RAM27"):
        check("import AssemblyP1.Noisy5BLGuard%s" % module in lines,
              "%s is not imported by AssemblyP1.lean" % module)


def check_forbidden():
    for path, name in ((RAM26, "RAM26"), (RAM27, "RAM27")):
        src = read(path)
        for token in FORBIDDEN:
            check(not re.search(r"\b" + token + r"\b", src), f"{name} contains {token}")


def struct_fields(src: str, name: str) -> list[tuple[str, str]]:
    m = re.search(r"^structure " + re.escape(name) + r"\b.*?\bwhere\b", src, re.M | re.S)
    if not m:
        raise Fail(name + " structure not found")
    rest = src[m.end():]
    fields = []
    for line in rest.splitlines():
        if not line.strip():
            continue
        if not line.startswith("  "):
            break
        mm = re.match(r"\s+(\w+) : (.+)$", line)
        if not mm:
            break
        fields.append((mm.group(1), norm(mm.group(2))))
    return fields


def check_ram27():
    src = read(RAM27)
    check(definition(src, "SBw") == "Pw n L ^ 2", "SBw definition differs")
    for name, expected in EXPECTED_SBW_DECLS.items():
        check(signature(src, name) == expected, f"{name} statement differs")
    old = struct_fields(read(RAM24), "ScratchBelowLayout")
    new = struct_fields(src, "ScratchBelowLayoutW")
    expected_fields = [(k, v.replace("SB", "SBw n L")) for k, v in old]
    check(new == expected_fields,
          "ScratchBelowLayoutW is not ScratchBelowLayout with SB -> SBw: %r" % (new,))


# ---------------------------------------------------------------------------
# mutation suite: each mutation of the real parsed data must be rejected
# ---------------------------------------------------------------------------

def mutation_tests():
    global MUTATIONS
    src = read(RAM26)

    def must_fail(name, fn):
        global MUTATIONS
        try:
            fn()
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation not rejected: " + name)

    # program-level
    must_fail("uSetup cell", lambda: check(
        definition(src, "uSetup").replace("SB + 7", "SB + 8") == EXPECTED_USETUP, "prog"))
    must_fail("uSetup drops a pair", lambda: check(
        definition(src, "uSetup").replace(", (rSqBase, SB + 4)", "") == EXPECTED_USETUP,
        "prog"))
    must_fail("bigCode branch register", lambda: check(
        definition(src, "bigCode").replace(".branch rOK", ".branch rL") == EXPECTED_BIGCODE,
        "prog"))
    must_fail("bigCode branch order", lambda: check(
        definition(src, "bigCode").replace("lGuardCode failCode", "failCode lGuardCode") ==
        EXPECTED_BIGCODE, "prog"))
    must_fail("bigCode drops fail", lambda: check(
        definition(src, "bigCode").replace(" failCode", "") == EXPECTED_BIGCODE, "prog"))

    # statement-level
    sig = signature(src, "bigCode_runs")
    for mut in (sig.replace("800000", "799999"),
                sig.replace("(h18 : 18 ≤ L)", "(h17 : L ≤ 17)"),
                sig.replace("if psiOK", "if allOK"),
                sig.replace("(hUw : u + 34 < 2 ^ width n L)",
                            "(hUw : u + 33 < 2 ^ width n L)")):
        must_fail("bigCode_runs " + mut[:40], lambda m=mut: check(
            m == EXPECTED_BIGCODE_RUNS, "sig"))

    sig = signature(src, "uSetup_spec")
    for mut in (sig.replace("rSqBase = n * L + 8", "rSqBase = n * L + 7"),
                sig.replace("(execBlock (ldList uSetup) st).mem = st.mem",
                            "(execBlock (ldList uSetup) st).mem = t.mem")):
        must_fail("uSetup_spec " + mut[:40], lambda m=mut: check(
            m == EXPECTED_USETUP_SPEC, "sig"))

    sig = signature(src, "uCode_preserves_zero_one")
    for mut in (sig.replace("preserves rN", "preserves rOne"),
                sig.replace("∧ preserves rL uCode", "")):
        must_fail("preserves " + mut[:40], lambda m=mut: check(
            m == EXPECTED_PRESERVES, "sig"))

    sig = signature(src, "gateSmall_at_u34_of_gate")
    for mut in (sig.replace("(u + 34)", "(u + 35)"),
                sig.replace("gateSmall", "gate"),
                sig.replace("(hL2 : 2 ≤ L)", "")):
        must_fail("gateSmall " + mut[:40], lambda m=mut: check(
            m == EXPECTED_GATESMALL, "sig"))

    # RAM27 mutations
    src27 = read(RAM27)
    must_fail("SBw body", lambda: check(
        definition(src27, "SBw") == "Pw n L ^ 3", "sbw"))
    must_fail("nL_lt_SBw", lambda: check(
        signature(src27, "nL_lt_SBw").replace("n * L + 4", "n * L + 5") ==
        EXPECTED_SBW_DECLS["nL_lt_SBw"], "sig"))
    must_fail("SBw_ne_acc", lambda: check(
        signature(src27, "SBw_ne_acc").replace("SBw", "SB") ==
        EXPECTED_SBW_DECLS["SBw_ne_acc"], "sig"))
    must_fail("exists layout W", lambda: check(
        signature(src27, "exists_scratchBelowLayoutW").replace(
            "ScratchBelowLayoutW", "ScratchBelowLayout") ==
        EXPECTED_SBW_DECLS["exists_scratchBelowLayoutW"], "sig"))
    fields = struct_fields(src27, "ScratchBelowLayoutW")
    fields[1] = ("hSB", "bndBase + 2 * GB L ≤ SBw n L")
    must_fail("layout W hSB", lambda: check(
        fields == [(k, v.replace("SB", "SBw n L")) for k, v in
                   struct_fields(read(RAM24), "ScratchBelowLayout")], "fields"))
    must_fail("SBw_add_lt_width range", lambda: check(
        signature(src27, "SBw_add_lt_width").replace("k < 32", "k < 16") ==
        EXPECTED_SBW_DECLS["SBw_add_lt_width"], "sig"))

    # registrations: mutate the list actually parsed from AssemblyP1.lean
    regs = registration_lines()
    must_fail("registrations drop", lambda: check(
        regs[:-1] == EXPECTED_REGISTRATIONS, "regs"))
    must_fail("registrations rename", lambda: check(
        regs[:-1] + [regs[-1].replace("exists_scratchBelowLayoutW",
                                     "exists_scratchBelowLayout")] ==
        EXPECTED_REGISTRATIONS, "regs"))

    # forbidden token injection into the real source
    must_fail("forbidden", lambda: check(
        not re.search(r"\b" + "sorry" + r"\b",
                      src + "\ntheorem injected : True := sorry"), "sorry"))


# ---------------------------------------------------------------------------

def main() -> int:
    try:
        check_programs()
        check_statements()
        check_bigcode_content()
        check_ram27()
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
