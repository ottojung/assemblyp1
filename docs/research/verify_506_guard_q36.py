#!/usr/bin/env python3
"""Finite structural and statement-level checks for the q36 small-L branch
(#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source:

  * the exact definitions of the eight programs ``restoreLd``,
    ``restoreCode``, ``primTailCode``, ``uThenSCode``, ``uSPrimCode``,
    ``vThenCode``, ``gThenCode`` and ``smallCode``;
  * the exact declarations (binders and type) of the ten registered
    endpoints, compared whole-statement after whitespace normalisation;
  * the cost field of every endpoint, parsed out of the statement and
    compared exactly with the named polynomial;
  * the output condition of every endpoint, parsed out of the statement and
    compared exactly;
  * that ``smallCode_runs`` assumes ``L <= 17`` and concludes ``psiOK``;
  * the exact ordered registration list of
    ``#print axioms AssemblyP1.Noisy5BLGuardRAM29.*`` in ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in ``RAM29``;
  * a mutation suite (statement-level, cost, program, hypothesis and
    registration mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM29 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM29.lean"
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


DECL = re.compile(
    r"^(theorem|def|lemma|structure|abbrev|instance|end|namespace|set_option)\b")


def definition(src: str, name: str) -> str:
    """The normalised body of ``def name ...`` up to the next declaration."""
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
    "restoreLd": "[(0, cellN), (2, cellU), (17, SB + 0)]",
    "restoreCode": "block (ldList restoreLd)",
    "primTailCode":
        ".branch outOK (.seq (block (ldList primSetup)) "
        "(.seq primCode (.branch pOK succCode failCode))) failCode",
    "uThenSCode":
        ".seq (block (ldList uSetup)) "
        "(.seq uCode (.branch rOK (restoreCode.seq sBranchCode) failCode))",
    "uSPrimCode": ".seq uThenSCode primTailCode",
    "vThenCode": ".seq (block (ldList vumSetup)) (.seq vumCode (.branch vOK k failCode))",
    "gThenCode": ".seq (block (ldList gateSetup)) (.seq gateCode (.branch gOK k failCode))",
    "smallCode": "gThenCode (vThenCode (restoreCode.seq uSPrimCode))",
}

EXPECTED_DECLS = {
    "restore_runs":
        "{L n : ℕ} (st : State (width n L)) : "
        "Runs restoreCode st (execBlock (ldList restoreLd) st) 13",
    "restore_preserves_one":
        "{L n : ℕ} (st : State (width n L)) : "
        "regVal (execBlock (ldList restoreLd) st) 1 = regVal st 1",
    "restore_spec":
        "{L n u cb : ℕ} (st : State (width n L)) (hN : memVal st cellN = n) "
        "(hU : memVal st cellU = u) (hCb : memVal st (SB + 0) = cb) : "
        "regVal (execBlock (ldList restoreLd) st) 0 = n ∧ "
        "regVal (execBlock (ldList restoreLd) st) 2 = u ∧ "
        "regVal (execBlock (ldList restoreLd) st) 17 = cb ∧ "
        "(execBlock (ldList restoreLd) st).mem = st.mem",
    "restore_sBranch_runs":
        "{L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) "
        "(hu6 : 6 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) "
        "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
        "(hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) "
        "(hReadW : rb + n * L + L < 2 ^ width n L) (hsup : SupIn st L n u B2 rb gb g rr) "
        "(hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) "
        "(hCnt : CntMem st cb (fun a => readCount g a)) "
        "(hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) "
        "(hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : "
        "∃ t K, Runs (restoreCode.seq sBranchCode) st t K ∧ "
        "K ≤ 200000 * (n * L + 1) + 14 ∧ "
        "regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)",
    "primTail_runs":
        "{L n gBase : ℕ} (hn : 1 ≤ n) (hL2 : 2 ≤ L) (st : State (width n L)) "
        "(g : DNARead L) (b : Bool) (hOut : regVal st outOK = (if b then 1 else 0)) "
        "(hLr : regVal st 1 = L) (hGBase : memVal st (SB + 1) = gBase) "
        "(hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : "
        "∃ t K, Runs primTailCode st t K ∧ K ≤ 64 * (n * L) + 80 ∧ "
        "regVal t outOK = (if b && primOK g then 1 else 0)",
    "uThenS_runs":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) "
        "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
        "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
        "(hB2def : B2 = 2 * 56 ^ (L - 1)) "
        "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) "
        "(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) "
        "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
        "(hUw : u + 34 < 2 ^ width n L) : "
        "∃ t K, Runs uThenSCode st t K ∧ K ≤ 200000 * (n * L + 1) + 200 ∧ "
        "(regVal t outOK = (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) ∧ "
        "regVal t 1 = L ∧ memVal t (SB + 1) = gBase ∧ GMem t gBase g",
    "uSPrim_runs":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) "
        "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
        "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
        "(hB2def : B2 = 2 * 56 ^ (L - 1)) "
        "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) "
        "(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) "
        "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
        "(hUw : u + 34 < 2 ^ width n L) : "
        "∃ t K, Runs uSPrimCode st t K ∧ K ≤ 200300 * (n * L + 1) ∧ "
        "regVal t outOK = "
        "(if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0)",
    "vThen_runs":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) "
        "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
        "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
        "(hB2def : B2 = 2 * 56 ^ (L - 1)) "
        "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) "
        "(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) "
        "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
        "(hUw : u + 34 < 2 ^ width n L) : "
        "∃ t K, Runs (vThenCode (restoreCode.seq uSPrimCode)) st t K ∧ "
        "K ≤ 200500 * (n * L + 1) ∧ "
        "regVal t outOK = "
        "(if vConjOK hn (u + 2) g rr && "
        "(uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g) then 1 else 0)",
    "gThen_runs":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) "
        "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
        "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
        "(hB2def : B2 = 2 * 56 ^ (L - 1)) "
        "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) "
        "(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) "
        "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
        "(hUw : u + 34 < 2 ^ width n L) : "
        "∃ t K, Runs smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧ "
        "regVal t outOK = "
        "(if gate L u n && "
        "(vConjOK hn (u + 2) g rr && "
        "(uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0)",
    "smallCode_runs":
        "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) "
        "(hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) "
        "(hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) "
        "(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) "
        "(hB2def : B2 = 2 * 56 ^ (L - 1)) "
        "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) "
        "(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) "
        "(hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) "
        "(hUw : u + 34 < 2 ^ width n L) : "
        "∃ t K, Runs smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧ "
        "regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
}

# The cost field of each endpoint, parsed out of the statement.
EXPECTED_COSTS = {
    "restore_sBranch_runs": "200000 * (n * L + 1) + 14",
    "primTail_runs": "64 * (n * L) + 80",
    "uThenS_runs": "200000 * (n * L + 1) + 200",
    "uSPrim_runs": "200300 * (n * L + 1)",
    "vThen_runs": "200500 * (n * L + 1)",
    "gThen_runs": "200600 * (n * L + 1)",
    "smallCode_runs": "200600 * (n * L + 1)",
}

# The output condition of each endpoint, parsed out of the statement.
EXPECTED_OUTPUTS = {
    "restore_sBranch_runs":
        "SconjSmall hL0 hL2 (u + 34) n g rr",
    "primTail_runs": "b && primOK g",
    "uThenS_runs": "uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr",
    "uSPrim_runs":
        "uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g",
    "vThen_runs":
        "vConjOK hn (u + 2) g rr && "
        "(uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)",
    "gThen_runs":
        "gate L u n && (vConjOK hn (u + 2) g rr && "
        "(uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g))",
    "smallCode_runs": "psiOK hn hL0 hL2 u g rr",
}

EXPECTED_REGISTRATIONS = [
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

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# the checks, on a source string
# ---------------------------------------------------------------------------

def cost_of(sig: str) -> str:
    m = re.search(r"K ≤ (.+?) ∧", sig)
    if not m:
        raise Fail("no cost field")
    return m.group(1)


def output_of(sig: str) -> str:
    m = re.search(r"regVal t outOK = \(if (.+?) then 1 else 0\)", sig)
    if not m:
        raise Fail("no output field")
    return m.group(1)


def check_source(src: str) -> None:
    for name, body in EXPECTED_DEFS.items():
        check(definition(src, name) == body, f"definition {name}")
    sigs = {}
    for name, body in EXPECTED_DECLS.items():
        sigs[name] = signature(src, name)
        check(sigs[name] == body, f"declaration {name}")
    for name, cost in EXPECTED_COSTS.items():
        check(cost_of(sigs[name]) == cost, f"cost of {name}")
    for name, out in EXPECTED_OUTPUTS.items():
        check(output_of(sigs[name]) == out, f"output of {name}")
    check("h17 : L ≤ 17" in sigs["smallCode_runs"], "smallCode_runs assumes L <= 17")
    check("(h18 : 18 ≤ L)" not in sigs["smallCode_runs"], "smallCode_runs does not assume 18 <= L")
    check("(hG6 : 6 ≤ gBase)" in sigs["smallCode_runs"], "smallCode_runs assumes 6 <= gBase")
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + re.escape(tok) + r"\b", src), f"forbidden token {tok}")


def check_registrations(main: str) -> None:
    found = re.findall(r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM29\..*$", main, re.M)
    check(found == EXPECTED_REGISTRATIONS, "RAM29 registration list")


def check_import(main: str) -> None:
    check(re.search(r"^import AssemblyP1\.Noisy5BLGuardRAM29$", main, re.M) is not None,
          "RAM29 import")


def run_on(ram: str, main: str) -> None:
    check_import(main)
    check_registrations(main)
    check_source(ram)


# ---------------------------------------------------------------------------
# mutations
# ---------------------------------------------------------------------------

def expect_reject(ram: str, main: str, label: str) -> None:
    global MUTATIONS
    try:
        run_on(ram, main)
    except Fail:
        MUTATIONS += 1
        return
    raise Fail(f"mutation not rejected: {label}")


def mutate(ram: str, main: str, old: str, new: str, label: str) -> None:
    if old not in ram:
        raise Fail(f"mutation source not found: {label}")
    expect_reject(ram.replace(old, new, 1), main, label)


def main() -> int:
    ram = strip_comments(RAM29.read_text(encoding="utf-8"))
    main_src = strip_comments(MAIN.read_text(encoding="utf-8"))
    run_on(ram, main_src)

    # program mutations
    mutate(ram, main_src, "[(0, cellN), (2, cellU), (17, SB + 0)]",
           "[(0, cellN), (2, cellU), (17, SB + 1)]", "restore reads SB+1")
    mutate(ram, main_src, "def restoreCode : Code := block (ldList restoreLd)",
           "def restoreCode : Code := .skip", "restore is skip")
    mutate(ram, main_src,
           "(.seq (block (ldList primSetup)) (.seq primCode (.branch pOK succCode failCode)))",
           "(.seq (block (ldList primSetup)) (.seq primCode (.branch pOK failCode succCode)))",
           "primitivity leaves swapped")
    mutate(ram, main_src,
           ".seq uCode (.branch rOK (restoreCode.seq sBranchCode) failCode)",
           ".seq uCode (.branch rOK sBranchCode failCode)",
           "restore dropped before (S)")
    mutate(ram, main_src, "def smallCode : Code := gThenCode",
           "def smallCode : Code := vThenCode", "gate stage dropped")
    # cost mutations
    mutate(ram, main_src, "K ≤ 200600 * (n * L + 1)",
           "K ≤ 200599 * (n * L + 1)", "cost off by one")
    mutate(ram, main_src, "K ≤ 200000 * (n * L + 1) + 14",
           "K ≤ 200000 * (n * L + 1) + 13", "restore cost off by one")
    # statement mutations
    mutate(ram, main_src,
           "regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
           "regVal t outOK = (if uOK rr then 1 else 0)", "conclusion weakened")
    mutate(ram, main_src, "(h17 : L ≤ 17)", "(h17 : L ≤ 18)", "range widened")
    mutate(ram, main_src, "(hG6 : 6 ≤ gBase)", "(hG6 : 5 ≤ gBase)", "genome separation weakened")
    mutate(ram, main_src, "(hUw : u + 34 < 2 ^ width n L)",
           "(hUw : u + 34 ≤ 2 ^ width n L)", "word bound weakened")
    # registration mutations
    expect_reject(ram, main_src.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM29.smallCode_runs\n", "", 1),
        "registration dropped")
    expect_reject(ram, main_src.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM29.primTail_runs",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_runs", 1),
        "registration duplicated")
    expect_reject(ram, main_src.replace(
        "import AssemblyP1.Noisy5BLGuardRAM29\n", "", 1), "import dropped")
    # forbidden token
    ram_bad = ram + "\nopaque hidden : Nat\n"
    expect_reject(ram_bad, main_src, "opaque added")

    print(f"OK ({CHECKS} checks, {MUTATIONS} mutations rejected)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Fail as exc:
        print(f"FAIL: {exc}")
        sys.exit(1)
