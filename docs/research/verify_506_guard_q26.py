#!/usr/bin/env python3
"""Finite structural, statement-level and arithmetic checks for the q26
per-word prefix (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source and then checks

  * the new register aliases of ``Noisy5BLGuardRAM16`` against the tables of
    ``Noisy5BLGuardRAM4`` and ``Noisy5BLGuardRAM12``, each resolved to its
    exact expected index (below 32);
  * the exact instruction sequences of ``tauPrep``, ``denPrep``,
    ``accBlock`` and ``incBlock`` as parsed opcode/operand tuples, and their
    declared lengths;
  * the exact right-hand sides of the stage ``Code`` definitions
    ``bStage``, ``tauStage``, ``denStage``, ``cmpStage``, ``accStage``,
    ``incStage`` and ``supSuffix`` (whitespace-normalised full text, not a
    substring);
  * the full declarations (binders and type) of the seven registered
    endpoints, compared verbatim after whitespace normalisation -- not by
    substring;
  * the two ``Runs`` cost identities used by the composition,
    ``1 + (10 C + 21) + (1 + 19 + (1 + 11 + (1 + 19 + (1 + 9 + 5)))) = 10 C + 89``
    for the suffix and
    ``1 + (24 L^2 + 4 L + n (56 L + 22) + 63) + (10 C + 89) =
     24 L^2 + 4 L + n (56 L + 22) + 10 C + 153``
    for the prefix, over the whole parameter range;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the exact ordered registration list in ``AssemblyP1.lean``;
  * a mutation suite (immediate, opcode, operand, dropped instruction,
    length, statement-level, cost, registration and register-table
    mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULES = {
    m: ROOT / "AssemblyP1" / f"Noisy5BLGuardRAM{m}.lean"
    for m in (4, 12, 15, 16)
}
MAIN = ROOT / "AssemblyP1.lean"

CHECKS = 0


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
# instruction parsing
# ---------------------------------------------------------------------------

def parse_instr_list(src: str, name: str):
    m = re.search(r"def\s+" + re.escape(name) + r"\b[^\n]*List Instr\s*:=\s*\[", src)
    if not m:
        raise Fail(f"instruction list {name} not found")
    start = m.end()
    depth = 1
    j = start
    while j < len(src) and depth:
        if src[j] == "[":
            depth += 1
        elif src[j] == "]":
            depth -= 1
        j += 1
    if depth:
        raise Fail(f"unterminated instruction list {name}")
    body = src[start:j - 1]
    out = []
    for entry in body.split(","):
        toks = entry.split()
        if not toks:
            continue
        head = toks[0]
        if head == ".imm":
            val = int(toks[2]) if toks[2].isdigit() else toks[2]
            out.append(("imm", toks[1], val))
        elif head == ".mov":
            out.append(("mov", toks[1], toks[2]))
        elif head == ".bin":
            out.append(("bin", toks[1].lstrip("."), toks[2], toks[3], toks[4]))
        elif head in (".load", ".store", ".readBit"):
            out.append((head.lstrip("."),) + tuple(toks[1:]))
        else:
            raise Fail(f"unknown instruction {entry!r} in {name}")
    return out


def parse_code_def(src: str, name: str) -> str:
    m = re.search(r"^def\s+" + re.escape(name) + r"\s*:\s*Code\s*:=\s*", src, re.M)
    if not m:
        raise Fail(f"code definition {name} not found")
    lines = src[m.end():].split("\n")
    out = []
    for idx, line in enumerate(lines):
        if idx == 0:
            out.append(line)
            continue
        if line.strip() == "" or line.startswith((" ", "\t")):
            out.append(line)
        else:
            break
    return norm(" ".join(out))


# ---------------------------------------------------------------------------
# registers and statements
# ---------------------------------------------------------------------------

def parse_registers(src: str):
    regs = {}
    for m in re.finditer(
            r"^(?:def|abbrev)\s+([A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(.+?)\s*$", src, re.M):
        regs[m.group(1)] = m.group(2)
    return regs


def resolve_reg(tables, module: int, name: str, depth: int = 0) -> int:
    if depth > 8:
        raise Fail(f"register alias cycle at {name}")
    table = tables[module]
    if name not in table:
        raise Fail(f"register {name} not found in RAM{module}")
    rhs = table[name]
    if rhs.isdigit():
        v = int(rhs)
        if v >= 32:
            raise Fail(f"register {name} = {v} out of range")
        return v
    m = re.match(r"AssemblyP1\.Noisy5BLGuardRAM(\d+)\.(\w+)$", rhs)
    if not m:
        raise Fail(f"unresolved register alias {name} := {rhs}")
    return resolve_reg(tables, int(m.group(1)), m.group(2), depth + 1)


def theorem_signature(src: str, name: str) -> str:
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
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


EXPECTED = {
    "tauPrep_spec":
        '{w : ℕ} (s : State w) {u : ℕ} (hm : memVal s 1 = u) (hu : u < 2 ^ w) '
        '(h1w : 1 < 2 ^ w) : regVal (execBlock tauPrep s) sBOne = 1 ∧ '
        'regVal (execBlock tauPrep s) rA18 = 1 ∧ regVal (execBlock tauPrep s) sU = u',
    "denPrep_spec":
        '{w : ℕ} (s : State w) {B2 : ℕ} (hm : memVal s 2 = B2) '
        '(hB2 : B2 < 2 ^ w) (h2w : 2 < 2 ^ w) : '
        'regVal (execBlock denPrep s) rA18 = 2 ∧ regVal (execBlock denPrep s) sDenB2 = B2',
    "accBlock_spec":
        '{w : ℕ} (s : State w) {ok bit : ℕ} (hok : memVal s 5 = ok) '
        '(hbit : regVal s sBit = bit) (hok1 : ok ≤ 1) (hbit1 : bit ≤ 1) '
        '(h1w : 1 < 2 ^ w) (h5w : 5 < 2 ^ w) : '
        'memVal (execBlock accBlock s) 5 = ok * bit ∧ '
        '(∀ a : ℕ, a < 2 ^ w → a ≠ 5 → memVal (execBlock accBlock s) a = memVal s a)',
    "incBlock_spec":
        '{w : ℕ} (s : State w) {i : ℕ} (hP : regVal s sP = i) '
        '(hiw : i + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) : '
        'regVal (execBlock incBlock s) sP = i + 1',
    "bStage_runs":
        '{L n : ℕ} (st : State (width n L)) {c : ℕ} (hC : regVal st sC = c) '
        '(hL : regVal st sL = L) (hc0 : 0 < c) (hcL : c ≤ L) '
        '(h3L : 3 * L + 1 < 2 ^ width n L) (h1w : 1 < 2 ^ width n L) : '
        '∃ t K, Runs bStage st t K ∧ '
        'K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 21 ∧ '
        'regVal t sClog = Nat.clog 2 ((2 * L + c - 1) / c) ∧ '
        '(∀ (r : Reg), r ∉ [4, 6, 13, 14, 15, 16] → '
        'regVal t r = regVal ((Instr.mov sBCnt sC).exec st) r) ∧ t.mem = st.mem',
    "supSuffix_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(_hGenW : gb + L ≤ 2 ^ width n L) '
        '(_hReadW : rb + n * L + L < 2 ^ width n L) {i ok : ℕ} (hi : i < L) '
        '(hin : SupIn st L n u B2 rb gb g rr) (hPreg : regVal st sP = i) '
        '(hCreg : regVal st sC = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) '
        '(hDreg : regVal st sD = linD hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr) '
        '(_hB2reg : regVal st sB2 = B2) (_hRbreg : regVal st sRb = rb) '
        '(_hGbreg : regVal st sGb = gb) (hNreg : regVal st sN = n) '
        '(hOKreg : memVal st 5 = ok) (hokle : ok ≤ 1) : '
        '∃ t, Runs supSuffix st t '
        '(10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) / '
        'countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 89) ∧ '
        'regVal t sP = i + 1 ∧ '
        'memVal t 5 = ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧ '
        'regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧ '
        'regVal t sT = linT hn hL0 u g (nodeWindow hL0 g ⟨i, hi⟩) ∧ '
        'regVal t sDen = linDen hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧ '
        '(∀ a : ℕ, a < 2 ^ width n L → a ≠ 5 → memVal t a = memVal st a)',
    "supPrefix_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) '
        '(hReadW : rb + n * L + L < 2 ^ width n L) {i ok : ℕ} '
        '(inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) (hi : i < L) : '
        '∃ t, Runs ((supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq '
        '(AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq '
        '(block AssemblyP1.Noisy5BLGuardRAM14.dCode)))).seq supSuffix) st t '
        '(24 * L * L + 4 * L + n * (56 * L + 22) + '
        '10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) / '
        'countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153) ∧ '
        'regVal t sP = i + 1 ∧ '
        'memVal t 5 = ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧ '
        'regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧ '
        'regVal t sT = linT hn hL0 u g (nodeWindow hL0 g ⟨i, hi⟩) ∧ '
        'regVal t sDen = linDen hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧ '
        '(∀ a : ℕ, a < 2 ^ width n L → a ≠ 5 → memVal t a = memVal st a)',
    "memVal_congr":
        '{w : ℕ} {s t : State w} {a : ℕ} (h : t.mem = s.mem) : memVal t a = memVal s a',
}

# Exact resolved indices of the new register aliases of Noisy5BLGuardRAM16.
EXPECTED_REGS = {"sBOne": 4, "sDenB2": 26}

EXPECTED_PROGRAMS = {
    "tauPrep": [("imm", "sBOne", 1), ("imm", "rA18", 1), ("load", "sU", "rA18")],
    "denPrep": [("imm", "rA18", 2), ("load", "sDenB2", "rA18")],
    "accBlock": [("imm", "rA18", 5), ("load", "rA8", "rA18"),
                 ("bin", "mul", "rA8", "rA8", "sBit"), ("store", "rA18", "rA8")],
    "incBlock": [("imm", "rA18", 1), ("bin", "add", "sP", "sP", "rA18")],
}

EXPECTED_LENGTHS = {"tauPrep_length": ("tauPrep", 3), "denPrep_length": ("denPrep", 2),
                    "accBlock_length": ("accBlock", 4), "incBlock_length": ("incBlock", 2)}

EXPECTED_CODES = {
    "bStage": "Code.seq (Code.prim (Instr.mov sBCnt sC)) "
              "AssemblyP1.Noisy5BLGuardRAM12.bsmallCode",
    "tauStage": "(block tauPrep).seq (block AssemblyP1.Noisy5BLGuardRAM12.tauNumPrep)",
    "denStage": "(block denPrep).seq (block AssemblyP1.Noisy5BLGuardRAM12.linDenPrep)",
    "cmpStage": "Code.seq (Code.prim (Instr.bin .mul sN sL sN)) "
                "(Code.seq (Code.prim (Instr.mov sCmpD sD)) "
                "(block AssemblyP1.Noisy5BLGuardRAM7.bndCmp))",
    "accStage": "block accBlock",
    "incStage": "block incBlock",
    "supSuffix": "bStage.seq (tauStage.seq (denStage.seq (cmpStage.seq "
                 "(accStage.seq incStage))))",
}

REGISTERED = [
    "tauPrep_spec",
    "denPrep_spec",
    "accBlock_spec",
    "incBlock_spec",
    "bStage_runs",
    "supSuffix_runs",
    "supPrefix_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src16: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src16),
              f"forbidden token {token!r} in the module")

    tables = {m: parse_registers(read(p)) for m, p in MODULES.items()}
    tables[16] = parse_registers(src16)
    regs = {name: resolve_reg(tables, 16, name) for name in tables[16]}
    check(set(regs) == set(EXPECTED_REGS),
          f"register alias set changed: {sorted(set(regs) ^ set(EXPECTED_REGS))}")
    for name, val in EXPECTED_REGS.items():
        check(regs[name] == val, f"register alias {name} = {regs[name]}, expected {val}")

    for name, expected in EXPECTED_PROGRAMS.items():
        got = parse_instr_list(src16, name)
        check(got == expected, f"{name} changed: {got}")

    for lemma, (name, length) in EXPECTED_LENGTHS.items():
        m = re.search(r"^theorem\s+" + re.escape(lemma) + r"\s*:\s*" + re.escape(name) +
                      r"\.length\s*=\s*(\d+)", src16, re.M)
        check(m is not None and int(m.group(1)) == length, f"{lemma} changed")

    for name, expected in EXPECTED_CODES.items():
        got = parse_code_def(src16, name)
        check(got == expected, f"code definition {name} changed:\n  got {got}")

    for name, sig in EXPECTED.items():
        got = theorem_signature(src16, name)
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    # the two cost identities of the composition, over the whole range
    for C in range(1, 1025):
        check(1 + (10 * C + 21) + (1 + 19 + (1 + 11 + (1 + 19 + (1 + 9 + 5)))) == 10 * C + 89,
              f"suffix cost identity fails at C={C}")
    for L in range(2, 18):
        for n in range(1, 65):
            for C in range(1, 65):
                q24 = 24 * L * L + 4 * L + n * (56 * L + 22) + 63
                check(1 + q24 + (10 * C + 89) ==
                      24 * L * L + 4 * L + n * (56 * L + 22) + 10 * C + 153,
                      f"prefix cost identity fails at L={L}, n={n}, C={C}")

    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM16\.(\w+)$", src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")


def verify() -> None:
    text16 = MODULES[16].read_text(encoding="utf-8")
    verify_text(strip_comments(text16), strip_comments(MAIN.read_text(encoding="utf-8")))


def mutations() -> int:
    src16 = read(MODULES[16])
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, src=None):
        cases.append((name, old, new, src))

    case("immediate", ".imm rA18 5,", ".imm rA18 4,")
    case("opcode", ".load sU rA18]", ".mov sU rA18]")
    case("operand", ".load sU rA18]", ".load sU rA8]")
    case("dropped instruction", ".imm rA18 1, .bin .add sP sP rA18]",
         ".bin .add sP sP rA18]")
    case("length", "tauPrep.length = 3", "tauPrep.length = 4")
    case("register sBOne", "abbrev sBOne : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOne",
         "abbrev sBOne : Reg := AssemblyP1.Noisy5BLGuardRAM4.rTwo")
    case("register sDenB2", "abbrev sDenB2 : Reg := AssemblyP1.Noisy5BLGuardRAM12.tB2",
         "abbrev sDenB2 : Reg := AssemblyP1.Noisy5BLGuardRAM12.tTmp")
    case("code bStage mov", "Code.seq (Code.prim (Instr.mov sBCnt sC))",
         "Code.seq (Code.prim (Instr.mov sBCnt sBCnt))")
    case("code tauStage block", "AssemblyP1.Noisy5BLGuardRAM12.tauNumPrep",
         "AssemblyP1.Noisy5BLGuardRAM12.linDenPrep")
    case("code supSuffix order", "accStage.seq incStage", "incStage.seq accStage")
    case("statement memVal_congr", "memVal t a = memVal s a", "memVal t a = memVal s (a + 1)")
    case("statement bStage cost",
         "K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 21",
         "K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 20")
    case("statement bStage guard", "(hcL : c ≤ L)", "(hcL : c < L)")
    case("statement suffix cost",
         "countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 89",
         "countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 90")
    case("statement suffix bit",
         "regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0)",
         "regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 0 else 1)")
    case("statement prefix cost",
         "+ 153", "+ 154")
    case("statement prefix address",
         "a ≠ 5 → memVal t a = memVal st a", "a ≠ 6 → memVal t a = memVal st a")
    case("statement acc block",
         "memVal (execBlock accBlock s) 5 = ok * bit",
         "memVal (execBlock accBlock s) 5 = ok + bit")
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM16.bStage_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM16.supSuffix_runs",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM16.supSuffix_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM16.bStage_runs", src_main)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM16.incBlock_spec\n", "", src_main)
    case("forbidden token",
         "theorem incBlock_spec", "axiom incBlock_spec")
    rejected = 0
    for name, old, new, src in cases:
        base = src16 if src is None else src
        check(old in base, f"mutation {name!r} does not apply")
        mutated = base.replace(old, new, 1)
        if src is None:
            args = (mutated, src_main)
        else:
            args = (src16, mutated)
        try:
            verify_text(*args)
        except Fail:
            rejected += 1
        else:
            raise Fail(f"mutation {name!r} was not rejected")
    check(rejected == len(cases), "not all mutations were rejected")
    return rejected


def main() -> int:
    try:
        verify()
        n = mutations()
    except Fail as exc:
        print(f"FAIL: {exc}")
        return 1
    print(f"OK ({CHECKS} checks, {n} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
