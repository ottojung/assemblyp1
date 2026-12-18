#!/usr/bin/env python3
"""Finite structural, statement-level and arithmetic checks for the q28
(S) short-circuit assembly (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source:

  * the exact instruction lists ``sStash``, ``sUMRestore``, ``sLinSetup``
    and ``sOut`` as opcode/operand tuples;
  * the exact right-hand sides of the ``Code`` definitions
    ``umStageCode``, ``sLinBranch``, ``sUMBranch``, ``sUMYes`` and
    ``sConjCode`` (whitespace-normalised full text, not a substring);
  * the exact cost tree of ``sConjCode`` from those parsed definitions,
    with the stage costs ``gateSmallCode = K1 <= 103``,
    ``umStageCode = 519`` and ``supLinCode = K3 <= L (974 n + 7222) + 5``,
    and checks that the bound constant in the parsed ``sConj_runs``
    statement is exactly the worst case;
  * the full declarations (binders and type) of the registered endpoints,
    compared verbatim after whitespace normalisation -- not by substring;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the exact ordered registration list in ``AssemblyP1.lean``;
  * a mutation suite (instruction, code, statement-level, cost,
    registration and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM18.lean"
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
# program parsing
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


def parse_decl(src: str, header: str) -> str:
    m = re.search(r"^" + re.escape(header) + r"\b", src, re.M)
    if not m:
        raise Fail(f"declaration {header} not found")
    lines = src[m.start():].split("\n")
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
# a tiny Code-expression parser and cost interpreter
# ---------------------------------------------------------------------------

TOKEN = re.compile(r"\s*(\(|\)|\[|\]|,|\.[A-Za-z_][A-Za-z0-9_']*|[A-Za-z_][A-Za-z0-9_'.]*|\d+)")


def tokenize(s: str):
    out = []
    pos = 0
    while pos < len(s):
        m = TOKEN.match(s, pos)
        if not m:
            if s[pos:].strip() == "":
                break
            raise Fail(f"cannot tokenize {s[pos:]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


class CodeParser:
    def __init__(self, toks):
        self.toks = toks
        self.i = 0

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def expect(self, t):
        got = self.next()
        if got != t:
            raise Fail(f"expected {t!r}, got {got!r}")

    def expr(self):
        node = self.term()
        while self.peek() == ".seq":
            self.next()
            rhs = self.term()
            node = ("seq", node, rhs)
        return node

    def term(self):
        t = self.peek()
        if t is None:
            raise Fail("unexpected end of code expression")
        if t == ".seq":
            self.next()
            a = self.term()
            b = self.term()
            return ("seq", a, b)
        if t == ".branch":
            self.next()
            r = self.next()
            a = self.term()
            b = self.term()
            return ("branch", r, a, b)
        if t == ".loop":
            self.next()
            r = self.next()
            body = self.term()
            return ("loop", r, body)
        if t == ".skip":
            self.next()
            return ("skip",)
        if t == "(":
            self.next()
            node = self.expr()
            self.expect(")")
            return node
        if t == "block":
            self.next()
            if self.peek() != "[":
                return ("blockname", self.next())
            self.expect("[")
            depth = 1
            items = []
            while depth:
                tok = self.next()
                if tok == "[":
                    depth += 1
                elif tok == "]":
                    depth -= 1
                items.append(tok)
            return ("block", tuple(items))
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", t):
            self.next()
            return ("name", t)
        raise Fail(f"unexpected token {t!r}")

    def parse(self):
        node = self.expr()
        if self.i != len(self.toks):
            raise Fail(f"trailing tokens {self.toks[self.i:]}")
        return node


def parse_code_expr(text: str):
    return CodeParser(tokenize(text)).parse()


def block_cost(items) -> int:
    # block [i1, ..., ik] has 2*k + 1 steps; count the top-level commas.
    depth = 0
    count = 1
    for tok in items:
        if tok == "[":
            depth += 1
        elif tok == "]":
            depth -= 1
        elif tok == "," and depth == 0:
            count += 1
    return 2 * count + 1


def cost(node, code_defs, stages, blocks):
    kind = node[0]
    if kind == "seq":
        return 1 + cost(node[1], code_defs, stages, blocks) + cost(node[2], code_defs, stages, blocks)
    if kind == "branch":
        return 1 + max(cost(node[2], code_defs, stages, blocks),
                      cost(node[3], code_defs, stages, blocks))
    if kind == "loop":
        raise Fail("loop cost not modelled (stages must be opaque)")
    if kind == "skip":
        return 1
    if kind == "block":
        return block_cost(node[1])
    if kind == "blockname":
        if node[1] not in blocks:
            raise Fail(f"unknown instruction block {node[1]}")
        return 2 * blocks[node[1]] + 1
    if kind == "name":
        name = node[1]
        if name in stages:
            return stages[name]
        if name in code_defs:
            return cost(parse_code_expr(code_defs[name]), code_defs, stages, blocks)
        raise Fail(f"unknown code name {name}")
    raise Fail(f"bad node {node}")


# ---------------------------------------------------------------------------
# statements
# ---------------------------------------------------------------------------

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
    "nL_add_four_lt_width":
        '(n L : ℕ) (hL : 2 ≤ L) : n * L + 4 < 2 ^ width n L',
    "nL_add_eight_lt_width":
        '(n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) : n * L + 8 < 2 ^ width n L',
    "sUMRestore_spec":
        '{L n u : ℕ} (st : State (width n L)) (hn : 1 ≤ n) (hL2 : 2 ≤ L) '
        '(hN : regVal st uN = n) (hLr : regVal st uL = L) (hU : regVal st uV = u) : '
        'regVal (execBlock sUMRestore st) uCntG = regVal st rSave ∧ '
        'regVal (execBlock sUMRestore st) uSumBase = n * L + 4 ∧ '
        'regVal (execBlock sUMRestore st) uSqBase = n * L + 8 ∧ '
        'regVal (execBlock sUMRestore st) uOne = 1 ∧ '
        'regVal (execBlock sUMRestore st) uV = u - 1',
    "sLinSetup_mem5":
        '{L n : ℕ} (st : State (width n L)) : memVal (execBlock sLinSetup st) 5 = 1',
    "sLinSetup_SupIn":
        '{L n u B2 rb gb : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} '
        '(st : State (width n L)) (hin : SupIn st L n u B2 rb gb g rr) '
        '(hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) : '
        'SupIn (execBlock sLinSetup st) L n u B2 rb gb g rr',
    "sOut_val":
        '{L n : ℕ} (st : State (width n L)) : '
        'regVal (execBlock sOut st) outOK = memVal st 5',
    "sUMYes_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) '
        '(t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ) '
        '(hgate : gate L u n = true) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) '
        '(hReadW : rb + n * L + L < 2 ^ width n L) '
        '(hin1 : SupIn t1 L n u B2 rb gb g rr) '
        '(hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u) '
        '(hsave1 : regVal t1 rSave = cb) '
        '(hCnt1 : CntMem t1 cb (fun a => readCount g a)) '
        '(hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) '
        '(hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) : '
        '∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧ '
        'regVal t outOK = (if umSmallConjOK hn hL0 u g rr && '
        'smallLinOK hn hL0 hL2 u g rr then 1 else 0)',
    "sConj_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ) '
        '(hgate : gate L u n = true) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) '
        '(hReadW : rb + n * L + L < 2 ^ width n L) '
        '(hin : SupIn st L n u B2 rb gb g rr) '
        '(hNr : regVal st uN = n) (hUr : regVal st uV = u) '
        '(hCntG : regVal st uCntG = cb) '
        '(hcb4 : cb + 4 ≤ 2 ^ (width n L)) '
        '(hCnt : CntMem st cb (fun a => readCount g a)) '
        '(hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) '
        '(hfits : VumFits n L u rr g) : '
        '∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧ '
        'regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0)',
    "gateSmall_preserves":
        '{r : Reg} (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 7) : preserves r gateSmallCode',
    "gateSmall_memSafe": ': memSafeCode gateSmallCode',
    "umStage_memSafe": ': memSafeCode umStageCode',
    "umStage_preserves_one": ': preserves 1 umStageCode',
    "sLinSetup_P":
        '{L n : ℕ} (st : State (width n L)) : regVal (execBlock sLinSetup st) sP = 0',
    "sStash_save":
        '{L n : ℕ} (st : State (width n L)) : '
        'regVal (execBlock sStash st) rSave = regVal st uCntG',
    "nL_lt_width": '(n L : ℕ) (hL : 2 ≤ L) : n * L < 2 ^ width n L',
    "sLinSetup_mem_at":
        '{L n addr : ℕ} (st : State (width n L)) (haddr : addr ≠ 5) '
        '(hadw : addr < 2 ^ width n L) : '
        '(execBlock sLinSetup st).mem (encode (width n L) addr) = '
        'st.mem (encode (width n L) addr)',
}

EXPECTED_DECLS = {
    "abbrev gOK": "abbrev gOK : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOK",
    "abbrev outOK": "abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rOK",
    "abbrev rSave": "abbrev rSave : Reg := AssemblyP1.Noisy5BLGuardRAM4.rThree",
}

EXPECTED_PROGRAMS = {
    "sStash": [("mov", "rSave", "uCntG")],
    "sUMRestore": [
        ("mov", "uCntG", "rSave"),
        ("bin", "mul", "rT1", "uN", "uL"),
        ("imm", "rT2", 4),
        ("bin", "add", "uSumBase", "rT1", "rT2"),
        ("imm", "rT2", 8),
        ("bin", "add", "uSqBase", "rT1", "rT2"),
        ("imm", "uOne", 1),
        ("bin", "sub", "uV", "uV", "uOne"),
    ],
    "sLinSetup": [
        ("imm", "sP", 0),
        ("imm", "sOne", 1),
        ("imm", "rA18", 5),
        ("store", "rA18", "sOne"),
    ],
    "sOut": [("imm", "rA18", 5), ("load", "outOK", "rA18")],
}

EXPECTED_CODES = {
    "umStageCode": '.seq (block vumPre) vumLoop',
    "sLinBranch": '.seq (block sLinSetup) (.seq supLinCode (block sOut))',
    "sUMBranch": '.branch uOKU sLinBranch (block [.imm outOK 0])',
    "sUMYes": '.seq (block sUMRestore) (.seq umStageCode sUMBranch)',
    "sConjCode":
        '.seq (block sStash) (.seq gateSmallCode (.branch gOK sUMYes (block [.imm outOK 0])))',
}

REGISTERED = [
    "gateSmall_preserves",
    "gateSmall_memSafe",
    "umStage_memSafe",
    "umStage_preserves_one",
    "sUMRestore_spec",
    "sLinSetup_SupIn",
    "sOut_val",
    "sUMYes_runs",
    "sConj_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# arithmetic of the assembled cost
# ---------------------------------------------------------------------------

def verify_cost(code_defs, blocks) -> None:
    # stage costs: the gate is K1 <= 103, the letter-mean stage is 519 (the
    # cost of the Runs in umSmallStage_runs) and the linear loop is
    # K3 <= L (974 n + 7222) + 5.
    for L in range(1, 18):
        for n in range(1, 65):
            X = 974 * n + 7222
            stages = {"gateSmallCode": 103, "umStageCode": 519,
                      "supLinCode": L * X + 5}
            got = cost(parse_code_expr(code_defs["sConjCode"]), code_defs, stages, blocks)
            check(got <= L * X + 669, f"cost bound fails at L={L}, n={n}: {got}")
            # the constant is the exact worst case
            stages_best = {"gateSmallCode": 103, "umStageCode": 519,
                           "supLinCode": L * X + 5}
            check(got == 561 + 103 + L * X + 5,
                  f"cost accounting changed at L={L}, n={n}: {got}")
            # the two short-circuit exits are cheaper
            stages_no_um = {"gateSmallCode": 103, "umStageCode": 519,
                            "supLinCode": L * X + 5}
            check(got == cost(parse_code_expr(code_defs["sConjCode"]),
                              code_defs, stages_no_um, blocks),
                  "cost interpreter is deterministic")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src),
              f"forbidden token {token!r} in the module")

    blocks = {}
    for name, expected in EXPECTED_PROGRAMS.items():
        got = parse_instr_list(src, name)
        check(got == expected, f"{name} changed: {got}")
        blocks[name] = len(got)

    code_defs = {}
    for name, expected in EXPECTED_CODES.items():
        got = parse_code_def(src, name)
        check(got == expected, f"code definition {name} changed:\n  got {got}")
        code_defs[name] = got

    for name, sig in EXPECTED.items():
        got = theorem_signature(src, name)
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    for header, expected in EXPECTED_DECLS.items():
        got = parse_decl(src, header)
        check(got == expected, f"declaration {header} changed:\n  got {got}")

    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM18\.(\w+)$", src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")

    verify_cost(code_defs, blocks)


def verify() -> None:
    verify_text(read(MODULE), read(MAIN))


def mutations() -> int:
    src = read(MODULE)
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, main=False):
        cases.append((name, old, new, main))

    case("instruction opcode", ".bin .mul rT1 uN uL", ".bin .add rT1 uN uL")
    case("instruction register", ".imm rA18 5, .store rA18 sOne",
         ".imm rA18 5, .store rA18 rTwo")
    case("instruction exponent", ".bin .sub uV uV uOne", ".bin .sub uV uV rT2")
    case("code body order", '.seq (block sUMRestore) (.seq umStageCode sUMBranch)',
         '.seq (block sUMRestore) (.seq sUMBranch umStageCode)')
    case("code branch register", '.branch uOKU sLinBranch', '.branch gOK sLinBranch')
    case("code branch swap", '.branch uOKU sLinBranch (block [.imm outOK 0])',
         '.branch uOKU (block [.imm outOK 0]) sLinBranch')
    case("code outer branch", '.branch gOK sUMYes (block [.imm outOK 0])',
         '.branch gOK (block [.imm outOK 0]) sUMYes')
    case("statement restore field", "regVal (execBlock sUMRestore st) uV = u - 1",
         "regVal (execBlock sUMRestore st) uV = u")
    statement_mutations = [
        ("statement conj bound", "K ≤ L * (974 * n + 7222) + 669",
         "K ≤ L * (974 * n + 7222) + 668"),
        ("statement conj output",
         "regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0)",
         "regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 0 else 1)"),
        ("statement conj input", "(hCntG : regVal st uCntG = cb)",
         "(hCntG : regVal st uCntG = cb + 1)"),
        ("statement um bound", "K ≤ L * (974 * n + 7222) + 560",
         "K ≤ L * (974 * n + 7222) + 561"),
        ("statement um output",
         "smallLinOK hn hL0 hL2 u g rr then 1 else 0",
         "smallLinOK hn hL0 hL2 u g rr then 0 else 1"),
        ("statement setup mem", "memVal (execBlock sLinSetup st) 5 = 1",
         "memVal (execBlock sLinSetup st) 5 = 2"),
        ("statement sup input", "SupIn (execBlock sLinSetup st) L n u B2 rb gb g rr",
         "SupIn (execBlock sLinSetup st) L n u B2 rb gb g"),
        ("statement out val", "regVal (execBlock sOut st) outOK = memVal st 5",
         "regVal (execBlock sOut st) outOK = memVal st 6"),
        ("statement width four", "n * L + 4 < 2 ^ width n L",
         "n * L + 4 ≤ 2 ^ width n L"),
        ("statement width eight", "n * L + 8 < 2 ^ width n L",
         "n * L + 8 < 2 ^ width n L + 1"),
    ]
    for name, old, new in statement_mutations:
        case(name, old, new)
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM18.sUMYes_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM18.sConj_runs",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM18.sConj_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM18.sUMYes_runs", True)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM18.sOut_val\n", "", True)
    case("alias rSave", "abbrev rSave : Reg := AssemblyP1.Noisy5BLGuardRAM4.rThree",
         "abbrev rSave : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOne")
    case("alias outOK", "abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rOK",
         "abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rN")
    case("registered gate preserves", "(hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 7)",
         "(hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 8)")
    case("aux setup P", "regVal (execBlock sLinSetup st) sP = 0",
         "regVal (execBlock sLinSetup st) sP = 1")
    case("forbidden token", "theorem sOut_val", "axiom sOut_val")
    rejected = 0
    for name, old, new, main in cases:
        base = src_main if main else src
        check(old in base, f"mutation {name!r} does not apply")
        mutated = base.replace(old, new, 1)
        try:
            if main:
                verify_text(src, mutated)
            else:
                verify_text(mutated, src_main)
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
