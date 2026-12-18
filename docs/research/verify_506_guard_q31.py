#!/usr/bin/env python3
"""Finite structural, statement-level and arithmetic checks for the q31
L-conditional guard fragment (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source:

  * the exact instruction lists ``bumpU`` and ``testL17``;
  * the exact right-hand sides of the ``Code`` definitions
    ``sBranchCode`` and ``lGuardCode`` (full normalised text, not a
    substring);
  * the exact cost tree of ``sBranchCode`` and ``lGuardCode`` from those
    parsed definitions, with the stage bounds
    ``sConjCode <= L (974 n + 7222) + 669`` and
    ``bndGuardCode <= 7000 (nL + 1)``, checking ``400000 (nL+1)`` for
    ``1 <= n <= 32`` and ``2 <= L <= 64`` and the two branch-specific
    bounds;
  * the full declarations (binders and type) of the seven registered
    endpoints and the two obstruction lemmas ``exists_bndBase`` and
    ``GuardIn20.not_of_SB_lt``, compared verbatim after whitespace
    normalisation -- not by substring;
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
MODULE22 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM22.lean"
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

def parse_instr_def(src: str, name: str) -> str:
    m = re.search(r"^def\s+" + re.escape(name) + r"\s*:\s*List Instr\s*:=\s*\[",
                  src, re.M)
    if not m:
        raise Fail(f"instruction definition {name} not found")
    start = m.end() - 1
    depth = 0
    j = start
    while j < len(src):
        if src[j] == "[":
            depth += 1
        elif src[j] == "]":
            depth -= 1
            if depth == 0:
                j += 1
                break
        j += 1
    if depth:
        raise Fail(f"unterminated instruction list {name}")
    return norm(src[start:j])


def instr_count(text: str) -> int:
    depth = 0
    count = 1
    for ch in text[1:-1]:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            count += 1
    return count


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
    raw, out, pos = [], [], 0
    while pos < len(s):
        m = TOKEN.match(s, pos)
        if not m:
            if s[pos:].strip() == "":
                break
            raise Fail(f"cannot tokenize {s[pos:]!r}")
        raw.append(m.group(1))
        pos = m.end()
    for t in raw:
        for kw in (".seq", ".branch", ".loop", ".skip"):
            if t.endswith(kw) and t != kw:
                out.append(t[:-len(kw)])
                out.append(kw)
                break
        else:
            out.append(t)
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


def cost(node, code_defs, stages, blocks, memo=None):
    if memo is None:
        memo = {}
    kind = node[0]
    if kind == "seq":
        return 1 + cost(node[1], code_defs, stages, blocks, memo) + \
            cost(node[2], code_defs, stages, blocks, memo)
    if kind == "branch":
        return 1 + max(cost(node[2], code_defs, stages, blocks, memo),
                      cost(node[3], code_defs, stages, blocks, memo))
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
        name = node[1].split(".")[-1]
        if name in stages:
            return stages[name]
        if name in code_defs:
            if name in memo:
                return memo[name]
            memo[name] = cost(parse_code_expr(code_defs[name]), code_defs, stages, blocks, memo)
            return memo[name]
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


EXPECTED_INSTRS = {
    "bumpU":
        "[.imm rSetA 1, .load rSetV rSetA, .imm rSetB 34, "
        ".bin .add rSetV rSetV rSetB, .store rSetA rSetV, .mov 2 rSetV, "
        ".imm rSetB (SB + 0), .load 17 rSetB]",
    "testL17": "[.imm rLt 18, .bin .lt rLt 1 rLt]",
}

EXPECTED_CODES = {
    "sBranchCode": "(block bumpU).seq sConjCode",
    "lGuardCode": "(block testL17).seq (.branch rLt sBranchCode bndGuardCode)",
}

EXPECTED = {
    "bumpU_runs":
        '{L n : ℕ} (st : State (width n L)) : '
        'Runs (block bumpU) st (execBlock bumpU st) 17',
    "bumpU_spec":
        '{L n u cb : ℕ} (st : State (width n L)) '
        '(hU : memVal st 1 = u) (hUw : u + 34 < 2 ^ width n L) '
        '(hCb : memVal st (SB + 0) = cb) (hCbW : cb < 2 ^ width n L) : '
        'memVal (execBlock bumpU st) 1 = u + 34 ∧ '
        'regVal (execBlock bumpU st) 2 = u + 34 ∧ '
        'regVal (execBlock bumpU st) 17 = cb ∧ '
        'regVal (execBlock bumpU st) 1 = regVal st 1 ∧ '
        'regVal (execBlock bumpU st) 0 = regVal st 0 ∧ '
        '(∀ β, β < 2 ^ width n L → β ≠ 1 → '
        'memVal (execBlock bumpU st) β = memVal st β)',
    "testL17_val":
        '{L n : ℕ} (st : State (width n L)) : '
        'regVal (execBlock testL17 st) rLt = '
        '(if regVal st 1 < 18 then 1 else 0)',
    "sBranch_runs":
        '{L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L) '
        '(hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17) '
        '(hgate34 : gate L (u + 34) n = true) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) '
        '(hin : SupIn st L n u B2 rb gb g rr) '
        '(hNr : regVal st 0 = n) '
        '(hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) '
        '(hCb1 : 1 < cb) '
        '(hCnt : CntMem st cb (fun a => readCount g a)) '
        '(hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) '
        '(hAccW : n * L + 12 < 2 ^ width n L) '
        '(hUw : u + 34 < 2 ^ width n L) : '
        '∃ t K, Runs sBranchCode st t K ∧ K ≤ 200000 * (n * L + 1) ∧ '
        'regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)',
    "GuardIn20.of_mem_eq":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} '
        '{st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L} '
        '(hin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) '
        '(hmem : t.mem = st.mem) (hN : regVal t 0 = n) (hL : regVal t 1 = L) : '
        'GuardIn20 t L n u B2 rb gb cb gBase qbase bndBase g rr',
    "SupIn.of_mem_eq":
        '{L n u B2 rb gb : ℕ} {st t : State (width n L)} '
        '{g : DNARead L} {rr : Fin n → DNARead L} '
        '(hin : SupIn st L n u B2 rb gb g rr) (hmem : t.mem = st.mem) '
        '(hL : regVal t 1 = regVal st 1) : '
        'SupIn t L n u B2 rb gb g rr',
    "lGuard_runs":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} '
        '(hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) '
        '(hgate : gate L u n = true) (hgate34 : gate L (u + 34) n = true) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) '
        '(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) '
        '(hsup : SupIn st L n u B2 rb gb g rr) '
        '(hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) : '
        '∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧ '
        'regVal t outOK = (if L ≤ 17 then '
        '(if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) '
        'else (if allOK L n u hn hL0 g rr then 1 else 0))',
    "exists_bndBase":
        '{L : ℕ} (h : 2 * GB L + 17 ≤ SB) : '
        '∃ bndBase : ℕ, 17 ≤ bndBase ∧ bndBase + 2 * GB L ≤ SB',
    "GuardIn20.not_of_SB_lt":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(h : SB < 2 * GB L + 17) : '
        '¬ GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr',
}

REGISTERED = [
    "bumpU_runs",
    "bumpU_spec",
    "testL17_val",
    "sBranch_runs",
    "GuardIn20.of_mem_eq",
    "SupIn.of_mem_eq",
    "lGuard_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# arithmetic of the assembled cost
# ---------------------------------------------------------------------------

def verify_cost(code_defs, blocks) -> None:
    for L in range(2, 65):
        for n in range(1, 33):
            nL = n * L
            stages = {
                "sConjCode": L * (974 * n + 7222) + 669,
                "bndGuardCode": 7000 * (nL + 1),
            }

            def c(name):
                return cost(parse_code_expr(code_defs[name]), code_defs, stages, blocks)

            check(c("sBranchCode") <= 200000 * (nL + 1),
                  f"sBranch bound fails at n={n}, L={L}: {c('sBranchCode')}")
            check(c("lGuardCode") <= 400000 * (nL + 1),
                  f"lGuard bound fails at n={n}, L={L}: {c('lGuardCode')}")
            if L <= 17:
                check(1 + 5 + c("sBranchCode") <= 400000 * (nL + 1),
                      f"small branch bound fails at n={n}, L={L}")
            else:
                check(1 + 5 + stages["bndGuardCode"] <= 400000 * (nL + 1),
                      f"big branch bound fails at n={n}, L={L}")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src22: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src22),
              f"forbidden token {token!r} in module 22")

    blocks = {}
    for name, expected in EXPECTED_INSTRS.items():
        got = parse_instr_def(src22, name)
        check(got == expected, f"instruction definition {name} changed: {got}")
        blocks[name] = instr_count(expected)

    code_defs = {}
    for name, expected in EXPECTED_CODES.items():
        got = parse_code_def(src22, name)
        check(got == expected, f"code definition {name} changed:\n  got {got}")
        code_defs[name] = got

    for name, sig in EXPECTED.items():
        got = theorem_signature(src22, name)
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM22\.(\w+(?:\.\w+)?)$", src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")

    verify_cost(code_defs, blocks)


def verify() -> None:
    verify_text(read(MODULE22), read(MAIN))


def apply_mutation(base: str, old: str, new: str):
    """Apply a mutation, tolerating whitespace reflow of the source.

    The declaration checks normalise whitespace, so a reformatted (but
    semantically identical) source must not make the mutation suite report
    'does not apply'; fall back to a whitespace-insensitive match.
    """
    if old in base:
        return base.replace(old, new, 1)
    pattern = re.compile(r"\s+".join(re.escape(part) for part in old.split()))
    m = pattern.search(base)
    if not m:
        return None
    return base[:m.start()] + new + base[m.end():]


def mutations() -> int:
    src22 = read(MODULE22)
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, main=False):
        cases.append((name, old, new, main))

    case("bump constant", ".imm rSetB 34,", ".imm rSetB 35,")
    case("bump store address", ".store rSetA rSetV,", ".store rSetV rSetV,")
    case("bump exponent register", ".mov 2 rSetV,", ".mov 3 rSetV,")
    case("bump count base", ".load 17 rSetB]", ".load 16 rSetB]")
    case("bump address cell", ".imm rSetA 1,", ".imm rSetA 2,")
    case("test constant", "def testL17 : List Instr := [.imm rLt 18, .bin .lt rLt 1 rLt]",
         "def testL17 : List Instr := [.imm rLt 19, .bin .lt rLt 1 rLt]")
    case("test opcode", "def testL17 : List Instr := [.imm rLt 18, .bin .lt rLt 1 rLt]",
         "def testL17 : List Instr := [.imm rLt 18, .bin .eq rLt 1 rLt]")
    case("test register", "def testL17 : List Instr := [.imm rLt 18, .bin .lt rLt 1 rLt]",
         "def testL17 : List Instr := [.imm rLt 18, .bin .lt rLt 2 rLt]")
    case("branch order", "def sBranchCode : Code := (block bumpU).seq sConjCode",
         "def sBranchCode : Code := sConjCode.seq (block bumpU)")
    case("guard branch register",
         "def lGuardCode : Code := (block testL17).seq (.branch rLt sBranchCode bndGuardCode)",
         "def lGuardCode : Code := (block testL17).seq (.branch 1 sBranchCode bndGuardCode)")
    case("guard branch order",
         "def lGuardCode : Code := (block testL17).seq (.branch rLt sBranchCode bndGuardCode)",
         "def lGuardCode : Code := (block testL17).seq (.branch rLt bndGuardCode sBranchCode)")
    case("guard test order",
         "def lGuardCode : Code := (block testL17).seq (.branch rLt sBranchCode bndGuardCode)",
         "def lGuardCode : Code := (.branch rLt sBranchCode bndGuardCode).seq (block testL17)")
    for name, old, new in [
        ("statement lGuard bound", "K ≤ 400000 * (n * L + 1)",
         "K ≤ 399999 * (n * L + 1)"),
        ("statement lGuard output flip",
         "regVal t outOK = (if L ≤ 17 then",
         "regVal t outOK = (if ¬ L ≤ 17 then"),
        ("statement lGuard small exponent", "(u + 34) n g rr then 1 else 0)",
         "(u + 35) n g rr then 1 else 0)"),
        ("statement lGuard gate",
         "(hgate : gate L u n = true) (hgate34 : gate L (u + 34) n = true)",
         "(hgate : gate L u n = true) (hgate34 : gate L u n = true)"),
        ("statement sBranch gate34",
         "(hgate34 : gate L (u + 34) n = true)",
         "(hgate34 : gate L u n = true)"),
        ("statement sBranch bound", "K ≤ 200000 * (n * L + 1)",
         "K ≤ 199999 * (n * L + 1)"),
        ("statement sBranch output", "SconjSmall hL0 hL2 (u + 34) n g rr",
         "SconjSmall hL0 hL2 u n g rr"),
        ("statement bump cell", "memVal (execBlock bumpU st) 1 = u + 34",
         "memVal (execBlock bumpU st) 1 = u + 35"),
        ("statement bump register", "regVal (execBlock bumpU st) 2 = u + 34",
         "regVal (execBlock bumpU st) 3 = u + 34"),
        ("statement bump frame", "memVal (execBlock bumpU st) β = memVal st β",
         "memVal (execBlock bumpU st) (β + 1) = memVal st β"),
        ("statement test value", "(if regVal st 1 < 18 then 1 else 0)",
         "(if regVal st 1 < 19 then 1 else 0)"),
        ("statement GuardIn20 transfer", "(hL : regVal t 1 = L) :",
         "(hL : regVal t 1 = L + 1) :"),
        ("statement SupIn transfer", "(hL : regVal t 1 = regVal st 1) :",
         "(hL : regVal t 2 = regVal st 1) :"),
    ]:
        case(name, old, new)
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM22.bumpU_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM22.bumpU_spec",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM22.bumpU_spec\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM22.bumpU_runs", main=True)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM22.lGuard_runs\n", "", main=True)
    case("forbidden token", "theorem testL17_val", "axiom testL17_val")
    case("obstruction table bound", "2 * GB L + 17 ≤ SB", "2 * GB L + 18 ≤ SB")
    case("obstruction contradiction",
         "¬ GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr",
         "GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr")
    case("obstruction hypothesis", "(h : SB < 2 * GB L + 17)",
         "(h : SB < 2 * GB L + 18)")

    rejected = 0
    for name, old, new, main in cases:
        base = src_main if main else src22
        mutated = apply_mutation(base, old, new)
        check(mutated is not None, f"mutation {name!r} does not apply")
        try:
            if main:
                verify_text(src22, mutated)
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
