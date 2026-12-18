#!/usr/bin/env python3
"""Finite structural, statement-level and arithmetic checks for the q30
(BND) chain (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source:

  * the exact pair lists ``bndLd`` and ``guardLd`` and the exact
    ``List Instr`` definitions ``bndSetup20`` and ``bndEqTest``;
  * the exact right-hand sides of the ``Code`` definitions ``tailCode`` and
    ``bndGuardCode`` (full normalised text, not a substring);
  * the exact cost tree of ``bndGuardCode`` from those parsed definitions,
    with the stage costs ``bndStage <= 2944 nL + 25`` and
    ``guardMidCode <= 4000 (nL + 1)``, checking the bound ``7000 (nL+1)``
    for ``1 <= n <= 32`` and ``2 <= L <= 17``;
  * the full declarations (binders and type) of the eleven registered
    endpoints (and of ``allOK_eq``), compared verbatim after whitespace
    normalisation -- not by substring;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in either module;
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
MODULE20 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM20.lean"
MODULE21 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM21.lean"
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

def parse_pair_list(src: str, name: str):
    m = re.search(r"def\s+" + re.escape(name) + r"\s*:\s*List \(Reg × ℕ\)\s*:=\s*\[", src)
    if not m:
        raise Fail(f"pair list {name} not found")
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
        raise Fail(f"unterminated pair list {name}")
    body = src[start:j - 1]
    entries, cur, depth = [], [], 0
    for ch in body:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            entries.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        entries.append("".join(cur))
    out = []
    for entry in entries:
        if not entry.strip():
            continue
        m = re.fullmatch(r"\s*\(\s*([^,()]+?)\s*,\s*([^,()]+?)\s*\)\s*", entry)
        if not m:
            raise Fail(f"bad pair {entry!r} in {name}")
        out.append((m.group(1), m.group(2)))
    return out


def parse_instr_alias(src: str, name: str) -> str:
    m = re.search(r"abbrev\s+" + re.escape(name) + r"\s*:\s*List Instr\s*:=\s*([^\n]+)", src)
    if not m:
        raise Fail(f"instruction alias {name} not found")
    return norm(m.group(1))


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
        return 1 + cost(node[1], code_defs, stages, blocks, memo) + cost(node[2], code_defs, stages, blocks, memo)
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



def parse_instr_def(src: str, name: str) -> str:
    m = re.search(r"^def\s+" + re.escape(name) + r"\s*:\s*List Instr\s*:=\s*([^\n]+)", src, re.M)
    if not m:
        raise Fail(f"instruction definition {name} not found")
    return norm(m.group(1))


EXPECTED = {
    "Runs.det":
        '{w : ℕ} {c : Code} {s t u : State w} {j k : ℕ} (h1 : Runs c s t j) '
        '(h2 : Runs c s u k) : t = u',
    "bndSetup20_spec":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (st : State (width n L)) '
        '(g : DNARead L) (rr : Fin n → DNARead L) '
        '(hin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) : '
        'BndRegs (execBlock bndSetup20 st) n L u bndBase rb gb ∧ '
        '(execBlock bndSetup20 st).mem = st.mem',
    "drvLoop_frame":
        '{w n L u base rb gb : ℕ} (st : State w) (g : DNARead L) '
        '(r : Fin n → DNARead L) (hL0 : 0 < L) '
        '(fits : DrvFits (w := w) n L u base rb gb hL0 g r) (i : ℕ) '
        '(inv : DrvInv st n L u base rb gb g r hL0 i) : '
        '∃ t K, Runs drvLoop st t K ∧ '
        'K = (42 * n + 28 * L + 66) * (GB L - i) + 1 ∧ '
        'DrvInv t n L u base rb gb g r hL0 (GB L) ∧ '
        '(∀ a : ℕ, a < 2 ^ w → '
        '(∀ j : Fin (GB L), a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) → '
        't.mem (encode w a) = st.mem (encode w a))',
    "bndStage_runs_frame":
        '{n L u base rb gb : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) '
        '(hn : 0 < n) (hL0 : 0 < L) (g : DNARead L) (r : Fin n → DNARead L) '
        '(st : State (width n L)) (hN : regVal st rN = n) (hLr : regVal st rL = L) '
        '(hOne : regVal st rOne = 1) (hZero : regVal st rZero = 0) '
        '(hC0 : regVal st rC0 = 3481 * L) (hL59 : regVal st rL59 = 59 * L) '
        '(hBase : regVal st rBase = base) (hRb : regVal st rRb = rb) '
        '(hGb : regVal st rGb = gb) '
        '(hAi : regVal st rAi = AssemblyP1.Noisy5BLGuardRAM7.bT L u) '
        '(hBi : regVal st rBi = AssemblyP1.Noisy5BLGuardRAM7.bDen n L) '
        '(hTwo : regVal st rTwo = u) (hS0 : regVal st rS = 0) '
        '(hOut0 : regVal st rOut = base) (hRem0 : regVal st rRem = GB L) '
        '(hRbW : rb + n * L + L < 2 ^ width n L) '
        '(hGbW : gb + L ≤ 2 ^ width n L) '
        '(hBaseW : base + 2 * GB L < 2 ^ width n L) '
        '(hDisjR : base + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb) '
        '(hReads : ReadsFlat st rb r) '
        '(hGenome : AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat st gb g) : '
        '∃ t K, Runs bndStage st t K ∧ '
        'K = (42 * n + 28 * L + 114) * GB L + 25 ∧ '
        '(regVal t wOK = 1 ↔ AssemblyP1.Noisy5BLGuardExact.bndConjOK hn hL0 u g r = true) ∧ '
        '(∀ a : ℕ, a < 2 ^ width n L → '
        '(∀ j : Fin (GB L), a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) → '
        't.mem (encode (width n L) a) = st.mem (encode (width n L) a))',
    "GuardIn.of_frame":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} {st t : State (width n L)} '
        '{g : DNARead L} {rr : Fin n → DNARead L} '
        '(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) '
        '(hfr : ∀ a : ℕ, a < 2 ^ width n L → '
        '(∀ j : Fin (GB L), a ≠ bndBase + 2 * j.val ∧ a ≠ bndBase + 2 * j.val + 1) → '
        't.mem (encode (width n L) a) = st.mem (encode (width n L) a)) '
        '(hLow : 17 ≤ bndBase) (hSB : bndBase + 2 * GB L ≤ SB) '
        '(hDisjR : bndBase + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb) '
        '(hRbW : rb + n * L + L < 2 ^ width n L) (hGbW : gb + L ≤ 2 ^ width n L) '
        '(hGw : gBase + 2 * L < 2 ^ width n L) '
        '(hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb) '
        '(hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4) '
        '(hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8) '
        '(hAccW : n * L + 12 < 2 ^ width n L) '
        '(hQOut : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u ≤ bndBase ∨ '
        'bndBase + 2 * GB L ≤ qbase) '
        '(hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L) '
        '(hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase) '
        '(hN : regVal t 0 = n) (hL : regVal t 1 = L) : '
        'GuardIn t L n u B2 rb gb cb gBase qbase g rr',
    "GuardIn.of_mem_eq":
        '{L n u B2 rb gb cb gBase qbase : ℕ} {st t : State (width n L)} '
        '{g : DNARead L} {rr : Fin n → DNARead L} '
        '(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hmem : t.mem = st.mem) '
        '(hN : regVal t 0 = n) (hL : regVal t 1 = L) : '
        'GuardIn t L n u B2 rb gb cb gBase qbase g rr',
    "bndEqTest_runs":
        '{L n : ℕ} (st : State (width n L)) : '
        'Runs (block bndEqTest) st (execBlock bndEqTest st) 5',
    "bndEqTest_val":
        '{L n : ℕ} (st : State (width n L)) : '
        'regVal (execBlock bndEqTest st) 7 = (if regVal st wOK = 1 then 1 else 0)',
    "guardLd_spec":
        '{L n : ℕ} (st : State (width n L)) (h0 : memVal st cellN = n) '
        '(h1 : memVal st (SB + 16) = L) : '
        'regVal (execBlock (ldList guardLd) st) 0 = n ∧ '
        'regVal (execBlock (ldList guardLd) st) 1 = L ∧ '
        '(execBlock (ldList guardLd) st).mem = st.mem',
    "tail_runs":
        '{L n u B2 rb gb cb gBase qbase : ℕ} (hn : 0 < n) (hL0 : 0 < L) '
        '(hL2 : 2 ≤ L) (hu : 6 ≤ u) (st : State (width n L)) (g : DNARead L) '
        '(rr : Fin n → DNARead L) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) '
        '(hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd) '
        '(hiff : regVal st wOK = 1 ↔ hbnd = true) : '
        '∃ t K, Runs tailCode st t K ∧ K ≤ 4006 * (n * L + 1) ∧ '
        'regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0)',
    "bndGuard_runs":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) '
        '(hL2 : 2 ≤ L) (hu : 6 ≤ u) (hgate : gate L u n = true) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) '
        '(hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) : '
        '∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧ '
        'regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0)',
    "allOK_eq":
        '(L n u : ℕ) (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L) '
        '(rr : Fin n → DNARead L) : '
        'allOK L n u hn hL0 g rr = (gate L u n && qConjOK hn u rr && '
        'vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g && '
        'bndConjOK hn hL0 u g rr)',
}

EXPECTED_SETUPS = {
    "bndLd": [("0", "cellN"), ("1", "SB + 16"), ("2", "SB + 15"), ("3", "SB + 14"),
              ("8", "SB + 9"), ("9", "SB + 10"), ("23", "SB + 8"), ("24", "cellRb"),
              ("25", "cellGb"), ("29", "SB + 11"), ("7", "SB + 12"), ("31", "cellU"),
              ("28", "SB + 14"), ("26", "SB + 8"), ("27", "SB + 13")],
    "guardLd": [("0", "cellN"), ("1", "SB + 16")],
}

EXPECTED_INSTRS = {
    "bndSetup20": "ldList bndLd ++ [.mov rBi 7]",
    "bndEqTest": "[.imm 7 1, .bin .eq 7 wOK 7]",
}

EXPECTED_CODES = {
    "tailCode":
        ".seq (block bndEqTest) (.branch 7 AssemblyP1.Noisy5BLGuardRAM19.guardMidCode "
        "(block [.imm outOK 0]))",
    "bndGuardCode":
        ".seq (block bndSetup20) (.seq bndStage (.seq (block (ldList guardLd)) tailCode))",
}

REGISTERED = [
    "Runs.det",
    "bndSetup20_spec",
    "drvLoop_frame",
    "bndStage_runs_frame",
    "GuardIn.of_frame",
    "GuardIn.of_mem_eq",
    "bndEqTest_runs",
    "bndEqTest_val",
    "guardLd_spec",
    "tail_runs",
    "bndGuard_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# arithmetic of the assembled cost
# ---------------------------------------------------------------------------

def verify_cost(code_defs, blocks) -> None:
    for L in range(2, 18):
        for n in range(1, 33):
            nL = n * L
            stages = {
                "bndStage": 2944 * nL + 25,
                "guardMidCode": 4000 * (nL + 1),
            }
            def c(name):
                return cost(parse_code_expr(code_defs[name]), code_defs, stages, blocks)
            check(c("tailCode") <= 4006 * (nL + 1),
                  f"tail bound fails at n={n}, L={L}: {c('tailCode')}")
            check(c("bndGuardCode") <= 7000 * (nL + 1),
                  f"guard bound fails at n={n}, L={L}: {c('bndGuardCode')}")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src20: str, src21: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src20),
              f"forbidden token {token!r} in module 20")
        check(not re.search(r"\b" + token + r"\b", src21),
              f"forbidden token {token!r} in module 21")

    setups = {}
    for name, expected in EXPECTED_SETUPS.items():
        for src in (src20, src21):
            if re.search(r"def\s+" + re.escape(name) + r"\s*:", src):
                got = parse_pair_list(src, name)
                check(got == expected, f"{name} changed: {got}")
                setups[name] = got
                break
        else:
            raise Fail(f"pair list {name} not found")

    blocks = {
        "bndSetup20": 31,
        "guardLd": 2 * len(setups["guardLd"]),
        "bndEqTest": 2,
    }
    for name, expected in EXPECTED_INSTRS.items():
        got = parse_instr_def(src20, name)
        check(got == expected, f"instruction definition {name} changed: {got}")

    code_defs = {}
    for name, expected in EXPECTED_CODES.items():
        got = parse_code_def(src21, name)
        check(got == expected, f"code definition {name} changed:\n  got {got}")
        code_defs[name] = got

    for name, sig in EXPECTED.items():
        got = None
        for src in (src20, src21):
            if re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M):
                got = theorem_signature(src, name)
                break
        else:
            raise Fail(f"theorem {name} not found")
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM2[01]\.(\w+(?:\.\w+)?)$", src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")

    # the guard code text is parsed with the block alias
    code_defs2 = dict(code_defs)
    code_defs2["bndGuardCode"] = code_defs["bndGuardCode"].replace(
        "block (ldList guardLd)", "block guardLdBlock")
    # guardLd is `ldList [(0, cellN), (1, SB + 16)]`, i.e. four instructions
    # (`ldFrom` = imm + load per pair), cost 2 * 4 + 1 = 9.
    verify_cost(code_defs2, {"bndSetup20": 31, "guardLdBlock": 4, "bndEqTest": 2})


def verify() -> None:
    verify_text(read(MODULE20), read(MODULE21), read(MAIN))


def mutations() -> int:
    src20 = read(MODULE20)
    src21 = read(MODULE21)
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, main=False, m21=False):
        cases.append((name, old, new, main, m21))

    case("setup register", "[(0, cellN), (1, SB + 16), (2, SB + 15),",
         "[(0, cellN), (1, SB + 16), (2, SB + 14),")
    case("setup cell", "(9, SB + 10), (23, SB + 8)", "(9, SB + 11), (23, SB + 8)")
    case("setup count base", "(31, cellU)", "(31, cellGb)")
    case("setup bden scratch", "(7, SB + 12)", "(7, SB + 11)")
    case("reload cell", "def guardLd : List (Reg × ℕ) := [(0, cellN), (1, SB + 16)]",
         "def guardLd : List (Reg × ℕ) := [(0, cellN), (1, SB + 15)]")
    case("setup move", "ldList bndLd ++ [.mov rBi 7]", "ldList bndLd ++ [.mov rBi 8]")
    case("eq test opcode", "def bndEqTest : List Instr := [.imm 7 1, .bin .eq 7 wOK 7]",
         "def bndEqTest : List Instr := [.imm 7 1, .bin .lt 7 wOK 7]")
    case("eq test register", "def bndEqTest : List Instr := [.imm 7 1, .bin .eq 7 wOK 7]",
         "def bndEqTest : List Instr := [.imm 7 1, .bin .eq 7 wOK 25]")
    case("code tail branch register",
         ".branch 7 AssemblyP1.Noisy5BLGuardRAM19.guardMidCode",
         ".branch 17 AssemblyP1.Noisy5BLGuardRAM19.guardMidCode", m21=True)
    case("code tail stage",
         ".seq (block bndEqTest)",
         ".seq (block [.imm 7 1])", m21=True)
    case("code guard order",
         ".seq bndStage (.seq (block (ldList guardLd)) tailCode)",
         ".seq (.seq (block (ldList guardLd)) tailCode) bndStage", m21=True)
    case("code guard leaf",
         "(block (ldList guardLd)) tailCode))",
         "(block (ldList guardLd)) bndStage))", m21=True)
    for name, old, new, m21 in [
        ("statement guard bound", "K ≤ 7000 * (n * L + 1)", "K ≤ 6999 * (n * L + 1)", True),
        ("statement guard output", "regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0)",
         "regVal t outOK = (if allOK L n u hn hL0 g rr then 0 else 1)", True),
        ("statement guard input",
         "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)",
         "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g)", True),
        ("statement tail bound", "K ≤ 4006 * (n * L + 1)", "K ≤ 4005 * (n * L + 1)", True),
        ("statement tail output",
         "regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0)",
         "regVal t outOK = (if midOK L n u hn hL0 g rr then 1 else 0)", True),
        ("statement allOK body", "primOK g && bndConjOK hn hL0 u g rr)",
         "primOK g && bndConjOK hn hL0 u g)", True),
        ("statement frame region",
         "t.mem (encode (width n L) a) = st.mem (encode (width n L) a))",
         "t.mem (encode (width n L) (a + 1)) = st.mem (encode (width n L) a))", False),
        ("statement drvLoop cost", "K = (42 * n + 28 * L + 66) * (GB L - i) + 1",
         "K = (42 * n + 28 * L + 66) * (GB L - i)", False),
        ("statement bndStage cost", "K = (42 * n + 28 * L + 114) * GB L + 25",
         "K = (42 * n + 28 * L + 114) * GB L + 24", False),
        ("statement reload", "(h1 : memVal st (SB + 16) = L)",
         "(h1 : memVal st (SB + 16) = L + 1)", False),
    ]:
        case(name, old, new, m21=m21)
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM21.tail_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM21.bndGuard_runs",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM21.bndGuard_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM21.tail_runs", main=True)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM20.guardLd_spec\n", "", main=True)
    case("forbidden token", "theorem bndEqTest_val", "axiom bndEqTest_val")

    rejected = 0
    for name, old, new, main, m21 in cases:
        base = src_main if main else (src21 if m21 else src20)
        check(old in base, f"mutation {name!r} does not apply")
        mutated = base.replace(old, new, 1)
        try:
            if main:
                verify_text(src20, src21, mutated)
            elif m21:
                verify_text(src20, mutated, src_main)
            else:
                verify_text(mutated, src21, src_main)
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
