#!/usr/bin/env python3
"""Finite structural, statement-level and arithmetic checks for the q29
guard-mid assembly (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source:

  * the exact pair lists ``gateSetup``, ``qSetup``, ``vumSetup`` and
    ``primSetup`` and the exact ``List Instr`` aliases of the setup codes;
  * the exact right-hand sides of the ``Code`` definitions ``failCode``,
    ``succCode``, ``bPrim``, ``afterPrim``, ``bUM``, ``bV``, ``afterVum``,
    ``bQ``, ``afterQ``, ``bGate`` and ``guardMidCode`` (full normalised
    text, not a substring);
  * the exact cost tree of every suffix from those parsed definitions,
    with the stage costs ``gateCode <= 10 nL + 49``,
    ``qCode6 = 636 u + 2703``, ``vumCode = 525`` and
    ``primCode <= 64 nL + 64``, checking the bounds stated in the
    registered theorems (``4000 (nL+1)``, ``3400 nL + 4000``,
    ``64 nL + 800``, ``64 nL + 200``) for ``1 <= n <= 32``, ``2 <= L``,
    ``3 <= u <= n L``;
  * the full declarations (binders and type) of six registered endpoints,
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
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM19.lean"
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


EXPECTED = {
    "ldList_spec":
        '{w : ℕ} (st : State w) (xs : List (Reg × ℕ)) (v : Reg → ℕ) '
        '(hnd : (xs.map Prod.fst).Nodup) '
        '(htmp : rLdTmp ∉ xs.map Prod.fst) '
        '(hfit : ∀ a, (∃ r, (r, a) ∈ xs) → a < 2 ^ w) '
        '(hm : ∀ r a, (r, a) ∈ xs → memVal st a = v r) : '
        '(∀ r a, (r, a) ∈ xs → regVal (execBlock (ldList xs) st) r = v r) ∧ '
        '(execBlock (ldList xs) st).mem = st.mem',
    "gateSetup_spec":
        '{L n u : ℕ} (st : State (width n L)) (hU : memVal st 1 = u) : '
        'regVal (execBlock (ldList gateSetup) st) 2 = u ∧ '
        '(execBlock (ldList gateSetup) st).mem = st.mem',
    "vumSetup_spec":
        '{L n u cb : ℕ} (st : State (width n L)) '
        '(hU2 : memVal st (SB + 5) = u + 2) '
        '(hOne : memVal st (SB + 7) = 1) '
        '(hNL4 : memVal st (SB + 3) = n * L + 4) '
        '(hNL8 : memVal st (SB + 4) = n * L + 8) '
        '(hCb : memVal st (SB + 0) = cb) : '
        'regVal (execBlock (ldList vumSetup) st) 2 = u + 2 ∧ '
        'regVal (execBlock (ldList vumSetup) st) 10 = 1 ∧ '
        'regVal (execBlock (ldList vumSetup) st) 15 = n * L + 4 ∧ '
        'regVal (execBlock (ldList vumSetup) st) 16 = n * L + 8 ∧ '
        'regVal (execBlock (ldList vumSetup) st) 17 = cb ∧ '
        '(execBlock (ldList vumSetup) st).mem = st.mem',
    "afterPrim_runs":
        '{L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) (st : State (width n L)) '
        '(g : DNARead L) (gBase : ℕ) (hLr : regVal st 1 = L) '
        '(hGBase : memVal st (SB + 1) = gBase) '
        '(hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : '
        '∃ t K, Runs afterPrim st t K ∧ K ≤ 64 * (n * L) + 200 ∧ '
        'regVal t outOK = (if primOK g then 1 else 0)',
    "afterVum_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase : ℕ) '
        '(hgate : gate L u n = true) '
        '(hN : regVal st 0 = n) (hLr : regVal st 1 = L) '
        '(hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1) '
        '(hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8) '
        '(hCb : memVal st (SB + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L) '
        '(hCnt : CntMem st cb (fun a => readCount g a)) '
        '(hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) '
        '(hGBase : memVal st (SB + 1) = gBase) '
        '(hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : '
        '∃ t K, Runs afterVum st t K ∧ K ≤ 64 * (n * L) + 800 ∧ '
        'regVal t outOK = (if (vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && '
        'primOK g) then 1 else 0)',
    "afterQ_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(cb gBase qbase : ℕ) (hgate : gate L u n = true) '
        '(hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u) '
        '(hQBase : memVal st (SB + 2) = qbase) '
        '(hQw : qbase + 9 * GQ u < 2 ^ width n L) '
        '(hQTab : QTabMem st qbase n L u rr) '
        '(hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1) '
        '(hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8) '
        '(hCb : memVal st (SB + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L) '
        '(hCnt : CntMem st cb (fun a => readCount g a)) '
        '(hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) '
        '(hGBase : memVal st (SB + 1) = gBase) '
        '(hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) : '
        '∃ t K, Runs afterQ st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧ '
        'regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr && '
        'umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
    "guardMid_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(B2 rb gb cb gBase qbase : ℕ) '
        '(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) : '
        '∃ t K, Runs guardMidCode st t K ∧ K ≤ 4000 * (n * L + 1) ∧ '
        'regVal t outOK = (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr && '
        'umConjOK hn hL0 u g rr && primOK g) then 1 else 0)',
    "ldFrom_spec":
        '{w : ℕ} (st : State w) (r : Reg) (a v : ℕ) (ha : a < 2 ^ w) '
        '(hm : memVal st a = v) : '
        'regVal (execBlock (ldFrom r a) st) r = v ∧ (execBlock (ldFrom r a) st).mem = st.mem',
    "ldList_preserves":
        '(xs : List (Reg × ℕ)) {r : Reg} (htmp : r ≠ rLdTmp) '
        '(hnot : r ∉ xs.map Prod.fst) : preserves r (block (ldList xs))',
    "qSetup_spec":
        '{L n qbase : ℕ} (st : State (width n L)) (hQ : memVal st (SB + 2) = qbase) : '
        'regVal (execBlock (ldList qSetup) st) 10 = qbase ∧ '
        '(execBlock (ldList qSetup) st).mem = st.mem',
    "primSetup_spec":
        '{L n gBase : ℕ} (st : State (width n L)) (hG : memVal st (SB + 1) = gBase) : '
        'regVal (execBlock (ldList primSetup) st) 2 = gBase ∧ '
        '(execBlock (ldList primSetup) st).mem = st.mem',
    "gateCode_preserves":
        '{r : Reg} (hr : r = 0 ∨ r = 1 ∨ r = 2) : '
        'preserves r AssemblyP1.Noisy5BLGuardRAM4.gateCode',
    "gateCode_memSafe":
        ': memSafeCode AssemblyP1.Noisy5BLGuardRAM4.gateCode',
    "qCode6_preserves":
        '{r : Reg} (hr : r = 0 ∨ r = 1) : '
        'preserves r AssemblyP1.Noisy5BLGuardRAM6.qCode6',
    "qCode6_memSafe": ': memSafeCode AssemblyP1.Noisy5BLGuardRAM6.qCode6',
    "vumCode_preserves_one":
        ': preserves 1 AssemblyP1.Noisy5BLGuardRAM2.vumCode',
    "vumCode_memSafe": ': memSafeCode AssemblyP1.Noisy5BLGuardRAM2.vumCode',
    "fail_runs":
        '{w : ℕ} (st : State w) : Runs failCode st (execBlock [.imm outOK 0] st) 3',
    "fail_val":
        '{L n : ℕ} (st : State (width n L)) : '
        'regVal (execBlock [.imm outOK 0] st) outOK = 0',
    "succ_runs":
        '{w : ℕ} (st : State w) : Runs succCode st (execBlock [.imm outOK 1] st) 3',
    "succ_val":
        '{L n : ℕ} (st : State (width n L)) : '
        'regVal (execBlock [.imm outOK 1] st) outOK = 1',
    "SB_add_lt_width":
        '(n L k : ℕ) (hk : k < 32) : SB + k < 2 ^ width n L',
}

EXPECTED_DECLS = {
    "abbrev SB": "abbrev SB : ℕ := 2 ^ 100",
    "abbrev rLdTmp": "abbrev rLdTmp : Reg := 30",
    "abbrev outOK": "abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rOK",
    "def ldFrom":
        "def ldFrom (r : Reg) (a : ℕ) : List Instr := [.imm rLdTmp a, .load r rLdTmp]",
    "def valsOf":
        'def valsOf (xs : List (Reg × ℕ)) : Reg → ℕ := '
        'fun r => match xs.find? (fun p => p.1 = r) with '
        '| some p => p.2 '
        '| none => 0',
    "structure GuardIn":
        'structure GuardIn {w : ℕ} (st : State w) (L n u : ℕ) '
        '(B2 rb gb cb gBase qbase : ℕ) (g : DNARead L) (rr : Fin n → DNARead L) : Prop where '
        'hN : regVal st 0 = n hL : regVal st 1 = L hU : memVal st 1 = u '
        'hCb : memVal st (SB + 0) = cb hGBase : memVal st (SB + 1) = gBase '
        'hQBase : memVal st (SB + 2) = qbase hNL4 : memVal st (SB + 3) = n * L + 4 '
        'hNL8 : memVal st (SB + 4) = n * L + 8 hU2 : memVal st (SB + 5) = u + 2 '
        'hOne : memVal st (SB + 7) = 1 hReads : ReadsFlat st rb rr '
        'hGenome : GenomeFlat st gb g hGMem : GMem st gBase g '
        'hCnt : CntMem st cb (fun a => readCount g a) '
        'hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) '
        'hQTab : QTabMem st qbase n L u rr hCb4 : cb + 4 ≤ 2 ^ width n L '
        'hQw : qbase + 9 * GQ u < 2 ^ width n L hGw : gBase + 2 * L < 2 ^ width n L',
}

EXPECTED_SETUPS = {
    "gateSetup": [("2", "1")],
    "qSetup": [("10", "SB + 2")],
    "vumSetup": [("2", "SB + 5"), ("10", "SB + 7"), ("15", "SB + 3"),
                 ("16", "SB + 4"), ("17", "SB + 0")],
    "primSetup": [("2", "SB + 1")],
}

EXPECTED_ALIASES = {
    "gateSetupCode": "ldList gateSetup",
    "qSetupCode": "ldList qSetup",
    "vumSetupCode": "ldList vumSetup",
    "primSetupCode": "ldList primSetup",
}

EXPECTED_CODES = {
    "failCode": "block [.imm outOK 0]",
    "succCode": "block [.imm outOK 1]",
    "bPrim": ".branch pOK succCode failCode",
    "afterPrim": ".seq (block primSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM3.primCode bPrim)",
    "bUM": ".branch uOKU afterPrim failCode",
    "bV": ".branch vOK bUM failCode",
    "afterVum": ".seq (block vumSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM2.vumCode bV)",
    "bQ": ".branch qOK afterVum failCode",
    "afterQ": ".seq (block qSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM6.qCode6 bQ)",
    "bGate": ".branch gOK afterQ failCode",
    "guardMidCode": ".seq (block gateSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM4.gateCode bGate)",
}

REGISTERED = [
    "ldFrom_spec",
    "ldList_preserves",
    "ldList_spec",
    "gateSetup_spec",
    "qSetup_spec",
    "vumSetup_spec",
    "primSetup_spec",
    "gateCode_preserves",
    "gateCode_memSafe",
    "qCode6_preserves",
    "qCode6_memSafe",
    "vumCode_preserves_one",
    "vumCode_memSafe",
    "fail_runs",
    "fail_val",
    "succ_runs",
    "succ_val",
    "afterPrim_runs",
    "afterVum_runs",
    "afterQ_runs",
    "guardMid_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# arithmetic of the assembled cost
# ---------------------------------------------------------------------------

def verify_cost(code_defs, blocks) -> None:
    for L in range(2, 18):
        for n in range(1, 17):
            nL = n * L
            for u in range(3, min(nL, 20) + 1):
                stages = {
                    "gateCode": 10 * nL + 49,
                    "qCode6": 636 * u + 2703,
                    "vumCode": 525,
                    "primCode": 64 * nL + 64,
                }
                def c(name):
                    return cost(parse_code_expr(code_defs[name]), code_defs, stages, blocks)
                check(c("guardMidCode") <= 4000 * (nL + 1),
                      f"guardMid bound fails at n={n}, L={L}, u={u}: {c('guardMidCode')}")
                check(c("afterQ") <= 3400 * nL + 4000,
                      f"afterQ bound fails at n={n}, L={L}, u={u}: {c('afterQ')}")
                check(c("afterVum") <= 64 * nL + 800,
                      f"afterVum bound fails at n={n}, L={L}, u={u}: {c('afterVum')}")
                check(c("afterPrim") <= 64 * nL + 200,
                      f"afterPrim bound fails at n={n}, L={L}, u={u}: {c('afterPrim')}")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src),
              f"forbidden token {token!r} in the module")

    setups = {}
    for name, expected in EXPECTED_SETUPS.items():
        got = parse_pair_list(src, name)
        check(got == expected, f"{name} changed: {got}")
        setups[name] = got

    blocks = {
        "gateSetupCode": 2 * len(setups["gateSetup"]),
        "qSetupCode": 2 * len(setups["qSetup"]),
        "vumSetupCode": 2 * len(setups["vumSetup"]),
        "primSetupCode": 2 * len(setups["primSetup"]),
    }
    for name, expected in EXPECTED_ALIASES.items():
        got = parse_instr_alias(src, name)
        check(got == expected, f"instruction alias {name} changed: {got}")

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
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM19\.(\w+)$", src_main, re.M)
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

    case("setup register", "[(2, SB + 5), (10, SB + 7),", "[(2, SB + 6), (10, SB + 7),")
    case("setup cell", "(15, SB + 3)", "(15, SB + 4)")
    case("setup count base", "(17, SB + 0)", "(17, SB + 2)")
    case("setup q base", "[(10, SB + 2)]", "[(10, SB + 3)]")
    case("setup prim base", "[(2, SB + 1)]", "[(2, SB + 0)]")
    case("alias body", "abbrev vumSetupCode : List Instr := ldList vumSetup",
         "abbrev vumSetupCode : List Instr := ldList qSetup")
    case("code leaf", "def succCode : Code := block [.imm outOK 1]",
         "def succCode : Code := block [.imm outOK 0]")
    case("code branch register", "def bUM : Code := .branch uOKU afterPrim failCode",
         "def bUM : Code := .branch vOK afterPrim failCode")
    case("code branch swap", "def bQ : Code := .branch qOK afterVum failCode",
         "def bQ : Code := .branch qOK failCode afterVum")
    case("code stage order", "def afterQ : Code := .seq (block qSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM6.qCode6 bQ)",
         "def afterQ : Code := .seq (block qSetupCode) (.seq bQ AssemblyP1.Noisy5BLGuardRAM6.qCode6)")
    case("code outer stage", "def guardMidCode : Code := .seq (block gateSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM4.gateCode bGate)",
         "def guardMidCode : Code := .seq (block gateSetupCode) (.seq bGate AssemblyP1.Noisy5BLGuardRAM4.gateCode)")
    for name, old, new in [
        ("statement guard bound", "K ≤ 4000 * (n * L + 1)", "K ≤ 3999 * (n * L + 1)"),
        ("statement guard output",
         "umConjOK hn hL0 u g rr && primOK g) then 1 else 0)",
         "umConjOK hn hL0 u g rr && primOK g) then 0 else 1)"),
        ("statement guard input", "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)",
         "(hin : GuardIn st L n u B2 rb gb cb gBase qbase g)"),
        ("statement afterQ bound", "K ≤ 3400 * (n * L) + 4000", "K ≤ 3400 * (n * L) + 3999"),
        ("statement afterVum bound", "K ≤ 64 * (n * L) + 800", "K ≤ 64 * (n * L) + 799"),
        ("statement afterPrim bound", "K ≤ 64 * (n * L) + 200", "K ≤ 64 * (n * L) + 199"),
        ("statement afterPrim output", "regVal t outOK = (if primOK g then 1 else 0)",
         "regVal t outOK = (if primOK g then 0 else 1)"),
        ("statement vumSetup cell", "(hNL4 : memVal st (SB + 3) = n * L + 4)",
         "(hNL4 : memVal st (SB + 3) = n * L + 5)"),
        ("statement gateSetup cell", "(hU : memVal st 1 = u)", "(hU : memVal st 1 = u + 1)"),
        ("statement ldList nodup", "(hnd : (xs.map Prod.fst).Nodup)",
         "(hnd : (xs.map Prod.snd).Nodup)"),
    ]:
        case(name, old, new)
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM19.afterQ_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM19.guardMid_runs",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM19.guardMid_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM19.afterQ_runs", True)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM19.succ_val\n", "", True)
    case("alias SB", "abbrev SB : ℕ := 2 ^ 100", "abbrev SB : ℕ := 2 ^ 99")
    case("alias rLdTmp", "abbrev rLdTmp : Reg := 30", "abbrev rLdTmp : Reg := 31")
    case("alias outOK", "abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rOK",
         "abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rN")
    case("GuardIn field", "hU2 : memVal st (SB + 5) = u + 2",
         "hU2 : memVal st (SB + 5) = u + 3")
    case("ldFrom body",
         "def ldFrom (r : Reg) (a : ℕ) : List Instr := [.imm rLdTmp a, .load r rLdTmp]",
         "def ldFrom (r : Reg) (a : ℕ) : List Instr := [.load r rLdTmp, .imm rLdTmp a]")
    case("registered ldFrom spec", "regVal (execBlock (ldFrom r a) st) r = v",
         "regVal (execBlock (ldFrom r a) st) r = v + 1")
    case("registered qSetup cell", "regVal (execBlock (ldList qSetup) st) 10 = qbase",
         "regVal (execBlock (ldList qSetup) st) 10 = qbase + 1")
    case("aux scratch bound", "(hk : k < 32)", "(hk : k < 31)")
    case("def valsOf lookup", "xs.find? (fun p => p.1 = r)", "xs.find? (fun p => p.2 = r)")
    case("forbidden token", "theorem succ_val", "axiom succ_val")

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
