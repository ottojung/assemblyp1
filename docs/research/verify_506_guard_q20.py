#!/usr/bin/env python3
"""Finite structural and arithmetic checks for the q20 driver (#506, E43).

Standard library only, exact integer arithmetic, no randomness.

Unlike the original q19 verifier, this script does not restate the Lean
programs: it *parses* them out of the sources and then checks

  * the register scope of the two source modules (indices below 32,
    pairwise distinct) and the local ``(BND)`` aliases;
  * the exact opcode/operand sequence of every driver block, and the exact
    code trees ``preLag``, ``drvBody``, ``drvLoop``, ``bndStage``;
  * every ``Runs`` cost stated in the module, as an exact polynomial in
    ``n``, ``L``, ``GB``, ``i``, against the cost recomputed from the parsed
    programs (block = 2k+1, seq = 1 + a + b, loop = (1+body) iterations + 1);
  * the loop costs ``42 i + 1`` (q18), ``28 j + 1`` (q19) and
    ``48 (GB - i) + 1`` (q17) as stated in the predecessor modules;
  * the O(nL) constant ``2944`` by the exact polynomial certificate
    ``2944 nL - (42n+28L+114)(16(L-1))
      = 448 L (n-L) + L (1824 n - 1376) + 672 n + 1824``,
    every term nonnegative for ``n >= L >= 2``;
  * the coordinate map ``i |-> (i/16, (i%16)/4, (i%16)%4)`` is a bijection
    onto ``Fin (L-1) x 4 x 4`` (exhaustively for L = 2..8), and
    ``i % 16 % 4 = i % 4``;
  * the table addresses ``base + 2j`` and ``base + 2j + 1`` are pairwise
    distinct, and the addresses written at step i are disjoint from every
    prefix entry j < i;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque``;
  * a mutation suite (opcodes, operands, costs, loop constants, the bound,
    a register collision, a code tree) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM10.lean"
RAM7 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM7.lean"
RAM8 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM8.lean"
RAM9 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM9.lean"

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
    """Collapse whitespace so a statement can be compared exactly."""
    return " ".join(s.split())


# ---------------------------------------------------------------------------
# polynomials over the atoms n, L, G (GB L), i, j
# ---------------------------------------------------------------------------

Poly = dict  # monomial (sorted tuple of str) -> int coefficient


def p_const(c: int) -> Poly:
    return {(): c} if c else {}


def p_var(v: str) -> Poly:
    return {(v,): 1}


def p_add(a: Poly, b: Poly, sign: int = 1) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + sign * c
        if out[m] == 0:
            del out[m]
    return out


def p_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(sorted(m1 + m2))
            out[m] = out.get(m, 0) + c1 * c2
            if out[m] == 0:
                del out[m]
    return out


def p_num(a: Poly) -> int:
    return a.get((), 0)


EXPR_TOKEN = re.compile(r"\d+|[A-Za-z_][A-Za-z0-9_]*|[+\-*()]")


class ExprParser:
    def __init__(self, text: str) -> None:
        self.toks = EXPR_TOKEN.findall(text)
        self.pos = 0

    def peek(self) -> str | None:
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def eat(self, tok: str | None = None) -> str:
        if self.pos >= len(self.toks):
            raise Fail("expression ended early")
        t = self.toks[self.pos]
        if tok is not None and t != tok:
            raise Fail(f"expected {tok!r}, found {t!r}")
        self.pos += 1
        return t

    def expr(self) -> Poly:
        p = self.term()
        while self.peek() in ("+", "-"):
            op = self.eat()
            q = self.term()
            p = p_add(p, q, 1 if op == "+" else -1)
        return p

    def term(self) -> Poly:
        p = self.factor()
        while self.peek() == "*":
            self.eat("*")
            p = p_mul(p, self.factor())
        return p

    def factor(self) -> Poly:
        t = self.peek()
        if t is None:
            raise Fail("expression ended early")
        if t == "(":
            self.eat("(")
            p = self.expr()
            self.eat(")")
            return p
        if t.isdigit():
            self.eat()
            return p_const(int(t))
        name = self.eat()
        if name == "GB":
            self.eat("L")
            return p_var("G")
        if name in ("n", "L", "i", "j"):
            return p_var(name)
        raise Fail(f"unknown atom {name!r}")


def parse_poly(text: str) -> Poly:
    p = ExprParser(text)
    out = p.expr()
    if p.peek() is not None:
        raise Fail(f"trailing tokens in {text!r}: {p.toks[p.pos:]}")
    return out


def p_str(p: Poly) -> str:
    if not p:
        return "0"
    parts = []
    for m in sorted(p):
        c = p[m]
        mono = "*".join(m) if m else "1"
        parts.append(f"{c}*{mono}")
    return " + ".join(parts)


def p_subst(p: Poly, var: str, value: Poly) -> Poly:
    out: Poly = {}
    for m, c in p.items():
        term = p_const(c)
        for v in m:
            term = p_mul(term, value if v == var else p_var(v))
        out = p_add(out, term)
    return out


# ---------------------------------------------------------------------------
# instruction and code-tree parsing
# ---------------------------------------------------------------------------

def parse_instr_list(src: str, name: str) -> list[tuple[str, ...]]:
    m = re.search(r"def\s+" + re.escape(name) + r"\s*:\s*List Instr\s*:=\s*\[", src)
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
    out: list[tuple[str, ...]] = []
    for entry in body.split(","):
        toks = entry.split()
        if not toks:
            continue
        head = toks[0]
        if head == ".imm":
            out.append(("imm", toks[1], toks[2]))
        elif head == ".mov":
            out.append(("mov", toks[1], toks[2]))
        elif head == ".bin":
            out.append(("bin", toks[1].lstrip("."), toks[2], toks[3], toks[4]))
        elif head == ".load":
            out.append(("load", toks[1], toks[2]))
        elif head == ".store":
            out.append(("store", toks[1], toks[2]))
        else:
            raise Fail(f"unknown instruction {entry!r} in {name}")
    return out


def read_code_rhs(src: str, name: str) -> str:
    m = re.search(r"def\s+" + re.escape(name) + r"\s*:\s*Code\s*:=\s*", src)
    if not m:
        raise Fail(f"code definition {name} not found")
    rest = src[m.end():]
    lines = rest.split("\n")
    kept = [lines[0]]
    for line in lines[1:]:
        if line and not line[0].isspace():
            break
        kept.append(line)
    return "\n".join(kept)


CODE_TOKEN = re.compile(r"\.\w+|[A-Za-z_][A-Za-z0-9_]*|[()]")


def parse_code(src: str, name: str):
    rhs = read_code_rhs(src, name)
    toks = CODE_TOKEN.findall(rhs)
    pos = [0]

    def atom():
        if pos[0] >= len(toks):
            raise Fail(f"code {name} ended early")
        t = toks[pos[0]]
        if t == "(":
            pos[0] += 1
            e = expr()
            if pos[0] >= len(toks) or toks[pos[0]] != ")":
                raise Fail(f"missing ) in {name}")
            pos[0] += 1
            return e
        if t == ".skip":
            pos[0] += 1
            return ("skip",)
        if t == "block":
            pos[0] += 1
            r = toks[pos[0]]
            pos[0] += 1
            return ("block", r)
        if t == ".loop":
            pos[0] += 1
            reg = toks[pos[0]]
            pos[0] += 1
            return ("loop", reg, atom())
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t):
            pos[0] += 1
            return ("atom", t)
        raise Fail(f"unexpected token {t!r} in code {name}")

    def expr():
        if pos[0] < len(toks) and toks[pos[0]] == ".seq":
            pos[0] += 1
            a = atom()
            b = atom()
            return ("seq", a, b)
        return atom()

    e = expr()
    if pos[0] != len(toks):
        raise Fail(f"trailing tokens in code {name}: {toks[pos[0]:]}")
    return e


# ---------------------------------------------------------------------------
# register tables
# ---------------------------------------------------------------------------

REG_DEF = re.compile(r"(?:abbrev|def)\s+(r[A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\b")
REG_ALIAS = re.compile(r"abbrev\s+(w[A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*"
                       r"AssemblyP1\.Noisy5BLGuardRAM7\.(r[A-Za-z0-9_]+)")


def parse_regs(src: str) -> dict[str, int]:
    return {m.group(1): int(m.group(2)) for m in REG_DEF.finditer(src)}


# ---------------------------------------------------------------------------
# the verification proper
# ---------------------------------------------------------------------------

EXPECTED_BLOCKS: dict[str, list[tuple[str, ...]]] = {
    "coordSlice": [
        ("imm", "rTmp", "16"),
        ("bin", "div", "rJ", "rS", "rTmp"),
        ("bin", "mod", "rTmp2", "rS", "rTmp"),
        ("imm", "rTmp", "4"),
        ("bin", "div", "rP", "rTmp2", "rTmp"),
        ("bin", "mod", "rQ", "rTmp2", "rTmp"),
    ],
    "xiPre": [
        ("bin", "add", "rTmp2", "rJ", "rOne"),
        ("bin", "sub", "rOff", "rL", "rTmp2"),
        ("mov", "rA", "rP"),
        ("mov", "rB", "rQ"),
        ("mov", "rI", "rN"),
        ("mov", "rPtr", "rRb"),
        ("imm", "rAcc", "0"),
    ],
    "lagPre": [
        ("bin", "add", "rT", "rJ", "rOne"),
        ("mov", "rA", "rQ"),
        ("mov", "rB", "rP"),
        ("imm", "rP", "0"),
        ("mov", "rQ", "rT"),
        ("bin", "mod", "rQ", "rQ", "rL"),
        ("mov", "rJ", "rL"),
        ("imm", "rCnt", "0"),
    ],
    "storeAdv": [
        ("store", "rOut", "rAcc"),
        ("bin", "add", "rOut", "rOut", "rOne"),
        ("store", "rOut", "rCnt"),
        ("bin", "add", "rOut", "rOut", "rOne"),
        ("bin", "add", "rS", "rS", "rOne"),
        ("bin", "sub", "rRem", "rRem", "rOne"),
    ],
    "bndSetup": [
        ("mov", "wT", "rAi"),
        ("mov", "wDen", "rBi"),
        ("bin", "sub", "rTmp", "rL", "rOne"),
        ("imm", "rTmp2", "16"),
        ("bin", "mul", "wRem", "rTmp", "rTmp2"),
        ("mov", "wPtr", "rBase"),
        ("bin", "mul", "wC", "rC0", "rN"),
        ("mov", "wU", "rTwo"),
        ("imm", "wOK", "1"),
        ("imm", "wOne", "1"),
    ],
}


def theorem_stmt(src: str, name: str) -> str:
    m = re.search(r"theorem\s+" + re.escape(name) + r"\b", src)
    if not m:
        raise Fail(f"theorem {name} not found")
    start = m.end()
    k = src.find(":= by", start)
    if k < 0:
        raise Fail(f"theorem {name} has no ':='")
    return src[start:k]


def theorem_concl(src: str, name: str) -> str:
    """The normalized conclusion of a theorem, after the final binder colon."""
    stmt = theorem_stmt(src, name)
    if " :\n" in stmt:
        return norm(stmt.rsplit(" :\n", 1)[-1])
    return norm(stmt.rsplit(" : ", 1)[-1])


def struct_fields(src: str, name: str) -> dict[str, str]:
    """The named fields of a structure, each normalized, in source order."""
    m = re.search(r"structure\s+" + re.escape(name) + r"\b", src)
    if not m:
        raise Fail(f"structure {name} not found")
    k = src.find("where\n", m.end())
    if k < 0:
        raise Fail(f"structure {name} has no 'where'")
    lines = src[k + len("where\n"):].split("\n")
    body = []
    for line in lines:
        if line and not line[0].isspace():
            break
        body.append(line)
    parts = re.split(r"(?m)^\s+(h[A-Za-z0-9_']+) :", "\n".join(body))
    fields = {}
    for k in range(1, len(parts), 2):
        fields[parts[k]] = norm(parts[k + 1])
    return fields


def field_conj(fields: dict[str, str], name: str) -> list[str]:
    """The conjuncts of a field whose value is a conjunction."""
    return [norm(p) for p in fields[name].split("∧")]


def verify_module(text: str, ram7: str, ram8: str, ram9: str) -> None:
    # register scope of the two sources
    regs8 = parse_regs(ram8)
    regs7 = parse_regs(ram7)
    check(len(regs8) >= 20, "q18 register table parsed")
    check(len(regs7) >= 15, "q17 register table parsed")
    check(all(0 <= v < 32 for v in regs8.values()), "q18 registers below 32")
    check(all(0 <= v < 32 for v in regs7.values()), "q17 registers below 32")
    check(len(set(regs8.values())) == len(regs8), "q18 registers pairwise distinct")
    check(len(set(regs7.values())) == len(regs7), "q17 registers pairwise distinct")

    # local aliases
    aliases = {m.group(1): m.group(2) for m in REG_ALIAS.finditer(text)}
    for local, remote in aliases.items():
        check(remote in regs7, f"alias {local} points at a q17 register")
    check(len(set(aliases.values())) == len(aliases), "aliases are to distinct registers")

    def rv(name: str) -> int:
        if name in regs8:
            return regs8[name]
        if name in regs7:
            return regs7[name]
        if name in aliases:
            return regs7[aliases[name]]
        raise Fail(f"register {name} is not defined")

    # blocks: exact programs and costs
    programs = {}
    for name, expected in EXPECTED_BLOCKS.items():
        parsed = parse_instr_list(text, name)
        programs[name] = parsed
        check(parsed == expected, f"{name} has the intended instruction sequence")
        for instr in parsed:
            for tok in instr[1:]:
                if re.fullmatch(r"r[A-Za-z0-9_]+|w[A-Za-z0-9_]+", tok):
                    rv(tok)  # every register operand is defined

    block_cost = {name: 2 * len(is_) + 1 for name, is_ in programs.items()}

    stmt = theorem_stmt(text, "coordSlice_runs")
    m = re.search(r"Runs \(block coordSlice\) st \(execBlock coordSlice st\) (\d+)", stmt)
    check(m is not None and int(m.group(1)) == block_cost["coordSlice"], "coordSlice cost 13")
    stmt = theorem_stmt(text, "xiPre_runs")
    m = re.search(r"Runs \(block xiPre\) st \(execBlock xiPre st\) (\d+)", stmt)
    check(m is not None and int(m.group(1)) == block_cost["xiPre"], "xiPre cost 15")
    stmt = theorem_stmt(text, "lagPre_runs")
    m = re.search(r"Runs \(block lagPre\) st \(execBlock lagPre st\) (\d+)", stmt)
    check(m is not None and int(m.group(1)) == block_cost["lagPre"], "lagPre cost 17")
    stmt = theorem_stmt(text, "storeAdv_runs")
    m = re.search(r"Runs \(block storeAdv\) st \(execBlock storeAdv st\) (\d+)", stmt)
    check(m is not None and int(m.group(1)) == block_cost["storeAdv"], "storeAdv cost 13")
    stmt = theorem_stmt(text, "bndSetup_runs")
    m = re.search(r"Runs \(block bndSetup\) st \(execBlock bndSetup st\) (\d+)", stmt)
    check(m is not None and int(m.group(1)) == block_cost["bndSetup"], "bndSetup cost 21")

    # the driver restores rT after the xi loop: lagPre starts with rT := rJ + rOne
    check(programs["lagPre"][0] == ("bin", "add", "rT", "rJ", "rOne"),
          "lagPre recomputes rT from rJ")
    # and the xi prelude consumes rT as its counter (rI is rT)
    check(rv("rI") == rv("rT"), "rI is rT (register 5)")
    check(any(instr[0] == "mov" and instr[1] == "rI" for instr in programs["xiPre"]),
          "xiPre loads the read counter into rI")

    # code trees
    trees = {
        "preLag": parse_code(text, "preLag"),
        "drvBody": parse_code(text, "drvBody"),
        "drvLoop": parse_code(text, "drvLoop"),
        "bndStage": parse_code(text, "bndStage"),
    }
    check(trees["preLag"] == ("seq", ("block", "coordSlice"),
                              ("seq", ("block", "xiPre"),
                               ("seq", ("atom", "xiLoop"),
                                ("seq", ("block", "lagPre"), ("atom", "lagLoop"))))),
          "preLag code tree")
    check(trees["drvBody"] == ("seq", ("atom", "preLag"), ("block", "storeAdv")),
          "drvBody code tree")
    check(trees["drvLoop"] == ("loop", "rRem", ("atom", "drvBody")), "drvLoop code tree")
    check(trees["bndStage"] == ("seq", ("atom", "drvLoop"),
                               ("seq", ("block", "bndSetup"), ("atom", "bndLoop"))),
          "bndStage code tree")

    # ---- the exact statements: invariants, fields and conclusions ----
    inv_fields = struct_fields(text, "DrvInv")
    expected_inv = {
        "hN": "regVal st rN = n",
        "hLr": "regVal st rL = L",
        "hOne": "regVal st rOne = 1",
        "hZero": "regVal st rZero = 0",
        "hC0": "regVal st rC0 = 3481 * L",
        "hL59": "regVal st rL59 = 59 * L",
        "hBase": "regVal st rBase = base",
        "hRb": "regVal st rRb = rb",
        "hGb": "regVal st rGb = gb",
        "hAi": "regVal st rAi = bT L u",
        "hBi": "regVal st rBi = bDen n L",
        "hTwo": "regVal st rTwo = u",
        "hS": "regVal st rS = i",
        "hOut": "regVal st rOut = base + 2 * i",
        "hRem": "regVal st rRem = GB L - i",
        "hi": "i ≤ GB L",
        "hReads": "ReadsFlat st rb r",
        "hGenome": "GenomeFlat st gb g",
        "hTab": norm(
            "∀ j : Fin (GB L), j.val < i → st.mem (encode w (base + 2 * j.val)) ="
            " encode w (bX n L (xiSum hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)) ∧"
            " st.mem (encode w (base + 2 * j.val + 1)) ="
            " encode w (lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1)"),
    }
    check(inv_fields == expected_inv,
          "DrvInv has exactly the expected fields (the two BTabMem words)")
    fit_fields = struct_fields(text, "DrvFits")
    expected_fits = {
        "hL2": "2 ≤ L",
        "hn": "0 < n",
        "hw": "256 ≤ 2 ^ w",
        "hRbW": "rb + n * L + L < 2 ^ w",
        "hGbW": "gb + L ≤ 2 ^ w",
        "hLw": "L < 2 ^ w",
        "h2w": "2 * L < 2 ^ w",
        "hL59": "59 * L < 2 ^ w",
        "hC0": "3481 * L < 2 ^ w",
        "hBig": "14000 * n * L < 2 ^ w",
        "hBaseW": "base + 2 * GB L < 2 ^ w",
        "hDisjR": "base + 2 * GB L ≤ rb",
        "hDisjG": "rb + n * L ≤ gb",
    }
    check(fit_fields == expected_fits, "DrvFits has exactly the expected fields")

    check(theorem_concl(text, "DrvInv.btab") == "BTabMem st base hL0 g r",
          "DrvInv.btab concludes BTabMem")
    check(theorem_concl(text, "preLag_runs") == norm(
        "∃ t, Runs preLag st t (42 * n + 28 * L + 51) ∧"
        " DrvInv t n L u base rb gb g r hL0 i ∧ t.mem = st.mem ∧"
        " regVal t rAcc = bX n L (xiSum hL0 r (coordAt L ⟨i, hi⟩).1 (coordAt L ⟨i, hi⟩).2.1"
        " (coordAt L ⟨i, hi⟩).2.2) ∧"
        " regVal t rCnt = lagCount hL0 g ((coordAt L ⟨i, hi⟩).1.val + 1)"
        " (coordAt L ⟨i, hi⟩).2.2 (coordAt L ⟨i, hi⟩).2.1"),
        "preLag_runs states the memory, bX and lagCount conclusions")
    check(theorem_concl(text, "drvStep") == norm(
        "∃ t, Runs drvBody st t (42 * n + 28 * L + 65) ∧"
        " DrvInv t n L u base rb gb g r hL0 (i + 1)"),
        "drvStep re-establishes the invariant at i+1")
    check(theorem_concl(text, "storeStep") == norm(
        "∃ t, Runs (block storeAdv) st t 13 ∧"
        " DrvInv t n L u base rb gb g r hL0 (i + 1)"),
        "storeStep re-establishes the invariant at i+1")
    check(theorem_concl(text, "drvLoop_runs") == norm(
        "∃ t K, Runs drvLoop st t K ∧"
        " K = (42 * n + 28 * L + 66) * (GB L - i) + 1 ∧"
        " DrvInv t n L u base rb gb g r hL0 (GB L)"),
        "drvLoop_runs leaves the invariant at GB")
    check(theorem_concl(text, "bndStage_runs") == norm(
        "∃ t K, Runs bndStage st t K ∧"
        " K = (42 * n + 28 * L + 114) * GB L + 25 ∧"
        " (regVal t wOK = 1 ↔ bndConjOK hn hL0 u g r = true)"),
        "bndStage_runs outputs exactly the (BND) bit")
    check(theorem_stmt(text, "bndStage_cost_le").lstrip().startswith(
        "{n L : ℕ} (hL : 2 ≤ L) (hLn : L ≤ n) :"),
        "bndStage_cost_le takes the gate's L <= n")
    check("(hS0 : regVal st rS = 0) (hOut0 : regVal st rOut = base)"
          " (hRem0 : regVal st rRem = GB L)" in norm(theorem_stmt(text, "bndStage_runs")),
          "bndStage_runs starts the driver at i = 0")
    check(theorem_concl(text, "GB_le_mul") == "GB L ≤ 16 * L",
          "GB_le_mul states GB L <= 16 L")
    check(theorem_concl(text, "bX_le") ==
          "bX n L (xiSum hL r s a b) ≤ 6962 * n * L", "bX_le states 6962 n L")

    def conj(name: str) -> list[str]:
        return [norm(p) for p in theorem_concl(text, name).split("∧")]

    for wanted in ("regVal (execBlock coordSlice st) rJ = i / 16",
                   "regVal (execBlock coordSlice st) rP = i % 16 / 4",
                   "regVal (execBlock coordSlice st) rQ = i % 16 % 4"):
        check(wanted in conj("coordSlice_runs"), f"coordSlice_runs has {wanted}")
    for wanted in ("regVal (execBlock xiPre st) rOff = L - (s + 1)",
                   "regVal (execBlock xiPre st) rA = a",
                   "regVal (execBlock xiPre st) rB = b",
                   "regVal (execBlock xiPre st) rI = n",
                   "regVal (execBlock xiPre st) rPtr = rb",
                   "regVal (execBlock xiPre st) rAcc = 0"):
        check(wanted in conj("xiPre_runs"), f"xiPre_runs has {wanted}")
    for wanted in ("regVal (execBlock lagPre st) rT = s + 1",
                   "regVal (execBlock lagPre st) rA = b",
                   "regVal (execBlock lagPre st) rB = a",
                   "regVal (execBlock lagPre st) rP = 0",
                   "regVal (execBlock lagPre st) rQ = (s + 1) % L",
                   "regVal (execBlock lagPre st) rJ = L",
                   "regVal (execBlock lagPre st) rCnt = 0"):
        check(wanted in conj("lagPre_runs"), f"lagPre_runs has {wanted}")
    for wanted in ("(execBlock storeAdv st).mem (encode w out) = encode w acc",
                   "(execBlock storeAdv st).mem (encode w (out + 1)) = encode w cnt",
                   "regVal (execBlock storeAdv st) rOut = out + 2",
                   "regVal (execBlock storeAdv st) rS = i + 1",
                   "regVal (execBlock storeAdv st) rRem = rem - 1"):
        check(wanted in conj("storeAdv_runs"), f"storeAdv_runs has {wanted}")
    for wanted in ("regVal (execBlock bndSetup st) wT = bT L u",
                   "regVal (execBlock bndSetup st) wDen = bDen n L",
                   "regVal (execBlock bndSetup st) wU = u",
                   "regVal (execBlock bndSetup st) wC = bOff n L",
                   "regVal (execBlock bndSetup st) wPtr = base",
                   "regVal (execBlock bndSetup st) wRem = GB L",
                   "regVal (execBlock bndSetup st) wOK = 1",
                   "regVal (execBlock bndSetup st) wOne = 1"):
        check(wanted in conj("bndSetup_runs"), f"bndSetup_runs has {wanted}")

    # loop costs, parsed from the predecessor modules
    m = re.search(r"theorem xiLoop_runs\b.*?K = (42 \* i \+ 1) ∧", ram8, re.S)
    check(m is not None, "q18 states xiLoop cost 42 i + 1")
    xi_cost = p_subst(parse_poly(m.group(1)), "i", p_var("n"))
    check(xi_cost == p_add(p_mul(p_const(42), p_var("n")), p_const(1)), "xi cost at i = n")
    m = re.search(r"theorem lagLoop_runs\b.*?K = (28 \* j \+ 1) ∧", ram9, re.S)
    check(m is not None, "q19 states lagLoop cost 28 j + 1")
    lag_cost = p_subst(parse_poly(m.group(1)), "j", p_var("L"))
    check(lag_cost == p_add(p_mul(p_const(28), p_var("L")), p_const(1)), "lag cost at j = L")
    m = re.search(r"theorem bndLoop_runs\b.*?K = (48 \* \(GB L - i\) \+ 1) ∧", ram7, re.S)
    check(m is not None, "q17 states bndLoop cost 48 (GB - i) + 1")
    bnd_cost = p_subst(parse_poly(m.group(1)), "i", p_const(0))
    check(bnd_cost == p_add(p_mul(p_const(48), p_var("G")), p_const(1)), "bnd cost at i = 0")

    # recompute the costs from the parsed trees
    memo: dict[str, Poly] = {}

    def code_cost(node) -> Poly:
        kind = node[0]
        if kind == "block":
            return p_const(block_cost[node[1]])
        if kind == "seq":
            return p_add(p_add(p_const(1), code_cost(node[1])), code_cost(node[2]))
        if kind == "atom":
            name = node[1]
            if name in memo:
                return memo[name]
            if name == "xiLoop":
                out = xi_cost
            elif name == "lagLoop":
                out = lag_cost
            elif name == "bndLoop":
                out = bnd_cost
            else:
                out = code_cost(trees[name])
            memo[name] = out
            return out
        if kind == "loop":
            body = code_cost(node[2])
            out = p_add(p_mul(p_add(p_const(1), body),
                              p_add(p_var("G"), p_mul(p_const(-1), p_var("i")))), p_const(1))
            return out
        raise Fail(f"cannot cost {node}")

    prelag_cost = code_cost(trees["preLag"])
    body_cost = code_cost(trees["drvBody"])
    drvloop_cost = code_cost(trees["drvLoop"])
    stage_cost = p_subst(code_cost(trees["bndStage"]), "i", p_const(0))

    # the stated costs
    stmt = theorem_stmt(text, "preLag_runs")
    m = re.search(r"Runs preLag st t \(([^()]*)\)", stmt)
    check(m is not None and parse_poly(m.group(1)) == prelag_cost, "stated preLag cost")
    stmt = theorem_stmt(text, "drvStep")
    m = re.search(r"Runs drvBody st t \(([^()]*)\)", stmt)
    check(m is not None and parse_poly(m.group(1)) == body_cost, "stated drvStep cost")
    stmt = theorem_stmt(text, "drvLoop_runs")
    m = re.search(r"K = (.+?) ∧", stmt)
    check(m is not None and parse_poly(m.group(1)) == drvloop_cost, "stated drvLoop cost")
    stmt = theorem_stmt(text, "bndStage_runs")
    m = re.search(r"K = (.+?) ∧", stmt)
    check(m is not None and parse_poly(m.group(1)) == stage_cost, "stated bndStage cost")

    # the O(nL) constant
    stmt = theorem_stmt(text, "bndStage_cost_le")
    m = re.search(r"\((42 \* n \+ 28 \* L \+ 114)\) \* GB L \+ 25 ≤ (\d+) \* n \* L \+ 25", stmt)
    check(m is not None, "cost bound statement parsed")
    c_claim = int(m.group(2))
    lhs = p_add(p_mul(parse_poly(m.group(1)), p_var("G")), p_const(25))
    rhs = p_add(p_mul(p_const(c_claim), p_mul(p_var("n"), p_var("L"))), p_const(25))
    check(lhs == stage_cost, "the cost bound is about the actual stage cost")
    diff = p_subst(p_add(rhs, lhs, -1), "G", p_mul(p_const(16), p_add(p_var("L"), p_const(-1))))
    cert = p_add(p_add(p_mul(p_mul(p_const(448), p_var("L")),
                              p_add(p_var("n"), p_var("L"), -1)),
                       p_mul(p_var("L"), p_add(p_mul(p_const(1824), p_var("n")), p_const(-1376)))),
                 p_add(p_mul(p_const(672), p_var("n")), p_const(1824)))
    check(diff == cert, "the exact O(nL) polynomial certificate")
    check(p_num(diff) >= 0, "certificate constant term nonnegative")
    for nn in range(2, 60):
        for LL in range(2, nn + 1):
            val = sum(c * (nn ** m.count("n")) * (LL ** m.count("L"))
                      for m, c in diff.items())
            check(val >= 0, f"cost bound at n={nn} L={LL}")
            # the certified decomposition is also nonnegative term by term
            t1 = 448 * LL * (nn - LL)
            t2 = LL * (1824 * nn - 1376)
            t3 = 672 * nn + 1824
            check(t1 >= 0 and t2 >= 0 and t3 >= 0, "certificate terms nonnegative")
            check(t1 + t2 + t3 == val, "certificate decomposition matches")

    # the coordinate map is a bijection
    for L in range(2, 9):
        gb = 16 * (L - 1)
        pairs = [(i // 16, (i % 16) // 4, (i % 16) % 4) for i in range(gb)]
        expected = [(s, a, b) for s in range(L - 1) for a in range(4) for b in range(4)]
        check(sorted(pairs) == sorted(expected), f"coordinate map bijective at L={L}")
        check(len(set(pairs)) == gb, f"coordinate map injective at L={L}")
        for i in range(gb):
            check(i % 16 % 4 == i % 4, "i%16%4 = i%4")

    # table addresses
    for L in range(2, 9):
        gb = 16 * (L - 1)
        base = 7
        addrs = [base + 2 * j for j in range(gb)] + [base + 2 * j + 1 for j in range(gb)]
        check(len(set(addrs)) == 2 * gb, f"table addresses distinct at L={L}")
        for i in range(gb):
            new = {base + 2 * i, base + 2 * i + 1}
            old = {base + 2 * j for j in range(i)} | {base + 2 * j + 1 for j in range(i)}
            check(not (new & old), f"step {i} writes fresh addresses at L={L}")
        # disjointness from the read and genome regions
        rb = base + 2 * gb
        gbreg = rb + 3 * L
        for i in range(gb):
            for addr in (base + 2 * i, base + 2 * i + 1):
                check(addr < rb, "table below the read region")
                for ii in range(3):
                    for p in range(L):
                        check(addr != rb + ii * L + p, "table disjoint from reads")
                for p in range(L):
                    check(addr != gbreg + p, "table disjoint from genome")

    # no forbidden declaration
    for bad in ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
                "extern", "implemented_by", "opaque"):
        check(re.search(r"\b" + bad + r"\b", text) is None, f"no {bad} in the module")


# ---------------------------------------------------------------------------
# mutation harness
# ---------------------------------------------------------------------------

MUTATIONS = [
    ("coordSlice opcode", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".bin .div rJ rS rTmp,", ".bin .div rJ rT rTmp,", 1),
    ("coordSlice immediate", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".imm rTmp 16,", ".imm rTmp 15,", 1),
    ("xiPre mover", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".mov rI rN,", ".mov rI rL,", 1),
    ("lagPre base", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".bin .add rT rJ rOne,", ".bin .add rT rP rOne,", 1),
    ("storeAdv source", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".store rOut rCnt,", ".store rOut rAcc,", 1),
    ("bndSetup source", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".mov wU rTwo,", ".mov wU rL,", 1),
    ("block cost", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "Runs (block coordSlice) st (execBlock coordSlice st) 13",
     "Runs (block coordSlice) st (execBlock coordSlice st) 15", 1),
    ("loop constant", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "(42 * n + 28 * L + 66) * (GB L - i) + 1",
     "(42 * n + 28 * L + 65) * (GB L - i) + 1", 1),
    ("stage constant", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "(42 * n + 28 * L + 114) * GB L + 25",
     "(42 * n + 28 * L + 113) * GB L + 25", 1),
    ("bound constant", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "≤ 2944 * n * L + 25", "≤ 2943 * n * L + 25", 1),
    ("code tree", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "(.seq (block lagPre) lagLoop)", "(.seq (block lagPre) xiLoop)", 1),
    ("register collision", "AssemblyP1/Noisy5BLGuardRAM8.lean",
     "abbrev rQ : Reg := 20", "abbrev rQ : Reg := 2", 1),
    ("DrvInv hTab odd address", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "st.mem (encode w (base + 2 * j.val + 1)) =",
     "st.mem (encode w (base + 2 * j.val + 2)) =", 1),
    ("DrvInv hTab bX -> lagCount", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "encode w (bX n L (xiSum hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)) ∧",
     "encode w (lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1) ∧", 1),
    ("DrvInv.btab base+1", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "BTabMem st base hL0 g r := by", "BTabMem st (base + 1) hL0 g r := by", 1),
    ("drvLoop_runs GB-1", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "DrvInv t n L u base rb gb g r hL0 (GB L) := by",
     "DrvInv t n L u base rb gb g r hL0 (GB L - 1) := by", 2),
    ("bndStage_runs bit = false", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "(regVal t wOK = 1 ↔ bndConjOK hn hL0 u g r = true)",
     "(regVal t wOK = 1 ↔ bndConjOK hn hL0 u g r = false)", 1),
    ("storeStep index i", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "Runs (block storeAdv) st t 13 ∧ DrvInv t n L u base rb gb g r hL0 (i + 1)",
     "Runs (block storeAdv) st t 13 ∧ DrvInv t n L u base rb gb g r hL0 i", 1),
    ("lagPre_runs rT = s", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "regVal (execBlock lagPre st) rT = s + 1 ∧",
     "regVal (execBlock lagPre st) rT = s ∧", 1),
    ("preLag_runs mem", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "t.mem = st.mem ∧", "t.mem = t.mem ∧", 1),
    ("DrvFits hBig 13000", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "hBig : 14000 * n * L < 2 ^ w", "hBig : 13000 * n * L < 2 ^ w", 1),
    ("bndStage_cost_le hLn weak", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "(hL : 2 ≤ L) (hLn : L ≤ n) :", "(hL : 2 ≤ L) (hLn : L ≤ n + 1) :", 1),
    ("GB_le_mul 15", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "theorem GB_le_mul (L : ℕ) : GB L ≤ 16 * L", "theorem GB_le_mul (L : ℕ) : GB L ≤ 15 * L", 1),
    ("coordSlice_runs rJ/15", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     "regVal (execBlock coordSlice st) rJ = i / 16",
     "regVal (execBlock coordSlice st) rJ = i / 15", 1),
    ("lagPre mod -> div", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".bin .mod rQ rQ rL,", ".bin .div rQ rQ rL,", 1),
    ("xiPre ptr -> rBase", "AssemblyP1/Noisy5BLGuardRAM10.lean",
     ".mov rPtr rRb,", ".mov rPtr rBase,", 1),
]


def load_sources():
    return (read(MODULE), read(RAM7), read(RAM8), read(RAM9))


def main() -> int:
    global CHECKS
    module, ram7, ram8, ram9 = load_sources()
    try:
        verify_module(module, ram7, ram8, ram9)
    except Fail as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    # mutation suite: every mutation must be rejected
    paths = {str(MODULE): module, str(RAM7): ram7, str(RAM8): ram8, str(RAM9): ram9}
    for label, path, old, new, count in MUTATIONS:
        key = str(ROOT / path)
        src = paths[key]
        if src.count(old) < count:
            print(f"FAIL: mutation {label} does not apply", file=sys.stderr)
            return 1
        mutated = src.replace(old, new, count)
        m_module = mutated if key == str(MODULE) else module
        m_ram7 = mutated if key == str(RAM7) else ram7
        m_ram8 = mutated if key == str(RAM8) else ram8
        m_ram9 = mutated if key == str(RAM9) else ram9
        try:
            verify_module(m_module, m_ram7, m_ram8, m_ram9)
        except Fail:
            CHECKS += 1  # the rejection itself is one passed check
            continue
        print(f"FAIL: mutation {label} was not rejected", file=sys.stderr)
        return 1
    print(f"OK: {CHECKS} checks passed, {len(MUTATIONS)} mutations rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
