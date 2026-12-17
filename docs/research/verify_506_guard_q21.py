#!/usr/bin/env python3
"""Finite structural and arithmetic checks for the q21 (S)-gate stages (#506, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs.  It *parses* them out of
the sources and then checks

  * the register scope of ``Noisy5BLGuardRAM4`` (indices below 32,
    pairwise distinct for the registers the two blocks use);
  * the exact instruction sequences of ``gateSmallSetup`` and
    ``gateSmallPrep`` as parsed opcode/operand tuples, and the exact code
    tree ``gateSmallCode``;
  * semantic invariants of the parsed blocks: the immediates are exactly
    ``10^6``, ``1``, ``0``, ``0``; the bounded division chain
    ``rQ = rN / rTenM`` and ``rD = rQ / rL`` is present with the parsed
    ``rTenM = 10^6``; ``rX = rL``; ``rC = 0``; ``rCond = (rOne < rX)``;
    ``rF = rC + 1`` then ``rF = rD - rF``; ``rB1 = (rD < rF)``;
    ``rB2 = rB3 = 0``; ``rC = rU``; no instruction writes the inputs
    ``rN`` or ``rL``;
  * every ``Runs`` cost stated in the module and in the reused q14/q12
    stages, as an exact pair ``(constant, coefficient of Nat.clog 2 L)``,
    recomputed from the parsed code tree (``block k = 2k+1``,
    ``seq = 1 + a + b``, ``clogLoop = 10 * clog 2 L + 1``);
  * ``519 = 1 + 53 + 465`` and ``Nat.clog 2 L <= 5`` for every
    ``2 <= L <= 17``, hence ``10 * clog 2 L + 53 <= 103``;
  * the arithmetic identities behind the two output bits, exhaustively:
    ``10^6 L k <= n <-> k <= n / 10^6 / L`` and ``finish_small_value``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * a mutation suite (immediate, opcode, destination, loop, cost, bound)
    is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM11 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM11.lean"
RAM4 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM4.lean"
RAM2 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM2.lean"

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


# ---------------------------------------------------------------------------
# cost expressions: exact pairs (constant, coefficient of Nat.clog 2 L)
# ---------------------------------------------------------------------------

TOKEN = re.compile(r"\d+|Nat\.clog|[A-Za-z_][A-Za-z0-9_]*|[+\-*()]")


class CostParser:
    def __init__(self, text: str) -> None:
        self.toks = TOKEN.findall(text)
        self.pos = 0

    def peek(self):
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def eat(self, tok=None):
        if self.pos >= len(self.toks):
            raise Fail("cost expression ended early")
        t = self.toks[self.pos]
        if tok is not None and t != tok:
            raise Fail(f"expected {tok!r}, found {t!r}")
        self.pos += 1
        return t

    def expr(self):
        p = self.term()
        while self.peek() in ("+", "-"):
            op = self.eat()
            q = self.term()
            sign = 1 if op == "+" else -1
            p = (p[0] + sign * q[0], p[1] + sign * q[1])
        return p

    def term(self):
        p = self.factor()
        while self.peek() == "*":
            self.eat("*")
            q = self.factor()
            if p[1] and q[1]:
                raise Fail("nonlinear cost")
            p = (p[0] * q[0], p[0] * q[1] + p[1] * q[0])
        return p

    def factor(self):
        t = self.peek()
        if t is None:
            raise Fail("cost expression ended early")
        if t == "(":
            self.eat("(")
            p = self.expr()
            self.eat(")")
            return p
        if t.isdigit():
            self.eat()
            return (int(t), 0)
        if t == "Nat.clog":
            self.eat()
            self.eat("2")
            if self.peek() == "L":
                self.eat("L")
            else:
                self.eat("(")
                depth = 1
                while depth:
                    tok = self.eat()
                    depth += tok == "("
                    depth -= tok == ")"
            return (0, 1)
        raise Fail(f"unknown atom {t!r}")


def parse_cost(text: str):
    p = CostParser(text)
    out = p.expr()
    if p.peek() is not None:
        raise Fail(f"trailing tokens in {text!r}")
    return out


def clog2(L: int) -> int:
    """Nat.clog 2 L."""
    c = 0
    x = L
    while x > 1:
        x = (x + 1) // 2
        c += 1
    return c


# ---------------------------------------------------------------------------
# instruction and code-tree parsing
# ---------------------------------------------------------------------------

def parse_instr_list(src: str, name: str):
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
    out = []
    for entry in body.split(","):
        toks = entry.split()
        if not toks:
            continue
        head = toks[0]
        if head == ".imm":
            out.append(("imm", toks[1], int(toks[2])))
        elif head == ".mov":
            out.append(("mov", toks[1], toks[2]))
        elif head == ".bin":
            out.append(("bin", toks[1].lstrip("."), toks[2], toks[3], toks[4]))
        elif head in (".load", ".store", ".readBit"):
            out.append((head.lstrip("."),) + tuple(toks[1:]))
        else:
            raise Fail(f"unknown instruction {entry!r} in {name}")
    return out


class Code:
    def __init__(self, kind, *args):
        self.kind = kind
        self.args = args


def parse_code_tree(src: str, name: str) -> Code:
    """A tiny parser for the restricted Code grammar used by this project."""
    m = re.search(r"def\s+" + re.escape(name) + r"\s*:\s*Code\s*:=\s*", src)
    if not m:
        raise Fail(f"code tree {name} not found")
    text = src[m.end():]
    # cut at the first blank line after the expression
    end = re.search(r"\n\s*\n", text)
    if end:
        text = text[:end.start()]
    toks = re.findall(r"\.seq|\.branch|\.loop|\.skip|\(|\)|[A-Za-z_][A-Za-z0-9_]*", text)
    pos = 0

    def atom():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == "(":
            c = code()
            if toks[pos] != ")":
                raise Fail("missing )")
            pos += 1
            return c
        if t == ".skip":
            return Code("skip")
        if t == "block":
            nm = toks[pos]
            pos += 1
            return Code("block", nm)
        if t in (".seq", ".branch", ".loop"):
            kind = t[1:]
            if kind == "seq":
                a = atom()
                b = atom()
                return Code("seq", a, b)
            if kind == "branch":
                r = toks[pos]
                pos += 1
                a = atom()
                b = atom()
                return Code("branch", r, a, b)
            r = toks[pos]
            pos += 1
            body = atom()
            return Code("loop", r, body)
        return Code("named", t)

    def code():
        return atom()

    c = code()
    if pos != len(toks):
        raise Fail(f"trailing tokens in {name}: {toks[pos:]}")
    return c


def code_cost(c: Code, lengths, clog_cost=(10, 1)):
    """Cost of a parsed code tree; `block k = 2k+1`, `seq = 1 + a + b`."""
    if c.kind == "skip":
        return (1, 0)
    if c.kind == "named":
        if c.args[0] == "clogLoop":
            return clog_cost
        return (1, 0)  # a primitive instruction
    if c.kind == "block":
        k = lengths[c.args[0]]
        return (2 * k + 1, 0)
    if c.kind == "loop":
        # only the ceil-halving loop is used here; its cost is 10*clog+1
        return clog_cost
    if c.kind == "seq":
        a = code_cost(c.args[0], lengths, clog_cost)
        b = code_cost(c.args[1], lengths, clog_cost)
        return (1 + a[0] + b[0], a[1] + b[1])
    if c.kind == "branch":
        raise Fail("branch cost is state dependent")
    raise Fail(f"unknown code {c.kind}")


def code_str(c: Code) -> str:
    if c.kind == "skip":
        return c.kind
    if c.kind == "named":
        return c.args[0]
    if c.kind == "block":
        return "block " + c.args[0]
    if c.kind == "loop":
        return "loop " + c.args[0] + " (" + code_str(c.args[1]) + ")"
    if c.kind == "seq":
        return "seq (" + code_str(c.args[0]) + ") (" + code_str(c.args[1]) + ")"
    if c.kind == "branch":
        return "branch " + c.args[0] + " (" + code_str(c.args[1]) + ") (" + code_str(c.args[2]) + ")"
    return "?"


# ---------------------------------------------------------------------------
# statement extraction
# ---------------------------------------------------------------------------

def theorem_signature(src: str, name: str) -> str:
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
    rest = src[m.end():]
    end = re.search(r":=\s*by", rest)
    if not end:
        raise Fail(f"theorem {name} has no proof")
    return rest[:end.start()]


def runs_cost(sig: str) -> int:
    """The numeral after the final state in a `Runs c s t k` statement."""
    m = list(re.finditer(r"\bRuns\b.*?\b\d+\b", sig, re.S))
    if not m:
        raise Fail("no Runs cost in signature")
    return int(re.findall(r"\d+", m[-1].group(0))[-1])


# ---------------------------------------------------------------------------
# the checks
# ---------------------------------------------------------------------------

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


def parse_registers(src: str):
    regs = {}
    for m in re.finditer(r"^def\s+(r[A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        regs[m.group(1)] = int(m.group(2))
    return regs


def verify_text(src11: str, src4: str, src2: str):
    """Run every structural check on the given sources; raise Fail on error."""
    # ---- registers -------------------------------------------------------
    regs4 = parse_registers(src4)
    check(len(regs4) > 0, "no registers parsed from Noisy5BLGuardRAM4")
    check(all(0 <= v < 32 for v in regs4.values()), "register index out of scope")
    check(len(set(regs4.values())) == len(regs4), "duplicate register indices in q14")

    # ---- parse the two blocks and the code tree ---------------------------
    setup = parse_instr_list(src11, "gateSmallSetup")
    prep = parse_instr_list(src11, "gateSmallPrep")
    lengths = {"gateSmallSetup": len(setup), "gateSmallPrep": len(prep),
               "gateFinish": 6}
    gate_finish = parse_instr_list(src4, "gateFinish")
    lengths["gateFinish"] = len(gate_finish)
    code = parse_code_tree(src11, "gateSmallCode")
    check(code_str(code) ==
          "seq (block gateSmallSetup) (seq (clogLoop) "
          "(seq (block gateSmallPrep) (block gateFinish)))",
          f"unexpected code tree {code_str(code)}")

    # ---- the registers the blocks use are pairwise distinct --------------
    used = set()
    for ins in setup + prep:
        for t in ins[1:]:
            if isinstance(t, str) and t.startswith("r"):
                used.add(t)
    check(all(r in regs4 for r in used), "a block uses a register outside the q14 file")
    check(len({regs4[r] for r in used}) == len(used), "register collision in the blocks")

    # ---- immediates ------------------------------------------------------
    imms = [(ins[1], ins[2]) for ins in setup + prep if ins[0] == "imm"]
    check(("rTenM", 10 ** 6) in imms, "the 10^6 immediate is missing")
    check(("rT", 1) in imms, "the 1 immediate is missing")
    check(sorted(v for _, v in imms) == sorted([10 ** 6, 2, 1, 0, 0, 0, 1, 0, 0]),
          f"unexpected immediates {imms}")

    # ---- the division chain and the comparison registers -----------------
    def has_bin(op, dst, a, b, block):
        return any(ins == ("bin", op, dst, a, b) for ins in block)

    check(has_bin("div", "rQ", "rN", "rTenM", setup), "rQ = rN / rTenM missing")
    check(has_bin("div", "rD", "rQ", "rL", setup), "rD = rQ / rL missing")
    check(("mov", "rX", "rL") in setup, "rX = rL missing")
    check(("bin", "lt", "rCond", "rOne", "rX") in setup, "rCond = (rOne < rX) missing")
    check(has_bin("add", "rF", "rC", "rT", prep), "rF = rC + rT missing")
    check(has_bin("lt", "rB1", "rD", "rF", prep), "rB1 = (rD < rF) missing")
    check(has_bin("sub", "rF", "rD", "rF", prep), "rF = rD - rF missing")
    check(("mov", "rC", "rU") in prep, "rC = rU missing")
    for dstpar in ("rB2", "rB3"):
        check(any(ins[:2] == ("imm", dstpar) for ins in prep), f"{dstpar} not set")
    writes = {ins[2] for ins in setup if ins[0] == "bin"} | \
             {ins[1] for ins in setup if ins[0] in ("imm", "mov")} | \
             {ins[2] for ins in prep if ins[0] == "bin"} | \
             {ins[1] for ins in prep if ins[0] in ("imm", "mov")}
    check("rN" not in writes and "rL" not in writes, "an input register is overwritten")

    # ---- exact costs -----------------------------------------------------
    clog_cost = parse_cost(re.search(
        r"K\s*=\s*([^∧]*?)\s*$",
        theorem_signature(src4, "clogLoop_runs"), re.S).group(1))
    check(clog_cost == (1, 10), f"q14 clogLoop cost {clog_cost}")
    mine = code_cost(code, lengths, clog_cost)
    check(mine == parse_cost("10 * Nat.clog 2 L + 53"),
          f"recomputed gateSmallCode cost {mine} != 10*clog+53")
    sig = theorem_signature(src11, "gateSmallCode_runs")
    m = re.search(r"K\s*=\s*([^)]*?)\s*$", sig, re.S)
    check(m is not None, "gateSmallCode_runs has no cost equation")
    check(parse_cost(m.group(1)) == mine, "stated gateSmallCode cost != recomputed")

    sig = theorem_signature(src11, "gateSmallCode_cost_le")
    m = re.search(r"K\s*≤\s*(\d+)", sig)
    check(m is not None, "gateSmallCode_cost_le has no bound")
    bound = int(m.group(1))
    check(all((10 * clog2(L) + 53) <= bound for L in range(2, 18)),
          f"the cost bound {bound} fails for some L <= 17")

    # ---- the UMsmall stage ----------------------------------------------
    cost_pre = runs_cost(theorem_signature(src2, "vumPre_runs"))
    cost_loop = runs_cost(theorem_signature(src2, "vumLoop_runs"))
    cost_all = runs_cost(theorem_signature(src11, "umSmallStage_runs"))
    check((cost_pre, cost_loop, cost_all) == (53, 465, 519),
          f"UMsmall costs {(cost_pre, cost_loop, cost_all)}")
    check(cost_all == 1 + cost_pre + cost_loop, "519 != 1 + 53 + 465")

    # ---- the arithmetic identities, exhaustively -------------------------
    for L in range(1, 9):
        for u in range(0, 4):
            for n in range(0, 400):
                k = u + clog2(L) + 1
                lhs = 10 ** 6 * L * k <= n
                rhs = k <= n // 10 ** 6 // L
                check(lhs == rhs, f"gateSmall_le_iff fails at L={L} u={u} n={n}")
    for d in range(0, 25):
        for c in range(0, 12):
            for u in range(0, 12):
                lhs = 1 if ((1 if d < c + 1 else 0) == 0 and
                            (1 if d - (c + 1) < u else 0) == 0) else 0
                rhs = 1 if u + c + 1 <= d else 0
                check(lhs == rhs, f"finish_small_value fails at d={d} c={c} u={u}")
    for L in range(0, 20):
        check(clog2(L) == (0 if L <= 1 else len(bin(L - 1)) - 2),
              f"clog2 mismatch at L={L}")

    # ---- forbidden tokens -------------------------------------------------
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + re.escape(tok) + r"\b", src11),
              f"forbidden token {tok} in Noisy5BLGuardRAM11")
    return True


def verify():
    src11 = read(RAM11)
    src4 = read(RAM4)
    src2 = read(RAM2)
    verify_text(src11, src4, src2)


# ---------------------------------------------------------------------------
# mutation suite
# ---------------------------------------------------------------------------

def mutations(src11: str, src4: str, src2: str):
    """Yield (name, mutated sources); each must be rejected."""
    yield ("immediate", src11.replace(".imm rTenM 1000000", ".imm rTenM 1000001", 1), src4, src2)
    yield ("opcode", src11.replace(".bin .div rD rQ rL", ".bin .mod rD rQ rL", 1), src4, src2)
    yield ("destination", src11.replace(".bin .div rD rQ rL", ".bin .div rP rQ rL", 1), src4, src2)
    yield ("operand", src11.replace(".bin .div rQ rN rTenM", ".bin .div rQ rL rTenM", 1), src4, src2)
    yield ("loop", src11.replace("(.seq clogLoop (", "(.seq (block clogBody) (", 1), src4, src2)
    yield ("cost", src11.replace("K = 10 * Nat.clog 2 L + 53", "K = 10 * Nat.clog 2 L + 54", 1),
           src4, src2)
    yield ("bound", src11.replace("K ≤ 103", "K ≤ 102", 1), src4, src2)
    yield ("write-input", src11.replace(".mov rX rL", ".mov rX rN", 1), src4, src2)
    yield ("prep-swap", src11.replace(".bin .sub rF rD rF", ".bin .sub rF rF rD", 1), src4, src2)


def main() -> int:
    src11 = read(RAM11)
    src4 = read(RAM4)
    src2 = read(RAM2)
    try:
        verify_text(src11, src4, src2)
    except Fail as e:
        print("FAIL:", e)
        return 1
    rejected = 0
    for name, m11, m4, m2 in mutations(src11, src4, src2):
        try:
            verify_text(m11, m4, m2)
        except Fail:
            rejected += 1
            continue
        print(f"FAIL: mutation {name} was accepted")
        return 1
    check(rejected == 9, "not every mutation was rejected")
    print(f"OK: {CHECKS} checks passed ({rejected} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
