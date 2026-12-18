#!/usr/bin/env python3
"""Finite structural and arithmetic checks for the q22 smallLinOK stages (#506, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the sources and then checks

  * the register scope of ``Noisy5BLGuardRAM4``/``Noisy5BLGuardRAM7`` and
    the local ``abbrev`` aliases of ``Noisy5BLGuardRAM12`` (each resolves to
    an index below 32; the registers used together in one block are
    pairwise distinct);
  * the exact instruction sequences of ``bsmallPrep``, ``tauNumPrep`` and
    ``linDenPrep`` as parsed opcode/operand tuples, and the exact code tree
    ``bsmallCode = .seq (block bsmallPrep) clogLoop``;
  * the full declarations (binders and type) of every registered endpoint,
    compared verbatim after whitespace normalisation -- not by substring;
  * the exact target of every local register alias, the full declarations
    (statement and body) of the stage definitions ``linD``/``linT``/
    ``linDen``/``linPass``, and the three length lemmas;
  * the exact list of ``#print axioms AssemblyP1.Noisy5BLGuardRAM12.*``
    registrations in ``AssemblyP1.lean``;
  * every ``Runs`` cost stated in the module, recomputed from the parsed
    programs (``block k = 2k+1``, ``seq = 1 + a + b``,
    ``clogLoop = 10 * clog 2 x + 1``): ``bsmallCode`` costs
    ``10 * clog 2 ((2L+c-1)/c) + 19``, ``tauNumPrep`` costs ``11``,
    ``linDenPrep`` costs ``5`` and the reused q20 comparison block costs
    ``15``;
  * the arithmetic behind the stages, exhaustively for ``2 <= L <= 17`` and
    ``1 <= c <= L``: ``(2L+c-1)/c <= 2L``, ``clog 2 ((2L+c-1)/c) <= 6`` and
    the cost is at most ``79``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * a mutation suite (program, cost, bound and statement mutations) is
    rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM12 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM12.lean"
RAM7 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM7.lean"
RAM4 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM4.lean"
AP1 = ROOT / "AssemblyP1.lean"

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

    def __eq__(self, other):
        return self.kind == other.kind and self.args == other.args

    def __repr__(self):
        return code_str(self)


def parse_code_tree(src: str, name: str) -> Code:
    m = re.search(r"def\s+" + re.escape(name) + r"\s*:\s*Code\s*:=\s*", src)
    if not m:
        raise Fail(f"code tree {name} not found")
    text = src[m.end():]
    end = re.search(r"\n\s*\n", text)
    if end:
        text = text[:end.start()]
    toks = re.findall(r"\.seq|\.branch|\.loop|\.skip|\(|\)|[A-Za-z_][A-Za-z0-9_]*", text)
    pos = 0

    def atom():
        nonlocal pos
        if pos >= len(toks):
            raise Fail("code tree ended early")
        t = toks[pos]
        pos += 1
        if t == "(":
            c = code()
            if pos >= len(toks) or toks[pos] != ")":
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
            if t == ".seq":
                return Code("seq", atom(), atom())
            if t == ".branch":
                r = toks[pos]
                pos += 1
                return Code("branch", r, atom(), atom())
            r = toks[pos]
            pos += 1
            return Code("loop", r, atom())
        return Code("named", t)

    def code():
        return atom()

    c = code()
    if pos != len(toks):
        raise Fail(f"trailing tokens in {name}: {toks[pos:]}")
    return c


def code_str(c: Code) -> str:
    if c.kind in ("skip", "named"):
        return c.args[0] if c.kind == "named" else c.kind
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
# register aliases
# ---------------------------------------------------------------------------

def parse_registers(src: str):
    regs = {}
    for m in re.finditer(r"^def\s+(r[A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        regs[m.group(1)] = int(m.group(2))
    for m in re.finditer(r"^abbrev\s+([A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        regs[m.group(1)] = int(m.group(2))
    return regs


def parse_aliases(src: str):
    out = {}
    for m in re.finditer(r"^abbrev\s+([A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(.+?)\s*$", src, re.M):
        out[m.group(1)] = m.group(2)
    return out


def resolve(aliases, regs4, regs7, name: str) -> int:
    seen = set()
    cur = name
    while True:
        if cur.startswith("AssemblyP1.Noisy5BLGuardRAM4."):
            return regs4[cur.split(".")[-1]]
        if cur.startswith("AssemblyP1.Noisy5BLGuardRAM7."):
            return regs7[cur.split(".")[-1]]
        if cur in regs4:
            return regs4[cur]
        if cur in regs7:
            return regs7[cur]
        if cur.isdigit():
            return int(cur)
        if cur in seen or cur not in aliases:
            raise Fail(f"cannot resolve register {name} (at {cur})")
        seen.add(cur)
        cur = aliases[cur]


# ---------------------------------------------------------------------------
# statements
# ---------------------------------------------------------------------------

def theorem_signature(src: str, name: str) -> str:
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
    rest = src[m.end():]
    end = re.search(r":=", rest)
    if not end:
        raise Fail(f"theorem {name} has no body")
    return norm(rest[:end.start()])


def def_text(src: str, name: str) -> str:
    """The full declaration of a `def`, up to the next blank line."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"definition {name} not found")
    rest = src[m.start():]
    end = rest.find("\n\n")
    if end < 0:
        end = len(rest)
    return norm(rest[:end])


EXPECTED = {
    "smallOK_eq_linPass":
        "{L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) "
        "(w : Kmer L) (r : Fin n → DNARead L) : smallOK hn hL hL2 u g w r = "
        "linPass hn hL hL2 u g w r",
    "linPass_bit":
        "{L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) "
        "(w : Kmer L) (r : Fin n → DNARead L) : (if linPass hn hL hL2 u g w r = true "
        "then 1 else 0) = (if linD hn hL hL2 g w r ^ 2 * (L * n) ≤ linT hn hL u g w * "
        "linDen hn hL hL2 g w r ^ 2 then 1 else 0)",
    "linCmp_runs":
        "{L n u : ℕ} (s : State (width n L)) (hgate : gate L u n = true) (hL : 2 ≤ L) "
        "(hu : 3 ≤ u) (hn : 0 < n) (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L) "
        "(r : Fin n → DNARead L) (hD : regVal s rD = linD hn (by omega) hL g w r) "
        "(hN : regVal s rN = L * n) (hT : regVal s rT = linT hn (by omega) u g w) "
        "(hDen : regVal s rDen = linDen hn (by omega) hL g w r) : ∃ t, "
        "Runs (block bndCmp) s t 15 ∧ regVal t rBit = "
        "(if smallOK hn (by omega) hL u g w r then 1 else 0)",
    "bsmallPrep_spec":
        "{w : ℕ} (s : State w) {c L : ℕ} (hc0 : 0 < c) (hcL : c ≤ L) "
        "(hCnt : regVal s bCnt = c) (hL : regVal s bL = L) "
        "(hw : 3 * L + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) : "
        "regVal (execBlock bsmallPrep s) bX = (2 * L + c - 1) / c ∧ "
        "regVal (execBlock bsmallPrep s) bC = 0 ∧ "
        "regVal (execBlock bsmallPrep s) bCond = (if 1 < (2 * L + c - 1) / c then 1 else 0) ∧ "
        "regVal (execBlock bsmallPrep s) bOne = 1 ∧ "
        "regVal (execBlock bsmallPrep s) bTwo = 2",
    "div_bsmall_le":
        "(L c : ℕ) (hc : 0 < c) : (2 * L + c - 1) / c ≤ 2 * L",
    "Bsmall_eq_clog":
        "{L : ℕ} (hL : 0 < L) (g : DNARead L) (w : Kmer L) : Bsmall hL g w = "
        "Nat.clog 2 ((2 * L + countSmall hL g w - 1) / countSmall hL g w)",
    "bsmallCode_runs":
        "{w : ℕ} (s : State w) {c L : ℕ} (hc0 : 0 < c) (hcL : c ≤ L) "
        "(hCnt : regVal s bCnt = c) (hL : regVal s bL = L) "
        "(hw : 3 * L + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) : ∃ t K, Runs bsmallCode s t K ∧ "
        "regVal t bC = Nat.clog 2 ((2 * L + c - 1) / c) ∧ "
        "K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 19",
    "bsmallCode_cost_le":
        "{L c : ℕ} (hL : L ≤ 17) (hc0 : 0 < c) {K : ℕ} "
        "(hK : K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 19) : K ≤ 79",
    "tauNumPrep_spec":
        "{w : ℕ} (s : State w) {c u B : ℕ} (hCnt : regVal s tCnt = c) "
        "(hOne : regVal s tOne = 1) (hU : regVal s tU = u) (hB : regVal s tB = B) "
        "(h1 : c + 1 < 2 ^ w) (h2 : u + B < 2 ^ w) (h3 : (c + 1) * (u + B) < 2 ^ w) "
        "(h4 : 100000 < 2 ^ w) (h5 : (c + 1) * (u + B) * 100000 < 2 ^ w) : "
        "regVal (execBlock tauNumPrep s) tT = 10 ^ 5 * (c + 1) * (u + B)",
    "linDenPrep_spec":
        "{w : ℕ} (s : State w) {L n B2 : ℕ} (hL : regVal s tL = L) "
        "(hN : regVal s tN = n) (hB2 : regVal s tB2 = B2) (h1 : L * n < 2 ^ w) "
        "(h2 : L * n * B2 < 2 ^ w) : regVal (execBlock linDenPrep s) tDen = L * n * B2",
    "tauNum_fits":
        "{L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) "
        "(_hn : 0 < n) (_h17 : L ≤ 17) (g : DNARead L) (w : Kmer L) : "
        "countSmall (by omega : 0 < L) g w + 1 < 2 ^ width n L ∧ "
        "u + Bsmall (by omega : 0 < L) g w < 2 ^ width n L ∧ "
        "(countSmall (by omega : 0 < L) g w + 1) * "
        "(u + Bsmall (by omega : 0 < L) g w) < 2 ^ width n L ∧ "
        "100000 < 2 ^ width n L ∧ "
        "(countSmall (by omega : 0 < L) g w + 1) * "
        "(u + Bsmall (by omega : 0 < L) g w) * 100000 < 2 ^ width n L",
    "tauNumStage_runs":
        "{L n u : ℕ} (s : State (width n L)) (hgate : gate L u n = true) "
        "(hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n) (h17 : L ≤ 17) (g : DNARead L) "
        "(w : Kmer L) (hCnt : regVal s tCnt = countSmall (by omega : 0 < L) g w) "
        "(hOne : regVal s tOne = 1) (hU : regVal s tU = u) "
        "(hB : regVal s tB = Bsmall (by omega : 0 < L) g w) : ∃ t, "
        "Runs (block tauNumPrep) s t 11 ∧ "
        "regVal t tT = (tauLinSq hn (by omega) u g w).num",
}

# The stage definitions themselves, pinned in full (declaration and body).
EXPECTED_DEFS = {
    "linD":
        "def linD {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (g : DNARead L) "
        "(w : Kmer L) (r : Fin n → DNARead L) : ℕ := "
        "(diffSmall hn hL hL2 g w r).num.natAbs",
    "linT":
        "def linT {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L) "
        "(w : Kmer L) : ℕ := (tauLinSq hn hL u g w).num.natAbs",
    "linDen":
        "def linDen {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (g : DNARead L) "
        "(w : Kmer L) (r : Fin n → DNARead L) : ℕ := (diffSmall hn hL hL2 g w r).den",
    "linPass":
        "def linPass {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ) "
        "(g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) : Bool := "
        "decide (linD hn hL hL2 g w r ^ 2 * (L * n) ≤ "
        "linT hn hL u g w * linDen hn hL hL2 g w r ^ 2)",
}

# The length lemmas the cost arithmetic rewrites with.
EXPECTED_LENGTHS = {
    "bsmallPrep_length": "bsmallPrep.length = 8",
    "tauNumPrep_length": "tauNumPrep.length = 5",
    "linDenPrep_length": "linDenPrep.length = 2",
}

# Local register aliases: each must resolve to the same index as its target.
EXPECTED_ALIASES = {
    "bL": "AssemblyP1.Noisy5BLGuardRAM4.rL",
    "bOne": "AssemblyP1.Noisy5BLGuardRAM4.rOne",
    "bTwo": "AssemblyP1.Noisy5BLGuardRAM4.rTwo",
    "bX": "AssemblyP1.Noisy5BLGuardRAM4.rX",
    "bC": "AssemblyP1.Noisy5BLGuardRAM4.rC",
    "bCond": "AssemblyP1.Noisy5BLGuardRAM4.rCond",
    "bT": "AssemblyP1.Noisy5BLGuardRAM4.rT",
    "bCnt": "23",
    "tCnt": "bCnt",
    "tOne": "bOne",
    "tU": "AssemblyP1.Noisy5BLGuardRAM4.rU",
    "tB": "bC",
    "tT": "AssemblyP1.Noisy5BLGuardRAM7.rT",
    "tDen": "AssemblyP1.Noisy5BLGuardRAM7.rDen",
    "tL": "bL",
    "tN": "AssemblyP1.Noisy5BLGuardRAM7.rN",
    "tB2": "26",
    "tTmp": "24",
    "tTmp2": "25",
}

# The registered endpoints in AssemblyP1.lean, in file order.
ENDPOINTS = [
    "smallOK_eq_linPass", "linPass_bit", "linCmp_runs", "div_bsmall_le",
    "Bsmall_eq_clog", "bsmallPrep_spec", "bsmallCode_runs", "bsmallCode_cost_le",
    "tauNumPrep_spec", "linDenPrep_spec", "tauNum_fits", "tauNumStage_runs",
]

PROGRAMS = {
    "bsmallPrep": [
        ("imm", "bTwo", 2),
        ("imm", "bOne", 1),
        ("bin", "mul", "bX", "bTwo", "bL"),
        ("bin", "add", "bX", "bX", "bCnt"),
        ("bin", "sub", "bX", "bX", "bOne"),
        ("bin", "div", "bX", "bX", "bCnt"),
        ("imm", "bC", 0),
        ("bin", "lt", "bCond", "bOne", "bX"),
    ],
    "tauNumPrep": [
        ("bin", "add", "tTmp", "tCnt", "tOne"),
        ("bin", "add", "tTmp2", "tU", "tB"),
        ("bin", "mul", "tTmp", "tTmp", "tTmp2"),
        ("imm", "tTmp2", 100000),
        ("bin", "mul", "tT", "tTmp", "tTmp2"),
    ],
    "linDenPrep": [
        ("bin", "mul", "tDen", "tL", "tN"),
        ("bin", "mul", "tDen", "tDen", "tB2"),
    ],
}


def clog2(x: int) -> int:
    c = 0
    while x > 1:
        x = (x + 1) // 2
        c += 1
    return c


# ---------------------------------------------------------------------------
# the checks
# ---------------------------------------------------------------------------

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


def verify_text(src12: str, src4: str, src7: str, srcap1: str):
    regs4 = parse_registers(src4)
    regs7 = parse_registers(src7)
    aliases = parse_aliases(src12)
    check(len(regs4) > 0 and len(regs7) > 0, "no registers parsed from the stage files")
    check(all(0 <= v < 32 for v in regs4.values()), "q14 register index out of scope")
    check(all(0 <= v < 32 for v in regs7.values()), "q20 register index out of scope")

    # every alias resolves and is in scope
    resolved = {a: resolve(aliases, regs4, regs7, a) for a in aliases}
    check(all(0 <= v < 32 for v in resolved.values()), "alias register index out of scope")

    # programs, exactly as intended
    parsed = {}
    for name, expected in PROGRAMS.items():
        got = parse_instr_list(src12, name)
        check(got == expected, f"{name} instructions {got} != {expected}")
        parsed[name] = got

    # register use inside each block is pairwise distinct
    for name, ins in parsed.items():
        used = set()
        for entry in ins:
            for t in entry[1:]:
                if isinstance(t, str) and (t[0] == "r" or t in aliases):
                    used.add(t)
        check(len({resolved[u] for u in used}) == len(used), f"register collision in {name}")

    # code tree
    code = parse_code_tree(src12, "bsmallCode")
    check(code_str(code) == "seq (block bsmallPrep) (clogLoop)",
          f"bsmallCode is {code_str(code)}")

    # costs recomputed from the parsed programs
    len_prep = len(parsed["bsmallPrep"])
    cost_prep = 2 * len_prep + 1
    check(cost_prep == 17, f"bsmallPrep block cost {cost_prep} != 17")
    check(1 + cost_prep + 1 == 19, "the seq dispatch arithmetic changed")
    check(2 * len(parsed["tauNumPrep"]) + 1 == 11, "tauNumPrep block cost != 11")
    check(2 * len(parsed["linDenPrep"]) + 1 == 5, "linDenPrep block cost != 5")
    bnd_cmp = parse_instr_list(src7, "bndCmp")
    check(2 * len(bnd_cmp) + 1 == 15, "bndCmp block cost != 15")

    # full declarations, verbatim
    for name, expected in EXPECTED.items():
        got = theorem_signature(src12, name)
        check(got == norm(expected), f"statement of {name} changed:\n  got {got}")

    # the length lemmas the cost arithmetic rewrites with
    for name, expected in EXPECTED_LENGTHS.items():
        got = theorem_signature(src12, name).removeprefix(":").strip()
        check(got == expected, f"statement of {name} changed:\n  got {got}")

    # the stage definitions, declaration and body
    for name, expected in EXPECTED_DEFS.items():
        got = def_text(src12, name)
        check(got == norm(expected), f"definition of {name} changed:\n  got {got}")

    # alias targets, resolved through the same register tables
    check(set(aliases) == set(EXPECTED_ALIASES),
          f"alias set changed: {sorted(set(aliases) ^ set(EXPECTED_ALIASES))}")
    for name, target in EXPECTED_ALIASES.items():
        check(resolve(aliases, regs4, regs7, name) ==
              resolve(aliases, regs4, regs7, target),
              f"alias {name} no longer resolves to {target}")

    # the registered endpoints in AssemblyP1.lean, exactly and in order
    registered = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM12\.([A-Za-z0-9_]+)\s*$",
        srcap1, re.M)
    check(registered == ENDPOINTS,
          f"registered endpoints {registered} != {ENDPOINTS}")

    # the arithmetic, exhaustively on the (S) branch
    for L in range(2, 18):
        for c in range(1, L + 1):
            x = (2 * L + c - 1) // c
            check(x <= 2 * L, f"div bound fails at L={L} c={c}")
            check(clog2(x) <= 6, f"clog bound fails at L={L} c={c}")
            check(10 * clog2(x) + 19 <= 79, f"cost bound fails at L={L} c={c}")
    for x in range(0, 70):
        check((clog2(x) == (0 if x <= 1 else len(bin(x - 1)) - 2)),
              f"clog2 mismatch at {x}")

    # forbidden tokens
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + re.escape(tok) + r"\b", src12),
              f"forbidden token {tok} in Noisy5BLGuardRAM12")
    return True


def verify():
    verify_text(read(RAM12), read(RAM4), read(RAM7), read(AP1))


# ---------------------------------------------------------------------------
# mutation suite: each mutation must be rejected
# ---------------------------------------------------------------------------

def mutations(src12: str, src4: str, src7: str):
    def m12(a, b, count=1):
        return src12.replace(a, b, count)

    yield ("immediate", m12(".imm bTwo 2", ".imm bTwo 3"), src4, src7)
    yield ("opcode", m12(".bin .div bX bX bCnt", ".bin .mod bX bX bCnt"), src4, src7)
    yield ("operand", m12(".bin .mul tDen tL tN", ".bin .mul tDen tN tL"), src4, src7)
    yield ("drop-instruction", m12("   .imm bC 0,\n", ""), src4, src7)
    yield ("code-tree", m12("def bsmallCode : Code := .seq (block bsmallPrep) clogLoop",
                            "def bsmallCode : Code := .seq clogLoop (block bsmallPrep)"),
           src4, src7)
    yield ("cost-19", m12("K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 19",
                          "K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 20"), src4, src7)
    yield ("bound-79", m12("K ≤ 79", "K ≤ 78"), src4, src7)
    yield ("statement-smallOK", m12("smallOK hn hL hL2 u g w r = linPass",
                                    "umSmallConjOK hn hL u g r = linPass"), src4, src7)
    yield ("statement-tau-const", m12("tT = 10 ^ 5 * (c + 1) * (u + B)",
                                      "tT = 10 ^ 4 * (c + 1) * (u + B)"), src4, src7)
    yield ("statement-div-bound", m12("(2 * L + c - 1) / c ≤ 2 * L",
                                      "(2 * L + c - 1) / c ≤ 2 * L + 1"), src4, src7)
    yield ("statement-clog", m12("Bsmall hL g w =\n      Nat.clog 2",
                                 "Bsmall hL g w =\n      Nat.log 2"), src4, src7)
    yield ("statement-cmp-cost", m12("Runs (block bndCmp) s t 15",
                                     "Runs (block bndCmp) s t 16"), src4, src7)
    yield ("statement-prep-output", m12("regVal (execBlock bsmallPrep s) bX =",
                                        "regVal (execBlock bsmallPrep s) bL ="), src4, src7)
    yield ("statement-fits-100001",
           m12("2 ^ width n L ∧\n      100000 < 2 ^ width n L ∧",
               "2 ^ width n L ∧\n      100001 < 2 ^ width n L ∧"), src4, src7)
    yield ("statement-fits-h17", m12("(_h17 : L ≤ 17) (g : DNARead L)",
                                     "(_h17 : L ≤ 16) (g : DNARead L)"), src4, src7)
    yield ("alias-tT", m12("abbrev tT : Reg := AssemblyP1.Noisy5BLGuardRAM7.rT",
                           "abbrev tT : Reg := AssemblyP1.Noisy5BLGuardRAM7.rA"), src4, src7)
    yield ("alias-tCnt", m12("abbrev tCnt : Reg := bCnt", "abbrev tCnt : Reg := 27"),
           src4, src7)
    yield ("length-bsmallPrep",
           m12("theorem bsmallPrep_length : bsmallPrep.length = 8",
               "theorem bsmallPrep_length : bsmallPrep.length = 9"), src4, src7)
    yield ("length-tauNumPrep",
           m12("theorem tauNumPrep_length : tauNumPrep.length = 5",
               "theorem tauNumPrep_length : tauNumPrep.length = 6"), src4, src7)
    yield ("length-linDenPrep",
           m12("theorem linDenPrep_length : linDenPrep.length = 2",
               "theorem linDenPrep_length : linDenPrep.length = 3"), src4, src7)
    yield ("def-linPass-le", m12("decide (linD hn hL hL2 g w r ^ 2 * (L * n) ≤",
                                 "decide (linD hn hL hL2 g w r ^ 2 * (L * n) <"), src4, src7)


def main() -> int:
    src12 = read(RAM12)
    src4 = read(RAM4)
    src7 = read(RAM7)
    srcap1 = read(AP1)
    try:
        verify_text(src12, src4, src7, srcap1)
    except Fail as e:
        print("FAIL:", e)
        return 1
    rejected = 0
    nmut = 0
    for name, m12, m4, m7 in mutations(src12, src4, src7):
        nmut += 1
        if m12 == src12:
            print(f"FAIL: mutation {name} did not apply")
            return 1
        try:
            verify_text(m12, m4, m7, srcap1)
        except Fail:
            rejected += 1
            continue
        print(f"FAIL: mutation {name} was accepted")
        return 1
    # a dropped registration must be rejected as well
    dropline = "#print axioms AssemblyP1.Noisy5BLGuardRAM12.tauNum_fits\n"
    check(dropline in srcap1, "registration line to mutate is missing")
    nmut += 1
    try:
        verify_text(src12, src4, src7, srcap1.replace(dropline, "", 1))
    except Fail:
        rejected += 1
    else:
        print("FAIL: mutation drop-registration was accepted")
        return 1
    check(rejected == nmut, "not every mutation was rejected")
    print(f"OK: {CHECKS} checks passed ({rejected} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
