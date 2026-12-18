#!/usr/bin/env python3
"""Finite structural and arithmetic checks for the q25 support-stage starter
(#506, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source and then checks

  * the register aliases of ``Noisy5BLGuardRAM15`` against the tables of
    ``Noisy5BLGuardRAM4``, ``Noisy5BLGuardRAM7``, ``Noisy5BLGuardRAM12``,
    ``Noisy5BLGuardRAM13`` and ``Noisy5BLGuardRAM14``, each resolved to its
    exact expected index (below 32), and that the registers used together in
    ``supReload`` are pairwise distinct;
  * the exact declarations of ``memVal``, ``SupIn`` and ``SupInv`` (the
    scratch-memory accessor, the static input facts and the loop
    invariant);
  * the exact instruction sequence of ``supReload`` as parsed
    opcode/operand tuples and the exact code tree of ``supReloadCode``;
  * the full declarations (binders and type) of the nine registered
    endpoints, compared verbatim after whitespace normalisation -- not by
    substring;
  * the ``Runs`` cost identity of ``supQ24_runs``,
    ``1 + 23 + (1 + (24 L^2 + 4 L + 9) + (1 + (n (56 L + 22) + 11) + 17)) =
    24 L^2 + 4 L + n (56 L + 22) + 63``, for every ``2 <= L <= 17`` and
    ``1 <= n <= 64``, and the declared ``supReload.length = 11``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the exact ordered registration list in ``AssemblyP1.lean``;
  * a mutation suite (immediate, opcode, operand, dropped instruction,
    code tree, cost, statement and registration mutations) is rejected.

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
    for m in (4, 7, 12, 13, 14, 15)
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
# instruction and code-tree parsing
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
    toks = re.findall(r"\.seq|\.branch|\.loop|\.skip|[A-Za-z0-9_]+", text)
    pos = 0

    def atom():
        nonlocal pos
        if pos >= len(toks):
            raise Fail("code tree ended early")
        t = toks[pos]
        pos += 1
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

    c = atom()
    if pos != len(toks):
        raise Fail(f"trailing tokens in {name}: {toks[pos:]}")
    return c


def code_str(c: Code) -> str:
    if c.kind == "skip":
        return "skip"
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


def parse_structure(src: str, name: str) -> str:
    m = re.search(r"^structure\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"structure {name} not found")
    rest = src[m.start():]
    end = re.search(r"\n\s*\n", rest)
    if end:
        rest = rest[:end.start()]
    return norm(rest)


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
    "smallLinOK_iff_all_starts":
        '{L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) (r : Fin n → DNARead L) : smallLinOK hn hL hL2 u g r = true ↔ ∀ i : Fin L, smallOK hn hL hL2 u g (nodeWindow hL g i) r = true',
    "load_memVal":
        '{w : ℕ} (s : State w) (d a : Reg) (α x : ℕ) (ha : regVal s a = α) (hm : memVal s α = x) (hx : x < 2 ^ w) : regVal ((Instr.load d a).exec s) d = x',
    "memVal_store_same":
        '{w : ℕ} (s : State w) (a r : Reg) (α x : ℕ) (ha : regVal s a = α) (hr : regVal s r = x) : memVal ((Instr.store a r).exec s) α = x',
    "memVal_store_other":
        '{w : ℕ} (s : State w) (a r : Reg) (α x β : ℕ) (ha : regVal s a = α) (_hr : regVal s r = x) (hαβ : β ≠ α) (hβ : β < 2 ^ w) : memVal ((Instr.store a r).exec s) β = memVal s β',
    "width_ge_128":
        '(n L : ℕ) : 128 ≤ width n L',
    "b2_lt_width":
        '{n L : ℕ} (hW : 35 ≤ W n L) (h17 : L ≤ 17) : 2 * 56 ^ (L - 1) < 2 ^ width n L',
    "le_pw_lt_width":
        '{n L c : ℕ} (hW : 35 ≤ W n L) (hc : c ≤ Pw n L) : c < 2 ^ width n L',
    "supReload_spec":
        '{L n : ℕ} (st : State (width n L)) (B2 rb gb : ℕ) (hN : memVal st 0 = n) (hB2 : memVal st 2 = B2) (hRb : memVal st 3 = rb) (hGb : memVal st 4 = gb) (hnw : n < 2 ^ width n L) (hB2w : B2 < 2 ^ width n L) (hrbw : rb < 2 ^ width n L) (hgbw : gb < 2 ^ width n L) : regVal (execBlock supReload st) sOne = 1 ∧ regVal (execBlock supReload st) sTwo = 2 ∧ regVal (execBlock supReload st) sC58 = 58 ∧ regVal (execBlock supReload st) sN = n ∧ regVal (execBlock supReload st) sRb = rb ∧ regVal (execBlock supReload st) sGb = gb ∧ regVal (execBlock supReload st) sB2 = B2',
    "supQ24_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) {i ok : ℕ} (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) (hi : i < L) : ∃ t, Runs (supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))) st t (24 * L * L + 4 * L + n * (56 * L + 22) + 63) ∧ regVal t sC = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) ∧ regVal t sD = linD hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧ regVal t sP = i ∧ regVal t sL = L ∧ regVal t sN = n ∧ regVal t sRb = rb ∧ regVal t sGb = gb ∧ regVal t sOne = 1 ∧ regVal t sTwo = 2 ∧ regVal t sB2 = B2 ∧ memVal t 5 = ok ∧ ReadsFlat t rb rr ∧ GenomeFlat t gb g ∧ t.mem = st.mem',
}

# Exact resolved indices of every register alias of Noisy5BLGuardRAM15.
EXPECTED_REGS = {
    "sL": 1, "sOne": 2, "sTwo": 31, "sN": 0, "sP": 19, "sGb": 25,
    "sRb": 24, "sC58": 26, "sAccP": 6, "sAccN": 7, "sC": 29, "sD": 30,
    "sB2": 23, "sBCnt": 23, "sClog": 14, "sT": 5, "sDen": 6, "sU": 2,
    "sCmpD": 4, "sBit": 3, "rA18": 18, "rA8": 8, "rCond": 17,
}

EXPECTED_MEMVAL = ("def memVal {w : ℕ} (st : State w) (a : ℕ) : ℕ := "
                   "(st.mem (encode w a)).val")

EXPECTED_STRUCTURES = {
    "SupIn":
        'structure SupIn {w : ℕ} (st : State w) (L n u B2 rb gb : ℕ) '
        '(g : DNARead L) (rr : Fin n → DNARead L) : Prop where '
        'hL : regVal st sL = L h8r : 8 ≤ rb h8g : 8 ≤ gb '
        'hReads : ReadsFlat st rb rr hGenome : GenomeFlat st gb g '
        'hN : memVal st 0 = n hU : memVal st 1 = u hB2 : memVal st 2 = B2 '
        'hRb : memVal st 3 = rb hGb : memVal st 4 = gb',
    "SupInv":
        'structure SupInv {L n : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) '
        '{w : ℕ} (st : State w) (u B2 rb gb : ℕ) (g : DNARead L) '
        '(rr : Fin n → DNARead L) (i ok : ℕ) : Prop where '
        'hin : SupIn st L n u B2 rb gb g rr hi : i ≤ L hP : regVal st sP = i '
        'hOK : memVal st 5 = ok hokle : ok ≤ 1 '
        'hOKsem : ok = 1 ↔ ∀ j : Fin L, j.val < i → '
        'smallOK hn hL0 hL2 u g (nodeWindow hL0 g j) rr = true',
}

REGISTERED = [
    "smallLinOK_iff_all_starts",
    "load_memVal",
    "memVal_store_same",
    "memVal_store_other",
    "width_ge_128",
    "b2_lt_width",
    "le_pw_lt_width",
    "supReload_spec",
    "supQ24_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src15: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src15),
              f"forbidden token {token!r} in the module")

    tables = {m: parse_registers(read(p)) for m, p in MODULES.items()}
    tables[15] = parse_registers(src15)
    regs = {name: resolve_reg(tables, 15, name) for name in tables[15]}
    check(set(regs) == set(EXPECTED_REGS),
          f"register alias set changed: {sorted(set(regs) ^ set(EXPECTED_REGS))}")
    for name, val in EXPECTED_REGS.items():
        check(regs[name] == val, f"register alias {name} = {regs[name]}, expected {val}")

    mv = re.search(r"^def\s+memVal\b[^\n]*$", src15, re.M)
    check(mv is not None and norm(mv.group(0)) == EXPECTED_MEMVAL, "memVal changed")

    for name, sig in EXPECTED_STRUCTURES.items():
        check(parse_structure(src15, name) == sig, f"structure {name} changed")

    prog = parse_instr_list(src15, "supReload")
    expected_prog = [
        ("imm", "sOne", 1),
        ("imm", "sTwo", 2),
        ("imm", "sC58", 58),
        ("imm", "rA18", 0),
        ("load", "sN", "rA18"),
        ("imm", "rA18", 3),
        ("load", "sRb", "rA18"),
        ("imm", "rA18", 4),
        ("load", "sGb", "rA18"),
        ("imm", "rA18", 2),
        ("load", "sB2", "rA18"),
    ]
    check(prog == expected_prog, f"supReload changed: {prog}")

    used = []
    for ins in prog:
        used.extend(t for t in ins[1:] if t in regs)
    distinct = {regs[t] for t in used}
    check(len(distinct) == len(set(used)),
          f"registers of supReload are not pairwise distinct: {used}")

    tree = parse_code_tree(src15, "supReloadCode")
    check(tree == Code("block", "supReload"), f"supReloadCode changed: {tree}")

    m = re.search(r"^theorem\s+supReload_length\s*:\s*supReload\.length\s*=\s*(\d+)",
                  src15, re.M)
    check(m is not None and int(m.group(1)) == 11, "supReload_length changed")

    for name, sig in EXPECTED.items():
        got = theorem_signature(src15, name)
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    # cost identity of supQ24_runs over the whole parameter range
    for L in range(2, 18):
        for n in range(1, 65):
            q24 = 24 * L * L + 4 * L + 9
            fhat = n * (56 * L + 22) + 11
            total = 1 + 23 + (1 + q24 + (1 + fhat + 17))
            check(total == 24 * L * L + 4 * L + n * (56 * L + 22) + 63,
                  f"cost identity fails at L={L}, n={n}")

    # exact ordered registration list
    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM15\.(\w+)$", src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")


def verify() -> None:
    text15 = MODULES[15].read_text(encoding="utf-8")
    verify_text(strip_comments(text15), strip_comments(MAIN.read_text(encoding="utf-8")))


def mutations() -> int:
    src15 = read(MODULES[15])
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, src=None):
        cases.append((name, old, new, src))

    case("immediate", ".imm sOne 1,", ".imm sOne 0,")
    case("opcode", ".load sN rA18,", ".mov sN rA18,")
    case("operand", ".load sN rA18,", ".load sN rA8,")
    case("dropped instruction", "   .imm rA18 2,\n   .load sB2 rA18]", "   .load sB2 rA18]")
    case("code tree", "def supReloadCode : Code := block supReload",
         "def supReloadCode : Code := .seq (block supReload) .skip")
    case("cost", "n * (56 * L + 22) + 63", "n * (56 * L + 22) + 62")
    case("length", "supReload.length = 11", "supReload.length = 10")
    case("statement", "regVal t sB2 = B2 ∧", "regVal t sB2 = B2 + 1 ∧")
    case("statement bound", "hB2w : B2 < 2 ^ width n L", "hB2w : B2 ≤ 2 ^ width n L")
    case("registration", "#print axioms AssemblyP1.Noisy5BLGuardRAM15.supReload_spec\n"
                         "#print axioms AssemblyP1.Noisy5BLGuardRAM15.supQ24_runs",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM15.supQ24_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM15.supReload_spec", src_main)
    case("SupInv window bound", "j.val < i", "j.val ≤ i")
    case("SupInv ok bound", "hokle : ok ≤ 1", "hokle : ok ≤ 2")
    case("SupIn read base", "h8r : 8 ≤ rb", "h8r : 7 ≤ rb")
    case("SupIn u cell", "hU : memVal st 1 = u", "hU : memVal st 0 = u")
    case("memVal address",
         "def memVal {w : ℕ} (st : State w) (a : ℕ) : ℕ := (st.mem (encode w a)).val",
         "def memVal {w : ℕ} (st : State w) (a : ℕ) : ℕ := (st.mem (encode w (a + 1))).val")
    case("register rA18", "abbrev rA18 : Reg := 18", "abbrev rA18 : Reg := 19")
    case("register sP", "abbrev sP : Reg := AssemblyP1.Noisy5BLGuardRAM13.rP",
         "abbrev sP : Reg := AssemblyP1.Noisy5BLGuardRAM13.rN")
    rejected = 0
    for name, old, new, src in cases:
        base = src15 if src is None else src
        check(old in base, f"mutation {name!r} does not apply")
        mutated = base.replace(old, new, 1)
        if src is None:
            args = (mutated, src_main)
        else:
            args = (src15, mutated)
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
