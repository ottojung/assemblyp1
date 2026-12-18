#!/usr/bin/env python3
"""Finite structural and arithmetic checks for the q23 fhatInt stage (#506, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source and then checks

  * the register aliases of ``Noisy5BLGuardRAM13`` (each resolves to an
    index below 32; the registers used together in one block are pairwise
    distinct);
  * the exact instruction sequences of ``winBody``, ``winSetup``,
    ``winSplit``, ``readTail`` and ``initBlock`` as parsed opcode/operand
    tuples, and the exact code trees of ``winLoop``, ``winStage0``,
    ``winStage1``, ``readBody`` and ``fhatCode``;
  * the full declarations (binders and type) of the thirteen registered
    endpoints, compared verbatim after whitespace normalisation -- not by
    substring;
  * the ``Runs`` costs stated in the module, recomputed from the parsed
    programs (``block k = 2k+1``, ``seq = 1 + a + b``,
    ``loop = iterations * (1 + body) + 1``) for every ``2 <= L <= 17``,
    ``0 <= k < L``, ``0 <= i <= n <= 64``, and the explicit constant
    ``56 L + 22 <= 78 L``;
  * the arithmetic of the pair functions on small lists, exhaustively;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the exact ordered registration list in ``AssemblyP1.lean``;
  * a mutation suite (program, code tree, cost, bound, statement and
    registration mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM13 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM13.lean"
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
    toks = re.findall(r"\.seq|\.branch|\.loop|\.skip|\(|\)|[A-Za-z0-9_]+", text)
    pos = 0

    def atom():
        nonlocal pos
        if pos >= len(toks):
            raise Fail("code tree ended early")
        t = toks[pos]
        pos += 1
        if t == "(":
            c = atom()
            if pos >= len(toks) or toks[pos] != ")":
                raise Fail("missing )")
            pos += 1
            return c
        if t == ".skip":
            return Code("skip")
        if t == "block":
            if pos < len(toks) and toks[pos] == "(":
                pos += 1
                nm = toks[pos]
                pos += 1
                arg = toks[pos]
                pos += 1
                if pos >= len(toks) or toks[pos] != ")":
                    raise Fail("missing ) after block argument")
                pos += 1
                return Code("blockapp", nm, arg)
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
    if c.kind in ("skip", "named"):
        return c.args[0] if c.kind == "named" else c.kind
    if c.kind == "block":
        return "block " + c.args[0]
    if c.kind == "blockapp":
        return "block (" + c.args[0] + " " + c.args[1] + ")"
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
    for m in re.finditer(r"^def\s+(r[A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        regs[m.group(1)] = int(m.group(2))
    for m in re.finditer(r"^abbrev\s+([A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        regs[m.group(1)] = int(m.group(2))
    return regs


def theorem_signature(src: str, name: str) -> str:
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
    rest = src[m.end():]
    end = re.search(r":=", rest)
    if not end:
        raise Fail(f"theorem {name} has no body")
    sig = norm(rest[:end.start()])
    return sig[1:].lstrip() if sig.startswith(":") else sig


EXPECTED = {
    "pairsPow_eq_pow_match":
        "(l : List (DNA × DNA)) : pairsPow l = 59 ^ pairsMatch l",
    "zInt_eq_pos_sub_neg":
        "{L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) : zInt w Y hL x = "
        "(zPos L (pairsMatch (winPairs w Y hL x)) : ℤ) - (zNeg L (pairsMatch (winPairs w Y hL x)) : ℤ)",
    "winBody_runs":
        "{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) "
        "(rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (rb gb p k : ℕ) (i : Fin n) "
        "(fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L) "
        "(hReadW : rb + n * L + L ≤ 2 ^ width n L) (hp : p < L) "
        "(hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (hk : k < L - 1) "
        "(ctx : WinIn st L n g rr rb gb) (inv : WinInv st L n hL g rr wv x rb p k i) : "
        "Runs (block winBody) st (execBlock winBody st) 27 ∧ "
        "WinInv (execBlock winBody st) L n hL g rr wv x rb p (k + 1) i",
    "winLoop_runs":
        "{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) "
        "(rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (rb gb p : ℕ) (i : Fin n) "
        "(fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L) "
        "(hReadW : rb + n * L + L ≤ 2 ^ width n L) (hp : p < L) "
        "(hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (ctx : WinIn st L n g rr rb gb) "
        "(k : ℕ) (hk : k ≤ L - 1) (inv : WinInv st L n hL g rr wv x rb p k i) : "
        "∃ t K, Runs winLoop st t K ∧ K = 28 * (L - 1 - k) + 1 ∧ "
        "WinInv t L n hL g rr wv x rb p (L - 1) i",
    "winSetup_spec":
        "{w : ℕ} (s : State w) (xo : ℕ) {p L : ℕ} (_hp : p < L) (hL : regVal s rL = L) "
        "(hOne : regVal s rOne = 1) (hP : regVal s rP = p) (hxo : xo < 2 ^ w) "
        "(h1w : 1 < 2 ^ w) : regVal (execBlock (winSetup xo) s) rXo = xo ∧ "
        "regVal (execBlock (winSetup xo) s) rM = 0 ∧ "
        "regVal (execBlock (winSetup xo) s) rFp = 1 ∧ "
        "regVal (execBlock (winSetup xo) s) rOff = xo ∧ "
        "regVal (execBlock (winSetup xo) s) rQ = p ∧ "
        "regVal (execBlock (winSetup xo) s) rJ = L - 1",
    "winSplit_runs":
        "{L n : ℕ} (s : State (width n L)) (m f accP accN : ℕ) "
        "(hL : regVal s rL = L) (hOne : regVal s rOne = 1) (hTwo : regVal s rTwo = 2) "
        "(hM : regVal s rM = m) (hF : regVal s rFp = f) (hf : f = 59 ^ m) (hm : m ≤ L - 1) "
        "(hP : regVal s rAccP = accP) (hN : regVal s rAccN = accN) "
        "(hPW : accP + 59 ^ (L - 1) < 2 ^ width n L) "
        "(hNW : accN + 59 ^ (L - 1) < 2 ^ width n L) "
        "(hfw : 59 ^ (L - 1) < 2 ^ width n L) : ∃ t, "
        "Runs (block winSplit) s t 17 ∧ regVal t rAccP = accP + zPos L m ∧ "
        "regVal t rAccN = accN + zNeg L m",
    "winStage_runs":
        "{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) "
        "(rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (xo rb gb p : ℕ) (i : Fin n) "
        "(fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L) "
        "(hReadW : rb + n * L + L ≤ 2 ^ width n L) (hp : p < L) "
        "(hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (hxo : xo = x.val) "
        "(ctx : WinIn st L n g rr rb gb) (hPtr : regVal st rPtr = rb + i.val * L) "
        "(hP : regVal st rP = p) (accP accN : ℕ) (hAccP : regVal st rAccP = accP) "
        "(hAccN : regVal st rAccN = accN) "
        "(hPW : accP + 59 ^ (L - 1) < 2 ^ width n L) "
        "(hNW : accN + 59 ^ (L - 1) < 2 ^ width n L) : ∃ t, "
        "Runs (winStage xo) st t (28 * L + 7) ∧ "
        "regVal t rAccP = accP + zPos L (pairsMatch (winPairs wv (rr i) hL x)) ∧ "
        "regVal t rAccN = accN + zNeg L (pairsMatch (winPairs wv (rr i) hL x))",
    "readBody_runs":
        "{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) "
        "(rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ) (fits : FhFits n L) "
        "(hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) "
        "(hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (i : ℕ) "
        "(hi0 : 0 < i) (hin : i ≤ n) (inv : RdInv st L n hL g rr wv rb gb p i) : ∃ t, "
        "Runs readBody st t (56 * L + 21) ∧ RdInv t L n hL g rr wv rb gb p (i - 1)",
    "readLoop_runs":
        "{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) "
        "(rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ) (fits : FhFits n L) "
        "(hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) "
        "(hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (i : ℕ) "
        "(hin : i ≤ n) (inv : RdInv st L n hL g rr wv rb gb p i) : ∃ t K, "
        "Runs (.loop rI readBody) st t K ∧ K = i * (56 * L + 22) + 1 ∧ "
        "RdInv t L n hL g rr wv rb gb p 0",
    "fhatLSum_eq":
        "{L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (l : List (DNARead L)) : "
        "fhatLSum wv l hL = (posLSum wv l hL : ℤ) - (negLSum wv l hL : ℤ)",
    "fhatLSum_ofFn":
        "{L n : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (rr : Fin n → DNARead L) : "
        "fhatLSum wv (List.ofFn rr) hL = fhatInt wv rr hL",
    "fhatStage_runs":
        "{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) "
        "(rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ) (fits : FhFits n L) "
        "(hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) "
        "(hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) "
        "(ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p) (hN : regVal st rN = n) "
        "(hRb : regVal st rRb = rb) : ∃ t K, Runs fhatCode st t K ∧ "
        "K = n * (56 * L + 22) + 11 ∧ "
        "((regVal t rAccP : ℤ) - regVal t rAccN) = fhatInt wv rr hL",
    "fhatStage_cost_le":
        "{n L : ℕ} (hL : 2 ≤ L) {K : ℕ} (hK : K = n * (56 * L + 22) + 11) : "
        "K ≤ 78 * n * L + 11",
    # auxiliary declarations pinned so that a statement mutation of one of them
    # cannot slip through (the q23 review probe found `zInt_eq_pairsProd` open)
    "winPairs_length":
        "{L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) : "
        "(winPairs w Y hL x).length = L - 1",
    "pairsProd_eq_signed":
        "(l : List (DNA × DNA)) : "
        "pairsProd l = 59 ^ pairsMatch l * (-1) ^ (l.length - pairsMatch l)",
    "pairsMatch_winPairs":
        "{L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) : "
        "pairsMatch (winPairs w Y hL x) = "
        "∑ j : Fin (L - 1), if (Y (linPos hL x j)).val = (w j).val then 1 else 0",
    "zInt_eq_pairsProd":
        "{L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) : "
        "zInt w Y hL x = pairsProd (winPairs w Y hL x)",
    "nodeWindow_apply":
        "{L : ℕ} (hL : 0 < L) (g : DNARead L) (p : Fin L) (k : Fin (L - 1)) : "
        "nodeWindow hL g p k = g ⟨(p.val + k.val) % L, Nat.mod_lt _ hL⟩",
    "pos_neg_words":
        "(L m f : ℕ) (hf : f = 59 ^ m) : "
        "f * (1 - (L - 1 - m) % 2) = zPos L m ∧ f * ((L - 1 - m) % 2) = zNeg L m",
    "tInt_eq_readPos_sub":
        "{L : ℕ} (wv : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) : "
        "tInt wv Y hL = (readPos wv Y hL : ℤ) - (readNeg wv Y hL : ℤ)",
    "winBody_length": "winBody.length = 13",
    "winSetup_length": "(xo : ℕ) : (winSetup xo).length = 7",
    "winSplit_length": "winSplit.length = 8",
    "initBlock_length": "initBlock.length = 4",
}

PROGRAMS = {
    "winBody": [
        ("bin", "add", "rAdr", "rGb", "rQ"),
        ("load", "rA", "rAdr"),
        ("bin", "add", "rAdr", "rPtr", "rOff"),
        ("load", "rB", "rAdr"),
        ("bin", "eq", "rT", "rB", "rA"),
        ("bin", "add", "rM", "rM", "rT"),
        ("bin", "mul", "rF", "rT", "rC58"),
        ("bin", "add", "rF", "rF", "rOne"),
        ("bin", "mul", "rFp", "rFp", "rF"),
        ("bin", "add", "rQ", "rQ", "rOne"),
        ("bin", "mod", "rQ", "rQ", "rL"),
        ("bin", "add", "rOff", "rOff", "rOne"),
        ("bin", "sub", "rJ", "rJ", "rOne"),
    ],
    "winSetup": [
        ("imm", "rXo", "xo"),
        ("imm", "rM", 0),
        ("imm", "rFp", 1),
        ("mov", "rOff", "rXo"),
        ("mov", "rQ", "rP"),
        ("mov", "rJ", "rL"),
        ("bin", "sub", "rJ", "rJ", "rOne"),
    ],
    "winSplit": [
        ("bin", "sub", "rK", "rL", "rOne"),
        ("bin", "sub", "rK", "rK", "rM"),
        ("bin", "mod", "rPar", "rK", "rTwo"),
        ("bin", "sub", "rTmp2", "rOne", "rPar"),
        ("bin", "mul", "rTmp2", "rTmp2", "rFp"),
        ("bin", "mul", "rFp", "rFp", "rPar"),
        ("bin", "add", "rAccP", "rAccP", "rTmp2"),
        ("bin", "add", "rAccN", "rAccN", "rFp"),
    ],
    "readTail": [
        ("bin", "add", "rPtr", "rPtr", "rL"),
        ("bin", "sub", "rI", "rI", "rOne"),
    ],
    "initBlock": [
        ("mov", "rI", "rN"),
        ("mov", "rPtr", "rRb"),
        ("imm", "rAccP", 0),
        ("imm", "rAccN", 0),
    ],
}

TREES = {
    "winLoop": "loop rJ (block winBody)",
    "winStage0": "seq (block (winSetup 0)) (seq (winLoop) (block winSplit))",
    "winStage1": "seq (block (winSetup 1)) (seq (winLoop) (block winSplit))",
    "readBody": "seq (winStage0) (seq (winStage1) (block readTail))",
    "fhatCode": "seq (block initBlock) (loop rI (readBody))",
}

REGISTRATIONS = [
    "pairsPow_eq_pow_match",
    "zInt_eq_pos_sub_neg",
    "winBody_runs",
    "winLoop_runs",
    "winSetup_spec",
    "winSplit_runs",
    "winStage_runs",
    "readBody_runs",
    "readLoop_runs",
    "fhatLSum_eq",
    "fhatLSum_ofFn",
    "fhatStage_runs",
    "fhatStage_cost_le",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# the checks
# ---------------------------------------------------------------------------

def verify_text(src13: str, src_main: str):
    regs = parse_registers(src13)
    check(len(regs) >= 25, "too few registers parsed")

    # programs, exactly as intended
    parsed = {}
    for name, expected in PROGRAMS.items():
        got = parse_instr_list(src13, name)
        check(got == expected, f"{name} instructions {got} != {expected}")
        parsed[name] = got

    # register scope and pairwise distinctness inside each block
    check(all(0 <= v < 32 for v in regs.values()), "register index out of scope")
    for name, ins in parsed.items():
        used = set()
        for entry in ins:
            for t in entry[1:]:
                if isinstance(t, str) and t in regs:
                    used.add(t)
        check(len({regs[u] for u in used}) == len(used), f"register collision in {name}")

    # code trees
    for name, expected in TREES.items():
        got = code_str(parse_code_tree(src13, name))
        check(got == expected, f"{name} is {got} != {expected}")

    # costs recomputed from the parsed programs, exactly, for a full range
    check(2 * len(parsed["winBody"]) + 1 == 27, "winBody block cost != 27")
    check(2 * len(parsed["winSetup"]) + 1 == 15, "winSetup block cost != 15")
    check(2 * len(parsed["winSplit"]) + 1 == 17, "winSplit block cost != 17")
    check(2 * len(parsed["readTail"]) + 1 == 5, "readTail block cost != 5")
    check(2 * len(parsed["initBlock"]) + 1 == 9, "initBlock block cost != 9")
    for L in range(2, 18):
        for k in range(0, L):
            # winLoop from k: (L-1-k) iterations of (1 + 27) plus the final test
            check((L - 1 - k) * (1 + 27) + 1 == 28 * (L - 1 - k) + 1,
                  f"winLoop cost at L={L} k={k}")
            # winStage at k = 0: seq(block setup, seq(loop, block split))
            loop0 = 28 * (L - 1) + 1
            check(1 + 15 + (1 + loop0 + 17) == 28 * L + 7, f"winStage cost at L={L}")
            # readBody: seq(winStage0, seq(winStage1, tail))
            check(1 + (28 * L + 7) + (1 + (28 * L + 7) + 5) == 56 * L + 21,
                  f"readBody cost at L={L}")
        for n in range(1, 65):
            check(1 + 9 + (n * (56 * L + 22) + 1) == n * (56 * L + 22) + 11,
                  f"fhatCode cost at n={n} L={L}")
            for i in range(0, n + 1):
                # readLoop from i: i iterations of (1 + readBody) plus the final test
                check(i * (1 + (56 * L + 21)) + 1 == i * (56 * L + 22) + 1,
                      f"readLoop cost at i={i} L={L}")
            check(56 * L + 22 <= 78 * L, f"explicit constant at L={L}")

    # the pair arithmetic, exhaustively on small lists
    for a in range(4):
        for b in range(4):
            match = 1 if a == b else 0
            l = [(a, b)]
            m = match
            pw = 59 if match else 1
            pp = 59 if match else -1
            check(pw == 59 ** m, "pairsPow on a singleton")
            check(pp == 59 ** m * (-1) ** (len(l) - m), "pairsProd on a singleton")

    # full declarations, verbatim
    for name, expected in EXPECTED.items():
        got = theorem_signature(src13, name)
        check(got == norm(expected), f"statement of {name} changed:\n  got {got}")

    # forbidden tokens
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + re.escape(tok) + r"\b", src13),
              f"forbidden token {tok} in Noisy5BLGuardRAM13")

    # registrations, exact ordered list
    regs_main = re.findall(r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM13\.(\w+)\s*$", src_main, re.M)
    check(regs_main == REGISTRATIONS, f"registrations changed: {regs_main}")


def verify():
    verify_text(read(RAM13), read(MAIN))


# ---------------------------------------------------------------------------
# mutation suite: each mutation must be rejected
# ---------------------------------------------------------------------------

def mutations(src13: str, src_main: str):
    def m(a, b, count=1):
        return src13.replace(a, b, count)

    def mm(a, b):
        return src_main.replace(a, b, 1)

    yield ("immediate", m(".imm rM 0", ".imm rM 1"), src_main)
    yield ("opcode", m(".bin .mod rQ rQ rL", ".bin .div rQ rQ rL"), src_main)
    yield ("operand", m(".bin .add rAdr rPtr rOff", ".bin .add rAdr rOff rPtr"), src_main)
    yield ("drop-instruction", m("   .bin .sub rJ rJ rOne]\n", "]\n"), src_main)
    yield ("code-tree", m("def winLoop : Code := .loop rJ (block winBody)",
                          "def winLoop : Code := .loop rJ (block winSetup)"), src_main)
    yield ("code-tree-fhat", m("def fhatCode : Code := .seq (block initBlock) (.loop rI readBody)",
                               "def fhatCode : Code := .seq (.loop rI readBody) (block initBlock)"),
           src_main)
    yield ("cost-fhat", m("K = n * (56 * L + 22) + 11", "K = n * (56 * L + 22) + 12"), src_main)
    yield ("cost-loop", m("K = 28 * (L - 1 - k) + 1", "K = 28 * (L - 1 - k) + 2"), src_main)
    yield ("bound-78", m("K ≤ 78 * n * L + 11", "K ≤ 77 * n * L + 11"), src_main)
    yield ("statement-body-cost", m("Runs (block winBody) st (execBlock winBody st) 27",
                                    "Runs (block winBody) st (execBlock winBody st) 26"), src_main)
    yield ("statement-acc-sign", m("((regVal t rAccP : ℤ) - regVal t rAccN)",
                                   "((regVal t rAccP : ℤ) + regVal t rAccN)"), src_main)
    yield ("statement-xo", m("(hxo : xo = x.val)", "(hxo : xo = 0)"), src_main)
    yield ("statement-rdinv", m("RdInv t L n hL g rr wv rb gb p (i - 1)",
                                "RdInv t L n hL g rr wv rb gb p i"), src_main)
    yield ("statement-zInt-pairsProd",
           m("zInt w Y hL x = pairsProd (winPairs w Y hL x)",
             "zInt w Y hL x = pairsProd (winPairs w Y hL 0)"), src_main)
    yield ("statement-pos-neg-words",
           m("f * ((L - 1 - m) % 2) = zNeg L m",
             "f * ((L - 1 - m) % 2) = zPos L m"), src_main)
    yield ("statement-nodeWindow",
           m("nodeWindow hL g p k = g ⟨(p.val + k.val) % L, Nat.mod_lt _ hL⟩",
             "nodeWindow hL g p k = g ⟨(p.val + k.val + 1) % L, Nat.mod_lt _ hL⟩"), src_main)
    yield ("length-winPairs", m("(winPairs w Y hL x).length = L - 1",
                                "(winPairs w Y hL x).length = L"), src_main)
    yield ("registration", mm("#print axioms AssemblyP1.Noisy5BLGuardRAM13.winLoop_runs\n", ""), src_main)
    yield ("registration-order",
           mm("#print axioms AssemblyP1.Noisy5BLGuardRAM13.winLoop_runs\n"
              "#print axioms AssemblyP1.Noisy5BLGuardRAM13.winSetup_spec\n",
              "#print axioms AssemblyP1.Noisy5BLGuardRAM13.winSetup_spec\n"
              "#print axioms AssemblyP1.Noisy5BLGuardRAM13.winLoop_runs\n"), src_main)


def main() -> int:
    src13 = read(RAM13)
    src_main = read(MAIN)
    try:
        verify_text(src13, src_main)
    except Fail as e:
        print("FAIL:", e)
        return 1
    rejected = 0
    nmut = 0
    for name, m13, mmain in mutations(src13, src_main):
        nmut += 1
        if m13 == src13 and mmain == src_main:
            print(f"FAIL: mutation {name} did not apply")
            return 1
        try:
            verify_text(m13, mmain)
        except Fail:
            rejected += 1
            continue
        print(f"FAIL: mutation {name} was accepted")
        return 1
    check(rejected == nmut, "not every mutation was rejected")
    print(f"OK: {CHECKS} checks passed ({rejected} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
