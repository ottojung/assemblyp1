#!/usr/bin/env python3
"""Finite structural and arithmetic checks for the q24 multiplicity and
absolute-numerator stage (#506, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source and then checks

  * the register aliases of ``Noisy5BLGuardRAM14`` (numeric ones, and the
    aliases that point at ``Noisy5BLGuardRAM13`` registers, resolved through
    that module's parsed table; each resolves to an index below 32; the
    registers used together in one block are pairwise distinct);
  * the exact instruction sequences of ``cntBody``, ``cntSetup``,
    ``cntTail``, ``cntInit`` and ``dCode`` as parsed opcode/operand tuples,
    and the exact code trees of ``cntLoop``, ``cntOuterBody`` and
    ``cntCode``;
  * the full declarations (binders and type) of the thirteen registered
    endpoints, compared verbatim after whitespace normalisation -- not by
    substring;
  * the ``Runs`` costs stated in the module, recomputed from the parsed
    programs (``block k = 2k+1``, ``seq = 1 + a + b``,
    ``loop = iterations * (1 + body) + 1``) for every ``2 <= L <= 17``,
    ``0 <= k < L``, ``0 <= i <= L <= 64`` and ``1 <= n <= 64``;
  * the integer identity behind the absolute numerator:
    ``(P L - E) + (E - P L) = |P L - E|`` for small ``P, E``;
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
RAM14 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM14.lean"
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
    for m in re.finditer(r"^(?:def|abbrev)\s+([A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        regs[m.group(1)] = int(m.group(2))
    return regs


def parse_registers14(src14: str, src13: str):
    regs13 = parse_registers(src13)
    regs = {}
    for m in re.finditer(r"^(?:def|abbrev)\s+([A-Za-z0-9_]+)\s*:\s*Reg\s*:=\s*(.+?)\s*$", src14, re.M):
        name, rhs = m.group(1), m.group(2)
        if rhs.isdigit():
            regs[name] = int(rhs)
        else:
            am = re.match(r"AssemblyP1\.Noisy5BLGuardRAM13\.(\w+)$", rhs)
            if am and am.group(1) in regs13:
                regs[name] = regs13[am.group(1)]
            else:
                raise Fail(f"unresolved register alias {name} := {rhs}")
    return regs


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


def decl_block(src: str, name: str) -> str:
    """The whole declaration `name` (keyword, name, binders, body) up to the
    next top-level command, whitespace-normalised."""
    m = re.search(r"^(?:def|structure|theorem|abbrev)\s+" + re.escape(name) + r"\b",
                  src, re.M)
    if not m:
        raise Fail(f"declaration {name} not found")
    rest = src[m.end():]
    nxt = re.search(
        r"^(?:def|structure|theorem|abbrev|section|end|open|set_option|namespace|"
        r"noncomputable|@\[)", rest, re.M)
    body = rest[:nxt.start()] if nxt else rest
    return norm(src[m.start():m.end()] + body)


EXPECTED = {
    "cmpMatch_eq_iff":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) : cmpMatch hL g s p k = k ↔ ∀ j < k, (g ⟨(s + j) % L, Nat.mod_lt _ hL⟩).val = (g ⟨(p + j) % L, Nat.mod_lt _ hL⟩).val',
    "countStarts_eq_countSmall":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (p : ℕ) (hp : p < L) : countStarts hL g p L = countSmall hL g (nodeWindow (L := L) hL g ⟨p, hp⟩)',
    "cntBody_runs":
        '{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (s p k gb : ℕ) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L) (inv : CntJInv st L hL g s p k gb) (hk : k < L - 1) : Runs (block cntBody) st (execBlock cntBody st) 23 ∧ CntJInv (execBlock cntBody st) L hL g s p (k + 1) gb',
    "cntLoop_runs":
        '{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (s p gb : ℕ) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L) (k : ℕ) (hk : k ≤ L - 1) (inv : CntJInv st L hL g s p k gb) : ∃ t K, Runs cntLoop st t K ∧ K = 24 * (L - 1 - k) + 1 ∧ CntJInv t L hL g s p (L - 1) gb',
    "cntOuterBody_runs":
        '{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (p gb s i : ℕ) (hp : p < L) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L) (inv : CntInv st L hL g p gb s i) (hi0 : 0 < i) : ∃ t K, Runs cntOuterBody st t K ∧ K = 24 * L + 3 ∧ CntInv t L hL g p gb (s + 1) (i - 1)',
    "cntOuter_runs":
        '{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (p gb s i : ℕ) (hp : p < L) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L) (inv : CntInv st L hL g p gb s i) : ∃ t K, Runs (.loop rI cntOuterBody) st t K ∧ K = i * (24 * L + 4) + 1 ∧ CntInv t L hL g p gb L 0',
    "cntStage_runs":
        '{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (p gb : ℕ) (hp : p < L) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L) (ctx : CntIn st L g p gb) : ∃ t K, Runs cntCode st t K ∧ K = 24 * L * L + 4 * L + 9 ∧ regVal t rC = countSmall (by omega : 0 < L) g (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) ∧ regVal t rP = p ∧ regVal t rL = L ∧ regVal t rOne = 1 ∧ regVal t rTwo = 2 ∧ regVal t rGb = gb ∧ regVal t rAccP = regVal st rAccP ∧ regVal t rAccN = regVal st rAccN',
    "natAbs_nat_sub":
        '(a b : ℕ) : ((a : ℤ) - (b : ℤ)).natAbs = (a - b) + (b - a)',
    "dStage_runs":
        '{L n u : ℕ} (st : State (width n L)) (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) (P N c B2 : ℕ) (hP : regVal st rAccP = P) (hN : regVal st rAccN = N) (hC : regVal st rC = c) (hNn : regVal st rN = n) (hLr : regVal st rL = L) (hB2 : regVal st rB2 = B2) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hPle : P ≤ n * (2 * 59 ^ (L - 1))) (hNle : N ≤ n * (2 * 59 ^ (L - 1))) (hcL : c ≤ L) : ∃ t, Runs (block dCode) st t 17 ∧ regVal t rdD = ((L : ℤ) * ((P : ℤ) - (N : ℤ)) - (c : ℤ) * (n : ℤ) * (B2 : ℤ)).natAbs',
    "fhatStage_bounds_runs":
        '{L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ) (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p) (hN : regVal st rN = n) (hRb : regVal st rRb = rb) : ∃ t K, Runs fhatCode st t K ∧ K = n * (56 * L + 22) + 11 ∧ regVal t rAccP ≤ n * (2 * 59 ^ (L - 1)) ∧ regVal t rAccN ≤ n * (2 * 59 ^ (L - 1)) ∧ ((regVal t rAccP : ℤ) - regVal t rAccN) = fhatInt wv rr hL',
    "cntCode_preserves":
        '{r : Reg} (h : r ∉ [rS, rI, rC, rAdr, rA, rB, rT, rM, rQ1, rQ2, rJ, rT2]) : AssemblyP1.CleanRAMRegisterFrame.preserves r cntCode',
    "fhatCode_preserves":
        '{r : Reg} (h : r ∉ [AssemblyP1.Noisy5BLGuardRAM13.rXo, AssemblyP1.Noisy5BLGuardRAM13.rM, AssemblyP1.Noisy5BLGuardRAM13.rFp, AssemblyP1.Noisy5BLGuardRAM13.rF, AssemblyP1.Noisy5BLGuardRAM13.rOff, AssemblyP1.Noisy5BLGuardRAM13.rQ, AssemblyP1.Noisy5BLGuardRAM13.rJ, AssemblyP1.Noisy5BLGuardRAM13.rAdr, AssemblyP1.Noisy5BLGuardRAM13.rA, AssemblyP1.Noisy5BLGuardRAM13.rB, AssemblyP1.Noisy5BLGuardRAM13.rT, AssemblyP1.Noisy5BLGuardRAM13.rK, AssemblyP1.Noisy5BLGuardRAM13.rPar, AssemblyP1.Noisy5BLGuardRAM13.rTmp2, AssemblyP1.Noisy5BLGuardRAM13.rAccP, AssemblyP1.Noisy5BLGuardRAM13.rAccN, AssemblyP1.Noisy5BLGuardRAM13.rI, AssemblyP1.Noisy5BLGuardRAM13.rPtr]) : AssemblyP1.CleanRAMRegisterFrame.preserves r fhatCode',
    "fhatCntDStage_runs":
        '{L n u : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L) (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ) (hn : 0 < n) (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p) (hN : regVal st rN = n) (hRb : regVal st rRb = rb) (B2 : ℕ) (hB2 : regVal st rB2 = B2) (hB2def : B2 = 2 * 56 ^ (L - 1)) : ∃ t K, Runs (cntCode.seq (fhatCode.seq (block dCode))) st t K ∧ K = (24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2 ∧ regVal t rC = countSmall (by omega : 0 < L) g (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) ∧ regVal t rdD = linD hn (by omega : 0 < L) hL g wv rr',
}

# The complete register alias table of `Noisy5BLGuardRAM14`, with the exact
# indices (the `RAM13` aliases resolved through that module's table).
REGISTERS14 = {
    "rL": 1, "rOne": 2, "rTwo": 31, "rGb": 25, "rP": 19, "rS": 27, "rI": 5,
    "rQ1": 20, "rQ2": 28, "rJ": 21, "rM": 14, "rT": 12, "rAdr": 18, "rA": 10,
    "rB": 11, "rC": 29, "rT2": 30, "rN": 0, "rAccP": 6, "rAccN": 7, "rB2": 23,
    "rdD": 30, "rdE": 27, "rdX": 28, "rdY": 26,
}

# Declarations carrying the multiplicity semantics, pinned verbatim: the
# comparison, the indicator and the start count, and the three invariants.
AUX_DECLS = {
    "cmpMatch":
        'def cmpMatch {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p : ℕ) : ℕ → ℕ | 0 => 0 | k + 1 => cmpMatch hL g s p k + (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val = (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0)',
    "startInd":
        'def startInd {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : ℕ := if nodeWindow (L := L) hL g ⟨s % L, Nat.mod_lt _ hL⟩ = nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ then 1 else 0',
    "countStarts":
        'def countStarts {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : ℕ := ∑ i ∈ Finset.range s, startInd hL g p i',
    "CntIn":
        'structure CntIn {w : ℕ} (st : State w) (L : ℕ) (g : DNARead L) (p gb : ℕ) : Prop where hP : regVal st rP = p hLr : regVal st rL = L hOne : regVal st rOne = 1 hTwo : regVal st rTwo = 2 hGb : regVal st rGb = gb hGenome : GenomeFlat st gb g',
    "CntJInv":
        'structure CntJInv {w : ℕ} (st : State w) (L : ℕ) (hL : 2 ≤ L) (g : DNARead L) (s p k gb : ℕ) : Prop where hk : k ≤ L - 1 hQ1 : regVal st rQ1 = (s + k) % L hQ2 : regVal st rQ2 = (p + k) % L hJ : regVal st rJ = (L - 1) - k hM : regVal st rM = cmpMatch (by omega : 0 < L) g s p k hLr : regVal st rL = L hOne : regVal st rOne = 1 hTwo : regVal st rTwo = 2 hGb : regVal st rGb = gb hGenome : GenomeFlat st gb g hP : regVal st rP = p',
    "CntInv":
        'structure CntInv {w : ℕ} (st : State w) (L : ℕ) (hL : 2 ≤ L) (g : DNARead L) (p gb s i : ℕ) : Prop where hi : i ≤ L hs : s = L - i hS : regVal st rS = s hI : regVal st rI = i hC : regVal st rC = countStarts (by omega : 0 < L) g p s hP : regVal st rP = p hLr : regVal st rL = L hOne : regVal st rOne = 1 hTwo : regVal st rTwo = 2 hGb : regVal st rGb = gb hGenome : GenomeFlat st gb g',
}

# Auxiliary theorem statements pinned exactly (not part of the thirteen
# registered endpoints, but needed by the claims of the note).
AUX_THEOREMS = {
    "cmpMatch_le":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) : cmpMatch hL g s p k ≤ k',
    "cmpMatch_succ":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) : cmpMatch hL g s p (k + 1) = cmpMatch hL g s p k + (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val = (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0)',
    "cmpMatch_full_eq_iff":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (s p : ℕ) : cmpMatch hL g s p (L - 1) = L - 1 ↔ nodeWindow (L := L) hL g ⟨s % L, Nat.mod_lt _ hL⟩ = nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩',
    "nodeWindow_val":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (p : ℕ) (j : Fin (L - 1)) : nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ j = g ⟨(p + j.val) % L, Nat.mod_lt _ hL⟩',
    "countStarts_succ":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : countStarts hL g p (s + 1) = countStarts hL g p s + startInd hL g p s',
    "countStarts_le":
        '{L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : countStarts hL g p s ≤ s',
    "cntBody_length": ': cntBody.length = 11',
    "cntSetup_length": ': cntSetup.length = 5',
    "cntTail_length": ': cntTail.length = 6',
    "cntInit_length": ': cntInit.length = 3',
    "dCode_length": ': dCode.length = 8',
    "cntSetup_spec":
        '{w : ℕ} (st : State w) (s p L : ℕ) (hS : regVal st rS = s) (hP : regVal st rP = p) (hL : regVal st rL = L) (hOne : regVal st rOne = 1) (h1w : 1 < 2 ^ w) : regVal (execBlock cntSetup st) rQ1 = s ∧ regVal (execBlock cntSetup st) rQ2 = p ∧ regVal (execBlock cntSetup st) rM = 0 ∧ regVal (execBlock cntSetup st) rJ = L - 1',
    "cntTail_spec":
        '{w : ℕ} (st : State w) (L m c s i : ℕ) (hL : regVal st rL = L) (hOne : regVal st rOne = 1) (hM : regVal st rM = m) (hC : regVal st rC = c) (hS : regVal st rS = s) (hI : regVal st rI = i) (h1w : 1 < 2 ^ w) (_hm : m ≤ L - 1) (hc : c ≤ s) (hs : s + 1 < 2 ^ w) : regVal (execBlock cntTail st) rT2 = L - 1 ∧ regVal (execBlock cntTail st) rT = (if m = L - 1 then 1 else 0) ∧ regVal (execBlock cntTail st) rC = c + (if m = L - 1 then 1 else 0) ∧ regVal (execBlock cntTail st) rS = s + 1 ∧ regVal (execBlock cntTail st) rI = i - 1',
    "cntInit_spec":
        '{L n : ℕ} (st : State (width n L)) (_hL : 2 ≤ L) (g : DNARead L) (p gb : ℕ) (ctx : CntIn st L g p gb) : regVal (execBlock cntInit st) rS = 0 ∧ regVal (execBlock cntInit st) rI = L ∧ regVal (execBlock cntInit st) rC = 0 ∧ regVal (execBlock cntInit st) rP = p ∧ regVal (execBlock cntInit st) rL = L ∧ regVal (execBlock cntInit st) rOne = 1 ∧ regVal (execBlock cntInit st) rTwo = 2 ∧ regVal (execBlock cntInit st) rGb = gb ∧ GenomeFlat (execBlock cntInit st) gb g',
    "mul_L_lt_width":
        '{n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) {P : ℕ} (hPle : P ≤ n * (2 * 59 ^ (L - 1))) : P * L < 2 ^ width n L',
    "eTerm_lt_width":
        '{n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) {N c B2 : ℕ} (hNle : N ≤ n * (2 * 59 ^ (L - 1))) (hcL : c ≤ L) (hB2def : B2 = 2 * 56 ^ (L - 1)) : N * L + c * n * B2 < 2 ^ width n L',
    "absDiff_lt_width":
        '{W D E : ℕ} (hD : D < 2 ^ W) (hE : E < 2 ^ W) : (D - E) + (E - D) < 2 ^ W',
    "cntBody_agree":
        '{w : ℕ} (st : State w) : AgreeExcept st (execBlock cntBody st) [rAdr, rA, rB, rT, rM, rQ1, rQ2, rJ]',
    "cntBody_preserves":
        '{r : Reg} (h : r ∉ [rAdr, rA, rB, rT, rM, rQ1, rQ2, rJ]) : AssemblyP1.CleanRAMRegisterFrame.preserves r (block cntBody)',
}

PROGRAMS = {
    "cntBody": [
        ("bin", "add", "rAdr", "rGb", "rQ1"),
        ("load", "rA", "rAdr"),
        ("bin", "add", "rAdr", "rGb", "rQ2"),
        ("load", "rB", "rAdr"),
        ("bin", "eq", "rT", "rA", "rB"),
        ("bin", "add", "rM", "rM", "rT"),
        ("bin", "add", "rQ1", "rQ1", "rOne"),
        ("bin", "mod", "rQ1", "rQ1", "rL"),
        ("bin", "add", "rQ2", "rQ2", "rOne"),
        ("bin", "mod", "rQ2", "rQ2", "rL"),
        ("bin", "sub", "rJ", "rJ", "rOne"),
    ],
    "cntSetup": [
        ("mov", "rQ1", "rS"),
        ("mov", "rQ2", "rP"),
        ("imm", "rM", 0),
        ("mov", "rJ", "rL"),
        ("bin", "sub", "rJ", "rJ", "rOne"),
    ],
    "cntTail": [
        ("mov", "rT2", "rL"),
        ("bin", "sub", "rT2", "rT2", "rOne"),
        ("bin", "eq", "rT", "rM", "rT2"),
        ("bin", "add", "rC", "rC", "rT"),
        ("bin", "add", "rS", "rS", "rOne"),
        ("bin", "sub", "rI", "rI", "rOne"),
    ],
    "cntInit": [
        ("imm", "rS", 0),
        ("mov", "rI", "rL"),
        ("imm", "rC", 0),
    ],
    "dCode": [
        ("bin", "mul", "rdD", "rAccP", "rL"),
        ("bin", "mul", "rdE", "rAccN", "rL"),
        ("bin", "mul", "rdX", "rC", "rN"),
        ("bin", "mul", "rdX", "rdX", "rB2"),
        ("bin", "add", "rdE", "rdE", "rdX"),
        ("bin", "sub", "rdX", "rdD", "rdE"),
        ("bin", "sub", "rdY", "rdE", "rdD"),
        ("bin", "add", "rdD", "rdX", "rdY"),
    ],
}

TREES = {
    "cntLoop": "loop rJ (block cntBody)",
    "cntOuterBody": "seq (block cntSetup) (seq (cntLoop) (block cntTail))",
    "cntCode": "seq (block cntInit) (loop rI (cntOuterBody))",
}

REGISTRATIONS = [
    "cmpMatch_eq_iff",
    "countStarts_eq_countSmall",
    "cntBody_runs",
    "cntLoop_runs",
    "cntOuterBody_runs",
    "cntOuter_runs",
    "cntStage_runs",
    "natAbs_nat_sub",
    "dStage_runs",
    "fhatStage_bounds_runs",
    "cntCode_preserves",
    "fhatCode_preserves",
    "fhatCntDStage_runs",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# the checks
# ---------------------------------------------------------------------------

def verify_text(src14: str, src13: str, src_main: str):
    regs = parse_registers14(src14, src13)
    check(len(regs) >= 20, "too few registers parsed")
    check(all(0 <= v < 32 for v in regs.values()), "register index out of scope")
    check(regs == REGISTERS14, f"register table changed: {regs}")

    parsed = {}
    for name, expected in PROGRAMS.items():
        got = parse_instr_list(src14, name)
        check(got == expected, f"{name} instructions {got} != {expected}")
        parsed[name] = got

    # pairwise distinctness inside each block
    for name, ins in parsed.items():
        used = set()
        for entry in ins:
            for t in entry[1:]:
                if isinstance(t, str) and t in regs:
                    used.add(t)
        check(len({regs[u] for u in used}) == len(used), f"register collision in {name}")

    for name, expected in TREES.items():
        got = code_str(parse_code_tree(src14, name))
        check(got == expected, f"{name} is {got} != {expected}")

    # costs recomputed from the parsed programs, exactly, over full ranges
    check(2 * len(parsed["cntBody"]) + 1 == 23, "cntBody block cost != 23")
    check(2 * len(parsed["cntSetup"]) + 1 == 11, "cntSetup block cost != 11")
    check(2 * len(parsed["cntTail"]) + 1 == 13, "cntTail block cost != 13")
    check(2 * len(parsed["cntInit"]) + 1 == 7, "cntInit block cost != 7")
    check(2 * len(parsed["dCode"]) + 1 == 17, "dCode block cost != 17")
    for L in range(2, 18):
        for k in range(0, L):
            check((L - 1 - k) * (1 + 23) + 1 == 24 * (L - 1 - k) + 1,
                  f"cntLoop cost at L={L} k={k}")
        body = 1 + 11 + (1 + (24 * (L - 1) + 1) + 13)
        check(body == 24 * L + 3, f"cntOuterBody cost at L={L}")
        for i in range(0, L + 1):
            check(i * (1 + body) + 1 == i * (24 * L + 4) + 1,
                  f"cntOuter loop cost at i={i} L={L}")
        check(1 + 7 + (L * (24 * L + 4) + 1) == 24 * L * L + 4 * L + 9,
              f"cntCode cost at L={L}")
        for n in range(1, 65):
            left = 1 + (24 * L * L + 4 * L + 9) + (1 + (n * (56 * L + 22) + 11) + 17)
            right = (24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2
            check(left == right, f"composed cost at n={n} L={L}")

    # the integer identity behind the absolute numerator, exhaustively
    def nsub(a, b):
        return a - b if a >= b else 0

    for P in range(12):
        for E in range(12):
            check(nsub(P * 3, E) + nsub(E, P * 3) == abs(P * 3 - E),
                  f"absolute-difference identity at P={P} E={E}")

    for name, expected in EXPECTED.items():
        got = theorem_signature(src14, name)
        check(got == norm(expected), f"statement of {name} changed:\n  got {got}")

    for name, expected in AUX_DECLS.items():
        got = decl_block(src14, name)
        check(got == norm(expected), f"declaration of {name} changed:\n  got {got}")

    for name, expected in AUX_THEOREMS.items():
        got = theorem_signature(src14, name)
        check(got == norm(expected), f"statement of {name} changed:\n  got {got}")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + re.escape(tok) + r"\b", src14),
              f"forbidden token {tok} in Noisy5BLGuardRAM14")

    regs_main = re.findall(r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM14\.(\w+)\s*$", src_main, re.M)
    check(regs_main == REGISTRATIONS, f"registrations changed: {regs_main}")


def verify():
    verify_text(read(RAM14), read(RAM13), read(MAIN))


# ---------------------------------------------------------------------------
# mutation suite: each mutation must be rejected
# ---------------------------------------------------------------------------

def mutations(src14: str, src_main: str):
    def m(a, b, count=1):
        return src14.replace(a, b, count)

    def mm(a, b):
        return src_main.replace(a, b, 1)

    yield ("immediate", m(".imm rM 0", ".imm rM 1"), src_main)
    yield ("opcode", m(".bin .mod rQ1 rQ1 rL", ".bin .div rQ1 rQ1 rL"), src_main)
    yield ("operand", m(".bin .add rAdr rGb rQ2", ".bin .add rAdr rQ2 rGb"), src_main)
    yield ("drop-instruction", m("   .bin .sub rJ rJ rOne]\n", "]\n"), src_main)
    yield ("code-tree-j", m("def cntLoop : Code := .loop rJ (block cntBody)",
                            "def cntLoop : Code := .loop rJ (block cntSetup)"), src_main)
    yield ("code-tree-outer",
           m("def cntOuterBody : Code := .seq (block cntSetup) (.seq cntLoop (block cntTail))",
             "def cntOuterBody : Code := .seq (block cntSetup) (.seq (block cntTail) cntLoop)"),
           src_main)
    yield ("code-tree-code", m("def cntCode : Code := .seq (block cntInit) (.loop rI cntOuterBody)",
                               "def cntCode : Code := .seq (.loop rI cntOuterBody) (block cntInit)"),
           src_main)
    yield ("cost-tail", m("K = 24 * L + 3", "K = 24 * L + 4"), src_main)
    yield ("cost-jloop", m("K = 24 * (L - 1 - k) + 1", "K = 24 * (L - 1 - k) + 2"), src_main)
    yield ("cost-outer", m("K = i * (24 * L + 4) + 1", "K = i * (24 * L + 5) + 1"), src_main)
    yield ("cost-code", m("K = 24 * L * L + 4 * L + 9", "K = 24 * L * L + 4 * L + 10"), src_main)
    yield ("statement-body-cost", m("Runs (block cntBody) st (execBlock cntBody st) 23",
                                    "Runs (block cntBody) st (execBlock cntBody st) 22"), src_main)
    yield ("statement-count",
           m("countStarts hL g p L = countSmall hL g (nodeWindow (L := L) hL g ⟨p, hp⟩)",
             "countStarts hL g p L = countSmall hL g (nodeWindow (L := L) hL g ⟨p, hp⟩) + 1"),
           src_main)
    yield ("statement-bound-sign",
           m("regVal t rAccP ≤ n * (2 * 59 ^ (L - 1))",
             "regVal t rAccP < n * (2 * 59 ^ (L - 1))"), src_main)
    yield ("statement-num-sign", m("- (c : ℤ) * (n : ℤ) * (B2 : ℤ)).natAbs",
                                  "+ (c : ℤ) * (n : ℤ) * (B2 : ℤ)).natAbs"), src_main)
    yield ("statement-composed-cost", m("+ 17 + 2", "+ 17 + 3"), src_main)
    yield ("statement-linD", m("regVal t rdD = linD hn (by omega : 0 < L) hL g wv rr",
                               "regVal t rdD = linT hn (by omega : 0 < L) u g wv"), src_main)
    yield ("registration", mm("#print axioms AssemblyP1.Noisy5BLGuardRAM14.cntLoop_runs\n", ""),
           src_main)
    yield ("registration-order",
           mm("#print axioms AssemblyP1.Noisy5BLGuardRAM14.cntLoop_runs\n"
              "#print axioms AssemblyP1.Noisy5BLGuardRAM14.cntOuterBody_runs\n",
              "#print axioms AssemblyP1.Noisy5BLGuardRAM14.cntOuterBody_runs\n"
              "#print axioms AssemblyP1.Noisy5BLGuardRAM14.cntLoop_runs\n"), src_main)
    yield ("register-table", m("abbrev rB2 : Reg := 23", "abbrev rB2 : Reg := 24"), src_main)
    yield ("aux-def-startInd",
           m("⟨p % L, Nat.mod_lt _ hL⟩ then 1 else 0",
             "⟨p % L, Nat.mod_lt _ hL⟩ then 2 else 0"), src_main)
    yield ("aux-invariant-CntInv", m("hs : s = L - i", "hs : s = L - i + 1"), src_main)
    yield ("aux-theorem-absDiff",
           m("(D - E) + (E - D) < 2 ^ W", "(D - E) + (E - D) ≤ 2 ^ W"), src_main)


def main() -> int:
    src14 = read(RAM14)
    src13 = read(RAM13)
    src_main = read(MAIN)
    try:
        verify_text(src14, src13, src_main)
    except Fail as e:
        print("FAIL:", e)
        return 1
    rejected = 0
    nmut = 0
    for name, m14, mmain in mutations(src14, src_main):
        nmut += 1
        if m14 == src14 and mmain == src_main:
            print(f"FAIL: mutation {name} did not apply")
            return 1
        try:
            verify_text(m14, src13, mmain)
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
