#!/usr/bin/env python3
"""Finite structural and arithmetic checks for docs/research/lean-506-guard-q18-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness.
The checks are, against AssemblyP1/Noisy5BLGuardRAM8.lean:

  A. the register table: every defined register is a word register
     (index < 32), the indices are pairwise distinct, and the module
     contains no sorry, admit or axiom;
  B. the instruction lists: xiInd 7, xiAcc 9, xiTail 2 entries, each
     referring only to defined registers, and the exact opcode/operand
     sequence against the intended program of the note; the code tree
     xiCoord = seq (block xiInd) (seq (block xiAcc) (block xiTail)) and
     xiLoop = loop rI xiCoord;
  C. the block costs 2k+1 (15, 19, 5), the body cost
     41 = 1 + 15 + (1 + 19 + 5), and the Runs statements with exactly
     those costs;
  D. the loop: 42 i + 1 steps for i remaining reads, so 42 n + 1 at the
     start of one coordinate, and 42 n + 1 <= 42 (n L) + 1 for L >= 1,
     with the module's K = 42 i + 1 and the final accumulator bX;
  E. the correction identity, exhaustively for all indicator pairs and
     1 <= L <= 8: (c=0 ? L : 0) - (c=1 ? 59L : 0) + pm (3481L) =
     L * ((i0 ? 59 : -1) * (i1 ? 59 : -1)) with c = i0 + i1, pm = i0 i1;
  F. the boundary sum: xiLSum is the list sum of xiInt and
     xiLSum_take_succ is the take-succ recurrence (both parsed from the
     module); the per-read product bound is 59*59 = 3481, exhaustive over
     all 4^4 boundary letter pairs and attained; the invariant's
     accumulator form and the 6962 = 2*3481 bound;
  G. the accumulator bound: the invariant's offset form
     3481 L (n - i) + L S does not exceed 6962 n L when |S| <= 3481 (n - i),
     sampled exactly.

It checks no proof term; those are checked by `lake build`.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM8.lean"

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


source = MODULE.read_text(encoding="utf-8")

# ---------------------------------------------------------------------------
# A. registers and forbidden declarations

REGISTERS = {}
for m in re.finditer(r"^(?:def|abbrev)\s+(r[A-Za-z0-9]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", source, re.M):
    REGISTERS[m.group(1)] = int(m.group(2))
check(len(REGISTERS) >= 20, "too few registers parsed")
check(all(v < 32 for v in REGISTERS.values()), "a register index is not below 32")
check(len(set(REGISTERS.values())) == len(REGISTERS), "register indices are not distinct")
for word in ("sorry", "admit", "axiom"):
    check(not re.search(r"\b" + word + r"\b", source), "module contains %r" % word)

# ---------------------------------------------------------------------------
# B. instruction lists

LISTS = {"xiInd": 7, "xiAcc": 9, "xiTail": 2}
PROGRAMS = {
    # the note's program text, restated independently of the module
    "xiInd": ["load rTmp rPtr",
              "bin eq rT1 rTmp rA",
              "bin add rAdr rPtr rOff",
              "load rTmp2 rAdr",
              "bin eq rT2 rTmp2 rB",
              "bin add rC rT1 rT2",
              "bin mul rPm rT1 rT2"],
    "xiAcc": ["bin add rAcc rAcc rC0",
              "bin eq rTmp rC rZero",
              "bin mul rTmp rTmp rL",
              "bin add rAcc rAcc rTmp",
              "bin eq rTmp rC rOne",
              "bin mul rTmp rTmp rL59",
              "bin sub rAcc rAcc rTmp",
              "bin mul rPm rPm rC0",
              "bin add rAcc rAcc rPm"],
    "xiTail": ["bin add rPtr rPtr rL",
               "bin sub rI rI rOne"],
}
for name, expected in LISTS.items():
    m = re.search(r"def\s+" + name + r"\s*:\s*List Instr\s*:=\s*\[(.*?)\]", source, re.S)
    check(m is not None, "%s not found" % name)
    if m is None:
        continue
    entries = [e.strip() for e in m.group(1).split(",") if e.strip()]
    check(len(entries) == expected, "%s has %d entries, expected %d"
          % (name, len(entries), expected))
    for entry in entries:
        for word in re.findall(r"\br[A-Za-z0-9]+\b", entry):
            check(word in REGISTERS, "%s uses undefined register %s" % (name, word))
    # the exact opcode and operand sequence, against the intended program
    got = [" ".join(tok.lstrip(".") for tok in e.split()) for e in entries]
    want = PROGRAMS[name]
    check(len(got) == len(want), "%s length against the intended program" % name)
    for pos, (g, w) in enumerate(zip(got, want)):
        check(g == w, "%s entry %d is %r, intended %r" % (name, pos, g, w))

# the code tree itself
check(re.search(r"def\s+xiCoord\s*:\s*Code\s*:=\s*"
               r"\.seq \(block xiInd\) \(\.seq \(block xiAcc\) \(block xiTail\)\)", source)
      is not None, "xiCoord is not the stated code tree")
check(re.search(r"def\s+xiLoop\s*:\s*Code\s*:=\s*\.loop rI xiCoord", source) is not None,
      "xiLoop is not loop rI xiCoord")

# ---------------------------------------------------------------------------
# C. block and body costs


def block_cost(k):
    return 2 * k + 1


k_ind = LISTS["xiInd"]
k_acc = LISTS["xiAcc"]
k_tail = LISTS["xiTail"]
check(block_cost(k_ind) == 15, "xiInd block cost")
check(block_cost(k_acc) == 19, "xiAcc block cost")
check(block_cost(k_tail) == 5, "xiTail block cost")
body = 1 + block_cost(k_ind) + (1 + block_cost(k_acc) + block_cost(k_tail))
check(body == 41, "body cost %d != 41" % body)
check("Runs xiCoord st t 41" in source, "the module does not state the 41-step body")
check("Runs (block xiInd) st (execBlock xiInd st) 15" in source,
    "the module does not state the 15-step prefix")
check("Runs (block xiAcc) st (execBlock xiAcc st) 19" in source,
    "the module does not state the 19-step accumulator block")
check("Runs (block xiTail) st (execBlock xiTail st) 5" in source,
    "the module does not state the 5-step tail")
# the cost in each Runs statement is the block cost of the parsed list
for name, cost in (("xiInd", block_cost(k_ind)), ("xiAcc", block_cost(k_acc)),
                   ("xiTail", block_cost(k_tail))):
    check(("Runs (block %s) st (execBlock %s st) %d" % (name, name, cost)) in source,
          "%s does not run in its block cost %d" % (name, cost))

# ---------------------------------------------------------------------------
# D. the loop

check(1 + body == 42, "one iteration is dispatch plus body = 42")
check("K = 42 * i + 1" in source, "the module does not state K = 42 i + 1")
check("regVal t rAcc = bX n L (xiSum hL r s a b)" in source,
      "the module does not state the final accumulator is bX")
for n in range(1, 40):
    K = n * (1 + body) + 1  # n iterations (dispatch plus body) plus the final test
    check(K == 42 * n + 1, "loop cost at n=%d" % n)
    for L in range(1, 8):
        check(K <= 42 * (n * L) + 1, "loop cost not O(nL) at n=%d L=%d" % (n, L))

# ---------------------------------------------------------------------------
# E. the correction identity (exhaustive over the indicator pairs)

for L in range(1, 9):
    for i0 in (0, 1):
        for i1 in (0, 1):
            c = i0 + i1
            pm = i0 * i1
            lhs = (L if c == 0 else 0) - (59 * L if c == 1 else 0) + pm * (3481 * L)
            xi = (59 if i0 else -1) * (59 if i1 else -1)
            check(lhs == L * xi, "correction identity at L=%d i0=%d i1=%d" % (L, i0, i1))

# ---------------------------------------------------------------------------
# F. the boundary sum: the definition, the recurrence and the per-read bound

# the comparison value in mInt_eq is the 59 of xiInt
m59 = re.search(r"mInt a y = if y = a then \((\d+) : ℤ\) else -1", source)
check(m59 is not None, "mInt_eq not found")
n59 = int(m59.group(1)) if m59 else None
# the per-read bound is 59 * 59
m3481 = re.search(r"\(xiInt hL Y s a b\)\.natAbs ≤ (\d+)", source)
check(m3481 is not None, "xiInt_natAbs_le not found")
n3481 = int(m3481.group(1)) if m3481 else None
check(n59 is not None and n3481 is not None and n59 * n59 == n3481,
      "the per-read bound is not 59 * 59")
# xiLSum is the list sum of xiInt
check(re.search(r"def\s+xiLSum.*?:=\s*\n?\s*\(l\.map \(fun Y => xiInt hL Y s a b\)\)\.sum",
                source, re.S) is not None,
      "xiLSum is not the list sum of xiInt")
# the recurrence is the take-succ identity
check("xiLSum hL s a b ((List.ofFn r).take (k + 1)) =" in source and
      "xiLSum hL s a b ((List.ofFn r).take k) + xiInt hL (r ⟨k, hk⟩) s a b" in source,
      "xiLSum_take_succ is not the take-succ recurrence")
# the correction identity and the per-read bound on every actual indicator pair
seen = set()
for a in range(4):
    for b in range(4):
        for y0 in range(4):
            for y1 in range(4):
                i0 = 1 if y0 == a else 0
                i1 = 1 if y1 == b else 0
                seen.add((i0, i1))
                value = (n59 if i0 else -1) * (n59 if i1 else -1)
                check(abs(value) <= n3481, "per-read product exceeds the bound")
                check(i0 + i1 in (0, 1, 2), "indicator sum range")
check(max(abs((n59 if i0 else -1) * (n59 if i1 else -1))
          for (i0, i1) in ((0, 0), (0, 1), (1, 0), (1, 1))) == n3481,
      "the per-read bound is not attained")
# the invariant's accumulator form and the 6962 bound are 2 * 3481
check("3481 * (L : ℤ) * ((n - i : ℕ) : ℤ)" in source, "the invariant accumulator form")
check("(L : ℤ) * xiLSum hL s a b ((List.ofFn r).take (n - i))" in source,
      "the invariant does not use the boundary sum")
check("regVal st rAcc ≤ 6962 * n * L" in source, "acc_le does not state 6962 n L")
check(source.count("regVal st rC0 = 3481 * L") == 2,
      "rC0 is not 3481 L in both the invariant and the accumulator block")
check(n3481 is not None and 6962 == 2 * n3481, "6962 is not two per-read bounds")

# ---------------------------------------------------------------------------
# G. the accumulator bound

for L in range(1, 8):
    for n in range(1, 8):
        for i in range(0, n + 1):
            for S in (-3481 * (n - i), 0, 3481 * (n - i)):
                acc = 3481 * L * (n - i) + L * S
                check(0 <= acc <= 6962 * n * L, "accumulator bound at L=%d n=%d i=%d S=%d"
                      % (L, n, i, S))

# ---------------------------------------------------------------------------

if FAILS:
    print("FAILED %d of %d checks:" % (len(FAILS), CHECKS))
    for f in FAILS[:20]:
        print(" -", f)
    sys.exit(1)
print("OK: %d checks passed" % CHECKS)
