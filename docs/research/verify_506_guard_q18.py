#!/usr/bin/env python3
"""Finite structural and arithmetic checks for docs/research/lean-506-guard-q18-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness.
The checks are, against AssemblyP1/Noisy5BLGuardRAM8.lean:

  A. the register table: every defined register is a word register
     (index < 32), the indices are pairwise distinct, and the module
     contains no sorry, admit or axiom;
  B. the instruction lists: xiInd 7, xiAcc 9, xiTail 2 entries, each
     referring only to defined registers;
  C. the block costs 2k+1 (15, 19, 5) and the body cost
     41 = 1 + 15 + (1 + 19 + 5) of xiCoord = seq (block xiInd)
     (seq (block xiAcc) (block xiTail));
  D. the loop: 42 i + 1 steps for i remaining reads, so 42 n + 1 at the
     start of one coordinate, and 42 n + 1 <= 42 (n L) + 1 for L >= 1;
  E. the correction identity, exhaustively for all indicator pairs and
     1 <= L <= 8: (c=0 ? L : 0) - (c=1 ? 59L : 0) + pm (3481L) =
     L * ((i0 ? 59 : -1) * (i1 ? 59 : -1)) with c = i0 + i1, pm = i0 i1;
  F. the boundary-sum recurrence on small read lists:
     xiLSum (take (k+1)) = xiLSum (take k) + xiInt (r k), and the
     per-read bound |xiInt| <= 3481;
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

# ---------------------------------------------------------------------------
# D. the loop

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
# F. the boundary-sum recurrence on small read lists

# xiInt on letters y0, y1 against a, b: (y0 == a ? 59 : -1) * (y1 == b ? 59 : -1)


def xi_int(y0, y1, a, b):
    return (59 if y0 == a else -1) * (59 if y1 == b else -1)


sizes = (0, 1, 2, 3)
letters = range(4)
for a in letters:
    for b in letters:
        reads = [(0, 1), (2, 3), (1, 1), (3, 0)]
        total = 0
        for k, (y0, y1) in enumerate(reads):
            # the prefix sum before adding read k
            prefix = sum(xi_int(r[0], r[1], a, b) for r in reads[:k])
            check(prefix == total, "prefix sum mismatch at k=%d" % k)
            total = total + xi_int(y0, y1, a, b)
            check(abs(xi_int(y0, y1, a, b)) <= 3481, "per-read bound")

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
