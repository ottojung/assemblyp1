#!/usr/bin/env python3
"""Finite checks for docs/research/lean-506-guard-q12-506.md (#506, E43).

Standard library only, exact integer arithmetic, small exhaustive grids,
no randomness.  The checks are:

  A. the instruction lists `vumPre` (26) and `vumEpi` (2) parsed from
     AssemblyP1/Noisy5BLGuardRAM2.lean have the lengths and the register
     indices assumed by the Runs costs (every index is a register 0..31);
  B. the cost arithmetic of the composed stage: prelude 53, epilogue 5,
     whole vumCode 525 = 1 + 53 + (1 + 465 + 5);
  C. an exact simulation of the prelude on a small grid of (n, L, u): it
     reads only its declared inputs, writes only the invariant registers,
     and ends with 5n, 59L, nL, 9 L^3 v (3600 n^2)^2,
     256 (u+3) (900 n L)^2, rOKV = rOKU = 1 and rA2 = 4, while rN, rL,
     rV, rOne, rSumBase, rSqBase, rCntG are unchanged; every intermediate
     value fits the word width 16*W of CleanRAMArithmetic;
  D. the epilogue `eq rOKV rOKV rOne; eq rOKU rOKU rOne` is the identity
     on 0/1 accumulators when rOne = 1 (all four input pairs).

It does not check any Lean proof term; those are checked by `lake build`.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM2.lean"
BASE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM.lean"

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


# ---------------------------------------------------------------------------
# parsing

def register_table(lines):
    """name -> index for `def rX : Reg := k` lines."""
    table = {}
    for line in lines:
        m = re.match(r"def\s+(r\w+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", line)
        if m:
            table[m.group(1)] = int(m.group(2))
    return table


def instruction_body(lines, name):
    """The source text of the list body of `def name : List Instr := [...]`."""
    for i, line in enumerate(lines):
        if re.match(r"def\s+" + re.escape(name) + r"\s*:\s*List Instr", line):
            chunks = [line.split(":=", 1)[1]]
            for later in lines[i + 1:]:
                if "]" in later:
                    chunks.append(later[:later.index("]") + 1])
                    break
                chunks.append(later)
            return " ".join(chunks)
    return None


def parse_instrs(text):
    """[('.bin', '.mul', ['rN2', 'rN', 'rN']), ('.imm', None, ['rT1', '5'])]"""
    out = []
    text = text.strip()
    if text.startswith("["):
        text = text[1:]
    if text.endswith("]"):
        text = text[:-1]
    for chunk in text.split(","):
        words = chunk.split()
        if not words:
            continue
        head = words[0]
        if head == ".bin":
            out.append((".bin", words[1], words[2:]))
        elif head in (".imm", ".mov", ".load", ".store", ".readBit"):
            out.append((head, None, words[1:]))
        else:
            out.append((head, None, words[1:]))
    return out


module_lines = MODULE.read_text().splitlines()
base_lines = BASE.read_text().splitlines()
REGS = register_table(base_lines)
REGS.update(register_table(module_lines))

pre = parse_instrs(instruction_body(module_lines, "vumPre"))
epi = parse_instrs(instruction_body(module_lines, "vumEpi"))

# A. lengths and register indices
check(len(pre) == 26, "A: vumPre has %d instructions, expected 26" % len(pre))
check(len(epi) == 2, "A: vumEpi has %d instructions, expected 2" % len(epi))
for kind, op, args in pre + epi:
    for word in args:
        if word in REGS:
            check(REGS[word] < 32, "A: register %s is not a Fin 32 index" % word)
check(all(kind in (".imm", ".bin", ".mov") for kind, _, _ in pre),
      "A: the prelude only touches registers (no load/store/readBit)")
check(all(kind in (".imm", ".bin", ".mov") for kind, _, _ in epi),
      "A: the epilogue only touches registers")

# B. cost arithmetic: a block of k instructions costs 2k+1, seq adds 1
block = lambda k: 2 * k + 1
pre_cost = block(len(pre))
epi_cost = block(len(epi))
loop_cost = 465  # proved in Noisy5BLGuardRAM2.vumLoop_runs
whole = 1 + pre_cost + (1 + loop_cost + epi_cost)
check(pre_cost == 53, "B: prelude cost %d != 53" % pre_cost)
check(epi_cost == 5, "B: epilogue cost %d != 5" % epi_cost)
check(whole == 525, "B: vumCode cost %d != 525" % whole)


# ---------------------------------------------------------------------------
# C. exact simulation of the prelude

def word_bits(n, L):
    return (n * L + L + 2).bit_length() - 1 + 8


def width(n, L):
    return 16 * word_bits(n, L)


def run(instrs, regs):
    """Execute register instructions; return (final regs, list of values)."""
    regs = dict(regs)
    seen = []
    for kind, op, args in instrs:
        if kind == ".imm":
            d, k = args[0], int(args[1])
            regs[d] = k
            seen.append(k)
        elif kind == ".mov":
            d, src = args
            if src not in regs:
                return None, seen, "reads undefined %s" % src
            regs[d] = regs[src]
            seen.append(regs[d])
        elif kind == ".bin":
            d, a, b = args
            if a not in regs:
                return None, seen, "reads undefined %s" % a
            if b not in regs:
                return None, seen, "reads undefined %s" % b
            x, y = regs[a], regs[b]
            if op == ".mul":
                z = x * y
            elif op == ".add":
                z = x + y
            elif op == ".sub":
                z = x - y
            elif op == ".lt":
                z = 1 if x < y else 0
            elif op == ".eq":
                z = 1 if x == y else 0
            else:
                return None, seen, "unknown op %s" % op
            regs[d] = z
            seen.append(z)
        else:
            return None, seen, "unexpected instruction %s" % kind
    return regs, seen, None


INVARIANT_WRITES = {"rN2", "rT1", "r5N", "r59L", "rNL", "rTauV", "rDenV",
                    "rDenV2", "rRHSv", "rT2", "rTauUM", "rDenUM", "rDenUM2",
                    "rRHSu", "rOKV", "rOKU", "rA2"}
PRESERVED = ["rN", "rL", "rV", "rOne", "rSumBase", "rSqBase", "rCntG"]

points = 0
for n in range(1, 5):
    for L in range(2, 6):
        for u in range(3, 7):
            v = u + 2
            nL = n * L
            init = {
                "rN": n, "rL": L, "rV": v, "rOne": 1,
                "rSumBase": nL + 4, "rSqBase": nL + 8, "rCntG": nL,
            }
            regs, seen, err = run(pre, init)
            check(err is None, "C: n=%d L=%d u=%d prelude %s" % (n, L, u, err))
            if regs is None:
                continue
            expected = {
                "r5N": 5 * n,
                "r59L": 59 * L,
                "rNL": n * L,
                "rRHSv": 9 * L ** 3 * v * (3600 * n ** 2) ** 2,
                "rRHSu": 256 * (u + 3) * (900 * (n * L)) ** 2,
                "rOKV": 1,
                "rOKU": 1,
                "rA2": 4,
            }
            for reg, val in expected.items():
                check(regs.get(reg) == val,
                      "C: n=%d L=%d u=%d %s = %r, expected %d"
                      % (n, L, u, reg, regs.get(reg), val))
            for reg in PRESERVED:
                check(regs.get(reg) == init[reg],
                      "C: n=%d L=%d u=%d %s was clobbered" % (n, L, u, reg))
            written = {reg for reg in regs if regs[reg] != init.get(reg)}
            check(written <= INVARIANT_WRITES,
                  "C: n=%d L=%d u=%d unexpected writes %r"
                  % (n, L, u, sorted(written - INVARIANT_WRITES)))
            bound = 2 ** width(n, L)
            check(all(x < bound for x in seen),
                  "C: n=%d L=%d u=%d a value exceeds the word" % (n, L, u))
            points += 1

# D. the epilogue on 0/1 accumulators
for x in (0, 1):
    for y in (0, 1):
        regs, seen, err = run(epi, {"rOKV": x, "rOKU": y, "rOne": 1})
        check(err is None and regs is not None and regs["rOKV"] == x and regs["rOKU"] == y,
              "D: epilogue (%d, %d) changed an accumulator" % (x, y))

if FAILS:
    print("FAIL (%d of %d checks):" % (len(FAILS), CHECKS))
    for msg in FAILS[:20]:
        print("  " + msg)
    sys.exit(1)
print("OK: %d checks passed (prelude points: %d)" % (CHECKS, points))
