#!/usr/bin/env python3
"""Finite structural checks for docs/research/lean-506-guard-q15-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness.  The checks
are, against AssemblyP1/Noisy5BLGuardRAM5.lean:

  A. the register table has exactly 32 entries, all distinct, covering
     0..31 (Reg = Fin 32);
  B. the instruction lists of the prelude (qPre1, qPre2, qPre3a, qPre3b,
     qPre4) and of the per-group body (qSeg1a, qSeg1b, qSeg2a, qSeg2b,
     qSeg3a, qSeg3b, qSeg4, qSeg5) parse, use only modelled instructions
     and modelled Bin operations, and have the lengths claimed by the
     document: 18 = 5+4+3+3+3 and 52 = 10+8+7+2+7+2+8+8;
  C. every register index occurring in an instruction is a table register;
  D. the cost arithmetic of the proved Runs derivations: a block of k
     instructions costs 2k+1, the prelude Code qPreCode (seq of the five
     blocks) costs 45, and the eight body segments cost 112 in total;
  E. the module contains no sorry, admit or axiom.

It does not check any Lean proof term, and it checks no claim about the
not-yet-composed loop or the median bit; those are checked by `lake build`
(and are not proved).
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM5.lean"

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


source = MODULE.read_text(encoding="utf-8")

# ---------------------------------------------------------------------------
# A. registers

REG_RE = re.compile(r"^def\s+(r\w+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", re.M)
regs = {name: int(idx) for name, idx in REG_RE.findall(source)}
check(len(regs) == 32, f"expected 32 registers, found {len(regs)}")
check(sorted(regs.values()) == list(range(32)),
      f"register indices are not exactly 0..31: {sorted(regs.values())}")

# ---------------------------------------------------------------------------
# B. instruction lists

LISTS = {
    "qPre1": 5, "qPre2": 4, "qPre3a": 3, "qPre3b": 3, "qPre4": 3,
    "qSeg1a": 10, "qSeg1b": 8, "qSeg2a": 7, "qSeg2b": 2,
    "qSeg3a": 7, "qSeg3b": 2, "qSeg4": 8, "qSeg5": 8,
}

INSTR_RE = re.compile(
    r"\.imm\s+(r\w+)\s+\d+"
    r"|\.mov\s+(r\w+)\s+(r\w+)"
    r"|\.bin\s+\.(add|sub|mul|div|mod|lt|eq)\s+(r\w+)\s+(r\w+)\s+(r\w+)"
    r"|\.load\s+(r\w+)\s+(r\w+)"
    r"|\.store\s+(r\w+)\s+(r\w+)"
    r"|\.readBit\s+(r\w+)\s+(r\w+)"
)

parsed = {}
for name, expected in LISTS.items():
    m = re.search(r"def\s+" + name + r"\s*:\s*List Instr\s*:=\s*\[(.*?)\]", source, re.S)
    check(m is not None, f"{name}: list not found")
    if m is None:
        continue
    body = m.group(1)
    instrs = []
    for chunk in body.split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        im = INSTR_RE.fullmatch(chunk)
        check(im is not None, f"{name}: unmodelled instruction {chunk!r}")
        if im is not None:
            instrs.append(im)
    parsed[name] = instrs
    check(len(instrs) == expected, f"{name}: length {len(instrs)} != {expected}")

pre_total = sum(LISTS[k] for k in ("qPre1", "qPre2", "qPre3a", "qPre3b", "qPre4"))
body_total = sum(LISTS[k] for k in ("qSeg1a", "qSeg1b", "qSeg2a", "qSeg2b",
                                   "qSeg3a", "qSeg3b", "qSeg4", "qSeg5"))
check(pre_total == 18, f"prelude total {pre_total} != 18")
check(body_total == 52, f"body total {body_total} != 52")

# ---------------------------------------------------------------------------
# C. every used register is in the table

used = set()
for instrs in parsed.values():
    for im in instrs:
        for g in im.groups():
            if g is not None and g.startswith("r"):
                used.add(g)
missing = sorted(r for r in used if r not in regs)
check(not missing, f"registers not in the table: {missing}")

# ---------------------------------------------------------------------------
# D. cost arithmetic (block of k: 2k+1; seq adds 1)

block = {name: 2 * LISTS[name] + 1 for name in LISTS}
pre_cost = 1 + block["qPre1"] + (1 + block["qPre2"] + (1 + block["qPre3a"] +
    (1 + block["qPre3b"] + block["qPre4"])))
check(pre_cost == 45, f"qPreCode cost {pre_cost} != 45")
body_cost = sum(block[k] for k in ("qSeg1a", "qSeg1b", "qSeg2a", "qSeg2b",
                                  "qSeg3a", "qSeg3b", "qSeg4", "qSeg5"))
check(body_cost == 112, f"body segment cost {body_cost} != 112")

# ---------------------------------------------------------------------------
# E. no forbidden declarations

for word in ("sorry", "admit", "axiom"):
    check(not re.search(r"\b" + word + r"\b", source), f"module contains {word!r}")

# ---------------------------------------------------------------------------

if FAILS:
    for f in FAILS:
        print(f"FAIL: {f}", file=sys.stderr)
    sys.exit(1)
print(f"OK: {CHECKS} checks passed (registers: {len(regs)}, "
      f"prelude cost: {pre_cost}, body cost: {body_cost})")
