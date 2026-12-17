#!/usr/bin/env python3
"""Finite structural and arithmetic checks for docs/research/lean-506-guard-q17-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness.
The checks are, against AssemblyP1/Noisy5BLGuardRAM7.lean:

  A. the register table: every defined register is a word register
     (index < 32) and the indices are pairwise distinct, and the module
     contains no sorry, admit or axiom;
  B. the instruction lists: bndLoad 4, bndAbs 7, bndCmp 7, bndMul 2
     entries, each referring only to defined registers;
  C. the block costs 2k+1 (9, 15, 15, 5) and the body cost
     47 = 1+9+(1+15+(1+15+5)) of bndCoord = seq (block bndLoad)
     (seq (block bndAbs) (seq (block bndCmp) (block bndMul)));
  D. the loop: GB = 16(L-1) (parsed from the module), one step 48 = 1+47,
     K = 48 GB + 1 = 768L-767, and K <= 768*(n*L) whenever L <= n*L;
  E. the constants, parsed from the module's own definitions: bOff =
     3481 n L, bDen = 3136 n L, bT = 64 (u+4+ceilLog2(16L)), bNum =
     L xi - 3136 n lag, bY = bOff + 3136 n lag, bX = (bOff + L xi).toNat,
     bPass = decide (bD^2 n <= bT bDen^2); 3481+3136 = 6617 and
     3481+3481 = 6962; the bndAbs immediate is the bDen constant; the
     offset dominates |L xi| for |xi| <= 3481 n;
  F. exhaustive small checks: Nat.dist a b = |a-b|; the lt/eq indicator
     identity (if a<b then 1 else 0)+(if a=b then 1 else 0) =
     (if a<=b then 1 else 0); and d^2 <= d^2 n for n >= 1;
  G. the bridge: for sampled signed numerators, num^2 = d^2 with
     d = natAbs num, so the word comparison d^2 n <= bT den^2 is exactly
     Frac.sqLe's num^2 * n <= bT * den^2, with den = 3136 n L and
     bT = 64 (u+4+ceilLog2(16L)).

It checks no proof term; those are checked by `lake build`.
"""

import math
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM7.lean"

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
for m in re.finditer(r"^def\s+(r[A-Za-z0-9]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", source, re.M):
    REGISTERS[m.group(1)] = int(m.group(2))
check(len(REGISTERS) == 22, "expected the 22 register definitions")
check(all(v < 32 for v in REGISTERS.values()), "a register index is not below 32")
check(len(set(REGISTERS.values())) == len(REGISTERS), "register indices are not distinct")
for word in ("sorry", "admit", "axiom"):
    check(not re.search(r"\b" + word + r"\b", source), "module contains %r" % word)

# ---------------------------------------------------------------------------
# B. instruction lists

LISTS = {"bndLoad": 4, "bndAbs": 7, "bndCmp": 7, "bndMul": 2}
PARSED = {}
for name, expected in LISTS.items():
    m = re.search(r"def\s+" + name + r"\s*:\s*List Instr\s*:=\s*\[(.*?)\]", source, re.S)
    check(m is not None, "%s not found" % name)
    if m is None:
        continue
    entries = [c.strip() for c in m.group(1).split(",") if c.strip()]
    PARSED[name] = entries
    check(len(entries) == expected, "%s has %d entries, expected %d"
          % (name, len(entries), expected))
    for entry in entries:
        for word in re.findall(r"\br[A-Za-z0-9]+\b", entry):
            check(word in REGISTERS, "%s uses undefined register %s" % (name, word))

# ---------------------------------------------------------------------------
# B2. the definitions, parsed from the module text

FLAT = " ".join(source.split())


def definition(name):
    m = re.search(r"^def\s+" + name + r"\b.*?:=\s*(.*?)(?=\n\S|\Z)", source, re.M | re.S)
    check(m is not None, "definition %s not found" % name)
    return " ".join(m.group(1).split()) if m else ""


DEFS = {name: definition(name)
        for name in ("bT", "bDen", "bNum", "bD", "bPass", "bOff", "bX", "bY", "GB",
                     "bndLoop", "bndCoord")}

# ---------------------------------------------------------------------------
# C. costs

for name, k in LISTS.items():
    check(2 * k + 1 == {"bndLoad": 9, "bndAbs": 15, "bndCmp": 15, "bndMul": 5}[name],
          "block cost of %s is not 2k+1" % name)

cost_load, cost_abs, cost_cmp, cost_mul = 9, 15, 15, 5
cost_body = 1 + cost_load + (1 + cost_abs + (1 + cost_cmp + cost_mul))
check(cost_body == 47, "body cost is not 47")
check(re.search(r"Runs bndCoord s t' 47", source) is not None,
      "the module does not state the 47-step body")
check(DEFS["bndCoord"] ==
      ".seq (block bndLoad) (.seq (block bndAbs) (.seq (block bndCmp) (block bndMul)))",
      "bndCoord is not the stated composition")
check(DEFS["bndLoop"] == ".loop rRem bndCoord", "bndLoop is not loop rRem bndCoord")

# ---------------------------------------------------------------------------
# D. the loop and its O(nL) bound

check(DEFS["GB"] == "16 * (L - 1)", "GB is not 16 * (L - 1)")


def GB(L):
    return 16 * (L - 1)


step = 1 + cost_body
check(step == 48, "loop step is not 48")
for L in range(2, 60):
    K = step * GB(L) + 1
    check(K == 768 * L - 767, "loop cost formula fails at L=%d" % L)
    for n in range(1, 8):
        if L <= n * L:
            check(K <= 768 * (n * L), "O(nL) loop bound fails at n=%d L=%d" % (n, L))

# ---------------------------------------------------------------------------
# E. the constants, parsed from the module definitions

m = re.search(r"(\d+) \* n \* L", DEFS["bOff"])
check(m is not None, "bOff does not have the shape c * n * L")
OFF = int(m.group(1)) if m else 0
m = re.search(r"(\d+) \* n \* L", DEFS["bDen"])
check(m is not None, "bDen does not have the shape c * n * L")
DEN = int(m.group(1)) if m else 0

check(OFF == 3481, "the offset constant is not 3481 (the xiSum_abs bound)")
check(DEN == 3136, "the denominator constant is not 3136")
check(OFF + DEN == 6617, "bY bound constant")
check(OFF + OFF == 6962, "bX bound constant")
check(DEFS["bY"] == "bOff n L + %d * n * lag" % DEN, "bY is not bOff + 3136 n lag")
check(DEFS["bX"] == "((bOff n L : ℤ) + (L : ℤ) * xi).toNat",
      "bX is not the offset plus L xi")
check(DEFS["bT"] == "64 * (u + 4 + ceilLog2 (16 * L))",
      "bT is not 64 * (u + 4 + ceilLog2 (16L))")
check(DEFS["bNum"] == "(L : ℤ) * xi - %d * (n : ℤ) * (lag : ℤ)" % DEN,
      "bNum is not L xi - 3136 n lag")
check(DEFS["bD"] == "(bNum n L xi lag).natAbs", "bD is not the absolute numerator")
check(DEFS["bPass"] == "decide (bD n L xi lag ^ 2 * n ≤ bT L u * bDen n L ^ 2)",
      "bPass is not the word comparison")

m = re.search(r"\.imm rTmp (\d+)", " ".join(PARSED["bndAbs"]))
check(m is not None and int(m.group(1)) == DEN,
      "bndAbs does not form 3136 n lag from the denominator constant")

for name, pat in (
        ("bndOK_eq_bPass", r"bndOK hn hL u g r s a b = bPass n L u"),
        ("bndLoop_runs", r"K = 48 \* \(GB L - i\) \+ 1"),
        ("bndLoop_conj", r"regVal t rOK = 1 ↔ bndConjOK hn hL0 u g r = true"),
):
    check(re.search(pat, FLAT) is not None, "the module does not state %s" % name)

# the offset dominates |L xi|: for |xi| <= 3481 n the stored word
# bOff + L xi is nonnegative (the `Int.toNat` of bX).
for n in (1, 2):
    for L in range(2, 18):
        if n == 2 and L > 5:
            continue
        samples = range(-3481 * n, 3481 * n + 1) if n == 1 else (-3481 * n, -1, 0, 1, 3481 * n)
        for xi in samples:
            check(OFF * n * L + L * xi >= 0, "the offset does not dominate at n=%d L=%d xi=%d"
                  % (n, L, xi))

# ---------------------------------------------------------------------------
# F. exhaustive small checks


def nsub(a, b):
    return a - b if a >= b else 0


def dist(a, b):
    return nsub(a, b) + nsub(b, a)


for a in range(0, 41):
    for b in range(0, 41):
        check(dist(a, b) == abs(a - b), "dist identity fails at %d %d" % (a, b))

for a in range(0, 21):
    for b in range(0, 21):
        check((1 if a < b else 0) + (1 if a == b else 0) == (1 if a <= b else 0),
              "indicator identity fails at %d %d" % (a, b))

for d in range(0, 30):
    for n in range(1, 10):
        check(d * d <= d * d * n, "d^2 <= d^2 n fails at d=%d n=%d" % (d, n))

# ---------------------------------------------------------------------------
# G. the bridge on sampled values


def ceil_log2(x):
    return (x - 1).bit_length() if x > 1 else 0


for L in (2, 3, 4, 5, 7, 8, 16, 17):
    for n in (1, 2, 3, 5):
        for u in (3, 4, 7):
            bT = 64 * (u + 4 + ceil_log2(16 * L))
            den = 3136 * n * L
            for xi in (0, 1, -1, 59, -59, 100, -100, 3481 * n, -3481 * n):
                for lag in (0, 1, L // 2, L):
                    num = L * xi - 3136 * n * lag
                    d = abs(num)
                    check(num * num == d * d, "num^2 != d^2")
                    check((d * d * n <= bT * den * den)
                          == (num * num * n <= bT * den * den),
                          "word comparison differs from sqLe")

# ---------------------------------------------------------------------------

if FAILS:
    for f in FAILS:
        print("FAIL:", f)
    print("%d checks, %d failures" % (CHECKS, len(FAILS)))
    sys.exit(1)
print("OK: %d checks passed" % CHECKS)
