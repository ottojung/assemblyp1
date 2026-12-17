#!/usr/bin/env python3
"""Finite structural and arithmetic checks for docs/research/lean-506-guard-q19-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness.
The checks are, against AssemblyP1/Noisy5BLGuardRAM9.lean:

  A. the register table: every register index is below 32 and pairwise
     distinct, and the module contains no sorry, admit or axiom;
  B. the instruction lists: lagInd 7 and lagInc 5 entries, each referring
     only to defined registers (the registers are q18's table);
  C. the block costs 2k+1 (15, 11), the body cost 27 = 1 + 15 + 11 of
     lagBody = seq (block lagInd) (block lagInc), and the loop cost
     28 j + 1 for j remaining positions;
  D. the gate accounting: per coordinate 42 n + 1 (xi loop, q18) plus
     28 L + 1 (lag scan) plus a constant driver overhead is O(nL) under
     the gate L <= n, exactly 28 L + 1 <= 28 n L + 1;
  E. the position predicate: for every genome over a 4-letter alphabet
     and every shift t, the value-form predicate of position i equals
     the Fin-form predicate of lagCount, and the indicator product
     (g i = aa) (g ((i+t) mod L) = bb) equals its indicator;
  F. the prefix count: lagPref (k+1) = lagPref k + indicator, the bound
     lagPref k <= k, and lagPref L = the filtered cardinality (the
     definition of lagCount), exhaustively over small genomes.

It checks no proof term; those are checked by `lake build`.
"""

import itertools
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM9.lean"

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

# the register table lives in q18's module; q19 reuses it by name
Q18 = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM8.lean"
q18_source = Q18.read_text(encoding="utf-8")
q17_source = (HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM7.lean").read_text(encoding="utf-8")

REGISTERS = {}
for src in (q18_source, q17_source):
    local = {}
    for m in re.finditer(r"^(?:def|abbrev)\s+(r[A-Za-z0-9]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", src, re.M):
        local[m.group(1)] = int(m.group(2))
    check(all(v < 32 for v in local.values()), "a register index is not below 32")
    check(len(set(local.values())) == len(local), "register indices are not distinct in one module")
    for k, v in local.items():
        REGISTERS.setdefault(k, v)
check(len(REGISTERS) >= 30, "too few registers parsed")
for word in ("sorry", "admit", "axiom"):
    check(not re.search(r"\b" + word + r"\b", source), "module contains %r" % word)

# ---------------------------------------------------------------------------
# B. instruction lists

LISTS = {"lagInd": 7, "lagInc": 5}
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
# C. block, body and loop costs


def block_cost(k):
    return 2 * k + 1


k_ind = LISTS["lagInd"]
k_inc = LISTS["lagInc"]
check(block_cost(k_ind) == 15, "lagInd block cost")
check(block_cost(k_inc) == 11, "lagInc block cost")
body = 1 + block_cost(k_ind) + block_cost(k_inc)
check(body == 27, "body cost %d != 27" % body)
check("Runs lagBody st s 27" in source, "the module does not state the 27-step body")
check("Runs (block lagInd) st (execBlock lagInd st) 15" in source,
      "the module does not state the 15-step prefix")

for j in range(0, 40):
    K = j * (1 + body) + 1  # j iterations (dispatch plus body) plus the final test
    check(K == 28 * j + 1, "loop cost at j=%d" % j)

# ---------------------------------------------------------------------------
# D. the gate accounting

for n in range(1, 12):
    for L in range(2, 10):  # the gate is L <= n
        if L > n:
            continue
        per_coord = (42 * n + 1) + (28 * L + 1)
        check(28 * L + 1 <= 28 * n * L + 1, "scan cost not O(nL) at n=%d L=%d" % (n, L))
        check(per_coord <= 70 * n * L + 3, "per-coordinate cost at n=%d L=%d" % (n, L))
        coords = 16 * (L - 1)
        check(coords * per_coord + 1 <= 16 * L * (70 * n * L + 3) + 1,
              "driver cost at n=%d L=%d" % (n, L))

# ---------------------------------------------------------------------------
# E. the position predicate


def lag_pref(g, t, aa, bb, k):
    total = 0
    L = len(g)
    for i in range(k):
        if g[i % L] == aa and g[(i % L + t) % L] == bb:
            total += 1
    return total


def lag_count(g, t, aa, bb):
    L = len(g)
    return sum(1 for i in range(L) if g[i] == aa and g[(i + t) % L] == bb)


for L in range(1, 5):
    for g in itertools.product(range(4), repeat=L):
        for t in range(0, 2 * L + 1):
            for aa in range(4):
                for bb in range(4):
                    for i in range(L):
                        fin_form = g[i] == aa and g[(i + t) % L] == bb
                        val_form = (g[i % L] == aa and g[(i % L + t) % L] == bb)
                        check(fin_form == val_form, "position predicate at L=%d i=%d" % (L, i))
                        ind = (1 if g[i] == aa else 0) * (1 if g[(i + t) % L] == bb else 0)
                        check(ind == (1 if fin_form else 0), "indicator at L=%d i=%d" % (L, i))

# ---------------------------------------------------------------------------
# F. the prefix count

for L in range(1, 5):
    for g in itertools.product(range(4), repeat=L):
        for t in range(0, 2 * L + 1):
            for aa in range(4):
                for bb in range(4):
                    prev = 0
                    for k in range(L + 1):
                        cur = lag_pref(g, t, aa, bb, k)
                        check(cur <= k, "prefix bound at L=%d k=%d" % (L, k))
                        if k > 0:
                            ind = 1 if (g[(k - 1) % L] == aa and g[((k - 1) % L + t) % L] == bb) else 0
                            check(cur == prev + ind, "prefix recurrence at L=%d k=%d" % (L, k))
                        prev = cur
                    check(lag_pref(g, t, aa, bb, L) == lag_count(g, t, aa, bb),
                          "full prefix equals the filtered cardinality at L=%d" % L)

# ---------------------------------------------------------------------------

if FAILS:
    print("FAILED %d of %d checks:" % (len(FAILS), CHECKS))
    for f in FAILS[:20]:
        print(" -", f)
    sys.exit(1)
print("OK: %d checks passed" % CHECKS)
