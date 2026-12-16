#!/usr/bin/env python3
"""Finite checks for docs/research/lean-506-guard-q11-506.md (#506, E43).

Standard library only, exact integer arithmetic, exhaustive small grids,
no randomness.  The checks are:

  A. the instruction lists of AssemblyP1/Noisy5BLGuardRAM2.lean have the
     lengths assumed by the Runs costs (parsed from the source);
  B. the cost arithmetic of the refined blocks (read 15, vCode 57,
     umCode 41, body 115, loop 465, whole vumCode 525);
  C. the 0/1 word logic (le_bit, bit_or, or_bit) on all small inputs;
  D. the (V) cast identities and the final bit on an exhaustive grid:
     varDiff.num = P - M, RHSv = tauVSq.num * den^2, and
     le + sq*(1-le) = (if varOK then 1 else 0);
  E. the (UM) cast identities and the final bit on the same grid;
  F. the four-letter product identity prod_bit_eq on all 16 bit tuples.

It does not check any Lean proof term; those are checked by `lake build`.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM2.lean"

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


def instruction_count(lines, name):
    """Count instruction lines of `def name : List Instr := [...]`."""
    start = None
    for i, line in enumerate(lines):
        if re.match(r"def\s+" + re.escape(name) + r"\s*:\s*List Instr", line):
            start = i
            break
    if start is None:
        return None
    count = 0
    for line in lines[start + 1:]:
        if re.match(r"(def|theorem|abbrev|structure|end)\b", line):
            break
        if re.match(r"\s+\[?\.(bin|imm|mov|load|store|readBit)\b", line):
            count += 1
    return count


# A. instruction counts parsed from the Lean source.
EXPECTED = {
    "vumPre": 26,
    "readStep": 7,
    "vStep1": 5,
    "vStep2": 6,
    "vStep3": 6,
    "vStep4": 8,
    "umStep1": 10,
    "umStep2": 9,
}
text = MODULE.read_text()
lines = text.splitlines()
counts = {}
for name, expected in EXPECTED.items():
    got = instruction_count(lines, name)
    counts[name] = got
    check(got == expected, "A: %s has %r instructions, expected %d" % (name, got, expected))
check("[.bin .eq rOKV rOKV rOne, .bin .eq rOKU rOKU rOne]" in text,
      "A: the 2-instruction epilogue is present")

# B. cost arithmetic (a block of k instructions costs 2k+1; seq adds 1).
def block(k):
    return 2 * k + 1


read_cost = block(counts.get("readStep") or 0)
vseg = [block(counts.get("vStep%d" % i) or 0) for i in (1, 2, 3, 4)]
v_code = 1 + vseg[0] + (1 + vseg[1] + (1 + vseg[2] + vseg[3]))
um_code = 1 + block(counts.get("umStep1") or 0) + block(counts.get("umStep2") or 0)
body = 1 + read_cost + (1 + v_code + um_code)
loop = 4 * (1 + body) + 1
pre = block(counts.get("vumPre") or 0)
whole = 1 + pre + (1 + loop + block(2))
check(read_cost == 15, "B: readCode cost %d != 15" % read_cost)
check(v_code == 57, "B: vCode cost %d != 57" % v_code)
check(um_code == 41, "B: umCode cost %d != 41" % um_code)
check(body == 115, "B: vumBody cost %d != 115" % body)
check(loop == 465, "B: vumLoop cost %d != 465" % loop)
check(whole == 525, "B: vumCode cost %d != 525" % whole)

# C. 0/1 word logic.
def le_bit(x, y):
    return (1 if x < y else 0) + (1 if x == y else 0)


def bit_or(x, y):
    return x + y * (1 - x)


def or_bit(x, y):
    return (1 if 0 < x + y else 0)


for x in (0, 1):
    for y in (0, 1):
        check(bit_or(x, y) == (1 if x == 1 or y == 1 else 0), "C: bit_or")
        check(or_bit(x, y) == bit_or(x, y), "C: or_bit")
for x in range(0, 9):
    for y in range(0, 9):
        check(le_bit(x, y) == (1 if x <= y else 0), "C: le_bit %d %d" % (x, y))

# D/E. exhaustive grid.  n <= 3, L <= 4, all statistic values in range.
def var_ok(n, L, s, q, c, v):
    num = 3600 * (n * q - s * s) - n * n * (112 * c + 59 * L)
    den = 3600 * n * n
    tnum = 9 * L ** 3 * v
    tden = 5 * n
    le_zero = num <= 0
    sq_le = num * num * tden <= tnum * den * den
    return num, den, tnum, tden, le_zero or sq_le


def um_ok(n, L, s, q, c, u):
    num = 900 * s - (840 * n * c + 15 * n * L)
    den = 900 * n * L
    tnum = 256 * (u + 3)
    tden = n * L
    return num, den, tnum, tden, num * num * tden <= tnum * den * den


grid = 0
for n in range(1, 4):
    for L in range(2, 5):
        for s in range(0, n * L + 1):
            for q in range(0, n * L * L + 1):
                for c in range(0, L + 1):
                    for v in range(1, 5):
                        num, den, tnum, tden, ok = var_ok(n, L, s, q, c, v)
                        P = 3600 * (n * q)
                        M = 3600 * (s * s) + n * n * (112 * c + 59 * L)
                        D = abs(P - M)
                        le = (1 if P < M else 0) + (1 if P == M else 0)
                        Rv = 9 * L ** 3 * v * (3600 * n * n) ** 2
                        sq = (1 if D * D * (5 * n) < Rv else 0) + \
                             (1 if D * D * (5 * n) == Rv else 0)
                        bit = le + sq * (1 - le)
                        check(num == P - M, "D: varDiff.num %d %d %d %d %d %d" % (n, L, s, q, c, v))
                        check(Rv == tnum * den * den, "D: RHSv")
                        check(bit == (1 if ok else 0), "D: (V) bit %d %d %d %d %d %d" % (n, L, s, q, c, v))
                        for u in range(1, 5):
                            unum, uden, utnum, utden, uok = um_ok(n, L, s, q, c, u)
                            A = 900 * s
                            B = 840 * n * c + 15 * n * L
                            UD = abs(A - B)
                            Ru = 256 * (u + 3) * (900 * (n * L)) ** 2
                            usq = (1 if UD * UD * (n * L) < Ru else 0) + \
                                  (1 if UD * UD * (n * L) == Ru else 0)
                            check(unum == A - B, "E: umDiff.num")
                            check(Ru == utnum * uden * uden, "E: RHSu")
                            check(usq == (1 if uok else 0), "E: (UM) bit")
                        grid += 1

# F. the four-letter product.
for mask in range(16):
    bits = [(mask >> i) & 1 for i in range(4)]
    prod = bits[3] * bits[2] * bits[1] * bits[0]
    check(prod == (1 if all(b == 1 for b in bits) else 0), "F: prod_bit_eq %d" % mask)

if FAILS:
    print("FAIL (%d of %d checks):" % (len(FAILS), CHECKS))
    for msg in FAILS[:20]:
        print("  " + msg)
    sys.exit(1)
print("OK: %d checks passed ((V)/(UM) grid points: %d)" % (CHECKS, grid))
