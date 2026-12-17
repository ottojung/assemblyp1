#!/usr/bin/env python3
"""Finite structural and arithmetic checks for docs/research/lean-506-guard-q16-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness (the sampled
vectors come from a fixed deterministic linear congruential generator).
The checks are, against AssemblyP1/Noisy5BLGuardRAM6.lean (and the reused
segment lists of AssemblyP1/Noisy5BLGuardRAM5.lean):

  A. the register table of RAM5 has exactly 32 entries, all distinct,
     covering 0..31 (Reg = Fin 32); the (Q) program is the composition
     qCode6 = seq qPreCode (seq qLoop (block qFin)); the module contains
     no sorry, admit or axiom;
  B. the flat instruction arithmetic: the prelude is 18 instructions
     (45 = 1+11+(1+9+(1+7+(1+7+7)))), the body is 52 (105 = 2*52+1), the
     final block is 2 (5 = 2*2+1), one loop iteration costs 106 = 1+105,
     so the loop costs 636u+2651 = 106*(6u+25)+1 and the stage costs
     636u+2703 = 2+45+(636u+2651)+5 for a range of u; the flat qBody is
     the concatenation qSeg1a++...+qSeg5 and qPre is qPre1++...+qPre4;
  C. the O(nL) bound: under the gate's consequences u <= n*L and
     1 <= n*L, 636u+2703 <= 3339*(n*L);
  D. the group arithmetic G_Q = 6u+25 is odd and G_Q/2+1 = 3u+13;
  E. the count invariant step of filter_count_succ exhaustively for
     G <= 12 (all bit vectors, all j): card{i<j+1 | P i} =
     card{i<j | P i} + (if P j then 1 else 0);
  F. the median arithmetic exhaustively for small values:
      1 - (if c < h then 1 else 0) = (if h <= c then 1 else 0);
  G. the bridge: the denominator identity (300*card^2)^2 = card^4*90000
     and the word bit 1 - (if rhs < lhs then 1 else 0) equals the leSqrt
     decision (num <= 0 or num^2*n <= T*den^2), matching groupDiff/leSqrt
     exactly, on samples that exercise both outcomes (some pass, some
     fail).

It checks no proof term; those are checked by `lake build`.
"""

import math
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE6 = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM6.lean"
MODULE5 = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM5.lean"

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


source6 = MODULE6.read_text(encoding="utf-8")
source5 = MODULE5.read_text(encoding="utf-8")

# ---------------------------------------------------------------------------
# A. the assembled program, the register table and no forbidden declarations

check(re.search(r"def qCode6 : Code := \.seq qPreCode \(\.seq qLoop \(block qFin\)\)", source6)
      is not None, "qCode6 is not the documented composition")
REG_RE = re.compile(r"^def\s+(r\w+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", re.M)
regs = {name: int(idx) for name, idx in REG_RE.findall(source5)}
check(len(regs) == 32, "RAM5: expected 32 registers, found %d" % len(regs))
check(sorted(regs.values()) == list(range(32)),
      "RAM5: register indices are not exactly 0..31: %r" % sorted(regs.values()))
for word in ("sorry", "admit", "axiom"):
    check(not re.search(r"\b" + word + r"\b", source6), "RAM6 contains %r" % word)

# ---------------------------------------------------------------------------
# B. instruction and cost arithmetic


def entries_of(source, name):
    m = re.search(r"def\s+" + name + r"\s*:\s*List Instr\s*:=\s*\[(.*?)\]", source, re.S)
    if m is None:
        return None
    return [c.strip() for c in m.group(1).split(",") if c.strip()]


LISTS = {
    "qPre1": 5, "qPre2": 4, "qPre3a": 3, "qPre3b": 3, "qPre4": 3,
    "qSeg1a": 10, "qSeg1b": 8, "qSeg2a": 7, "qSeg2b": 2,
    "qSeg3a": 7, "qSeg3b": 2, "qSeg4": 8, "qSeg5": 8,
}
entries = {}
for name, expected in LISTS.items():
    got = entries_of(source5, name)
    check(got is not None, "RAM5: %s not found" % name)
    if got is None:
        continue
    entries[name] = got
    check(len(got) == expected, "RAM5: %s has %d entries, expected %d"
          % (name, len(got), expected))

if len(entries) == len(LISTS):
    body = entries_of(source5, "qBody")
    check(body is not None, "RAM5: qBody not found")
    if body is not None:
        flat = []
        for name in ("qSeg1a", "qSeg1b", "qSeg2a", "qSeg2b",
                     "qSeg3a", "qSeg3b", "qSeg4", "qSeg5"):
            flat.extend(entries[name])
        check(body == flat, "RAM5: qBody is not qSeg1a++...+qSeg5")
    check(re.search(r"def qPre : List Instr := qPre1 \+\+ qPre2 \+\+ qPre3a \+\+ qPre3b \+\+ qPre4",
                    source5) is not None, "RAM5: qPre is not qPre1++...+qPre4")

pre_instrs = sum(LISTS[k] for k in ("qPre1", "qPre2", "qPre3a", "qPre3b", "qPre4"))
body_instrs = sum(LISTS[k] for k in ("qSeg1a", "qSeg1b", "qSeg2a", "qSeg2b",
                                    "qSeg3a", "qSeg3b", "qSeg4", "qSeg5"))
fin_instrs = 2
check(pre_instrs == 18, "prelude is %d instructions, expected 18" % pre_instrs)
check(body_instrs == 52, "body is %d instructions, expected 52" % body_instrs)

block = {name: 2 * LISTS[name] + 1 for name in LISTS}
pre_cost = 1 + block["qPre1"] + (1 + block["qPre2"] + (1 + block["qPre3a"] +
    (1 + block["qPre3b"] + block["qPre4"])))
check(pre_cost == 45, "qPreCode costs %d, expected 45" % pre_cost)
body_cost = 2 * body_instrs + 1
check(body_cost == 105, "flat qBody costs %d, expected 105" % body_cost)
fin_cost = 2 * fin_instrs + 1
check(fin_cost == 5, "qFin costs %d, expected 5" % fin_cost)
iter_cost = 1 + body_cost
check(iter_cost == 106, "one loop iteration costs %d, expected 106" % iter_cost)

for u in range(0, 2001):
    G = 6 * u + 25
    loop_cost = iter_cost * G + 1
    total = 2 + pre_cost + loop_cost + fin_cost
    check(loop_cost == 636 * u + 2651, "loop cost mismatch at u=%d" % u)
    check(total == 636 * u + 2703, "total cost mismatch at u=%d" % u)
check(re.search(r"636 \* u \+ 2703", source6) is not None, "module does not state 636u+2703")
check(re.search(r"3339 \* \(n \* L\)", source6) is not None, "module does not state 3339(nL)")

# ---------------------------------------------------------------------------
# C. the O(nL) bound under the gate

for nL in range(1, 400):
    for u in range(0, nL + 1):
        check(636 * u + 2703 <= 3339 * nL, "bound fails at u=%d, nL=%d" % (u, nL))

# ---------------------------------------------------------------------------
# D. group arithmetic

for u in range(0, 2001):
    G = 6 * u + 25
    check(G % 2 == 1, "G_Q not odd at u=%d" % u)
    check(G // 2 + 1 == 3 * u + 13, "G_Q/2+1 mismatch at u=%d" % u)

# ---------------------------------------------------------------------------
# E. the count invariant step, exhaustively for small G

for G in range(1, 13):
    for mask in range(2 ** G):
        P = [(mask >> i) & 1 for i in range(G)]
        for j in range(G):
            before = sum(1 for i in range(j) if P[i])
            after = sum(1 for i in range(j + 1) if P[i])
            check(after == before + (1 if P[j] else 0),
                  "count step fails at G=%d mask=%d j=%d" % (G, mask, j))

# ---------------------------------------------------------------------------
# F. the median arithmetic

for c in range(0, 200):
    for h in range(0, 200):
        left = 1 - (1 if c < h else 0)
        right = 1 if h <= c else 0
        check(left == right, "median arithmetic fails at c=%d h=%d" % (c, h))

# ---------------------------------------------------------------------------
# G. the bridge


def lcg(seed):
    x = seed
    while True:
        x = (1103515245 * x + 12345) % (2 ** 31)
        yield x


def bridge_sample(card, L, u, n, sm, sq):
    """Check one bridge sample; return True iff the leSqrt decision passes."""
    T = 49 * L * L * (u + 2)
    A = 300 * card * sum(sq)
    B = 29 * L * card * card + 300 * sum(x * x for x in sm)
    D = max(A - B, 0)
    lhs = D * D * n
    rhs = ((card * card) * (card * card)) * 90000 * T
    bit = 1 - (1 if rhs < lhs else 0)
    num = A - B
    den = 300 * card * card
    leZero = num <= 0
    sqLe = num * num * n <= T * den * den
    gok = leZero or sqLe
    check(bit == (1 if gok else 0),
          "bridge fails at card=%d L=%d u=%d n=%d sm=%r sq=%r" % (card, L, u, n, sm, sq))
    check((300 * card * card) ** 2 == card ** 4 * 90000,
          "denominator identity fails at card=%d" % card)
    return gok


gen = lcg(506)
samples = 0
passing = 0
failing = 0
for _sample in range(3000):
    card = 1 + next(gen) % 4
    L = 2 + next(gen) % 4
    u = 3 + next(gen) % 5
    n = 1 + next(gen) % 3
    sm = [next(gen) % 5 for _ in range(4)]
    sq = [next(gen) % 41 for _ in range(4)]
    if bridge_sample(card, L, u, n, sm, sq):
        passing += 1
    else:
        failing += 1
    samples += 1

# Hand-built edge samples: the empty group, and one where rhs = lhs exactly
# (so the strict comparison rhs < lhs and the non-strict one differ).
# card=300, L=2, n=u+2: A-B = 300*card^2*7L and T = (7L)^2*n.
EDGES = [
    (0, 2, 3, 1, [0, 0, 0, 0], [0, 0, 0, 0]),
    (300, 2, 3, 5, [0, 0, 0, 0], [4258, 0, 0, 0]),
]
for card, L, u, n, sm, sq in EDGES:
    T = 49 * L * L * (u + 2)
    A = 300 * card * sum(sq)
    B = 29 * L * card * card + 300 * sum(x * x for x in sm)
    D = max(A - B, 0)
    rhs = ((card * card) * (card * card)) * 90000 * T
    check(D * D * n == rhs, "edge sample is not on the boundary at card=%d" % card)
    if bridge_sample(card, L, u, n, sm, sq):
        passing += 1
    else:
        failing += 1
    samples += 1

# the sampled family must exercise both outcomes of the decision
check(passing > 0, "no bridge sample passes: the check would be vacuous")
check(failing > 0, "no bridge sample fails: the rejecting branch is never exercised")

# ---------------------------------------------------------------------------

if FAILS:
    for f in FAILS:
        print("FAIL: " + f, file=sys.stderr)
    sys.exit(1)
print("OK: %d checks passed (registers: %d, costs: prelude %d, body %d, loop 636u+2651, "
      "total 636u+2703; %d bridge samples: %d pass, %d fail)"
      % (CHECKS, len(regs), pre_cost, body_cost, samples, passing, failing))
