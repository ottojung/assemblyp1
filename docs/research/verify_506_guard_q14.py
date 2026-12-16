#!/usr/bin/env python3
"""Finite checks for docs/research/lean-506-guard-q14-506.md (#506, E43).

Standard library only, exact integer arithmetic, small exhaustive grids and
a fixed deterministic sample, no randomness.  The checks are:

  A. the instruction lists `gateSetup` (16), `clogBody` (4) and
     `gateFinish` (6) parsed from AssemblyP1/Noisy5BLGuardRAM4.lean have the
     lengths and register indices assumed by the Runs costs (every index is
     a register 0..31) and use only modelled instructions;
  B. the cost arithmetic: a block of k instructions costs 2k+1, a seq adds
     1, so the whole program costs `10 * clog2 L + 49`, which is at most
     `10 * (n * L) + 49` for n >= 1, L >= 2, and the ceil-halving loop runs
     `clog2 L <= L` iterations;
  C. the pure arithmetic of `gate_iff_fails`: for an exhaustive small box
     and a fixed deterministic sample of larger values,
     `10^7 * L * (u + ceilLog2 L + 3) <= n` is equivalent to the four
     negated truncated comparisons on `n / 10^7 / L`;
  D. an exact step-by-step simulation of the whole `gateCode` tree
     (registers with mod-2^w word arithmetic, control flow, dispatch and
     step count) at w = 32 on a deterministic grid of (n, L, u) that
     contains both accepting and rejecting inputs (the gate threshold
     `10^7 * L * (u + clog2 L + 3)` and its neighbours are included
     wherever they fit in 32 bits), checking that the decision register is
     `gate L u n`, the step count is exactly `10 * clog2 L + 49`, and the
     loop runs exactly `clog2 L` iterations.

It does not check any Lean proof term; those are checked by `lake build`.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM4.lean"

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
        else:
            out.append((head, None, words[1:]))
    return out


module_lines = MODULE.read_text().splitlines()
REGS = register_table(module_lines)

blocks = {}
for name, expected in (("gateSetup", 16), ("clogBody", 4), ("gateFinish", 6)):
    blocks[name] = parse_instrs(instruction_body(module_lines, name))
    check(len(blocks[name]) == expected,
          "A: %s has %d instructions, expected %d"
          % (name, len(blocks[name]), expected))
    for kind, op, args in blocks[name]:
        for word in args:
            if word in REGS:
                check(REGS[word] < 32, "A: register %s is not a Fin 32 index" % word)
        check(kind in (".imm", ".mov", ".bin", ".load", ".store", ".readBit"),
              "A: %s uses unmodelled instruction %s" % (name, kind))
        if kind == ".bin":
            check(op in (".add", ".sub", ".mul", ".div", ".mod", ".lt", ".eq"),
                  "A: %s uses unmodelled op %s" % (name, op))

# every register named in the module's register table is a distinct index
check(len(set(REGS.values())) == len(REGS),
      "A: the register table has duplicate indices")

# ---------------------------------------------------------------------------
# B. cost arithmetic

def block_cost(k):
    return 2 * k + 1


def clog2(L):
    """Nat.clog 2 L: least k with L <= 2^k (0 for L <= 1)."""
    return (L - 1).bit_length() if L >= 1 else 0


def gate(L, u, n):
    return 10 ** 7 * L * (u + clog2(L) + 3) <= n


setup_cost = block_cost(len(blocks["gateSetup"]))
body_cost = block_cost(len(blocks["clogBody"]))
finish_cost = block_cost(len(blocks["gateFinish"]))
check(setup_cost == 33, "B: setup cost %d != 33" % setup_cost)
check(body_cost == 9, "B: body cost %d != 9" % body_cost)
check(finish_cost == 13, "B: finish cost %d != 13" % finish_cost)

for L in range(2, 300):
    loop_cost = 10 * clog2(L) + 1          # 10 per iteration, final dispatch
    whole = 1 + setup_cost + (1 + loop_cost + finish_cost)
    check(whole == 10 * clog2(L) + 49,
          "B: whole cost %d != 10 clog2 L + 49 at L=%d" % (whole, L))
    for n in (1, 2, 3, 5, 100, 10 ** 7):
        check(whole <= 10 * (n * L) + 49,
              "B: whole cost %d > 10 nL + 49 at n=%d L=%d" % (whole, n, L))
    check(clog2(L) <= L, "B: clog2 %d > L" % L)

# ---------------------------------------------------------------------------
# C. the arithmetic decision gate_iff_fails

def fails(L, u, n):
    # explicit Nat truncated subtraction, exactly as in the Lean statement
    q = n // 10 ** 7
    d = q // L if L else 0
    return [q < L, d < 3, max(d - 3, 0) < u, max(d - 3 - u, 0) < clog2(L)]


cases = 0
for n in range(0, 41):
    for L in range(1, 13):
        for u in range(0, 10):
            cases += 1
            check(gate(L, u, n) == (not any(fails(L, u, n))),
                  "C: gate mismatch at n=%d L=%d u=%d" % (n, L, u))
for k in range(0, 4):
    for j in range(-2, 3):
        n = max(0, k * 10 ** 7 + j)
        for L in range(1, 25):
            for u in range(0, 8):
                cases += 1
                check(gate(L, u, n) == (not any(fails(L, u, n))),
                      "C: gate mismatch at n=%d L=%d u=%d" % (n, L, u))

x = 12345
for _ in range(400):
    x = (1103515245 * x + 12345) % (2 ** 31)
    n = x
    x = (1103515245 * x + 12345) % (2 ** 31)
    L = 1 + x % 500
    x = (1103515245 * x + 12345) % (2 ** 31)
    u = x % 200
    cases += 1
    check(gate(L, u, n) == (not any(fails(L, u, n))),
          "C: gate mismatch at n=%d L=%d u=%d" % (n, L, u))

# ---------------------------------------------------------------------------
# D. exact simulation of gateCode at w = 32

W = 32
MOD = 2 ** W


def simulate(n, L, u):
    """Run gateCode; return (regs, steps, loop iterations)."""
    regs = {"rN": n % MOD, "rL": L % MOD, "rU": u % MOD}
    get = lambda r: regs.get(r, 0)
    steps = 0
    loop_iters = 0

    def put(r, v):
        regs[r] = v % MOD

    def exec_instr(instr):
        kind, op, args = instr
        if kind == ".imm":
            put(args[0], int(args[1]))
        elif kind == ".mov":
            put(args[0], get(args[1]))
        elif kind == ".bin":
            d, a, b = args
            x, y = get(a), get(b)
            if op == ".add":
                z = x + y
            elif op == ".sub":
                z = max(x - y, 0)
            elif op == ".mul":
                z = x * y
            elif op == ".div":
                z = 0 if y == 0 else x // y
            elif op == ".mod":
                z = x if y == 0 else x % y
            elif op == ".lt":
                z = 1 if x < y else 0
            elif op == ".eq":
                z = 1 if x == y else 0
            else:
                raise AssertionError(op)
            put(d, z)
        elif kind == ".load":
            d, a = args
            put(d, 0)  # gateCode never loads
        elif kind == ".store":
            raise AssertionError("gateCode never stores")
        else:
            raise AssertionError(kind)

    def run_block(instrs):
        for instr in instrs:
            exec_instr(instr)

    def run_code(code, depth=0):
        nonlocal steps, loop_iters
        if depth > 100:
            raise AssertionError("runaway recursion")
        tag = code[0]
        if tag == "block":
            steps += block_cost(len(code[1]))
            run_block(code[1])
        elif tag == "seq":
            steps += 1
            run_code(code[1], depth + 1)
            run_code(code[2], depth + 1)
        elif tag == "loop":
            r, body = code[1], code[2]
            steps += 1
            iters = 0
            while get(r) != 0:
                iters += 1
                if iters > 1000:
                    raise AssertionError("runaway loop")
                run_code(body, depth + 1)
                steps += 1
            if r == "rCond":
                loop_iters = iters

    setup = ("block", blocks["gateSetup"])
    loop = ("loop", "rCond", ("block", blocks["clogBody"]))
    finish = ("block", blocks["gateFinish"])
    run_code(("seq", setup, ("seq", loop, finish)))
    return regs, steps, loop_iters


grid = [(n, L, u)
        for n in (1, 2, 10 ** 7 - 1, 10 ** 7, 10 ** 7 + 1, 2 * 10 ** 7, 3 * 10 ** 7 + 5)
        for L in (2, 3, 4, 5, 7, 16, 17, 18, 100)
        for u in (0, 1, 2, 3, 8, 40)]
grid += [(n, L, u) for n in (1, 2, 3) for L in range(2, 66) for u in (0, 3)]
# both branches of the decision: the gate threshold and its neighbours,
# restricted to inputs that fit in a 32-bit word
for L in (2, 3, 4, 5, 7, 16, 17):
    for u in (0, 1):
        thr = 10 ** 7 * L * (u + clog2(L) + 3)
        grid += [(n, L, u) for n in (thr - 1, thr, thr + 1) if n < 2 ** 32]
check(any(gate(L, u, n) for n, L, u in grid), "D: the grid has no accepting input")
check(any(not gate(L, u, n) for n, L, u in grid), "D: the grid has no rejecting input")

sims = 0
for n, L, u in grid:
    regs, steps, iters = simulate(n, L, u)
    check(regs.get("rOK", 0) == (1 if gate(L, u, n) else 0),
          "D: decision %r at n=%d L=%d u=%d" % (regs.get("rOK"), n, L, u))
    check(steps == 10 * clog2(L) + 49,
          "D: steps %d != 10 clog2 L + 49 at L=%d" % (steps, L))
    check(iters == clog2(L),
          "D: %d loop iterations != clog2 %d at L=%d" % (iters, L, L))
    sims += 1

if FAILS:
    print("FAIL (%d of %d checks):" % (len(FAILS), CHECKS))
    for msg in FAILS[:20]:
        print("  " + msg)
    sys.exit(1)
print("OK: %d checks passed (arithmetic cases: %d, simulated inputs: %d)"
      % (CHECKS, cases, sims))
