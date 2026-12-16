#!/usr/bin/env python3
"""Finite checks for docs/research/lean-506-guard-q13-506.md (#506, E43).

Standard library only, exact integer arithmetic, small exhaustive grids,
no randomness.  The checks are:

  A. the instruction lists `primSetup` (7), `primPre` (8), `primInner` (9),
     `primPost` (6) and `primFinal` (9) parsed from
     AssemblyP1/Noisy5BLGuardRAM3.lean have the lengths and register
     indices assumed by the Runs costs (every index is a register 0..31);
  B. the cost arithmetic: a block of k instructions costs 2k+1, a seq adds
     1, and the potential constants of the Lean proof are consistent,
     i.e. one outer iteration costs `34 + 20 m` and satisfies
     `34 + 20 m <= 54 + 20 (k - k')` whenever `m <= k - k' + 1`;
  C. an exact simulation of the whole `primCode` (the Code tree of the
     Lean definitions) on every word over {0,1} of length 2..8 and over
     {0,1,2} of length 2..6, with the candidate stored at `gBase`, checking
     that the final decision register is `primOK`, that the failure array in
     memory is the brute-force longest-border array, that the total step
     count obeys `steps <= 64 * (n * L) + 64` at n = 1, and that the number
     of walk iterations is at most L.

It does not check any Lean proof term; those are checked by `lake build`.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardRAM3.lean"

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
for name, expected in (("primSetup", 7), ("primPre", 8), ("primInner", 9),
                       ("primPost", 6), ("primFinal", 9)):
    blocks[name] = parse_instrs(instruction_body(module_lines, name))
    check(len(blocks[name]) == expected,
          "A: %s has %d instructions, expected %d" % (name, len(blocks[name]), expected))
    for kind, op, args in blocks[name]:
        for word in args:
            if word in REGS:
                check(REGS[word] < 32, "A: register %s is not a Fin 32 index" % word)

# every instruction kind used is one of the modelled ones
for name, instrs in blocks.items():
    for kind, op, args in instrs:
        check(kind in (".imm", ".mov", ".bin", ".load", ".store"),
              "A: %s uses unmodelled instruction %s" % (name, kind))
        if kind == ".bin":
            check(op in (".add", ".sub", ".mul", ".mod", ".lt", ".eq"),
                  "A: %s uses unmodelled op %s" % (name, op))

# ---------------------------------------------------------------------------
# B. cost arithmetic

def block_cost(k):
    return 2 * k + 1


setup_cost = block_cost(len(blocks["primSetup"]))
pre_cost = block_cost(len(blocks["primPre"]))
inner_cost = block_cost(len(blocks["primInner"]))
post_cost = block_cost(len(blocks["primPost"]))
final_cost = block_cost(len(blocks["primFinal"]))
check(setup_cost == 15, "B: setup cost %d != 15" % setup_cost)
check(pre_cost == 17, "B: pre cost %d != 17" % pre_cost)
check(inner_cost == 19, "B: inner cost %d != 19" % inner_cost)
check(post_cost == 13, "B: post cost %d != 13" % post_cost)
check(final_cost == 19, "B: final cost %d != 19" % final_cost)
# one outer iteration with m walk iterations: dispatch + body
# = 1 + (1 + pre + (1 + inner + post)) = 34 + 20 m
for m in range(0, 9):
    walk = 20 * m + 1
    outer = 1 + (1 + pre_cost + (1 + walk + post_cost))
    check(outer == 34 + 20 * m, "B: outer iteration with m=%d costs %d" % (m, outer))
# the potential step used in the Lean proof
for k in range(0, 12):
    for k_next in range(0, 12):
        for m in range(0, 12):
            if m <= k - k_next + 1:
                check(34 + 20 * m <= 54 + 20 * (k - k_next),
                      "B: potential step k=%d k'=%d m=%d" % (k, k_next, m))
# whole program at n = 1: 1 + setup + (1 + outer + final) <= 64 L + 64 for L >= 2
for L in range(2, 200):
    outer = 54 * (L - 1) + 1
    whole = 1 + setup_cost + (1 + outer + final_cost)
    check(whole <= 64 * (1 * L) + 64, "B: whole cost %d > 64 L + 64 at L=%d" % (whole, L))

# ---------------------------------------------------------------------------
# C. exact simulation of primCode

def block(instrs):
    return ("block", instrs)


def simulate_word(word, alphabet):
    """Run primCode on `word`; return (regs, mem, steps, walk iterations)."""
    L = len(word)
    gBase = 100
    regs = {"rL": L, "rG": gBase}
    mem = {gBase + j: word[j] for j in range(L)}
    get = lambda r: regs.get(r, 0)
    steps = 0
    walk_iters = 0

    def put(r, v):
        regs[r] = v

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
            put(d, mem.get(get(a), 0))
        elif kind == ".store":
            a, src = args
            mem[get(a)] = get(src)
        else:
            raise AssertionError(kind)

    def run_block(instrs):
        for instr in instrs:
            exec_instr(instr)

    def run_code(code, depth=0):
        nonlocal steps, walk_iters
        if depth > 10 * L + 100:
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
                if iters > 100 * L + 100:
                    raise AssertionError("runaway loop")
                run_code(body, depth + 1)
                steps += 1
            if r == "rCont":
                walk_iters += iters

    setup = block(blocks["primSetup"])
    pre = block(blocks["primPre"])
    inner = block(blocks["primInner"])
    post = block(blocks["primPost"])
    final = block(blocks["primFinal"])
    inner_loop = ("loop", "rCont", inner)
    outer_body = ("seq", pre, ("seq", inner_loop, post))
    outer_loop = ("loop", "rRem", outer_body)
    code = ("seq", setup, ("seq", outer_loop, final))
    run_code(code)
    return regs, mem, steps, walk_iters


def borders(word):
    """f[i] = longest proper border of word[:i+1], brute force."""
    out = []
    for i in range(len(word)):
        prefix = word[:i + 1]
        best = 0
        for t in range(1, len(prefix)):
            if prefix[:t] == prefix[len(prefix) - t:]:
                best = t
        out.append(best)
    return out


def primitive(word):
    L = len(word)
    for H in range(1, L):
        if L % H == 0 and all(word[i] == word[i % H] for i in range(L)):
            return False
    return True


words = 0
max_steps = 0
for alphabet in ((0, 1), (0, 1, 2)):
    maxlen = 8 if len(alphabet) == 2 else 6
    for L in range(2, maxlen + 1):
        for x in range(len(alphabet) ** L):
            word = []
            y = x
            for _ in range(L):
                word.append(alphabet[y % len(alphabet)])
                y //= len(alphabet)
            regs, mem, steps, walk_iters = simulate_word(word, alphabet)
            gBase = 100
            exp_f = borders(word)
            got_f = [mem.get(gBase + L + j, 0) for j in range(L)]
            check(got_f == exp_f, "C: failure array %r for word %r, expected %r"
                  % (got_f, word, exp_f))
            exp_ok = 1 if primitive(word) else 0
            check(regs.get("rOK", 0) == exp_ok, "C: decision %r for word %r, expected %d"
                  % (regs.get("rOK"), word, exp_ok))
            check(steps <= 64 * (1 * L) + 64, "C: steps %d > 64 L + 64 for %r" % (steps, word))
            check(walk_iters <= L, "C: %d walk iterations > L for %r" % (walk_iters, word))
            words += 1
            max_steps = max(max_steps, steps)

if FAILS:
    print("FAIL (%d of %d checks):" % (len(FAILS), CHECKS))
    for msg in FAILS[:20]:
        print("  " + msg)
    sys.exit(1)
print("OK: %d checks passed (simulated words: %d, max steps %d)"
      % (CHECKS, words, max_steps))
