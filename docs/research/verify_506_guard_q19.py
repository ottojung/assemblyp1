#!/usr/bin/env python3
"""Finite structural and arithmetic checks for docs/research/lean-506-guard-q19-506.md (#506, E43).

Standard library only, exact integer arithmetic, no randomness.
The checks, against AssemblyP1/Noisy5BLGuardRAM9.lean (and the register
tables of its q18/q17 imports), are:

  A. the register scope: the q19 names resolve as Lean resolves them
     (q18's table, then q17 only for names q18 does not define), every
     index is below 32, the registers q19 uses are pairwise distinct, the
     constant registers are never written, and the module uses no
     forbidden declaration (sorry, admit, axiom, native_decide, unsafe,
     partial, extern, implemented_by, opaque);
  B. the instruction lists: the exact opcode/operand sequence of lagInd
     (7) and lagInc (5), with only `bin` and `load` instructions, and the
     code trees lagBody = seq (block lagInd) (block lagInc) and
     lagLoop = loop rJ lagBody;
  C. the `Runs` costs stated in the module: lagInd 15 = 2*7+1, lagInc
     11 = 2*5+1, the body 27 = 1+15+11, the loop 28 j + 1, the scan
     28 L + 1 and the gate inequality 28 L + 1 <= 28 n L + 1;
  D. the invariant and the scan statements: LagInv's p/q/j/counter fields,
     lagScan_runs' start registers p = 0, q = t % L, j = L, counter = 0,
     its conclusion counter = lagCount, and lagPref L = lagCount;
  E. the position predicate: the module's lagP is the value form of the
     `Fin` form used by lagCount, and the indicator product is its
     indicator, exhaustively over small genomes and shifts;
  F. the prefix count: lagPref (k+1) = lagPref k + indicator, the bound
     lagPref k <= k, and lagPref L = the filtered cardinality, exhaustively
     over small genomes.

It checks no proof term; those are checked by `lake build`.
"""

import itertools
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM9.lean"

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


def norm(text):
    return re.sub(r"\s+", " ", text).strip()


source = MODULE.read_text(encoding="utf-8")
flat = norm(source)

# ---------------------------------------------------------------------------
# A. registers and forbidden declarations

Q18 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM8.lean"
Q17 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM7.lean"
q18_source = Q18.read_text(encoding="utf-8")
q17_source = Q17.read_text(encoding="utf-8")

REG_DEF = re.compile(r"^(?:def|abbrev)\s+(r[A-Za-z0-9]+)\s*:\s*Reg\s*:=\s*(\d+)\s*$", re.M)


def reg_table(src):
    return {m.group(1): int(m.group(2)) for m in REG_DEF.finditer(src)}


q18_regs = reg_table(q18_source)
q17_regs = reg_table(q17_source)
check(len(q18_regs) >= 25, "too few q18 registers parsed")
check(len(q17_regs) >= 5, "too few q17 registers parsed")

# Lean's name resolution in the q19 module: q18 is opened fully, q17 only
# for rT, so a q18 name shadows a q17 name of the same spelling.
SCOPE = dict(q18_regs)
for name, value in q17_regs.items():
    SCOPE.setdefault(name, value)
check(SCOPE.get("rT") == q17_regs.get("rT"), "rT does not resolve to q17's register")

for word in ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"):
    check(not re.search(r"\b" + word + r"\b", source), "module contains %r" % word)

# ---------------------------------------------------------------------------
# B. the instruction lists and the code trees

PROGRAMS = {
    "lagInd": [
        ("bin", "add", ["rAdr", "rGb", "rP"]),
        ("load", None, ["rTmp", "rAdr"]),
        ("bin", "eq", ["rT1", "rTmp", "rA"]),
        ("bin", "add", ["rAdr", "rGb", "rQ"]),
        ("load", None, ["rTmp2", "rAdr"]),
        ("bin", "eq", ["rT2", "rTmp2", "rB"]),
        ("bin", "mul", ["rC", "rT1", "rT2"]),
    ],
    "lagInc": [
        ("bin", "add", ["rCnt", "rCnt", "rC"]),
        ("bin", "add", ["rP", "rP", "rOne"]),
        ("bin", "add", ["rTmp", "rP", "rT"]),
        ("bin", "mod", ["rQ", "rTmp", "rL"]),
        ("bin", "sub", ["rJ", "rJ", "rOne"]),
    ],
}

ENTRY = re.compile(r"^\.([a-z]+)(?:\s+\.([a-z]+))?\s+(.*)$")


def parse_program(name):
    m = re.search(r"def\s+" + name + r"\s*:\s*List Instr\s*:=\s*\[(.*?)\]", source, re.S)
    check(m is not None, "%s not found" % name)
    if m is None:
        return []
    out = []
    for entry in [e.strip() for e in m.group(1).split(",") if e.strip()]:
        em = ENTRY.match(entry)
        check(em is not None, "%s entry %r is not an instruction" % (name, entry))
        if em is None:
            continue
        kind, op, rest = em.group(1), em.group(2), em.group(3).split()
        out.append((kind, op, rest))
    return out


USED = []
for name, expected in PROGRAMS.items():
    parsed = parse_program(name)
    check(parsed == expected, "%s differs from the intended program" % name)
    USED.extend(r for _, _, ops in parsed for r in ops)

check("def lagBody : Code := .seq (block lagInd) (block lagInc)" in flat,
      "lagBody is not seq (block lagInd) (block lagInc)")
check("def lagLoop : Code := .loop rJ lagBody" in flat,
      "lagLoop is not loop rJ lagBody")

# every instruction is a register operation or a memory load: no branch,
# readBit, store or immediate hides a computation or consumes input
for name in PROGRAMS:
    for kind, op, _ in parse_program(name):
        check(kind in ("bin", "load"), "%s contains a %r instruction" % (name, kind))

# the registers used must resolve in the actual scope and be distinct
CONSTANTS = ["rL", "rOne", "rT", "rGb", "rA", "rB"]
USED.extend(CONSTANTS)
USED.extend(["rP", "rQ", "rJ", "rCnt", "rTmp", "rC"])
for r in USED:
    check(r in SCOPE, "q19 uses %s, which the opened modules do not define" % r)
resolved = {r: SCOPE[r] for r in USED if r in SCOPE}
check(all(v < 32 for v in resolved.values()), "a register index is not below 32")
check(len(set(resolved.values())) == len(resolved),
      "two registers used together share an index: %r" % resolved)


def written(name):
    return [ops[0] for _, _, ops in parse_program(name) if ops]


WRITTEN = set(written("lagInd")) | set(written("lagInc"))
for c in CONSTANTS:
    check(c not in WRITTEN, "the constant register %s is overwritten" % c)

# ---------------------------------------------------------------------------
# C. block, body, loop and scan costs as stated in the module

k_ind = len(PROGRAMS["lagInd"])
k_inc = len(PROGRAMS["lagInc"])


def block_cost(k):
    return 2 * k + 1


check(block_cost(k_ind) == 15, "lagInd block cost")
check(block_cost(k_inc) == 11, "lagInc block cost")
body = 1 + block_cost(k_ind) + block_cost(k_inc)
check(body == 27, "body cost %d != 27" % body)

check("Runs (block lagInd) st (execBlock lagInd st) %d" % block_cost(k_ind) in flat,
      "the module does not state the 15-step prefix")
check("Runs (block lagInc) st (execBlock lagInc st) %d" % block_cost(k_inc) in flat,
      "the module does not state the 11-step counter block")
check("Runs lagBody st s %d" % body in flat, "the module does not state the 27-step body")
check("∃ s K, Runs lagLoop st s K" in flat, "lagLoop_runs does not run lagLoop")
check("K = 28 * j + 1" in flat, "the module does not state K = 28 j + 1")
check("∃ s K, Runs lagLoop st s K" in flat, "lagScan_runs does not run lagLoop")
check("K = 28 * L + 1" in flat, "the module does not state K = 28 L + 1")
check("28 * L + 1 ≤ 28 * n * L + 1" in flat, "the module does not state the gate inequality")

for j in range(0, 40):
    K = j * (1 + body) + 1  # j dispatches plus bodies, plus the final test
    check(K == 28 * j + 1, "loop cost at j=%d" % j)

check("∃ s K, Runs lagLoop st s K ∧ K = 28 * j + 1" in flat,
      "lagLoop_runs does not state Runs lagLoop with K = 28 j + 1")

# ---------------------------------------------------------------------------
# D. the invariant and the scan statements

def field(text, name):
    m = re.search(r"^\s+" + name + r" : (.+)$", text, re.M)
    return m.group(1).strip() if m else None


lag_inv_block = source[source.index("structure LagInv"):]
lag_inv_block = lag_inv_block[:lag_inv_block.index("theorem lagInd_agree")]
for name, expected in (
        ("hj", "j ≤ L"),
        ("hLr", "regVal st rL = L"),
        ("hGb", "regVal st rGb = gb"),
        ("hA", "regVal st rA = aa.val"),
        ("hB", "regVal st rB = bb.val"),
        ("hOne", "regVal st rOne = 1"),
        ("hT", "regVal st rT = t"),
        ("hP", "regVal st rP = L - j"),
        ("hQ", "regVal st rQ = (L - j + t) % L"),
        ("hJ", "regVal st rJ = j"),
        ("hCnt", "regVal st rCnt = lagPref hL g aa bb t (L - j)"),
        ("hGenome", "GenomeFlat st gb g")):
    check(field(lag_inv_block, name) == expected, "LagInv.%s is not %r" % (name, expected))

scan_sig = source[source.index("theorem lagScan_runs"):]
scan_sig = scan_sig[:scan_sig.index(":= by")]
for name, expected in (
        ("hP0", "regVal st rP = 0"),
        ("hQ0", "regVal st rQ = t % L"),
        ("hJ0", "regVal st rJ = L"),
        ("hCnt0", "regVal st rCnt = 0"),
        ("hGenome", "GenomeFlat st gb g")):
    m = re.search(r"\(h" + name[1:] + r" : (.+?)\)", scan_sig, re.S)
    check(m is not None and norm(m.group(1)) == expected,
          "lagScan_runs is missing %r" % (name + " : " + expected))

check("∃ s K, Runs lagLoop st s K ∧ K = 28 * L + 1 ∧ regVal s rCnt = lagCount hL0 g t aa bb" in flat,
      "lagScan_runs does not conclude 28 L + 1 steps with counter = lagCount")
check("lagPref hL g aa bb t L = lagCount hL g t aa bb" in flat,
      "lagPref_eq_lagCount is not stated")
check("lagPref hL g aa bb t (k + 1) = lagPref hL g aa bb t k + (if lagP hL g aa bb t k then 1 else 0)" in flat,
      "lagPref_succ is not stated")
check("lagPref hL g aa bb t k ≤ k" in flat, "lagPref_le is not stated")

# the module's lagP, lagPref and lagCount forms (the value and Fin forms)
check("(g ⟨i % L, Nat.mod_lt _ hL⟩).val = aa.val ∧ (g (cycIdx L hL (i % L + t))).val = bb.val" in flat,
      "lagP is not the value form of the lag predicate")
check("def lagPref {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t k : ℕ) : ℕ := ∑ i ∈ Finset.range k, if lagP hL g aa bb t i then 1 else 0" in flat,
      "lagPref is not the range sum of the lag indicator")
exact_source = (ROOT / "AssemblyP1" / "Noisy5BLGuardExact.lean").read_text(encoding="utf-8")
check("g i = aa ∧ g (cycIdx L hL (i.val + t)) = bb" in norm(exact_source),
      "lagCount is not the filtered Fin-form cardinality")

# ---------------------------------------------------------------------------
# E. the position predicate (value form = Fin form, indicator = indicator)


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
