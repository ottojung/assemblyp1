#!/usr/bin/env python3
"""Finite, exact checks supporting docs/research/lean-506-x10-k16-review.md.

Standard library and `fractions` only; no floating point in any decision.
Evidence only: the authoritative checks are Lean's kernel plus the build and
axiom inspection recorded in the review. This script checks the numerical
constants and the source-text wiring independently of Lean.
"""

from fractions import Fraction as F
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
K16 = ROOT / "AssemblyP1/X10K16Sample.lean"
NOTE = ROOT / "docs/research/x10-decoder-half-506.md"
ROOT_LEAN = ROOT / "AssemblyP1.lean"

count = 0


def check(condition: bool, message: str) -> None:
    global count
    if not condition:
        print("[fail]", message)
        raise SystemExit(1)
    count += 1
    print("[ok]", message)


# --- exact constants of X10K16Sample -------------------------------------
alpha = F(59, 56)
V16 = F(16**2) * alpha**32
B16 = alpha**16
C16 = 8 * V16 + F(8, 3) * B16

check(V16 == F(256) * alpha**32, "V16 = 256 alpha^32 = 16^2 alpha^32")
check(B16 == alpha**16, "B16 = alpha^16")
check(C16 == 8 * V16 + F(8, 3) * B16, "C16 = 8 V16 + (8/3) B16")
check(C16 <= 11000, "C16 <= 11000")

# --- the Bernstein gate, exactly as C16_log_threshold_le -----------------
# ln 2 < 7/10 implies ln 4 < 7/5; the log threshold is linear in u, so the
# endpoint u = 3 and the slope 7 C16 / 10 <= 30000 suffice.
ln2_ub = F(7, 10)
check(C16 * (ln2_ub + 16 * (2 * ln2_ub) + 3 * ln2_ub) <= 30000 * (3 + 24),
      "gate endpoint at u = 3: C16 (ln2 + 16 ln4 + 3 ln2) <= 30000*27")
check(C16 * ln2_ub <= 30000, "gate slope: C16 ln2 <= 30000")

# --- arithmetic used by T16_le_C016_mul_scale ----------------------------
check(F(30000) * 9 <= F(10) ** 10, "30000*9 <= 10^10")
check(F(10) ** 10 * 256 * 5 >= F(3) * 10**11,
      "10^10 L^2 (u + lnL) >= 3*10^11 at L = 16, u = 3, lnL >= 2")

# --- source text: the constants and the read count ----------------------
src = K16.read_text(encoding="utf-8")
for needle in [
    "def V16 : ℝ := 256 * alpha5 ^ 32",
    "def B16 : ℝ := alpha5 ^ 16",
    "def C16 : ℝ := 8 * V16 + (8 / 3) * B16",
    "def T16 (u L : ℝ) : ℝ :=",
    "max (30000 * L * (u + 24)) (3 * 10 ^ 11 / L)",
    "def C016 : ℝ := 10 ^ 18",
]:
    check(needle in src, "X10K16Sample.lean contains %r" % needle)

note = NOTE.read_text(encoding="utf-8")
t16 = re.compile(r"T16\(u,L\) = max\( ?30000 L\(u\+24\), ?3[*x]10\^11 ?/ ?L ?\)")
check(len(t16.findall(note)) >= 2,
      "the note states T16(u,L) = max(30000 L(u+24), 3*10^11/L) (at least twice)")
check("10^18" in note, "the note states C_0 = 10^18")

# --- root wiring: imports and #print axioms ------------------------------
root = ROOT_LEAN.read_text(encoding="utf-8")
check("import AssemblyP1.X10K16Inversion" in root, "root imports X10K16Inversion")
check("import AssemblyP1.X10K16Sample" in root, "root imports X10K16Sample")
endpoints = [
    "X10K14Inversion.HInv_iff_windows14",
    "X10K14Inversion.forced_of_windows14Distinct",
    "X10K16Inversion.p2_of_windows15Distinct",
    "X10K16Inversion.d16_determines",
    "X10K16Inversion.d16_determines_of_kStar_eq",
    "X10K16Inversion.D_eq_sum_D_succ",
    "X10K16Inversion.D15_eq_of_D16_eq",
    "X10K16Inversion.forced16_of_windows15Distinct",
    "X10K16Sample.var_Tstat_channel_le_r16",
    "X10K16Sample.var_Tstat_noisy_le_r16",
    "X10K16Sample.per_query_tail16",
    "X10K16Sample.card_mer16",
    "X10K16Sample.bad16_le",
    "X10K16Sample.est16_eq_of_good",
    "X10K16Sample.gate16",
    "X10K16Sample.C16_le",
    "X10K16Sample.C16_log_threshold_le",
    "X10K16Sample.gate16_of_threshold",
    "X10K16Sample.gate16_of_T16",
    "X10K16Sample.two_le_log",
    "X10K16Sample.T16_le_C016_mul_scale",
]
for name in endpoints:
    check("#print axioms AssemblyP1.%s" % name in root,
          "root prints axioms of %s" % name)

# --- hygiene: no forbidden construct in code (comments stripped) --------
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b")
for path in [
    ROOT / "AssemblyP1/X10K14Inversion.lean",
    ROOT / "AssemblyP1/X10K16Inversion.lean",
    K16,
]:
    text = path.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    check(not forbidden.search(text), "%s: no forbidden construct in code" % path.name)

print("\nall %d review checks passed" % count)
