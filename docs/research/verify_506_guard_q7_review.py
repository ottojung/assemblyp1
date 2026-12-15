#!/usr/bin/env python3
"""Independent exact-arithmetic checks for
docs/research/lean-506-guard-q7-review-506.md.

Written by the reviewer, independent of the author's
verify_506_guard_q7.py.  Standard library only (fractions.Fraction and
integers); no randomness, no floating point in any decision.  It checks the
arithmetic that the reviewed module feeds to linarith/nlinarith, the exact
B_w formula, the allocation, a non-vacuity witness and (as a text check)
that the Lean constants are the note's constants.  It proves nothing.
"""

import re
from fractions import Fraction
from pathlib import Path

FAILS = []
HERE = Path(__file__).resolve().parent
LEAN = HERE.parent.parent / "AssemblyP1" / "Noisy5BLGuardQ7.lean"

LN2 = Fraction(7, 10)  # Lean: Real.log_two_lt_d9, i.e. ln 2 < 7/10


def check(tag, cond, detail=""):
    if cond:
        print(f"[ok] {tag} {detail}".rstrip())
    else:
        print(f"[FAIL] {tag} {detail}".rstrip())
        FAILS.append(tag)


def clog2(m):
    """Smallest k with m <= 2^k (m >= 1)."""
    k = 0
    while 2 ** k < m:
        k += 1
    return k


def ceil_log2_lower(x_num, x_den):
    """Exact ceil(log2(x)) as the smallest k with x <= 2^k, x = num/den > 0."""
    k = 0
    while Fraction(x_num, x_den) > 2 ** k:
        k += 1
    return k


# ---------------------------------------------------------------------------
print("\n== [A] B_w = ceil(log2(2/F_w)) is exactly clog 2 (ceil(2L/c)) ==")
# Bsmall hL g w = Nat.clog 2 ((2*L + c - 1)/c) with c = c_{L-1}(w;g) >= 1.
bad = []
for L in range(2, 18):
    for c in range(1, L + 1):
        m = (2 * L + c - 1) // c  # ceil(2L/c)
        if clog2(m) != ceil_log2_lower(2 * L, c):
            bad.append((L, c, clog2(m), ceil_log2_lower(2 * L, c)))
check("[A] clog 2 (ceil(2L/c)) = ceil(log2(2L/c)) for L=2..17, c=1..L",
      not bad, "" if not bad else str(bad[:3]))

# ---------------------------------------------------------------------------
print("\n== [B] linear-coordinate exponent chain ==")
ok = True
for u in range(3, 200):
    if not Fraction(u + 6) * LN2 <= Fraction(21, 10) * u:
        ok = False
        check(f"[B] (u+6) ln2 <= 21u/10 at u={u}", False)
        break
check("[B] (u+6) ln2 <= 21u/10 for u=3..199", ok)
check("[B] 21/10 <= 6000/17", Fraction(21, 10) <= Fraction(6000, 17))
check("[B] (2*10^5)/(100/3) = 6000", Fraction(2 * 10 ** 5) / Fraction(100, 3) == 6000)
check("[B] 32 + (8/3)(1/2) = 100/3", 32 + Fraction(8, 3) * Fraction(1, 2) == Fraction(100, 3))
# tau <= 1/2: 10^5*(3/2)*3(u+lnL) / (10^6 L (u+lnL)) = 9/(20L) <= 9/40 <= 1/4.
worst = max(Fraction(10 ** 5) * Fraction(3, 2) * 3 / (Fraction(10 ** 6) * L)
            for L in range(2, 18))
check("[B] tau^2 <= 1/4 for L=2..17", worst <= Fraction(1, 4), f"max {worst}")

# ---------------------------------------------------------------------------
print("\n== [C] letter-mean exponent chain ==")
ok = True
for u in range(3, 200):
    if not Fraction(u + 6) * LN2 <= Fraction(29, 10) * u:
        ok = False
        check(f"[C] (u+6) ln2 <= 29u/10 at u={u}", False)
        break
check("[C] (u+6) ln2 <= 29u/10 for u=3..199", ok)
check("[C] 29/10 <= 96/17", Fraction(29, 10) <= Fraction(96, 17))
check("[C] 256/(8/3) = 96", Fraction(256) / Fraction(8, 3) == 96)

# ---------------------------------------------------------------------------
print("\n== [D] gate at the 2^29 scale ==")
check("[D] ceil(log2 L) <= 5 for L=2..17", all(clog2(L) <= 5 for L in range(2, 18)))
check("[D] u+40 <= 15u for u=3..199", all(u + 40 <= 15 * u for u in range(3, 200)))
check("[D] 10^6 * 15 <= 2^29", 10 ** 6 * 15 <= 2 ** 29)
check("[D] 10^6 * 14 <= 2^29 (small threshold)",
      all(10 ** 6 * (u + 34) <= 14 * 10 ** 6 * u for u in range(3, 200)))

# ---------------------------------------------------------------------------
print("\n== [E] allocation ==")
check("[E] (1/2)^(u+3) + 17(1/2)^(u+5) <= (1/2)^u for u=3..199",
      all(Fraction(1, 2) ** (u + 3) + 17 * Fraction(1, 2) ** (u + 5)
          <= Fraction(1, 2) ** u for u in range(3, 200)))
check("[E] 2*2^-(u+6) = 2^-(u+5)",
      all(2 * Fraction(1, 2) ** (u + 6) == Fraction(1, 2) ** (u + 5)
          for u in range(0, 200)))

# ---------------------------------------------------------------------------
print("\n== [F] non-vacuity witness (L=17, u=3, n=6*10^10) ==")
L, u, n = 17, 3, 6 * 10 ** 10
lnL = Fraction(283, 100)  # ln 17 < 2.83 < 3
check("[F] ln 17 < 3", lnL < 3)
check("[F] gateSmall at u: 10^6 L (u+6) <= n", 10 ** 6 * L * (u + 6) <= n)
check("[F] gateSmall at u+34: 10^6 L (u+34+6) <= n", 10 ** 6 * L * (u + 34 + 6) <= n)
check("[F] 10^6 L (u+lnL) <= n",
      Fraction(10 ** 6) * L * (u + lnL) <= n)
check("[F] 10^6 L (u+34+lnL) <= 2^29 L (u+lnL)",
      Fraction(10 ** 6) * L * (u + 34 + lnL) <= 2 ** 29 * L * (u + lnL))
check("[F] 2^29 L (u+lnL) <= n", Fraction(2 ** 29) * L * (u + lnL) <= n)
check("[F] 2^28 L (u+2+lnL) <= n", Fraction(2 ** 28) * L * (u + 2 + lnL) <= n)
check("[F] gate L u n: 10^7 L (u+5+3) <= n", 10 ** 7 * L * (u + 5 + 3) <= n)
check("[F] 1 - 2^-3 > 0", 1 - Fraction(1, 2) ** 3 > 0)

# ---------------------------------------------------------------------------
print("\n== [G] Lean source constants (text check) ==")
text = LEAN.read_text()
code = re.sub(r"/-.*?-/", "", text, flags=re.S)  # drop block comments
code = re.sub(r"--[^\n]*", "", code)               # drop line comments
check("[G] order L-1: 'abbrev Kmer (L : ℕ) := DNARead (L - 1)'",
      "abbrev Kmer (L : ℕ) := DNARead (L - 1)" in code)
check("[G] two linear windows, T = (Z_0+Z_1)/2",
      "(Zsmall w Y hL 0 + Zsmall w Y hL 1) / 2" in code)
check("[G] Lambda = 10^5 in tauLin", "10 ^ 5 * (Fsmall hL g w + 1 / (L : ℝ))" in code)
check("[G] Lambda_1 = 256 in UMsmall", "Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)))" in code)
check("[G] C_G = 10^6 in gateSmall", "decide (10 ^ 6 * L * (u + ceilLog2 L + 1) ≤ n)" in code)
check("[G] B_w = clog 2 (ceil(2L/c))",
      "Nat.clog 2 ((2 * L + countSmall hL g w - 1) / countSmall hL g w)" in code)
check("[G] F_w = c_{L-1}(w;g)/L", "(countSmall hL g w : ℝ) / (L : ℝ)" in code)
check("[G] UM centre lam5*p_a(g)+1/60",
      "lam5 * readFreq g a + 1 / 60" in code)

print()
if FAILS:
    print("FAILED:", FAILS)
    raise SystemExit(1)
print("OK")
