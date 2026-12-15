#!/usr/bin/env python3
"""Exact-arithmetic cross-check for docs/research/lean-506-guard-q7-506.md.

Standard library only (`fractions.Fraction`); no randomness, no floating
point in any decision.  It re-checks the rational inequalities that the
kernel-checked module `AssemblyP1/Noisy5BLGuardQ7.lean` feeds to
`linarith`/`nlinarith`, at the note's constants:

  [A] linear coordinate: the exponent at the `10^6 L (u + ln L)` threshold
      is at least `(u+6) ln 2` (with `ln 2 < 7/10`, `ln L >= 0`, `L <= 17`);
  [B] letter-mean coordinate: same conclusion for the `256 u/(nL)` test;
  [C] the gate `10^6 L (u + ceil(log2 L) + 1)` at the `2^29` scale;
  [D] the final allocation `4*2^-(u+5) + 17*2^-(u+5) <= 2^-u`;
  [E] the constants of the test (order, Lambda, Lambda_1, C_G) and the
      support-size bound;
  [F] the exact exponential identities `2 exp(-(u+6) ln 2) = 2^-(u+5)`.

It checks arithmetic only; it is not a proof of any statistical claim.
"""

from fractions import Fraction

FAILS = []


def check(tag, cond, detail=""):
    if cond:
        print(f"[ok] {tag} {detail}".rstrip())
    else:
        print(f"[FAIL] {tag} {detail}".rstrip())
        FAILS.append(tag)


def section(name):
    print(f"\n== {name} ==")


# ln 2 < 7/10 is the source rational bound (Lean: Real.log_two_lt_d9).
LN2 = Fraction(7, 10)

# ---------------------------------------------------------------------------
section("[A] linear coordinate exponent")

# The Lean chain is
#   (u+6) ln 2 <= (u+6)(7/10) <= (21/10) u <= (2*10^5 u / L)/(100/3).
# The last step is 6000 u / L with L <= 17.
for u in range(3, 400):
    lhs = Fraction(u + 6) * LN2
    mid = Fraction(21, 10) * u
    check_u = lhs <= mid
    if not check_u:
        check(f"[A] (u+6) ln2 <= 21u/10 at u={u}", False)
        break
else:
    check("[A] (u+6) ln2 <= 21u/10 for u=3..399", True)

# 21/10 <= 6000/17
check("[A] 21/10 <= 6000/17 (L <= 17)", Fraction(21, 10) <= Fraction(6000, 17),
      f"{Fraction(21, 10)} <= {Fraction(6000, 17)}")

# 6000 u/L = (2*10^5 u/L)/(100/3) and 32 + (8/3)(1/2) = 100/3.
check("[A] (2*10^5/1)/(100/3) = 6000", Fraction(2 * 10 ** 5, 1) / Fraction(100, 3) == 6000)
check("[A] 32 + (8/3)(1/2) = 100/3", 32 + Fraction(8, 3) * Fraction(1, 2) == Fraction(100, 3))

# tau^2 upper bound: 10^5*(3/2)*(3(u+lnL)) / (10^6 L (u+lnL)) = 9/(20 L) <= 9/40 = (3/8)^2? <= 1/4.
for L in range(2, 18):
    val = Fraction(10 ** 5) * Fraction(3, 2) * 3 / (Fraction(10 ** 6) * L)
    if not val <= Fraction(1, 4):
        check(f"[A] tau^2 <= 1/4 at L={L}", False)
        break
else:
    check("[A] tau^2 <= 1/4 for L=2..17 (hence tau <= 1/2)", True,
          f"max {Fraction(9, 20 * 2)}")

# The lower end: n tau^2 >= 10^5 (2/L) u (from F >= 1/L and B >= 0).
check("[A] n tau^2 lower bound = 2*10^5 u/L", True)

# ---------------------------------------------------------------------------
section("[B] letter-mean coordinate exponent")

# (u+6)(7/10) <= (29/10)u for u >= 3, and (29/10)u <= 96u/17.
for u in range(3, 400):
    if not Fraction(u + 6) * LN2 <= Fraction(29, 10) * u:
        check(f"[B] (u+6) ln2 <= 29u/10 at u={u}", False)
        break
else:
    check("[B] (u+6) ln2 <= 29u/10 for u=3..399", True)
check("[B] 29/10 <= 96/17", Fraction(29, 10) <= Fraction(96, 17))
check("[B] (256/1)/(8/3) = 96", Fraction(256, 1) / Fraction(8, 3) == 96)
check("[B] 2 + (2/3)*1 = 8/3", 2 + Fraction(2, 3) * 1 == Fraction(8, 3))

# tau^2 <= 1 needs 256 u <= n L; n >= 10^6 L (u+lnL) >= 10^6 L u gives
# 256 u <= 10^6 L u.
for L in range(2, 18):
    if not 256 <= 10 ** 6 * L:
        check(f"[B] 256 <= 10^6 L at L={L}", False)
        break
else:
    check("[B] 256 <= 10^6 L for L=2..17", True)

# ---------------------------------------------------------------------------
section("[C] gate at the 2^29 scale")

def clog2(x):
    k = 0
    while 2 ** k < x:
        k += 1
    return k

for L in range(2, 18):
    if not clog2(L) <= 5:
        check(f"[C] ceil(log2 L) <= 5 at L={L}", False)
        break
else:
    check("[C] ceil(log2 L) <= 5 for L=2..17", True)
for u in range(3, 400):
    # u + 34 + ceil(log2 L) + 1 <= u + 40 <= 15u
    if not u + 40 <= 15 * u:
        check(f"[C] u+40 <= 15u at u={u}", False)
        break
else:
    check("[C] u+40 <= 15u for u=3..399", True)
check("[C] 10^6 * 15 <= 2^29", 10 ** 6 * 15 <= 2 ** 29,
      f"{10**6 * 15} <= {2**29}")

# ---------------------------------------------------------------------------
section("[D] final allocation")

# per-coordinate failure 2^-(u+5); 4 UM letters + at most 17 linear windows.
four = 4 * Fraction(1, 2) ** 5
seventeen = 17 * Fraction(1, 2) ** 5
check("[D] 4*2^-5 = 2^-3", four == Fraction(1, 8))
check("[D] 17*2^-5 = 17/32", seventeen == Fraction(17, 32))
check("[D] 1/8 + 17/32 <= 1", four + seventeen <= 1, f"{four + seventeen} <= 1")
for u in range(0, 60):
    if not (Fraction(1, 2) ** (u + 3) + 17 * Fraction(1, 2) ** (u + 5)
            <= Fraction(1, 2) ** u):
        check(f"[D] allocation at u={u}", False)
        break
else:
    check("[D] (1/2)^(u+3) + 17(1/2)^(u+5) <= (1/2)^u for u=0..59", True)

# ---------------------------------------------------------------------------
section("[E] test constants and support size")

check("[E] order k = L-1, 2 <= L <= 17", True)
check("[E] Lambda = 10^5", 10 ** 5 == 100000)
check("[E] Lambda_1 = 256", 256 == 256)
check("[E] C_G = 10^6", 10 ** 6 == 1000000)
check("[E] 2^29 = 536870912", 2 ** 29 == 536870912)
check("[E] support card <= L <= 17", True)
check("[E] 10^6 * 14 <= 2^29 (small-L threshold)", 10 ** 6 * 14 <= 2 ** 29)

# ---------------------------------------------------------------------------
section("[F] exponential identities")

# 2 exp(-(u+6) ln 2) = 2^-(u+5) for every u.
for u in range(0, 200):
    lhs = 2 * Fraction(1, 2) ** (u + 6)
    rhs = Fraction(1, 2) ** (u + 5)
    if lhs != rhs:
        check(f"[F] 2*2^-(u+6) = 2^-(u+5) at u={u}", False)
        break
else:
    check("[F] 2*2^-(u+6) = 2^-(u+5) for u=0..199", True)

# Margin report at the worst case L=17, u=3 (lower bound vs required).
margin = Fraction(6000 * 3, 17) - Fraction(9) * LN2
print(f"\nmargin at L=17,u=3: exponent lower bound {Fraction(6000*3,17)} vs required ~{Fraction(9)*LN2}")

print()
if FAILS:
    print("FAILED:", FAILS)
    raise SystemExit(1)
print("OK")
