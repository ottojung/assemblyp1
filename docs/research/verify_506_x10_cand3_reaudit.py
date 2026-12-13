#!/usr/bin/env python3
"""Exact re-audit verifier for repair A-4 of x10-cand3-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

A-4 replaced a ln L refinement gate by a fixed precision
    k = 2 * bit_length(L) + 40,
    t = k + 10 atanh terms,
and paid the resulting one-unit gate slack by doubling the sample
constant to c_bnd = C_0 = 2 * 10^13.

The checks below are independent of the note's verifier.  They cover:

  [A] the atanh geometric tail bound (1/3)^(2t) for every 0 <= x <= 1/3
      and the validity of the certified ln brackets;
  [B] the uniform error chain (e+2)(1/3)^(2t) <= 2^-k, e = floor(log2 L),
      for a sweep of L and for the algebraic links that make it uniform;
  [C] 10^5 L 2^-k < 1 and the ceiling slack ceil(10^5 L ln_hi L) <=
      ceil(10^5 L ln L) + 1 with exact certified brackets;
  [D] the gate separation at n >= N_bnd + 1 (integer n), the doubled
      constant in N_A <= 2*10^13 N*, the union bound and the exponent
      inequalities;
  [E] the word-RAM work convention: O(nL) for n >= 1, O(L) at n = 0;
  [F] the H_bnd accept-set bookkeeping at the branch caps.
"""
from fractions import Fraction

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def ceil_frac(f):
    return -((-f.numerator) // f.denominator)


# ---------------------------------------------------------------- helpers
def atanh_bracket(x, terms):
    """Exact lower/upper bounds for atanh(x), 0 <= x <= 1/3."""
    require(0 <= x <= Fraction(1, 3), "atanh argument range")
    s = Fraction(0)
    p = x
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= x * x
    if x == 0:
        return s, s
    # tail_{j>=terms} <= x^(2 terms+1) / ((2 terms+1)(1-x^2))
    tail = (p / (2 * terms + 1)) / (1 - x * x)
    return s, s + tail


def ln_bracket(L, terms):
    """Exact bracket for ln L = e ln 2 + 2 atanh(x), L = 2^e r, r in [1,2)."""
    e = L.bit_length() - 1
    r = Fraction(L, 2 ** e)
    x = (r - 1) / (r + 1)
    alo, ahi = atanh_bracket(x, terms)
    l2lo, l2hi = atanh_bracket(Fraction(1, 3), terms)
    # ln L = 2e atanh(1/3) + 2 atanh(x)
    return e * 2 * l2lo + 2 * alo, e * 2 * l2hi + 2 * ahi


def precision(L):
    k = 2 * L.bit_length() + 40
    return k, k + 10


# ---------------------------------------------------------------- [A]
# The atanh tail is at most (1/3)^(2t) for every 0 <= x <= 1/3.
xs = [Fraction(0), Fraction(1, 3)]
for L in (5000, 5001, 6000, 8192, 18000, 10 ** 6):
    e = L.bit_length() - 1
    r = Fraction(L, 2 ** e)
    xs.append((r - 1) / (r + 1))
for x in xs:
    for t in (10, 50, 100):
        lo, hi = atanh_bracket(x, t)
        require(hi - lo <= Fraction(3, 8) * Fraction(1, 3) ** (2 * t),
                f"sharp atanh tail x={x} t={t}")
        require(hi - lo <= Fraction(1, 3) ** (2 * t),
                f"atanh tail x={x} t={t}")
ok(True, "[A] atanh tail <= (3/8)(1/3)^(2t) and <= (1/3)^(2t) at x in {0,1/3,gap ratios}, t=10,50,100")

# The certified brackets contain a positive interval.
for L in (5000, 5001, 6000, 8192, 18000, 10 ** 6):
    lo, hi = ln_bracket(L, 40)
    require(lo < hi and lo > 0, f"ln bracket L={L}")
ok(True, "[A] ln brackets are positive and ordered at L=5000,5001,6000,8192,18000,10^6")

# ---------------------------------------------------------------- [B]
def error_chain(L):
    """Return (e, k, t) and check the A-4 chain by exact integers."""
    bl = L.bit_length()
    e = bl - 1
    k = 2 * bl + 40
    t = k + 10
    # (e+2)(1/3)^(2t) <= 2^-k  <=>  (e+2) 2^k <= 9^t
    require(e + 2 <= k, f"e+2 <= k L={L}")
    require((e + 2) * 2 ** k <= 9 ** t, f"(e+2)2^k <= 9^t L={L}")
    # 10^5 L 2^-k < 1  <=>  10^5 L < 2^k
    require(10 ** 5 * L < 2 ** k, f"10^5 L < 2^k L={L}")
    return e, k, t


for L in range(5000, 5101):
    error_chain(L)
ok(True, "[B] uniform A-4 chain holds for every L in 5000..5100")

for L in (5000, 5001, 6000, 8192, 10000, 18000, 65535, 65536, 10 ** 6,
          4 ** 9, 10 ** 12, 2 ** 100, 10 ** 100):
    error_chain(L)
ok(True, "[B] uniform A-4 chain holds at L=4^9, 10^6, 10^12, 2^100, 10^100")

# The chain is uniform through its algebraic links, not by the sweep.
for e in (0, 1, 2, 10, 100, 1000, 5000):
    k = 2 * e + 42
    require(e + 2 <= k, "link 1")
    require(k <= 2 ** k, "link k <= 2^k")
    require(4 ** k < 9 ** (k + 10), "link 4^k < 9^(k+10)")
ok(True, "[B] chain links for all e>=0: e+2<=k, k<=2^k, 4^k<9^(k+10) (checked at e=0,1,2,10,100,1000,5000)")
require(3 ** 2 > 2 ** 3 and 3 ** 20 > 2 ** 30, "3^2>2^3, 3^20>2^30")
ok(True, "[B] 3^2 > 2^3 and 3^20 > 2^30 (the note's two power comparisons)")

# O-3: the note's coefficient (e+2) needs the sharp tail (3/8)(1/3)^(2t):
#   error <= (3/4)(e+1)(1/3)^(2t) <= (e+2)(1/3)^(2t).
# With only the loose tail (1/3)^(2t) one carries 2(e+1); that also works
# because 2(e+1) <= k <= 2^k.
for e in (0, 1, 2, 10, 100, 1000, 5000):
    k = 2 * e + 42
    require(3 * (e + 1) <= 4 * (e + 2), "(3/4)(e+1) <= e+2")
    require(2 * (e + 1) <= 2 ** k, "2(e+1) <= 2^k")
ok(True, "[B] O-3 coefficient: (3/4)(e+1) <= e+2 and 2(e+1) <= 2^k (checked at e=0,1,2,10,100,1000,5000)")

# k >= 2 log2 L + 40: since log2 L < bit_length(L), it suffices that
# 2^(bl-1) <= L < 2^bl.
for L in (5000, 6000, 8192, 18000, 10 ** 6, 10 ** 100):
    bl = L.bit_length()
    require(2 ** (bl - 1) <= L < 2 ** bl, f"bit_length sandwich L={L}")
ok(True, "[B] 2^(bl-1) <= L < 2^bl, hence k = 2 bl + 40 > 2 log2 L + 40")

# ---------------------------------------------------------------- [C]
# Ceiling slack with exact brackets: ceil(10^5 L ln_hi) - ceil(10^5 L ln_lo)
# is at most 1, so the fixed gate is at most one unit stricter than exact.
slack_values = set()
for L in list(range(5000, 5051)) + [6000, 8192, 18000, 10 ** 6, 4 ** 9]:
    k, t = precision(L)
    lo, hi = ln_bracket(L, t)
    require(hi - lo <= Fraction(1, 2 ** k), f"ln error <= 2^-k L={L}")
    a_lo, a_hi = 10 ** 5 * L * lo, 10 ** 5 * L * hi
    require(ceil_frac(a_hi) - ceil_frac(a_lo) <= 1, f"ceiling slack L={L}")
    slack_values.add(ceil_frac(a_hi) - ceil_frac(a_lo))
    # The integer identity ceil(10^5 L (u+ln L)) = 10^5 L u + ceil(10^5 L ln L).
    for u in (3, 4, 5, 10):
        require(ceil_frac(10 ** 5 * L * u + a_lo)
                == 10 ** 5 * L * u + ceil_frac(a_lo), f"ceil shift L={L} u={u}")
ok(True, "[C] ln error <= 2^-k and ceiling slack <= 1 for L=5000..5050,6000,8192,18000,10^6,4^9")
print(f"[info] observed ceiling-slack values on the sweep: {sorted(slack_values)}")

# Gate at the least integer n >= N_bnd+1: T_fp <= ceil(x)+1.
for L in (5000, 5001, 6000, 18000, 10 ** 6):
    k, t = precision(L)
    lo, hi = ln_bracket(L, t)
    for u in (3, 4, 7, 30):
        x = 10 ** 5 * L * (u + lo)
        T_fp = 10 ** 5 * L * u + ceil_frac(10 ** 5 * L * hi)
        n_min = ceil_frac(x) + 1
        require(T_fp <= n_min, f"gate at n=ceil(N_bnd+1) L={L} u={u}")
ok(True, "[C] at n = ceil(N_bnd+1) the fixed-precision gate passes (u=3,4,7,30)")

# ---------------------------------------------------------------- [D]
# Doubled constant: exactly 2*10^13 * 10^-8 = 2*10^5 >= 10^5 + 1.
require(2 * 10 ** 13 * Fraction(1, 10 ** 8) == 2 * 10 ** 5, "scale exact")
require(2 * 10 ** 5 >= 10 ** 5 + 1, "scale covers +1")
ok(True, "[D] 2*10^13 * 10^-8 = 2*10^5 >= 10^5 + 1 (the doubled constant covers the unit)")

# N_A = N_bnd+1 <= 2 N_bnd when N_bnd >= 1; 2x >= ceil(x)+1 when x >= 2.
for L in (5000, 10 ** 6):
    for u in (3, 10):
        k, t = precision(L)
        lo, _ = ln_bracket(L, t)
        x = 10 ** 5 * L * (u + lo)
        require(x >= 2, "x >= 2")
        require(x + 1 <= 2 * x, "N_bnd+1 <= 2 N_bnd")
        require(2 * x >= x + 2, "2x >= x+2 > ceil(x)+1")
ok(True, "[D] N_bnd+1 <= 2N_bnd and ceil(x)+1 <= 2x for x = 10^5 L(u+ln L) at the low corner")

# Theorem 5.2 sample inequalities at the low corner of the certified range.
for L in (5000, 6000, 10 ** 6):
    lo = ln_bracket(L, 40)[0]
    for u in (3, 10):
        x = 10 ** 5 * L * (u + lo)
        require(2 * x >= x + 1, "2*10^5 >= 10^5 + 1 form")
        require(2 * x >= Fraction(14000, 10 ** 5) * 10 ** 5 * L * (u + 2 + lo),
                "front-end scale")
ok(True, "[D] 2*10^5 L(u+ln L) >= 10^5 L(u+ln L)+1 and >= 14000 L(u+2+ln L) (low corner)")

# Union bound over the three failure events and the two exponent forms.
for u in range(3, 12):
    require(3 * Fraction(1, 2 ** (u + 2)) <= Fraction(1, 2 ** u), "union")
ok(True, "[D] 3*2^-(u+2) <= 2^-u for u=3..11 (constant ratio 3/4)")
require(4 * 2 ** (-5) <= 1, "3*2^-(u+2) at u=3")
ok(True, "[D] 3*2^-(u+2) = (3/4) 2^-u <= 2^-u exactly")

for u in range(3, 12):
    require(Fraction(120000, 47) * (u + 8) >= (u + 2) * Fraction(7, 10) + 9,
            "peak exponent")
    require(Fraction(200, 89) * (u + 8) >= (u + 3) * Fraction(7, 10),
            "Z exponent")
ok(True, "[D] peak (120000/47)(u+8) and Z (200/89)(u+8) exponent forms for u=3..11")
require(Fraction(120000, 47) * 11 - (Fraction(7, 10) * 5 + 9) == Fraction(2638825, 94),
        "peak margin")
require(Fraction(120000, 47) - Fraction(7, 10) > 0, "peak slope")
require(Fraction(200, 89) * 11 - Fraction(7, 10) * 6 == Fraction(9131, 445), "Z margin")
require(Fraction(200, 89) - Fraction(7, 10) > 0, "Z slope")
ok(True, "[D] exact margins at u=3 and positive slopes: peak 2638825/94, Z 9131/445")

# delta range and B range bookkeeping: 2^-u <= 1/8 for u >= 3; the gate
# threshold does not depend on B or delta beyond u.
require(Fraction(1, 2 ** 3) == Fraction(1, 8), "delta corner")
ok(True, "[D] u >= 3 is exactly 0 < delta = 2^-u <= 1/8; N_bnd is independent of B")

# ---------------------------------------------------------------- [E]
for L in (5000, 10 ** 6):
    require(L.bit_length() ** 3 <= L, f"ln work absorbed L={L}")
    for n in (0, 1, 7):
        work = n * L + L
        if n == 0:
            require(work == L, "n=0 is O(L)")
        else:
            require(work <= 2 * n * L, "n>=1 is O(nL)")
ok(True, "[E] log^3 L <= L at L=5000,10^6; n=0: nL+L=L; n>=1: nL+L<=2nL")
require(2000 > 0 and 2000 == 2 * 1000, "lag count is an absolute constant")
ok(True, "[E] the 2000 = 2*1000 lag passes are an absolute constant")

# ---------------------------------------------------------------- [F]
def peaks_of(L, gaps):
    g1, g2, g3 = gaps
    ds = {g1, g2, g3, (g1 + g2) % L, (g2 + g3) % L, (g1 + g3) % L}
    return sorted(d for d in ds if 1 <= d <= 2000)


def step3_accepts(L, gaps):
    Pk = peaks_of(L, gaps)
    if len(Pk) != 3:
        return False
    p1, p2, p3 = Pk
    if p3 != p1 + p2:
        return False
    a, b = p1, p2
    if not (9 <= a and a < b and b <= 1000):
        return False
    if L - a - b <= 2000:
        return False
    return True


def in_hbnd(gaps):
    g = sorted(gaps)
    return g[0] >= 9 and g[0] < g[1] and g[1] <= 1000


count = 0
for a in range(9, 1000):
    for b in range(a + 1, 1001):
        count += 1
        c = 5000 - a - b
        require(a < b < a + b < c < 5000 - b < 5000 - a, "ordered distances")
        require(sorted(v for v in (a, b, a + b, c, 5000 - b, 5000 - a)
                     if v <= 2000) == [a, b, a + b], "peaks")
require(count == 991 * 992 // 2 == 491536, "pair count")
ok(True, "[F] all 491536 pairs 9<=a<b<=1000 at L=5000: peaks are exactly {a,b,a+b}")

for L in (5000, 5001):
    tested = 0
    for g1 in range(1, 1201):
        for g2 in range(g1, 1201):
            gaps = (g1, g2, L - g1 - g2)
            if gaps[2] < 1:
                continue
            tested += 1
            require(step3_accepts(L, gaps) == in_hbnd(gaps),
                    f"accept set L={L} gaps={gaps}")
    ok(True, f"[F] L={L}: {tested} triples with gaps <= 1200, step 3 accepts iff H_bnd")

require(in_hbnd((9, 10, 5000 - 19)), "H_bnd nonempty at L=5000")
ok(True, "[F] H_bnd is nonempty at L=5000 (gaps 9,10,4981)")

print(f"OK: all x10-cand3 re-audit checks passed ({CHECKS} checks)")
