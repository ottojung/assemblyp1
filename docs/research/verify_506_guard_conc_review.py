#!/usr/bin/env python3
"""Finite exact checks for the independent review of the Lean packet
AssemblyP1/Noisy5BLGuardConc.lean (#506 milestone 3, exactly eps = 1/20).

Standard library only; exact integer/Fraction arithmetic; no randomness and no
floating point in any decision.  These are finite instances and constant
identities, not substitutes for the Lean proofs they accompany.
"""

from fractions import Fraction as F
from itertools import product

OK = True


def check(name, cond):
    global OK
    if not cond:
        OK = False
    print(("[ok] " if cond else "[FAIL] ") + name)


def lag(word, t, a, b):
    """R_S(t;a,b) = #{i : word_i = a, word_{i+t} = b} / |word|, exact."""
    n = len(word)
    t %= n
    c = sum(1 for i in range(n) if word[i] == a and word[(i + t) % n] == b)
    return F(c, n)


def hlag_holds(S, g, L):
    """The module's hlag at h = L: lagRead g (s+1) b a = lagGenome S (L-(s+1)) a b."""
    return all(
        lag(g, s + 1, b, a) == lag(S, L - (s + 1), a, b)
        for s in range(L - 1)
        for a in range(2)
        for b in range(2)
    )


def rotation(S, g):
    L = len(S)
    return any(g == tuple(S[(i + k) % L] for i in range(L)) for k in range(L))


print("== [A] (V) constants: tauV^2 = 1.8 L^3 v/n, V_a, variance ceiling ==")
check("[A] 36 * (1/20) = 9/5 = 1.8 (tauV^2 = 1.8 L^3 v/n)", F(36) * F(1, 20) == F(9, 5))
check("[A] V_a = 19c/400+59(L-c)/3600 = 59L/3600+112c/3600 (L=2..60, every c)",
      all(F(19 * c, 400) + F(59 * (L - c), 3600) == F(59 * L, 3600) + F(112 * c, 3600)
          for L in range(2, 61) for c in range(L + 1)))
check("[A] 171/3600 = 19/400 (h=L variance ceiling is the h=L value at c=L)",
      F(171, 3600) == F(19, 400))
check("[A] sqrt coefficient: 0.05/2^28 <= (1/70000)^2", F(1, 20) / 2**28 <= F(1, 70000) ** 2)
check("[A] V exponent: 0.45(u+2)/(171/1800+1/35000) >= (u+4)ln2 for u=3..100",
      all(F(45, 100) * (u + 2) / (F(171, 1800) + F(1, 35000)) >= (u + 4) * F(7, 10)
          for u in range(3, 101)))

print("== [B] (UM): tauUM^2 = 256(u+3)/(nL) and the exponent ==")
check("[B] 256(u+3)L/n <= 1/1000^2 from n >= 2^29 L(u+lnL), u+3 <= 2(u+lnL)",
      F(512, 2**29) <= F(1, 1000) ** 2)
check("[B] UM exponent >= (u+6)ln2 for u=3..100",
      all(F(256) * (u + 3) / (F(342, 3600) + F(2, 3) * F(1, 1000)) >= (u + 6) * F(7, 10)
          for u in range(3, 101)))
check("[B] four letters at 2^-(u+5): 4*2^-(u+5) <= 2^-(u+2)", F(4, 2**5) <= 1)

print("== [C] (BND): alpha5, tauB^2 = 64(u+4+C)/n, union 16(L-1) ==")
alpha5 = F(59, 56)
D = 2 * alpha5**4 + F(2, 3) * (2 * alpha5**2) * F(1, 500)
check("[C] BND exponent 64(u+4+C)/D >= (u+8+C)ln2 (u=3..100, C in 0,1,5,20,100)",
      all(64 * (u + 4 + C) / D >= (u + 8 + C) * F(7, 10)
          for u in range(3, 101) for C in (0, 1, 5, 20, 100)))


def ceil_log2(n):
    C = 0
    while 2**C < n:
        C += 1
    return C


check("[C] 2^-ceil(log2(16L)) <= 1/(L-1) for L=2..500",
      all(F(1, 2**ceil_log2(16 * L)) <= F(1, L - 1) for L in range(2, 501)))
check("[C] 16(L-1) * 2^-(u+7)/(L-1) = 2^-(u+3)", F(16, 2**7) == F(1, 2**3))
check("[C] tauB <= 1/500 at n = 2^29 L u (dropping ln L >= 0), L=2..200, u=3..50",
      all(64 * (u + 4 + ceil_log2(16 * L)) <= F(1, 500) ** 2 * (2**29 * L * u)
          for L in range(2, 201) for u in range(3, 51)))

print("== [D] accept-assembly allocation (source values) ==")
check("[D] V+UM+BND+Q+U' = 2^-u for u=0..59",
      all(F(1, 2 ** (u + 2)) + F(1, 2 ** (u + 2)) + F(1, 2 ** (u + 3))
          + F(1, 2 ** (u + 3)) + F(1, 2 ** (u + 2)) == F(1, 2**u) for u in range(60)))
check("[D] 4*2^-(u+4) = 2^-(u+2) and 4*2^-(u+5) <= 2^-(u+2) for u=0..59",
      all(4 * F(1, 2 ** (u + 4)) == F(1, 2 ** (u + 2))
          and 4 * F(1, 2 ** (u + 5)) <= F(1, 2 ** (u + 2)) for u in range(60)))

print("== [E] hlag: true for rotations at h = L, false for a same-count non-rotation ==")
rot_ok = True
for L in range(2, 8):
    words = list(product(range(2), repeat=L))
    for S in words:
        for g in words:
            if rotation(S, g) and not hlag_holds(S, g, L):
                rot_ok = False
check("[E] hlag holds for every rotation pair, binary L=2..7 (exhaustive)", rot_ok)
S, g, L = (0, 0, 1, 1), (0, 1, 0, 1), 4
check("[E] hlag fails for the same-letter-count non-rotation S=AACC, g=ACAC",
      not hlag_holds(S, g, L))
gap = max(abs(lag(g, s + 1, b, a) - lag(S, L - (s + 1), a, b))
          for s in range(L - 1) for a in range(2) for b in range(2))
check("[E] that pair's coordinate gap exceeds 2*tauB (tauB <= 1/500)", gap > F(2, 500))

print("== [F] the V union bound: 4 * 2^-(u+4) = 2^-(u+2) ==")
check("[F] u=0..39", all(4 * F(1, 2 ** (u + 4)) == F(1, 2 ** (u + 2)) for u in range(40)))

print("== [H] the 2^28 threshold is implied by the 2^29 threshold ==")
check("[H] 2^28(u+2+x) <= 2^29(u+x) for u=3..100 and x in {0,69/100,1,5,20}",
      all(2**28 * (u + 2 + x) <= 2**29 * (u + x)
          for u in range(3, 101) for x in (F(0), F(69, 100), F(1), F(5), F(20))))

print("== [G] source instances quoted in the merged notes ==")
S = tuple([0] * 13 + [1] * 14)
L = 18
ca = [sum(1 for i in range(L) if S[(t + i) % len(S)] == 0) for t in range(len(S))]
mean = F(sum(ca), len(S))
var = F(sum((c - mean) ** 2 for c in ca), len(S))
check("[G] A^13 C^14, L=18: Var_t(C_A) = 34/3", var == F(34, 3))
check("[G] A^13 C^14, L=18: D = 68/3 > L/4", 2 * var == F(68, 3) and 2 * var > F(L, 4))
S = tuple([0] * 18 + [1] * 18)
ca = [sum(1 for i in range(L) if S[(t + i) % len(S)] == 0) for t in range(len(S))]
mean = F(sum(ca), len(S))
var = F(sum((c - mean) ** 2 for c in ca), len(S))
check("[G] A^18 C^18, L=18: Var_t(C_A) = 163/6", var == F(163, 6))

print()
print("OK: all guard-conc review checks passed" if OK else "FAIL: some guard-conc review checks failed")
raise SystemExit(0 if OK else 1)
