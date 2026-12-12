#!/usr/bin/env python3
"""Independent exact verifier for the audit of near-periodic-band-506.md.

Standard library only; integers and fractions.Fraction; no floats, no Monte
Carlo.  It does not import the audited verifier
(verify_506_near_periodic_band.py); the breakpoint enumeration below is
written from the linear functions themselves rather than from the audited
case formulas.

Sections
  [A] key numerals of the note (envelope, thresholds)
  [B] Lemma MC: letter totals, Dbar >= D, and equality iff a common maximiser
  [C] Lemma RB: the chain, the integer error identity, and the fact that
      V must be argmax(bar n) rather than argmax(X)
  [D] Theorem H2: independent all-real-p exhaustion for M <= 5, the D = 2
      split at M = 40 over all real p, the V0 = V1 equality erratum, and the
      half-to-even boundary in the V0 != V1 proof
  [E] Proposition O cell at M = 5 and M = 7
  [F] breakpoint count 445071 and a brute-force dense-grid cross-check
"""

from fractions import Fraction
import math

FAIL = []


def check(tag, ok, msg):
    if ok:
        print("[ok] [%s] %s" % (tag, msg))
    else:
        print("[FAIL] [%s] %s" % (tag, msg))
        FAIL.append((tag, msg))


def comps(M):
    """All compositions of M into four ordered nonnegative parts."""
    return [(a, b, c, M - a - b - c)
            for a in range(M + 1) for b in range(M - a + 1)
            for c in range(M - a - b + 1)]


def breakpoints(a, b):
    """All p in [0,1] where some x_i or y_i is a half-integer or two x's
    (or two y's) are equal.  x = p a + (1-p) b, y = p b + (1-p) a.
    This is a generic line-based enumeration, independent of the audited
    script's formulas."""
    lines = [((a[i] - b[i]), b[i]) for i in range(4)] \
        + [((b[i] - a[i]), a[i]) for i in range(4)]
    pts = {Fraction(0), Fraction(1)}
    for (slope, intercept) in lines:
        if slope == 0:
            continue
        lo, hi = sorted([intercept, intercept + slope])
        kmin = math.ceil(lo - Fraction(1, 2))
        kmax = math.floor(hi - Fraction(1, 2))
        for k in range(kmin, kmax + 1):
            q = (Fraction(2 * k + 1, 2) - intercept) / slope
            if 0 < q < 1:
                pts.add(q)
    for family in (lines[:4], lines[4:]):
        for i in range(4):
            for j in range(i + 1, 4):
                slope = family[i][0] - family[j][0]
                intercept = family[j][1] - family[i][1]
                if slope:
                    q = Fraction(intercept, slope)
                    if 0 < q < 1:
                        pts.add(q)
    return sorted(pts)


def test_h2(a, b, p):
    """The h* = 2 mixture quantities, with built-in half-to-even rounding."""
    x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
    y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
    V0 = max(range(4), key=lambda i: (x[i], -i))
    V1 = max(range(4), key=lambda i: (y[i], -i))
    X = [round(v) for v in x]          # Fraction.__round__ is half-to-even
    Y = [round(v) for v in y]
    R = sum(X[i] for i in range(4) if i != V0) \
        + sum(Y[i] for i in range(4) if i != V1)
    D = 2 * sum(a) - max(a) - max(b)
    E = sum(X[i] - x[i] for i in range(4)) + sum(Y[i] - y[i] for i in range(4))
    return R, D, E, V0, V1, X, Y


def all_real_tests(a, b):
    pts = breakpoints(a, b)
    tests = set(pts)
    for u, v in zip(pts, pts[1:]):
        tests.add((u + v) / 2)
    return sorted(tests)


# ------------------------------------------------------------- [A] numerals
print("[A] key numerals")
EPS2 = Fraction(67725, 1254400000)
check("A", EPS2 == Fraction(225 * 301, 100 * 6272 * 2000),
      "eps_max^2 = 225*301/(100*6272*2000) = 67725/1254400000")
check("A", EPS2 <= Fraction(1, 28 ** 2), "eps_max <= 1/28")
check("A", EPS2 <= Fraction(1, 126 ** 2), "eps_max <= 1/126")
check("A", EPS2 <= Fraction(736, 100000) ** 2, "eps_max <= 736/100000")
check("A", Fraction(3, 14) + Fraction(736, 100000) <= Fraction(22165, 100000),
      "3/14 + eps_max <= 22165/100000")
check("A", 2 * (Fraction(3, 14) + Fraction(1, 28)) == Fraction(1, 2),
      "h*=2 threshold 2(3/14+1/28) = 1/2")
check("A", 2 * (Fraction(3, 14) + EPS2) < Fraction(1, 2),
      "strict h*=2 threshold at eps_max")

# ------------------------------------------------------------- [B] Lemma MC
print("[B] Lemma MC: mixture defect")
mismatch = 0
for M in (2, 3):
    h = 2
    for n0 in comps(M):
        for n1 in comps(M):
            n = [n0, n1]
            for p0 in (Fraction(0), Fraction(1, 4), Fraction(1, 2),
                       Fraction(3, 4), Fraction(1)):
                p = [p0, 1 - p0]
                bar = [[sum(p[k] * n[(c - k) % h][a] for k in range(h))
                        for a in range(4)] for c in range(h)]
                D = h * M - sum(max(n[c]) for c in range(h))
                barD = h * M - sum(max(bar[c]) for c in range(h))
                common = all(
                    any(all(n[(c - k) % h][a] == max(n[(c - k) % h])
                            for k in range(h) if p[k] > 0)
                        for a in range(4))
                    for c in range(h))
                if (barD == D) != common:
                    mismatch += 1
check("B", mismatch == 0,
      "h=2, M=2,3: Dbar = D iff every bin has a common maximiser (500+2000 cells)")

# deterministic cells at h = 3, 5 (finite evidence for the general proof)
cells = [
    (3, 3, [[1, 1, 1, 0], [0, 2, 1, 0], [2, 0, 0, 1]],
     [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]),
    (5, 5, [[2, 0, 1, 2], [1, 2, 1, 1], [0, 3, 0, 2], [2, 1, 1, 1], [3, 0, 1, 1]],
     [Fraction(1, 5)] * 5),
]
for (h, M, n, p) in cells:
    bar = [[sum(p[k] * n[(c - k) % h][a] for k in range(h))
            for a in range(4)] for c in range(h)]
    D = h * M - sum(max(n[c]) for c in range(h))
    barD = h * M - sum(max(bar[c]) for c in range(h))
    totals = [sum(bar[c][a] for c in range(h)) for a in range(4)]
    true_tot = [sum(n[c][a] for c in range(h)) for a in range(4)]
    check("B", barD >= D, "h=%d M=%d: Dbar=%s >= D=%d" % (h, M, barD, D))
    check("B", totals == true_tot,
          "h=%d M=%d: letter totals class-independent" % (h, M))

# ------------------------------------------------------------- [C] Lemma RB
print("[C] Lemma RB: rounding budget")
first_vcounter = None
for M in (2, 3):
    h = 2
    for n0 in comps(M):
        for n1 in comps(M):
            n = [n0, n1]
            for p0 in (Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)):
                p = [p0, 1 - p0]
                bar = [[sum(p[k] * n[(c - k) % h][a] for k in range(h))
                        for a in range(4)] for c in range(h)]
                V = [max(range(4), key=lambda a: (bar[c][a], -a)) for c in range(h)]
                X = [[round(bar[c][a]) for a in range(4)] for c in range(h)]
                R = sum(X[c][a] for c in range(h) for a in range(4) if a != V[c])
                D = h * M - sum(max(n[c]) for c in range(h))
                barD = h * M - sum(max(bar[c]) for c in range(h))
                mid = h * M - sum(bar[c][V[c]] for c in range(h))
                E = sum(X[c][a] - bar[c][a] for c in range(h) for a in range(4))
                ok = D <= barD <= mid <= R + Fraction(3 * h, 2)
                if not ok:
                    check("C", False, "chain fails at M=%d %s %s p=%s" % (M, n0, n1, p0))
                if E.denominator != 1:
                    check("C", False, "E not an integer")
                if R != h * M + E - sum(X[c][V[c]] for c in range(h)):
                    check("C", False, "identity fails")
                if R == 1 and D > 1 + Fraction(3 * h, 2):
                    check("C", False, "R=1 but D > 1+3h/2")
                VX = [max(range(4), key=lambda a: (X[c][a], -a)) for c in range(h)]
                if first_vcounter is None and VX != V:
                    midX = h * M - sum(bar[c][VX[c]] for c in range(h))
                    if midX > barD:
                        first_vcounter = (M, n[0], n[1], p0, V, VX, barD, midX)
check("C", True, "h=2, M=2,3 cells: D <= Dbar <= hM-sum(bar_V) <= R+3h/2, E integer, identity")
check("C", first_vcounter is not None,
      "with V = argmax(X) instead of argmax(bar n) the middle bound already fails: %s"
      % (first_vcounter,))

# ------------------------------------------------ [D] Theorem H2 at h* = 2
print("[D] Theorem H2 at h* = 2")
cases = 0
bad = 0
vrot_cases = 0
vrot_bad = 0
for M in range(2, 6):
    for a in comps(M):
        for b in comps(M):
            for p in all_real_tests(a, b):
                cases += 1
                R, D, E, V0, V1, X, Y = test_h2(a, b, p)
                if R == 1 and D >= 2:
                    bad += 1
                if R == 1 and D == 1 and V0 != V1:
                    vrot_cases += 1
                    W0 = max(range(4), key=lambda i: (a[i], -i))
                    W1 = max(range(4), key=lambda i: (b[i], -i))
                    if (V0, V1) not in ((W0, W1), (W1, W0)):
                        vrot_bad += 1
check("D", bad == 0,
      "all real p, M <= 5: no R = 1 with D >= 2 (%d exact cases)" % cases)
check("D", vrot_bad == 0,
      "R = 1, D = 1, V0 != V1: V is a rotation of V* (%d cases)" % vrot_cases)

# D = 2 split at M = 40 over all real p
M = 40
split_cases = 0
split_bad = 0
for A in range(4):
    for B in range(4):
        if A == B:
            continue
        for j in range(4):
            for k in range(4):
                a = [0] * 4
                b = [0] * 4
                a[A] = M - 1
                a[j] += 1
                b[B] = M - 1
                b[k] += 1
                for p in all_real_tests(tuple(a), tuple(b)):
                    split_cases += 1
                    R, D, E, V0, V1, X, Y = test_h2(tuple(a), tuple(b), p)
                    if D == 2 and V0 != V1 and R <= 1:
                        split_bad += 1
check("D", split_bad == 0,
      "D = 2, V0 != V1: R >= 2 for all real p (M = 40, %d cases)" % split_cases)

# the V0 = V1 equality erratum: D = 2M - s_V is false in general
M = 10
a = (10, 0, 0, 0)
b = (0, 9, 1, 0)
p = Fraction(1, 2)
x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
V = (max(range(4), key=lambda i: (x[i], -i)),
     max(range(4), key=lambda i: (y[i], -i)))
sV = a[V[0]] + b[V[1]]
D = 2 * M - max(a) - max(b)
check("D", V[0] == V[1], "erratum cell: V0 = V1 = A")
check("D", D != 2 * M - sV and D <= 2 * M - sV,
      "D = 2M - s_V is false: D=%d, 2M-s_V=%d (only <= holds)" % (D, 2 * M - sV))

# the half-to-even boundary: round(1/2) = 0, not 1
check("D", round(Fraction(1, 2)) == 0,
      "half-to-even: round(1/2) = 0, so 'Y_alpha >= 1 when y_alpha >= 1/2' fails at equality")
M = 3
a = (2, 1, 0, 0)
b = (0, 0, 2, 1)
p = Fraction(3, 4)
R, D, E, V0, V1, X, Y = test_h2(a, b, p)
y_alpha = (1 - p) * a[0] + p * b[0]
check("D", y_alpha == Fraction(1, 2) and round(y_alpha) == 0,
      "boundary cell: y_alpha = 1/2 rounds to 0")
check("D", V0 != V1 and D == 2 and R >= 2,
      "boundary cell: V0 != V1, D = 2, R = %d >= 2 (via X_k = round(p) = 1)" % R)

# ------------------------------------------------------ [E] Proposition O
print("[E] Proposition O cell")
for M in (5, 7):
    h = 3
    n = [[0] * 4 for _ in range(h)]
    n[0][0] = M - 2
    n[0][1] = 2
    n[1][0] = M
    n[2][0] = M
    p = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)]
    bar = [[sum(p[k] * n[(c - k) % h][a] for k in range(h))
            for a in range(4)] for c in range(h)]
    X = [[round(bar[c][a]) for a in range(4)] for c in range(h)]
    V = [max(range(4), key=lambda a: (bar[c][a], -a)) for c in range(h)]
    R = sum(X[c][a] for c in range(h) for a in range(4) if a != V[c])
    D = h * M - sum(max(n[c]) for c in range(h))
    caps = [sum(bar[c][a] for a in range(4) if a != V[c]) for c in range(h)]
    check("E", D == 2, "M=%d: D = 2" % M)
    check("E", R == 1, "M=%d: rounded total = 1" % M)
    check("E", V == [0, 0, 0], "M=%d: V = A^3" % M)
    check("E", len(set(V)) == 1 and 1 != h,
          "M=%d: V has minimal period 1 != h* = 3 (gate declines)" % M)
    check("E", all(c <= Fraction(M, 4) for c in caps),
          "M=%d: every cap %s <= M/4" % (M, caps))
    check("E", all(bar[c][0] == M - 2 * p[c] and bar[c][1] == 2 * p[c]
                   for c in range(h)),
          "M=%d: bar_A = M-2p_c, bar_C = 2p_c" % M)

# ------------------------------------------- [F] exhaustion structure
print("[F] exhaustion structure")
total = 0
for M in range(2, 8):
    for a in comps(M):
        for b in comps(M):
            k = len(breakpoints(a, b))
            total += k + (k - 1)
check("F", total == 445071,
      "independent generic breakpoint count over M <= 7 equals 445071")

# brute-force dense grid for M <= 3: every breakpoint has denominator
# dividing lcm(1..2M), and the half-grid has a point in every open interval
# between consecutive breakpoints, so this tests all real p without using
# the breakpoint code at all.
dense_bad = 0
dense_cases = 0
for M in (2, 3):
    Q = 2 * math.lcm(*range(1, 2 * M + 1))
    for a in comps(M):
        for b in comps(M):
            for k in range(Q + 1):
                dense_cases += 1
                R, D, E, V0, V1, X, Y = test_h2(a, b, Fraction(k, Q))
                if R == 1 and D >= 2:
                    dense_bad += 1
check("F", dense_bad == 0,
      "brute-force dense grid (no breakpoint code), M <= 3: no R = 1 with D >= 2 (%d cases)"
      % dense_cases)

# ---------------------------------------------------------------------------
print()
if FAIL:
    print("FAIL: %d check(s) failed" % len(FAIL))
    raise SystemExit(1)
print("OK: all independent near-periodic band audit checks passed")
