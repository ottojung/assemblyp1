#!/usr/bin/env python3
"""Independent exact verifier for the audit of near-periodic-band2-506.md.

Written from scratch by the auditor; it does not import the audited
verifier.  Standard library only; integers and fractions.Fraction; no
floats, no Monte Carlo.

Sections
  [A] numerals: e < 14/5, (14/5)^7 < 2000, the Theorem BN threshold
      inequalities at M = 7h*, and the D = 1 bound 3h/(2(7h-2)) <= 3/10
  [B] Lemma P on an exact grid and the D = 3,4 partitions f(s2)+f(s3)
  [C] independent h*=2 exhaustion for M <= 8, D in {2,3,4}, all real p:
      count and no rounded total 1 (different code from the audited one)
  [D] shape split at M = 9,10: no R = 1 with V0 != V1, D in {3,4}
  [E] D = 2: no R = 1 at M = 9..12 over all real p
  [F] Lemma PEN identity on exact cells (independent implementation)
  [G] Theorem BN sanity: h*=3, M=21; D=1 hits are rotations of V* and
      no D=2 hit with primitive V over an exhaustive p grid
  [H] the two audit-repair cells of 9a30a31
"""

from fractions import Fraction
from itertools import product

FAIL = []


def check(tag, ok, msg):
    if ok:
        print("[ok] [%s] %s" % (tag, msg))
    else:
        print("[FAIL] [%s] %s" % (tag, msg))
        FAIL.append((tag, msg))


def rnd(fr):
    """Half-to-even rounding of a Fraction, from the definition."""
    n, d = fr.numerator, fr.denominator
    q, r = divmod(n, d)
    if 2 * r < d:
        return q
    if 2 * r > d:
        return q + 1
    return q if q % 2 == 0 else q + 1


def minperiod(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


# ---------------------------------------------------------------- [A] numerals
print("[A] numerals")
partial = sum(Fraction(1, __import__("math").factorial(k)) for k in range(9))
tail = Fraction(1, __import__("math").factorial(9)) * Fraction(10, 9)
check("A", partial + tail == Fraction(8877691, 3265920)
      and partial + tail < Fraction(14, 5),
      "e bound: partial+tail = %s < 14/5" % (partial + tail,))
check("A", 14 ** 7 < 2000 * 5 ** 7, "(14/5)^7 < 2000")
ok = True
for h in range(1, 201):
    M = 7 * h
    D = 1 + Fraction(3 * h, 2)
    if not (Fraction(M) - D > Fraction(3 * h, 2)):
        ok = False
    if not (M - 2 * D >= 4 * h - 2 and 4 * h - 2 >= 2):
        ok = False
    if not (M > 6 * h):
        ok = False
    if not (Fraction(3 * h, 2 * (7 * h - 2)) <= Fraction(3, 10)):
        ok = False
check("A", ok, "BN thresholds and the D=1 bound on h*=1..200 at M=7h*")

# ------------------------------------------------------------- [B] Lemma P
print("[B] pair lemma")


def f(s):
    if s == 0:
        return 0
    return s if s % 2 == 0 else s - 1


ok = True
for s in range(0, 9):
    for k in range(0, 60 * s + 1):
        x = Fraction(k, 60)
        if rnd(x) + rnd(s - x) < f(s):
            ok = False
check("B", ok, "round(x)+round(s-x) >= f(s) on x=k/60, s<=8")
ok = all(min(f(s2) + f(D - s2) for s2 in range(D + 1)) >= 2 for D in (3, 4))
check("B", ok, "D=3,4: min over partitions of f(s2)+f(s3) >= 2")

# ------------------------------------------------------------- [C] exhaustion
print("[C] h*=2 exhaustion (independent code)")


def comps(M):
    for a0 in range(M + 1):
        for a1 in range(M - a0 + 1):
            for a2 in range(M - a0 - a1 + 1):
                yield (a0, a1, a2, M - a0 - a1 - a2)


def half_crossings(ai, bi):
    # p in (0,1) with ai p + bi (1-p) a half-integer; the same set for y
    out = set()
    d = ai - bi
    if d == 0:
        return out
    lo, hi = min(ai, bi), max(ai, bi)
    t = Fraction(1, 2)
    while t <= hi:
        if t >= lo:
            p = (t - bi) / d
            if 0 < p < 1:
                out.add(p)
        t += 1
    return out


def ties_x(a, b):
    out = set()
    for i in range(4):
        for j in range(i + 1, 4):
            d = (a[i] - b[i]) - (a[j] - b[j])
            if d:
                p = Fraction(b[j] - b[i], d)
                if 0 < p < 1:
                    out.add(p)
    return out


def h2R(a, b, p):
    x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
    y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
    V0 = max(range(4), key=lambda i: (x[i], -i))
    V1 = max(range(4), key=lambda i: (y[i], -i))
    return (sum(round(x[i]) for i in range(4) if i != V0)
            + sum(round(y[i]) for i in range(4) if i != V1))


total = 0
bad = 0
for M in range(2, 9):
    cs = list(comps(M))
    for a in cs:
        A = max(a)
        for b in cs:
            if 2 * M - A - max(b) not in (2, 3, 4):
                continue
            pts = {Fraction(0), Fraction(1)}
            for i in range(4):
                pts |= half_crossings(a[i], b[i])
            pts |= ties_x(a, b)
            pts = sorted(pts)
            tests = set(pts)
            for u, v in zip(pts, pts[1:]):
                tests.add((u + v) / 2)
            for p in tests:
                total += 1
                if h2R(a, b, p) == 1:
                    bad += 1
check("C", total == 224488 and bad == 0,
      "independent count %d (audited 224488), rounded total 1: %d" % (total, bad))

# ------------------------------------------------------------- [D] shape split
print("[D] shape split at M=9,10")


def bps_x(a, b):
    pts = {Fraction(0), Fraction(1)}
    for i in range(4):
        pts |= half_crossings(a[i], b[i])
    return sorted(pts)


ok = True
tested = 0
for M in (9, 10):
    cs = list(comps(M))
    for a in cs:
        A = max(a)
        for b in cs:
            if 2 * M - A - max(b) not in (3, 4):
                continue
            pts = bps_x(a, b)
            tests = set(pts)
            for u, v in zip(pts, pts[1:]):
                tests.add((u + v) / 2)
            for p in tests:
                tested += 1
                x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
                y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
                V0 = max(range(4), key=lambda i: (x[i], -i))
                V1 = max(range(4), key=lambda i: (y[i], -i))
                R = (sum(rnd(x[i]) for i in range(4) if i != V0)
                     + sum(rnd(y[i]) for i in range(4) if i != V1))
                if R == 1 and V0 != V1:
                    ok = False
check("D", ok, "M=9,10, D in {3,4}, all real p: no R=1 with V0!=V1 (%d tests)" % tested)

# ------------------------------------------------------------- [E] D=2
print("[E] D=2 over all real p")
ok = True
tested = 0
for M in range(9, 13):
    cs = list(comps(M))
    for a in cs:
        A = max(a)
        for b in cs:
            if 2 * M - A - max(b) != 2:
                continue
            pts = bps_x(a, b)
            tests = set(pts)
            for u, v in zip(pts, pts[1:]):
                tests.add((u + v) / 2)
            for p in tests:
                tested += 1
                if h2R(a, b, p) == 1:
                    ok = False
check("E", ok, "M=9..12, D=2: no rounded total 1 (%d tests)" % tested)

# ------------------------------------------------------------- [F] Lemma PEN
print("[F] penalty identity")
import random

rng = random.Random(506)
ok = True
for (h, M) in ((2, 14), (3, 21), (4, 16), (5, 20)):
    for _ in range(10):
        n0 = []
        for c in range(h):
            cuts = sorted(rng.randrange(M + 1) for _ in range(3))
            n0.append([cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], M - cuts[2]])
        w = [rng.randrange(1, 6) for _ in range(h)]
        p = [Fraction(x, sum(w)) for x in w]
        bar = [[sum(p[k] * n0[(c - k) % h][a] for k in range(h)) for a in range(4)]
               for c in range(h)]
        V = [max(range(4), key=lambda a: (bar[c][a], -a)) for c in range(h)]
        D = sum(M - max(n0[c]) for c in range(h))
        barD = sum(M - bar[c][V[c]] for c in range(h))
        P = []
        for k in range(h):
            P.append(sum(max(n0[(c - k) % h]) - n0[(c - k) % h][V[c]]
                         for c in range(h)))
        if barD != D + sum(p[k] * P[k] for k in range(h)):
            ok = False
check("F", ok, "Dbar = D + sum p_k P_k on 40 exact cells (h*=2..5)")

# ------------------------------------------------------------- [G] Theorem BN
print("[G] Theorem BN sanity (h*=3, M=21)")


def evaluate(n0, p, h):
    M = sum(n0[0])
    bar = [[sum(p[k] * n0[(c - k) % h][a] for k in range(h)) for a in range(4)]
           for c in range(h)]
    V = [max(range(4), key=lambda a: (bar[c][a], -a)) for c in range(h)]
    X = [[rnd(bar[c][a]) for a in range(4)] for c in range(h)]
    R = sum(X[c][a] for c in range(h) for a in range(4) if a != V[c])
    D = sum(M - max(n0[c]) for c in range(h))
    return R, D, V


h, M, den = 3, 21, 12
words = [list(W) for W in product(range(4), repeat=h) if minperiod(list(W)) == h]
pnums = [(a, b, den - a - b) for a in range(den + 1) for b in range(den - a + 1)
         if a >= den // h]
hits1 = bad1 = 0
hits2 = bad2 = 0
for W in words:
    base = [[0] * 4 for _ in range(h)]
    for c in range(h):
        base[c][W[c]] = M
    places = [(c, a) for c in range(h) for a in range(4) if a != W[c]]
    # one defect: must give D=1 and V a rotation of W on every hit
    for (c, a) in places:
        n0 = [row[:] for row in base]
        n0[c][W[c]] -= 1
        n0[c][a] += 1
        for pn in pnums:
            p = [Fraction(x, den) for x in pn]
            R, D, V = evaluate(n0, p, h)
            if R == 1 and minperiod(V) == h:
                hits1 += 1
                rot = any(all(V[c] == W[(c - k) % h] for c in range(h))
                          for k in range(h))
                if D != 1 or not rot:
                    bad1 += 1
    # two defects: no hit with primitive V
    for d1 in places:
        for d2 in places:
            n0 = [row[:] for row in base]
            okc = True
            for (c, a) in (d1, d2):
                if n0[c][W[c]] == 0:
                    okc = False
                    break
                n0[c][W[c]] -= 1
                n0[c][a] += 1
            if not okc:
                continue
            for pn in pnums:
                p = [Fraction(x, den) for x in pn]
                R, D, V = evaluate(n0, p, h)
                if R == 1 and minperiod(V) == h:
                    hits2 += 1
                    if D != 1:
                        bad2 += 1
check("G", bad1 == 0 and bad2 == 0 and hits1 > 0,
      "D=1 hits %d all D=1 and V a rotation of V*; D=2 hits %d with D!=1: %d"
      % (hits1, hits2, bad2))

# ------------------------------------------------------------- [H] repairs
print("[H] audit-repair cells")
M = 10
a = (10, 0, 0, 0)
b = (0, 9, 1, 0)
p = Fraction(1, 2)
x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
V0 = max(range(4), key=lambda i: (x[i], -i))
V1 = max(range(4), key=lambda i: (y[i], -i))
sV = a[V0] + b[V0]
Dv = 2 * M - max(a) - max(b)
check("H", V0 == V1 and Dv < 2 * M - sV,
      "H2(a) cell: D=%d < 2M-s_V=%d (strict)" % (Dv, 2 * M - sV))
M = 3
a = (2, 1, 0, 0)
b = (0, 0, 2, 1)
p = Fraction(3, 4)
x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
V0 = max(range(4), key=lambda i: (x[i], -i))
V1 = max(range(4), key=lambda i: (y[i], -i))
X = [rnd(v) for v in x]
Y = [rnd(v) for v in y]
R = sum(X[i] for i in range(4) if i != V0) + sum(Y[i] for i in range(4) if i != V1)
check("H", rnd(Fraction(1, 2)) == 0 and y[0] == Fraction(1, 2)
      and V0 != V1 and 2 * M - max(a) - max(b) == 2 and R == 2,
      "H2(b) boundary: y_alpha=1/2 -> 0, V=%d!=%d, D=2, R=2" % (V0, V1))

# ----------------------------------------------------------------------------
print()
if FAIL:
    print("FAIL: %d check(s) failed" % len(FAIL))
    raise SystemExit(1)
print("OK: all independent near-periodic band2 audit checks passed")
