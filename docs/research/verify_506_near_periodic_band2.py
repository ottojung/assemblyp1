#!/usr/bin/env python3
"""Exact bounded verifier for near-periodic-band2-506.md.

Standard library only; integers and fractions.Fraction; no floats, no Monte
Carlo.  Random-looking cells are a fixed deterministic LCG / seeded RNG, so
the output is reproducible.

Sections
  [A] toolbox: e < 14/5 (exact series bound), (14/5)^7 < 2000 hence
      ln 2000 > 7, and the threshold inequalities of Theorems H2-close/BN
      on an exact grid
  [B] pair lemma round(x)+round(s-x) minima and the D=3,4 partitions
  [C] h* = 2: exhaustive over all real p for M <= 8, D in {2,3,4}:
      no rounded total 1
  [D] h* = 2 shape identities (the SC2/SC3 identity x_1 = t1+(1-p)(M-t1))
  [E] the identity Dbar = D + sum_kappa p_kappa P_kappa on exact cells
  [F] Proposition O control (declined by the V-period gate) and a D=1
      positive control with verified correct output
  [G] general-h* sweeps (2-shift mixtures, exact breakpoints):
      whenever R = 1 and V has minimal period h*, then D = 1,
      V is a rotation of V*, and the output word is a rotation of
      the constructed truth
  [H] audit repairs at 9a30a31: H2(a)'s D <= 2M - s_V (equality false
      on the audit's cell) and H2(b)'s half-to-even boundary cell
"""

from fractions import Fraction
from itertools import product
import random
import sys

FAIL = []


def check(tag, ok, msg):
    if ok:
        print("[ok] [%s] %s" % (tag, msg))
    else:
        print("[FAIL] [%s] %s" % (tag, msg))
        FAIL.append((tag, msg))


def rnd(fr):
    """Exact half-to-even rounding of a Fraction to an int."""
    n, d = fr.numerator, fr.denominator
    q, r = divmod(n, d)
    if 2 * r < d:
        return q
    if 2 * r > d:
        return q + 1
    return q if q % 2 == 0 else q + 1


# ---------------------------------------------------------------- [A] toolbox
print("[A] toolbox")
# e = sum 1/k! <= sum_{k=0}^{8} 1/k! + (1/9!)/(1-1/10) < 14/5 (exact)
import math
partial = sum(Fraction(1, math.factorial(k)) for k in range(9))
tail = Fraction(1, math.factorial(9)) * Fraction(10, 9)
check("A", partial + tail < Fraction(14, 5),
      "e < 14/5 by exact series bound (partial+tail = %s)" % (partial + tail,))
check("A", 14 ** 7 < 2000 * 5 ** 7, "(14/5)^7 < 2000, hence e^7 < 2000 <= L, ln L > 7")
# Thresholds of Theorem BN (M >= 7h*, D <= 1+3h*/2 when R=1):
# (TB)  (M-D)/h* > 3/2;  (TA1) M-2D > 3h*-2;  (TA2) M > 6h*.
ok = True
for h in range(1, 201):
    M = 7 * h
    Dmax = 1 + Fraction(3 * h, 2)
    if not (Fraction(M) - Dmax > Fraction(3 * h, 2)):
        ok = False
    if not (M - 2 * Dmax > 3 * h - 2):
        ok = False
    if not (M > 6 * h):
        ok = False
check("A", ok, "BN thresholds (TB)(TA1)(TA2) hold on grid h*=1..200 at M=7h*")
# D=1 bound: 3h/(2(7h-2)) <= 3/10 for h>=1  <=>  30h <= 42h-12
check("A", all(3 * h * 10 <= 3 * (14 * h - 4) for h in range(1, 201)),
      "D=1 identity bound: 3h*/(2(7h*-2)) <= 3/10 (p0 >= 7/10)")

# ---------------------------------------------------------------- [B] pair lemma
print("[B] pair lemma (h*=2, letters 2 and 3)")
# f(s) = min over x of round(x)+round(s-x): s if s even, s-1 if s odd (s>=1), 0 if s=0
def f(s):
    if s == 0:
        return 0
    return s if s % 2 == 0 else s - 1


ok = True
for s in range(0, 7):
    for k in range(0, 40 * s + 1):
        x = Fraction(k, 40)
        if rnd(x) + rnd(s - x) < f(s):
            ok = False
check("B", ok, "round(x)+round(s-x) >= f(s) on exact grid x=k/40, s<=6")
for D in (3, 4):
    mins = min(f(s2) + f(D - s2) for s2 in range(D + 1))
    check("B", mins >= 2, "D=%d: min over partitions of f(s2)+f(s3) = %d >= 2" % (D, mins))

# ---------------------------------------------------------------- [C] h*=2 finite
print("[C] h* = 2: exhaustive over all real p (M <= 8, D in {2,3,4})")


def comps(M):
    return [(a, b, c, M - a - b - c)
            for a in range(M + 1) for b in range(M - a + 1)
            for c in range(M - a - b + 1)]


def breakpoints2(a, b):
    pts = {Fraction(0), Fraction(1)}
    for i in range(4):
        di = a[i] - b[i]
        if di:
            for k in range(0, max(a[i], b[i]) + 1):
                q = (Fraction(2 * k + 1, 2) - b[i]) / di
                if 0 < q < 1:
                    pts.add(q)
    for i in range(4):
        for j in range(i + 1, 4):
            den = (a[i] - b[i]) - (a[j] - b[j])
            if den:
                q = Fraction(b[j] - b[i], den)
                if 0 < q < 1:
                    pts.add(q)
    return sorted(pts)


def h2R(a, b, p):
    x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
    y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
    V0 = max(range(4), key=lambda i: (x[i], -i))
    V1 = max(range(4), key=lambda i: (y[i], -i))
    return (sum(rnd(x[i]) for i in range(4) if i != V0)
            + sum(rnd(y[i]) for i in range(4) if i != V1))


cases = 0
bad = 0
for M in range(2, 9):
    cs = comps(M)
    for a in cs:
        A = max(a)
        for b in cs:
            if 2 * M - A - max(b) not in (2, 3, 4):
                continue
            pts = breakpoints2(a, b)
            tests = set(pts)
            for u, v in zip(pts, pts[1:]):
                tests.add((u + v) / 2)
            for p in tests:
                cases += 1
                if h2R(a, b, p) == 1:
                    bad += 1
check("C", bad == 0,
      "h*=2 all real p, M<=8, D in {2,3,4}: no rounded total 1 (%d exact cases)" % cases)

# ------------------------------------------------------------- [D] shape identities
print("[D] h* = 2 shape identity (SC2): x_1 = t1 + (1-p)(M-t1) when t2 = 0")


def lcg(seed):
    x = seed
    while True:
        x = (1103515245 * x + 12345) % (2 ** 31)
        yield x


ok = True
rng = lcg(777)
for _ in range(50):
    M = 9 + next(rng) % 40
    t1 = 1 + next(rng) % 4
    p = Fraction(1 + next(rng) % 19, 20)  # in (1/20, 1)
    if p <= Fraction(1, 2):
        p = 1 - p
    a1 = t1  # all row-a defects are letter 1 (beta)
    x1 = p * a1 + (1 - p) * M  # t2 = 0: b_1 = M
    if x1 != t1 + (1 - p) * (M - t1):
        ok = False
    if not x1 >= t1:
        ok = False
check("D", ok, "SC2 identity and x_1 >= t1 = D on 50 exact cells (M>=9, p>1/2)")

# ------------------------------------------------- [E] Dbar = D + sum p_k P_k
print("[E] penalty identity Dbar = D + sum_kappa p_kappa P_kappa")


def minperiod(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


def evaluate(n0, p, h):
    M = sum(n0[0])
    bar = [[sum(p[k] * n0[(c - k) % h][a] for k in range(h)) for a in range(4)]
           for c in range(h)]
    V = [max(range(4), key=lambda a: (bar[c][a], -a)) for c in range(h)]
    X = [[rnd(bar[c][a]) for a in range(4)] for c in range(h)]
    R = sum(X[c][a] for c in range(h) for a in range(4) if a != V[c])
    D = sum(M - max(n0[c]) for c in range(h))
    barD = sum(M - bar[c][V[c]] for c in range(h))
    P = []
    for k in range(h):
        tot = Fraction(0)
        for c in range(h):
            row = n0[(c - k) % h]
            tot += max(row) - row[V[c]]
        P.append(tot)
    ident = (barD == D + sum(p[k] * P[k] for k in range(h)))
    entry = [(c, a) for c in range(h) for a in range(4) if a != V[c] and X[c][a] == 1]
    return R, D, V, X, ident, entry, P


rng = lcg(4242)
ok = True
for (h, M) in ((2, 14), (3, 21), (4, 16), (5, 20)):
    for _ in range(15):
        n0 = []
        for c in range(h):
            pts = sorted(next(rng) % (M + 1) for _ in range(3))
            n0.append([pts[0], pts[1] - pts[0], pts[2] - pts[1], M - pts[2]])
        w = [Fraction((next(rng) % 9) + 1) for _ in range(h)]
        p = [q / sum(w) for q in w]
        _, _, _, _, ident, _, _ = evaluate(n0, p, h)
        if not ident:
            ok = False
check("E", ok, "Dbar = D + sum p_k P_k on 60 exact cells (h*=2..5)")

# ---------------------------------------------------------------- [F] controls
print("[F] controls: Proposition O decline and a D=1 correct-output cell")


def canonical_S(n0, h, M):
    S = [0] * (h * M)
    for c in range(h):
        letters = []
        for a in range(4):
            letters += [a] * n0[c][a]
        for j, a in enumerate(letters):
            S[c + j * h] = a
    return S


def is_rotation(g, S):
    L = len(S)
    if len(g) != L:
        return False
    gg = g + g
    return any(gg[s:s + L] == S for s in range(L))


def output_word(V, entry, h, M):
    g = [V[i % h] for i in range(h * M)]
    if entry:
        c0, a0 = entry[0]
        g[c0] = a0
    return g


# Proposition O (imported): h=3, M=5, D=2, R=1, V=A^3 declined by period gate
n0 = [[3, 2, 0, 0], [5, 0, 0, 0], [5, 0, 0, 0]]
R, D, V, X, ident, entry, P = evaluate(n0, [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)], 3)
check("F", (R, D, V) == (1, 2, [0, 0, 0]) and minperiod(V) == 1,
      "Proposition O cell: R=1, D=2, V=A^3 (period gate declines)")

# D=1 positive control: h=3, M=21 (>=7h*), W=ACG, one T defect, p concentrated
h, M, W = 3, 21, [0, 1, 2]
n0 = [[0] * 4 for _ in range(h)]
for c in range(h):
    n0[c][W[c]] = M
n0[1][W[1]] -= 1
n0[1][3] += 1
p = [Fraction(991, 1000), Fraction(5, 1000), Fraction(4, 1000)]
R, D, V, X, ident, entry, P = evaluate(n0, p, h)
S = canonical_S(n0, h, M)
g = output_word(V, entry, h, M)
check("F", R == 1 and D == 1 and V == W and entry == [(1, 3)] and is_rotation(g, S),
      "D=1 control: R=1, D=1, V=ACG, entry=(1,T), output is a rotation of S")

# ------------------------------------------------------------- [G] general sweeps
print("[G] general-h* sweeps: R=1 and V primitive imply D=1 with correct output")


def bp2(n0, h, k):
    pts = {Fraction(0), Fraction(1)}
    for c in range(h):
        for a in range(4):
            base = n0[c][a]
            slope = n0[(c - k) % h][a] - base
            if slope:
                lo, hi = min(base, base + slope), max(base, base + slope)
                for t in range(lo, hi + 1):
                    q = (Fraction(2 * t + 1, 2) - base) / slope
                    if 0 < q < 1:
                        pts.add(q)
    for c in range(h):
        for a in range(4):
            for b in range(a + 1, 4):
                base = n0[c][a] - n0[c][b]
                slope = ((n0[(c - k) % h][a] - n0[c][a])
                         - (n0[(c - k) % h][b] - n0[c][b]))
                if slope:
                    q = Fraction(-base, slope)
                    if 0 < q < 1:
                        pts.add(q)
    return sorted(pts)


def profile(W, M, defects, h):
    n0 = [[0] * 4 for _ in range(h)]
    for c in range(h):
        n0[c][W[c]] = M
    for (c, a) in defects:
        n0[c][W[c]] -= 1
        n0[c][a] += 1
    return n0


def test_cell(n0, p, h, st, W):
    M = sum(n0[0])
    R, D, V, X, ident, entry, P = evaluate(n0, p, h)
    st[0] += 1
    if not ident:
        st[2] += 1
        print("[FAIL] [G] identity failure")
        return
    if R == 1 and minperiod(V) == h:
        st[1] += 1
        if D != 1:
            st[2] += 1
            print("[FAIL] [G] R=1 primitive with D=%d (h=%d M=%d)" % (D, h, M))
            return
        # audit repair R3: V must be a rotation of the exact majority W
        if not any(all(V[c] == W[(c - k) % h] for c in range(h)) for k in range(h)):
            st[2] += 1
            print("[FAIL] [G] V is not a rotation of V* (h=%d M=%d)" % (h, M))
            return
        S = canonical_S(n0, h, M)
        g = output_word(V, entry, h, M)
        if not is_rotation(g, S):
            st[2] += 1
            print("[FAIL] [G] wrong output at D=1 (h=%d M=%d)" % (h, M))


rnd_gen = random.Random(20261212)
st = [0, 0, 0]  # trials, hits, fails
for h in (3, 4, 5):
    words = [list(t) for t in product(range(4), repeat=h) if minperiod(list(t)) == h]
    rnd_gen.shuffle(words)
    words = words[:8] + [[0] * h]
    for M in (7 * h, 7 * h + 3):
        for W in words:
            for Dd in (1, 2, 3):
                for _ in range(4):
                    defects = []
                    for _ in range(Dd):
                        c = rnd_gen.randrange(h)
                        a = rnd_gen.choice([x for x in range(4) if x != W[c]])
                        defects.append((c, a))
                    n0 = profile(W, M, defects, h)
                    if any(v < 0 for row in n0 for v in row):
                        continue
                    for k in range(1, h):
                        pts = bp2(n0, h, k)
                        tests = set(pts)
                        for u, v in zip(pts, pts[1:]):
                            tests.add((u + v) / 2)
                        for q in tests:
                            p = [Fraction(0)] * h
                            p[0] = 1 - q
                            p[k] = q
                            test_cell(n0, p, h, st, W)
    print("[G] h*=%d done: trials=%d hits=%d fails=%d" % (h, st[0], st[1], st[2]))
    sys.stdout.flush()

check("G", st[2] == 0,
      "sweeps: %d exact trials, %d hits (R=1, V primitive), %d failures: "
      "every hit has D=1, V a rotation of V*, and output=[S]"
      % (st[0], st[1], st[2]))

# ------------------------------------------------ [H] audit repairs (9a30a31)
print("[H] audit repairs: H2(a) inequality and H2(b) half-to-even boundary")

# H2(a): D = 2M - A - B <= 2M - s_V, and the inequality is strict here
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
check("H", V0 == V1 and Dv <= 2 * M - sV and Dv != 2 * M - sV,
      "H2(a) cell M=10: D=%d <= 2M-s_V=%d, equality false" % (Dv, 2 * M - sV))

# H2(b): boundary cell where y_alpha = 1/2 rounds to 0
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
Dv = 2 * M - max(a) - max(b)
check("H", rnd(Fraction(1, 2)) == 0 and y[0] == Fraction(1, 2) and Y[0] == 0
      and V0 != V1 and Dv == 2 and R == 2 and X[1] == 1 and Y[3] == 1,
      "H2(b) boundary cell M=3: y_alpha=1/2 rounds to 0, V=%d!=%d, D=2, R=2 via X_j=Y_k=1"
      % (V0, V1))

# ----------------------------------------------------------------------------
print()
if FAIL:
    print("FAIL: %d check(s) failed" % len(FAIL))
    raise SystemExit(1)
print("OK: all near-periodic band2 checks passed")
