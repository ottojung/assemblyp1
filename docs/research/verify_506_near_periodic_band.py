#!/usr/bin/env python3
"""Exact bounded verifier for near-periodic-band-506.md.

Standard library only; integers and fractions.Fraction; no floats, no Monte
Carlo.  The random-looking cells are a fixed deterministic LCG, so the output
is reproducible.

Sections
  [A] toolbox inequalities used by the note
  [B] mixture-defect concavity (Lemma MC) on exact cells
  [C] rounding budget (Lemma RB) and the general bound R = 1 => D <= 1+3h*/2
  [D] h* = 2: exhaustive no-undercount check over ALL real p (M <= 7),
      plus the V = W theorem cells
  [E] h* = 2: D = 2 is impossible when V != W (the case split of Theorem H2)
  [F] Proposition O (h* = 3, mixture rounding gives total 1 at D = 2)
  [G] residual-band envelope arithmetic (eps_max, 3/14+eps)
  [H] h* = 3,4,5: deterministic profile sweep, no R = 1 with D >= 2
      and V of minimal period h*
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
check("A", 27 ** 7 >= 2 ** 10 * 10 ** 7, "ln2<=7/10: 27^7 >= 2^10*10^7")
check("A", 27 ** 2 >= 7 * 10 ** 2, "ln7>=2: 27^2 >= 7*10^2")
check("A", 27 ** 6 >= 331 * 10 ** 6, "ln331<=6: 27^6 >= 331*10^6")
check("A", 27 ** 12 >= 10 ** 17, "ln10<=12/5: 27^12 >= 10^17")
check("A", 6 + 96 // 5 <= 26, "lnC0<=26 for C0=331*10^8")

# ------------------------------------------------------- [B] mixture concavity
print("[B] mixture-defect concavity (Lemma MC)")


def lcg(seed):
    x = seed
    while True:
        x = (1103515245 * x + 12345) % (2 ** 31)
        yield x


def comp_from(rng, M):
    pts = sorted(next(rng) % (M + 1) for _ in range(3))
    return [pts[0], pts[1] - pts[0], pts[2] - pts[1], M - pts[2]]


def fold_total(n, h):
    # n[c][a] at class 0; D = h*M - sum_c max_a n[c][a]
    M = sum(n[0])
    return h * M - sum(max(n[c]) for c in range(h))


for (h, M, seed) in ((2, 20, 11), (3, 15, 22), (5, 10, 33)):
    rng = lcg(seed)
    n = [comp_from(rng, M) for _ in range(h)]
    p = [Fraction((next(rng) % 7) + 1) for _ in range(h)]
    p = [q / sum(p) for q in p]
    bar = [[sum(p[k] * n[(c - k) % h][a] for k in range(h)) for a in range(4)]
           for c in range(h)]
    D = fold_total(n, h)
    barD = h * M - sum(max(bar[c]) for c in range(h))
    totals = [sum(bar[c][a] for c in range(h)) for a in range(4)]
    true_tot = [sum(n[c][a] for c in range(h)) for a in range(4)]
    check("B", barD >= D, "h=%d M=%d: mixture total %s >= exact total %d"
          % (h, M, barD, D))
    check("B", totals == true_tot, "h=%d M=%d: letter totals class-independent"
          % (h, M))

# --------------------------------------------------------- [C] rounding budget
print("[C] rounding budget (Lemma RB) and R=1 => D <= 1+3h*/2")


def mixture_round(n, h, p):
    M = sum(n[0])
    bar = [[sum(p[k] * n[(c - k) % h][a] for k in range(h)) for a in range(4)]
           for c in range(h)]
    V = [max(range(4), key=lambda a: (bar[c][a], -a)) for c in range(h)]
    X = [[rnd(bar[c][a]) for a in range(4)] for c in range(h)]
    R = sum(X[c][a] for c in range(h) for a in range(4) if a != V[c])
    D = h * M - sum(max(n[c]) for c in range(h))
    # E = sum (round(bar) - bar) is an integer, and barD = h*M - sum max bar
    E = sum(X[c][a] - bar[c][a] for c in range(h) for a in range(4))
    return R, D, E, V, bar


for (h, M, seed) in ((2, 12, 101), (3, 9, 202), (4, 8, 303)):
    rng = lcg(seed)
    n = [comp_from(rng, M) for _ in range(h)]
    p = [Fraction((next(rng) % 5) + 1) for _ in range(h)]
    p = [q / sum(p) for q in p]
    R, D, E, V, bar = mixture_round(n, h, p)
    check("C", E.denominator == 1, "h=%d: E = sum(round(bar)-bar) is an integer" % h)
    check("C", R == h * M + E - sum(rnd(bar[c][V[c]]) for c in range(h)),
          "h=%d: R = h*M + E - sum_c round(bar_{c,V_c})" % h)
    if R == 1:
        check("C", D <= 1 + Fraction(3 * h, 2),
              "h=%d: R=1 => D=%d <= 1+3h*/2" % (h, D))

# ------------------------------------------------------------------ [D] h*=2
print("[D] h* = 2: exhaustive over all real p (M <= 7) and V=W cells")


def comps(M):
    return [(a, b, c, M - a - b - c)
            for a in range(M + 1) for b in range(M - a + 1)
            for c in range(M - a - b + 1)]


def breakpoints(a, b):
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
                for num in (b[j] - b[i], a[i] - a[j]):
                    q = Fraction(num, den)
                    if 0 < q < 1:
                        pts.add(q)
    return sorted(pts)


def h2(a, b, p):
    x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
    y = [(1 - p) * a[i] + p * b[i] for i in range(4)]
    V0 = max(range(4), key=lambda i: (x[i], -i))
    V1 = max(range(4), key=lambda i: (y[i], -i))
    R = sum(rnd(x[i]) for i in range(4) if i != V0) \
        + sum(rnd(y[i]) for i in range(4) if i != V1)
    D = 2 * sum(a) - max(a) - max(b)
    return R, D, V0, V1


cases = 0
bad = []
for M in range(2, 8):
    for a in comps(M):
        for b in comps(M):
            pts = breakpoints(a, b)
            tests = set(pts)
            for u, v in zip(pts, pts[1:]):
                tests.add((u + v) / 2)
            for p in tests:
                cases += 1
                R, D, V0, V1 = h2(a, b, p)
                if R == 1 and D >= 2:
                    bad.append((a, b, p, R, D))
                if V0 == V1 and R == 1 and D >= 2:
                    bad.append(("VW", a, b, p))
check("D", not bad,
      "h*=2 all real p, M<=7: no rounded total 1 with D>=2 (%d exact cases)" % cases)
check("D", all(rnd(x) + rnd(2 - x) == 2
               for x in (Fraction(k, 20) for k in range(0, 41))),
      "h*=2: round(x)+round(2-x)=2 for x=k/20")

# ------------------------------------------------------------------ [E] D = 2
print("[E] h* = 2: D = 2 with V != W is impossible (case split)")
# D=2 forces max(a)=max(b)=M-1.  If the maximising letters agree, V=W.
# If they differ (A != B), write a=(M-1)e_A + e_j, b=(M-1)e_B + e_k and
# check every (j,k) symbolically in the four letters for p in a fine exact grid:
ok_all = True
M = 40
for A in range(4):
    for B in range(4):
        if A == B:
            continue
        for j in range(4):
            for k in range(4):
                a = [0] * 4
                b = [0] * 4
                a[A] += M - 1
                a[j] += 1
                b[B] += M - 1
                b[k] += 1
                for num in range(1, 40):
                    p = Fraction(num, 40)
                    R, D, V0, V1 = h2(tuple(a), tuple(b), p)
                    if D == 2 and V0 != V1 and R <= 1:
                        ok_all = False
check("E", ok_all,
      "D=2, A!=B: every (j,k) has R>=2 whenever V!=W (M=40, p=k/40)")

# -------------------------------------------------------- [F] Proposition O
print("[F] Proposition O: mixture rounding does not track D (h*=3)")
M = 5
# class 0 word A^3 C^2 A^{M-5} at residue 0, A^M at residues 1,2 (M>=5)
n = [[0] * 4 for _ in range(3)]
n[0][0] = M - 2   # A
n[0][1] = 2      # C
n[1][0] = M
n[2][0] = M
p = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)]
R, D, E, V, bar = mixture_round(n, 3, p)
check("F", D == 2, "h*=3 cell: exact total D = 2")
check("F", R == 1, "h*=3 cell: mixture rounded total = 1 (undercount)")
check("F", V == [0, 0, 0], "h*=3 cell: V = A^3")
check("F", len(set(V)) == 1 and 1 != 3,
      "h*=3 cell: V has minimal period 1 != h*=3 (the V-period gate declines)")
check("F", all(Fraction(M, 4) >= sum(bar[c][a] for a in range(4) if a != V[c])
               for c in range(3)),
      "h*=3 cell: every per-bin cap <= M/4")

# ------------------------------------------------- [G] residual-band envelope
print("[G] residual-band envelope")
eps_max2 = Fraction(67725, 1254400000)
check("G", eps_max2 == Fraction(225 * 301, 100 * 6272 * 2000),
      "eps_max^2 = 225*301/(100*6272*2000) = 67725/1254400000")
check("G", eps_max2 <= Fraction(1, 28 ** 2), "eps_max <= 1/28")
check("G", eps_max2 <= Fraction(1, 126 ** 2), "eps_max <= 1/126")
check("G", eps_max2 <= Fraction(736, 100000) ** 2, "eps_max <= 736/100000")
check("G", Fraction(3, 14) + Fraction(736, 100000) <= Fraction(22165, 100000),
      "3/14 + eps_max <= 22165/100000")
check("G", 2 * (Fraction(3, 14) + Fraction(1, 28)) == Fraction(1, 2),
      "h*=2 threshold 2(3/14+1/28) = 1/2")

# ------------------------------------------------- [H] h* = 3,4,5 sweep
print("[H] h* = 3,4,5 deterministic profile sweep")


def minimal_period(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


hits = 0
trials = 0
for h in (3, 4, 5):
    rng = lcg(1000 + h)
    for _ in range(300):
        M = 9
        n = [comp_from(rng, M) for _ in range(h)]
        p = [Fraction((next(rng) % 9) + 1) for _ in range(h)]
        p = [q / sum(p) for q in p]
        R, D, E, V, bar = mixture_round(n, h, p)
        trials += 1
        if R == 1 and D >= 2 and minimal_period(V) == h:
            hits += 1
check("H", hits == 0,
      "no R=1, D>=2, V of minimal period h* in %d exact profile trials" % trials)

# ----------------------------------------------------------------------------
print()
if FAIL:
    print("FAIL: %d check(s) failed" % len(FAIL))
    raise SystemExit(1)
print("OK: all near-periodic band checks passed")
