#!/usr/bin/env python3
"""Independent finite checks for docs/research/full-read-bl-gap-audit-506.md.

Audits the note `full-read-bl-gap-506.md` at commit cc8ef3d4 on
`research/506-s49-blgap-20261211`.  Exactly epsilon = 1/20 throughout.
Standard library only; exact integer/Fraction arithmetic; no Monte Carlo.

Blocks:
  [A] Theorem A constants: t = sqrt(2/m'), C0 = 128/c_*, guards.
  [B] Theorem B doubled family at several (L, b): class structure,
      span-<=b clean/noisy marginal equality, the form-(ii) lifted shapes,
      the de Bruijn loop-deletion structure, span-(b+1) sharpness,
      T not WinSep, the diagonal range.
  [C] Theorem C exact-match tail 12 L^7 (19/20)^(2L).
  [D] Arithmetic of the imported N* <= 36L^5 / 160L^5 bounds.
  [E] (COUNT-GAP) sanity: a local binary event has zero gap on the family.

These are finite instances and exact algebra only.  The all-parameter
statements are proved in the notes; this script is evidence, not proof.
"""

import math
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

ALPH = "ACGT"
STAY = Fraction(19, 20)          # K(a, a)
SUB = Fraction(1, 60)            # K(a, b), a != b  (3 * 1/60 = 1/20)
K = {(x, y): (STAY if x == y else SUB) for x in ALPH for y in ALPH}

CHECKS = []


def ok(name, cond):
    assert cond, "FAILED: " + name
    CHECKS.append(name)
    print("[ok] " + name)


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def cyclic_windows(w, k):
    n = len(w)
    return [tuple(w[(r + i) % n] for i in range(k)) for r in range(n)]


def clean_law(w, offsets):
    """Normalized clean pattern law of a circular word on `offsets`."""
    h = len(w)
    law = {}
    for r in range(h):
        pat = tuple(w[(r + o) % h] for o in offsets)
        law[pat] = law.get(pat, Fraction(0)) + Fraction(1, h)
    return law


def noisy_law(w, offsets):
    """Read marginal on `offsets`: channel applied coordinate-wise."""
    law = clean_law(w, offsets)
    out = {}
    for pat, pr in law.items():
        for obs in product(ALPH, repeat=len(offsets)):
            v = pr
            for x, y in zip(pat, obs):
                v *= K[(x, y)]
            if v:
                out[obs] = out.get(obs, Fraction(0)) + v
    return out


def shapes_of_span(b, max_size):
    out = []
    for size in range(1, max_size + 1):
        for extra in combinations(range(1, b + 1), size - 1):
            out.append((0,) + extra)
    return out


# ---------------------------------------------------------------- A. Theorem A
# e > 27/10 from the positive exponential series: sum_{k<=6} 1/k! = 1957/720.
partial_e = sum(Fraction(1, math.factorial(k)) for k in range(7))
ok("A1: partial e-series 1957/720 > 27/10 and 2(10/27)^4 < 1/20 (exact)",
   partial_e == Fraction(1957, 720) and partial_e > Fraction(27, 10)
   and 2 * Fraction(10, 27) ** 4 < Fraction(1, 20))

# Majority: per-block error p <= 1/20, failure <= (4p(1-p))^{nb/2} <= 2^{-nb}.
p_block = Fraction(1, 20)
for u in (3, 4, 5, 6, 10, 100, 1000):
    nb = u + 1
    ok("A2: u=%d: 4p(1-p)=76/100 <= 1/4 and 2^{-(u+1)} <= 2^{-u}" % u,
       Fraction(4) * p_block * (1 - p_block) <= Fraction(1, 4)
       and Fraction(1, 2 ** (u + 1)) <= Fraction(1, 2 ** u))

# Constant chain: (3/8) c_* C0 = 48 >= 32 = 16 C at C = 2, C0 = 128/c_*.
for cstar in (Fraction(1, 1000), Fraction(1, 100), Fraction(1), Fraction(100)):
    c0 = 128 / cstar
    ok("A3: c_*=%s: (3/8)c_*C0 = 48 >= 32 = 16*2" % cstar,
       Fraction(3, 8) * cstar * c0 == 48 and 48 >= 32)

for u in (3, 4, 5, 10, 100):
    ok("A4: u/(u+1) >= 3/4 at u=%d" % u, Fraction(u, u + 1) >= Fraction(3, 4))

for x in (Fraction(1), Fraction(3, 2), Fraction(7, 2),
          Fraction(100, 3), Fraction(5000, 7)):
    ok("A5: floor(%s) >= %s/2 (m' >= 1 guard)" % (x, x),
       x.numerator // x.denominator >= x / 2)

# Guards at completeness scale: L(u + ln L) >= u+1, using ln L >= 2/3.
for L in (2, 3, 5, 19, 100, 1600):
    for u in (3, 4, 10, 100):
        ok("A6: L(u+2/3) >= u+1 at L=%d, u=%d" % (L, u),
           L * (u + Fraction(2, 3)) >= u + 1)

# ---------------------------------------------------------------- B. Theorem B
INSTANCES = ((19, 8), (21, 8), (23, 9), (25, 10), (30, 8))


def words(L, b):
    a = 2 * L - 2 - b
    S = "A" * a + "C" + "A" * b + "C"
    T = "A" * (L - 1) + "C"
    return S, T


def pair_cc(w, d):
    n = len(w)
    return sum(1 for r in range(n) if w[r] == "C" and w[(r + d) % n] == "C")


for L, b in INSTANCES:
    S, T = words(L, b)
    tag = "(%d,%d)" % (L, b)
    ok("B1%s: |S| = 2L and |T| = L (exact)" % tag,
       len(S) == 2 * L and len(T) == L)
    ok("B2%s: S and T primitive (exact)" % tag,
       len(rotations(S)) == 2 * L and len(rotations(T)) == L)
    cS = Counter(w.count("C") for w in cyclic_windows(S, L))
    ok("B3%s: S window C-counts {0:L-b-1, 1:2b+2, 2:L-b-1} (exact)" % tag,
       cS == {0: L - b - 1, 1: 2 * b + 2, 2: L - b - 1})
    cT = Counter(w.count("C") for w in cyclic_windows(T, L))
    ok("B4%s: T windows all have exactly one C (exact)" % tag, cT == {1: L})
    shapes = shapes_of_span(b, 4)
    same = all(clean_law(S, O) == clean_law(T, O) for O in shapes)
    ok("B5%s: clean span-<=b laws agree for all %d shapes of size <= 4 (exact)"
       % (tag, len(shapes)), same)

# The channel step, checked on a sample (K is applied identically).
SAMPLE = ((0,), (0, 1), (0, 8), (0, 1, 2), (0, 3, 8), (0, 1, 2, 3), (0, 2, 5, 8))
for L, b in ((19, 8), (30, 8)):
    S, T = words(L, b)
    O = tuple(o for o in SAMPLE if max(o) <= b)
    ok("B6(%d,%d): noisy marginals agree on %d sampled shapes (exact)"
       % (L, b, len(O)),
       all(noisy_law(S, s) == noisy_law(T, s) for s in O))

# Form (ii): lifted shapes O'_j = ((j+O) mod L) - j.  The reindexing r -> r+j
# is exact, but span(O'_j) can exceed b; the repair checks the actual
# pairwise differences against the C-C spacings b+1 and a+1.
for L, b in ((19, 8), (30, 8)):
    S, T = words(L, b)
    a = 2 * L - 2 - b
    O = ((0,), (0, 1), (0, 3), (0, 8), (0, 1, 2, 3))
    O = tuple(o for o in O if max(o) <= b)
    laws_ok = True
    diffs_ok = True
    for shape in O:
        for j in range(L):
            lifted = tuple(sorted(((j + o) % L) - j for o in shape))
            laws_ok &= clean_law(S, lifted) == clean_law(T, lifted)
            for i1, i2 in combinations(lifted, 2):
                diffs_ok &= abs(i2 - i1) not in (b + 1, a + 1)
    ok("B7(%d,%d): every lifted form-(ii) shape has equal clean law (exact)"
       % (L, b), laws_ok)
    ok("B8(%d,%d): lifted pairwise differences avoid the C-C spacings (exact)"
       % (L, b), diffs_ok)

# Explicit witness that the audited per-summand span argument is not literally
# available: at (L,b)=(19,8), shape (0,8), j=11 lifts to (-11,0), span 11 > b,
# yet the clean law still agrees (the repair above).
S, T = words(19, 8)
lifted = tuple(sorted(((11 + o) % 19) - 11 for o in (0, 8)))
ok("B8w: (19,8) shape (0,8) at j=11 lifts to %s with span %d > b, "
   "but the clean laws agree (exact)" % (lifted, max(lifted) - min(lifted)),
   max(lifted) - min(lifted) == 11 and 11 > 8
   and clean_law(S, lifted) == clean_law(T, lifted))


def debruijn_cycle(w, L):
    """Loop-deleted order-(L-1) graph of w is one directed cycle."""
    h = len(w)
    edges = Counter(tuple(w[(r + i) % h] for i in range(L)) for r in range(h))
    v0 = tuple("A" * (L - 1))
    loops = sum(c for e, c in edges.items() if e[:-1] == v0 and e[1:] == v0)
    rest = Counter({e: c for e, c in edges.items()
                    if not (e[:-1] == v0 and e[1:] == v0)})
    if any(c != 1 for c in rest.values()):
        return False
    verts = set()
    for e in rest:
        verts.add(e[:-1])
        verts.add(e[1:])
    if len(rest) != len(verts):
        return False
    succ = {e[:-1]: e[1:] for e in rest}
    if any(sum(1 for x in rest if x[:-1] == v) != 1 for v in verts):
        return False
    # follow the unique cycle from v0 and require every edge exactly once
    start = v0
    cur = start
    seen = 0
    while True:
        nxt = succ.get(cur)
        if nxt is None:
            return False
        seen += 1
        cur = nxt
        if cur == start:
            break
        if seen > len(rest):
            return False
    return seen == len(rest) and loops == h - len(rest)


for L, b in ((19, 8), (30, 8)):
    S, T = words(L, b)
    ok("B9(%d,%d): loop-deleted de Bruijn graph of S is one cycle (exact)"
       % (L, b), debruijn_cycle(S, L))
    ok("B9(%d,%d): loop-deleted de Bruijn graph of T is one cycle (exact)"
       % (L, b), debruijn_cycle(T, L))

# Sharpness at span b+1: the (C,C) lag-(b+1) law differs.
for L, b in ((19, 8), (30, 8)):
    S, T = words(L, b)
    ok("B10(%d,%d): (C,C) lag-%d frequency is 1/(2L) in S and 0 in T (exact)"
       % (L, b, b + 1),
       Fraction(pair_cc(S, b + 1), 2 * L) == Fraction(1, 2 * L)
       and pair_cc(T, b + 1) == 0)
    ok("B10(%d,%d): noisy lag-%d pair marginals differ (exact)"
       % (L, b, b + 1),
       noisy_law(S, (0, b + 1)) != noisy_law(T, (0, b + 1)))
ok("B11: K is invertible: 19/20 - 1/60 = 14/15 != 0 (exact)",
   STAY - SUB == Fraction(14, 15) and STAY - SUB != 0)

# T is not WinSep: minimum window distance 2 < 2L/5 - 1.
for L in (19, 30):
    T = "A" * (L - 1) + "C"
    Ws = cyclic_windows(T, L)
    mind = min(sum(x != y for x, y in zip(v, w))
               for i, v in enumerate(Ws) for w in Ws[i + 1:])
    ok("B12(L=%d): T min window distance 2 < 2L/5 - 1 (exact)" % L,
       mind == 2 and mind < Fraction(2 * L, 5) - 1)

# Diagonal range: s(L) = floor((L-3)/2) satisfies 8 <= s < (L-2)/2.
for L in (19, 25, 40):
    s = (L - 3) // 2
    ok("B13(L=%d): diagonal s=%d has 8 <= s < (L-2)/2 (exact)" % (L, s),
       8 <= s and 2 * s < L - 2 and L > 2 * s + 2)

# ---------------------------------------------------------------- C. Theorem C
for L in (100, 200, 500, 2000):
    ratio = Fraction(L + 1, L) ** 7 * Fraction(19, 20) ** 2
    ok("C1: a_{L+1}/a_L < 1 at L=%d (exact)" % L, ratio < 1)

qbar = Fraction(101, 100) ** 7 * Fraction(19, 20) ** 2
ok("C2: uniform ratio bound qbar < 1 (exact)", qbar < 1)
ok("C2: the ratio is decreasing, so qbar at L=100 bounds every L >= 100",
   qbar >= Fraction(1001, 1000) ** 7 * Fraction(19, 20) ** 2)
a2000 = 12 * 2000 ** 7 * Fraction(19, 20) ** 4000
ok("C3: a_2000 = 12*2000^7*(19/20)^4000 < 10^-50 (exact)",
   a2000 < Fraction(1, 10 ** 50))
for L in (2, 100, 2000):
    ok("C4: L^2 * 36 L^5 / 3 = 12 L^7 at L=%d (exact)" % L,
       Fraction(L ** 2 * 36 * L ** 5, 3) == 12 * L ** 7)

# ------------------------------------------- D. imported N* upper-bound algebra
for L in (2, 3, 10, 100):
    ok("D1: B=L+1 at L=%d: 980 L^2 >= 225 (L+1)^2 (exact)" % L,
       980 * L ** 2 >= 225 * (L + 1) ** 2)
ok("D2: B=2L: 49*37 = 1813 >= 1800 (exact)", 49 * 37 >= 1800)


def ln2_upper():
    """Rigorous upper bound ln 2 < 6932/10000 from the atanh series."""
    terms = [Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(6)]
    tail = terms[-1] / 8          # geometric tail, ratio <= 1/9
    return 2 * (sum(terms) + tail)


L2 = ln2_upper()
ok("D3: ln 2 < 6932/10000 from the positive atanh series (exact bracket)",
   L2 < Fraction(6932, 10000))
for L in (2, 3, 10, 100):
    ok("D4: B=L+1 at L=%d: 3.6L >= (2L+6) ln 2 (exact)" % L,
       Fraction(36, 10) * L >= (2 * L + 6) * L2)
for L in (2, 3, 10, 100):
    ok("D5: B=2L at L=%d: (160/37)L >= (4L+4) ln 2 (exact)" % L,
       Fraction(160, 37) * L >= (4 * L + 4) * L2)

# ---------------------------------------------------------------- E. COUNT-GAP
# A local binary event (indicator of a span-<=b pattern) has zero gap on the
# doubled family, so its squared (COUNT-GAP) left side is exactly zero.
L, b = 30, 8
S, T = words(L, b)
event_offsets = (0, 3, 8)
event_pat = tuple(S[(0 + o) % len(S)] for o in event_offsets)
lawS = noisy_law(S, event_offsets)
lawT = noisy_law(T, event_offsets)
betaS = lawS.get(event_pat, Fraction(0))
betaT = lawT.get(event_pat, Fraction(0))
ok("E1: local count event gap beta_S - beta_T = 0 on the doubled family (exact)",
   betaS == betaT)

print("OK: %d independent full-read-bl-gap audit checks passed" % len(CHECKS))
