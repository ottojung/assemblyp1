#!/usr/bin/env python3
"""Independent audit verifier for tournament-composition-506.md (#506, eps = 1/20).

Standard library only, exact integer/Fraction arithmetic, no code shared
with the target verifier verify_506_tournament_composition.py.

  [A] Lemma 1: the two-test inequality for every deterministic test and for
      random randomized tests; the likelihood-ratio test with ties charged
      against the first hypothesis attains the minimum.
  [B] Lemma 2: the BEST-theorem count equals the fibre sum
      sum_{w in fibre} prod_x m_x!/sigma(w); for small h the Eulerian count is
      also computed by brute-force enumeration of cyclic edge sequences (not
      by the BEST formula); the singleton-fibre criterion for primitive words;
      the h = L remark.
  [C] The read law P_g is a probability and depends only on (h, Spec_L(g)).
  [D] The constants of Theorem TC: 2^-u in [delta/4, delta/2] for every
      delta in (0, 1/8]; the halving count e = 2 + ceil(log2 k); the union
      bound; the repaired branch constant 9 and the repaired remark bound.
  [E] Structural checks: C_506 membership is rotation invariant; a tournament
      with strict comparisons has at most one strict winner.
"""

from fractions import Fraction as Fr
from itertools import product
from math import factorial
import random
import sys

checks = 0
fails = []


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


# ---------------------------------------------------------------- [A] Lemma 1
rng = random.Random(20261223)
for trial in range(200):
    size = rng.randint(2, 7)
    a = [rng.randint(1, 7) for _ in range(size)]
    b = [rng.randint(1, 7) for _ in range(size)]
    P = [Fr(x, sum(a)) for x in a]
    Q = [Fr(x, sum(b)) for x in b]
    smin = sum(min(p, q) for p, q in zip(P, Q))
    # every deterministic test errs at least sum min
    best = None
    for mask in range(2 ** size):  # bit i = 1: declare the first hypothesis
        err = sum(P[i] if not (mask >> i) & 1 else Q[i] for i in range(size))
        check(err >= smin, "A: deterministic test below sum min")
        best = err if best is None else min(best, err)
    check(best == smin, "A: sum min not attained")
    # likelihood ratio, ties charged against the first hypothesis
    err_lr = sum(P[i] if P[i] <= Q[i] else Q[i] for i in range(size))
    check(err_lr == smin, "A: LR with ties against the first hypothesis")
    # randomized tests: the error sum is an average of deterministic ones
    for _ in range(20):
        phi = [Fr(rng.randint(0, 12), 12) for _ in range(size)]
        err = sum((1 - phi[i]) * P[i] + phi[i] * Q[i] for i in range(size))
        check(err >= smin, "A: randomized test below sum min")

# ---------------------------------------------------------------- [B] Lemma 2
ALPH = "ACGT"


def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w):
    return min(rotations(w))


def sigma(w):
    return sum(1 for r in rotations(w) if r == w)


def spec(w, L):
    h = len(w)
    ww = w + w
    return tuple(sorted(ww[i:i + L] for i in range(h)))


def debruijn(w, L):
    sp = spec(w, L)
    verts = sorted(set([x[:-1] for x in sp] + [x[1:] for x in sp]))
    idx = {v: i for i, v in enumerate(verts)}
    edges = [(idx[x[:-1]], idx[x[1:]]) for x in sp]
    return verts, edges


def det_bareiss(mat):
    """Exact integer determinant, fraction-free elimination."""
    a = [row[:] for row in mat]
    n = len(a)
    if n == 0:
        return 1
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            p = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if p is None:
                return 0
            a[k], a[p] = a[p], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
        for i in range(k + 1, n):
            a[i][k] = 0
    return sign * a[n - 1][n - 1]


def best_ec(w, L):
    verts, edges = debruijn(w, L)
    nv = len(verts)
    A = [[0] * nv for _ in range(nv)]
    outdeg = [0] * nv
    for u, v in edges:
        A[u][v] += 1
        outdeg[u] += 1
    if nv == 1:
        t = 1
    else:
        lap = [[(outdeg[i] if i == j else 0) - A[i][j] for j in range(nv)]
               for i in range(nv)]
        t = det_bareiss([row[1:] for row in lap[1:]])
    ec = t
    for d in outdeg:
        ec *= factorial(d - 1)
    return ec


def brute_ec(w, L):
    """Eulerian circuits as cyclic edge sequences, by exhaustive traversal
    from a fixed first edge (edges distinguished by position)."""
    verts, edges = debruijn(w, L)
    h = len(edges)
    if h == 0:
        return 0
    start = edges[0][0]
    full = (1 << h) - 1
    count = 0

    def rec(cur, used):
        nonlocal count
        if used == full:
            if cur == start:
                count += 1
            return
        for e in range(h):
            if not (used >> e) & 1 and edges[e][0] == cur:
                rec(edges[e][1], used | (1 << e))

    rec(edges[0][1], 1)
    return count


groups_brute = 0
groups_best = 0
max_brute = 0
for h in range(2, 8):
    words = set(canon("".join(t)) for t in product(ALPH, repeat=h))
    for L in range(2, h + 1):
        fib = {}
        for w in words:
            fib.setdefault(spec(w, L), []).append(w)
        for sp, members in fib.items():
            w0 = members[0]
            mult = {}
            for x in sp:
                mult[x] = mult.get(x, 0) + 1
            prodm = 1
            for v in mult.values():
                prodm *= factorial(v)
            fs = sum(Fr(prodm, sigma(w)) for w in members)
            ec = best_ec(w0, L)
            check(Fr(ec) == fs, "B: BEST count != fibre sum h=%d L=%d" % (h, L))
            groups_best += 1
            if h <= 6:
                be = brute_ec(w0, L)
                check(be == ec,
                      "B: brute Eulerian count != BEST h=%d L=%d" % (h, L))
                groups_brute += 1
                max_brute = max(max_brute, be)
            for w in members:
                if sigma(w) == 1:
                    check((Fr(ec) == prodm) == (len(members) == 1),
                          "B: criterion h=%d L=%d %s" % (h, L, w))
            if h == L:
                check(len(members) == 1, "B: h = L fibre not singleton")

# ---------------------------------------------------------------- [C] read law
K = {}
for a in ALPH:
    for b in ALPH:
        K[(a, b)] = Fr(19, 20) if a == b else Fr(1, 60)


def law(g, L):
    h = len(g)
    out = {}
    for y in product(ALPH, repeat=L):
        s = Fr(0)
        for i in range(h):
            p = Fr(1)
            for j in range(L):
                p *= K[(g[(i + j) % h], y[j])]
            s += p
        out[y] = s / h
    return out


for L in (2, 3):
    seen = {}
    for h in range(L, 5):
        for t in product(ALPH, repeat=h):
            g = "".join(t)
            if g != canon(g):
                continue
            P = law(g, L)
            check(sum(P.values()) == 1, "C: law is not a probability")
            key = (h, spec(g, L))
            if key in seen:
                check(seen[key] == P, "C: law depends on more than (h, spec)")
            else:
                seen[key] = P

# ---------------------------------------------------------------- [D] constants


def ceil_log2_recip(delta):
    """Exact ceil(log2(1/delta)) for a rational delta in (0, 1]."""
    p, q = delta.numerator, delta.denominator
    e = 0
    while (1 << e) * p < q:
        e += 1
    return e


def ceil_log2_int(k):
    j = 0
    while (1 << j) < k:
        j += 1
    return j


deltas = [Fr(p, q) for p, q in
          [(1, 8), (1, 9), (1, 10), (1, 12), (1, 16), (1, 17), (2, 17),
           (3, 25), (1, 20), (7, 57), (1, 32), (5, 41), (11, 89)]]
for delta in deltas:
    check(delta <= Fr(1, 8), "D: delta grid outside the range")
    ti = max(3, ceil_log2_recip(delta))
    u = ti + 1
    check(2 <= delta * 2 ** u, "D: 2^-u > delta/2")
    check(delta * 2 ** u <= 4, "D: 2^-u < delta/4")
    if delta * 2 ** u != 2:
        # the target's line N*(2^-u) <= N*(delta/2) would need 2^-u >= delta/2,
        # i.e. delta * 2^u <= 2; here it is strict the other way
        check(delta * 2 ** u > 2, "D: 2^-u = delta/2 at a non-dyadic delta")
for k in range(1, 17):
    e = 2 + ceil_log2_int(k)
    check(4 * k <= 2 ** e, "D: 4k > 2^e")
    check(Fr(1, 2 ** e) <= Fr(1, 4 * k), "D: delta/2^e > delta/(4k)")
    check(2 * (k - 1) * Fr(1, 4 * k) <= Fr(1, 2), "D: union bound")
check(3 ** 6 == 729, "D: 3^6")
check(729 <= 9 * 14 * 10 ** 12, "D: branch term dominates")
check(2 * 9 * 14 * 10 ** 12 + 1 < 3 * 10 ** 14, "D: repaired constant < 3e14")
check(2 * 3 * 14 * 10 ** 12 + 1 < 10 ** 14, "D: original arithmetic")

# ---------------------------------------------------------------- [E] structure
for h in range(2, 7):
    for t in product(ALPH, repeat=h):
        w = "".join(t)
        for r in rotations(w):
            check(sigma(w) == sigma(r), "E: sigma not rotation invariant")
            check(spec(w, 2) == spec(r, 2), "E: spectrum not rotation invariant")


for h in range(2, 7):
    classes = sorted(set(canon("".join(t)) for t in product(ALPH, repeat=h)))
    for L in range(2, h + 1):
        count = {}
        for w in classes:
            count[spec(w, L)] = count.get(spec(w, L), 0) + 1

        def in_class(w):
            if len(w) < L or sigma(w) != 1:
                return False
            return count[spec(w, L)] == 1

        for w in classes:
            c = in_class(w)
            check(all(in_class(r) == c for r in rotations(w)),
                  "E: membership not rotation invariant")

for _ in range(200):
    k = rng.randint(1, 8)
    val = {}
    for i in range(k):
        for j in range(i + 1, k):
            v = Fr(rng.randint(-2, 2), rng.randint(1, 3))
            val[(i, j)] = v
            val[(j, i)] = -v
    winners = [i for i in range(k)
               if all(val[(i, j)] > 0 for j in range(k) if j != i)]
    check(len(winners) <= 1, "E: two strict tournament winners")

check(max_brute >= 2, "B: no nontrivial Eulerian count was brute-forced")

if fails:
    for f in fails[:20]:
        print("FAIL:", f)
    print("FAILED %d of %d" % (len(fails), checks))
    sys.exit(1)
print("OK: %d exact audit checks passed (%d fibre groups by BEST, %d by brute force)"
      % (checks, groups_best, groups_brute))
