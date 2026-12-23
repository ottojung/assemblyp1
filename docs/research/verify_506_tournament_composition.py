#!/usr/bin/env python3
"""Exact checks for tournament-composition-506.md.

[A] Lemma 1: two-test inequality (exhaustive over deterministic tests).
[B] Lemma 2: BEST-theorem fibre criterion against brute force, h <= 7.
[C] read laws P_g at small L, h.
[D] constants of Theorem TC.
Standard library only; exact Fractions; prints OK on success.
"""
from fractions import Fraction as Fr
from itertools import product
from math import factorial, ceil, log2
import random
import sys

checks = 0
fails = []


def check(c, msg):
    global checks
    checks += 1
    if not c:
        fails.append(msg)


# ---------- [A] ----------
rng = random.Random(506)
for trial in range(300):
    size = rng.randint(2, 8)
    a = [rng.randint(0, 9) for _ in range(size)]
    b = [rng.randint(0, 9) for _ in range(size)]
    if sum(a) == 0 or sum(b) == 0:
        continue
    P = [Fr(x, sum(a)) for x in a]
    Q = [Fr(x, sum(b)) for x in b]
    smin = sum(min(p, q) for p, q in zip(P, Q))
    best = None
    for test in product((0, 1), repeat=size):  # 1 = declare first hypothesis
        err = sum(P[i] for i in range(size) if test[i] == 0) + \
            sum(Q[i] for i in range(size) if test[i] == 1)
        check(err >= smin, "A: test beats sum-min")
        best = err if best is None else min(best, err)
    check(best == smin, "A: sum-min attained")
    lr = [1 if P[i] > Q[i] else 0 for i in range(size)]  # ties -> not first
    err_lr = sum(P[i] for i in range(size) if lr[i] == 0) + \
        sum(Q[i] for i in range(size) if lr[i] == 1)
    check(err_lr == smin, "A: LR with ties charged to first attains sum-min")

# ---------- [B] ----------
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


def det(m):
    m = [row[:] for row in m]
    n = len(m)
    out = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            if f:
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return out


def best_count(w, L):
    """ec(G) by BEST for the de Bruijn multigraph of cyclic L-windows of w."""
    sp = spec(w, L)
    verts = sorted(set([x[:-1] for x in sp] + [x[1:] for x in sp]))
    idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)
    A = [[0] * nv for _ in range(nv)]
    outdeg = [0] * nv
    for x in sp:
        u, v = idx[x[:-1]], idx[x[1:]]
        A[u][v] += 1
        outdeg[u] += 1
    # Laplacian (out-degree), arborescences rooted at vertex 0 (oriented toward root)
    Lap = [[Fr((outdeg[i] if i == j else 0) - A[i][j]) for j in range(nv)] for i in range(nv)]
    minor = [row[1:] for row in Lap[1:]]
    t = det(minor) if nv > 1 else Fr(1)
    ec = t
    for d in outdeg:
        ec *= factorial(d - 1)
    mult = {}
    for x in sp:
        mult[x] = mult.get(x, 0) + 1
    prodm = 1
    for v in mult.values():
        prodm *= factorial(v)
    return ec, prodm


groups_checked = 0
for h in range(2, 8):
    words = set(canon("".join(t)) for t in product(ALPH, repeat=h))
    for L in range(2, h + 1):
        fib = {}
        for w in words:
            fib.setdefault(spec(w, L), []).append(w)
        for sp, members in fib.items():
            w0 = members[0]
            ec, prodm = best_count(w0, L)
            expect = sum(Fr(prodm, sigma(w)) for w in members)
            check(ec == expect, "B: BEST identity h=%d L=%d %s" % (h, L, w0))
            groups_checked += 1
            for w in members:
                if sigma(w) == 1:
                    check((ec == prodm) == (len(members) == 1),
                          "B: criterion h=%d L=%d %s" % (h, L, w))
            if h == L:
                check(len(members) == 1, "B: h = L fibre is singleton")

# ---------- [C] ----------
K = {}
for a in ALPH:
    for b in ALPH:
        K[(a, b)] = Fr(19, 20) if a == b else Fr(1, 60)


def law(g, L):
    h = len(g)
    gg = g * (L // h + 2)
    out = {}
    for y in product(ALPH, repeat=L):
        s = Fr(0)
        for i in range(h):
            p = Fr(1)
            for j in range(L):
                p *= K[(gg[i + j], y[j])]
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
            check(sum(P.values()) == 1, "C: law sums to 1")
            key = (h, spec(g, L))
            if key in seen:
                check(seen[key] == P, "C: law depends only on (h, spec)")
            else:
                seen[key] = P

# ---------- [D] ----------
d = Fr(1, 8)
for k in range(1, 17):
    dd = d / (4 * k)
    check(2 * (k - 1) * dd <= d / 2, "D: union bound k=%d" % k)
    check(dd <= Fr(1, 8), "D: delta'' <= 1/8")
    e = 2 + ceil(log2(k)) if k > 1 else 2
    check(Fr(1, 2 ** e) <= Fr(1, 4 * k), "D: halvings reach delta/(4k), k=%d" % k)
check(3 ** (2 + 4) == 729, "D: 3^6")
check(2 * 9 * 14 * 10 ** 12 + 1 < 3 * 10 ** 14, "D: remark constant (R-TC-1)")
check(729 < 2 * 9 * 14 * 10 ** 12, "D: branch term dominates")

if fails:
    for f in fails[:20]:
        print("FAIL:", f)
    print("FAILED %d of %d" % (len(fails), checks))
    sys.exit(1)
print("OK: %d exact checks passed (%d fibre groups)" % (checks, groups_checked))
