#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-midid-506.md (#506 milestone 2, eps=1/20).

Written from scratch for the independent audit of
docs/research/x10-o3-midid-506.md; no code is shared with the packet verifier
verify_506_x10_o3_midid.py (own defect engine, own span-membership solver, own
enumeration conventions).  Standard library only, exact integers, no
randomness, no floating point in any decision.  Every block value is compared
with PINS; a failed check raises CheckError and main exits nonzero.

  E   the engine: the bit-rotation/popcount pair counter against a naive loop;
  A   Theorem MID-ID at the packet family (q <= 7, every rho, k in [q+1,3q],
      every p, every r, G the least G = rho (mod q) with G >= 2k+2q);
  B   Theorem MID-ID at its exact boundary hypothesis G >= 2k+q (q <= 8,
      every r for q <= 7, r in {1, q//2, q} at q = 8);
  C   Corollary BLOCK-SUM and Proposition RHO0-MID at the packet family;
  D   q = 12: exact union-span census, Conjecture MID-HALF on the span,
      first-nonzero lag maximum, Delta periodicity census, the off-span
      control and the W-only witness;
  F   rho = 0: the middle block is -Phi and one Phi period sums to zero on
      every union word (the repaired period-sum identity);
  G   Conjecture MID-LOCUS: packet family (30 cases) and the extended family
      q <= 6 with every k in [q,3q] (the orbit cases the packet skips too).
"""

import itertools
import math
import resource
import sys
import time
from fractions import Fraction

CHECKS = 0
PINS = {}


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def pin(name, value):
    if name not in PINS:
        raise AssertionError("unpinned block value " + name)
    check(value == PINS[name], "pin %s: got %r want %r" % (name, value, PINS[name]))


# ------------------------------------------------------------------ engine

def words(q):
    return itertools.product((0, 1), repeat=q)


def n11_naive(X, s):
    n = len(X)
    return sum(X[i] * X[(i + s) % n] for i in range(n))


def n11_all_naive(X):
    return [n11_naive(X, s) for s in range(len(X))]


def n11_all_rot(X):
    """Circular autocorrelation by rotating a bit string and popcounting."""
    n = len(X)
    x = 0
    for i, v in enumerate(X):
        if v:
            x |= 1 << i
    full = (1 << n) - 1
    out = []
    for s in range(n):
        rot = ((x << s) | (x >> (n - s))) & full if s else x
        out.append((x & rot).bit_count())
    return out


def block_engine():
    mism = 0
    cases = 0
    for n in range(2, 13):
        for X in itertools.product((0, 1), repeat=n):
            if n11_all_naive(list(X)) != n11_all_rot(list(X)):
                mism += 1
            cases += 1
    # teeth: the compared counter is not identically zero
    check(any(n11_all_rot([1, 0, 1, 1, 0, 1])), "engine counter is identically zero")
    return mism, cases


def limit_G(q, rho, k, extra=0):
    G = rho % q
    while G < 2 * k + 2 * q + extra:
        G += q
    return G


def boundary_G(q, rho, k):
    G = rho % q
    while G < 2 * k + q:
        G += q
    return G


def defect(q, rho, k, p, G):
    """D and E of the d = q limit instance on the 2(G+q) circle."""
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    cs = n11_all_rot(S)
    ct = n11_all_rot(T)
    n = 2 * m
    D = [cs[s] - ct[s] for s in range(n)]
    E = [D[(s + q) % n] - D[s] for s in range(n)]
    return D, E


def row(q, rho, k, p):
    f = [p[(c + k) % q] - p[c] for c in range(q)]
    h = [p[(c + k - rho) % q] - p[c] for c in range(q)]
    de = [p[(c + rho) % q] - p[c] for c in range(q)]
    return f, h, de


def phi(f, t):
    q = len(f)
    return sum(f[c] * f[(c + t) % q] for c in range(q))


def cross(de, f, t):
    q = len(f)
    return sum(de[c] * f[(c + t) % q] for c in range(q))


def midid_rhs(q, rho, k, p, r):
    """The right-hand side of Theorem MID-ID, written from the statement."""
    f, h, de = row(q, rho, k, p)
    val = -phi(f, k - r)
    for u in range(r):
        val += de[u] * h[(rho - r + u) % q]
    val += cross(de, f, k - r)
    for j in range(q - r):
        val -= de[j] * f[(rho + r + j - k) % q]
    for j in range(q - r, q):
        val -= de[j] * h[(rho + r + j - k) % q]
    return val


def block_sum_rhs(q, rho, k, p):
    """The right-hand side of Corollary BLOCK-SUM, written from the statement."""
    f, h, de = row(q, rho, k, p)
    total = 0
    for u in range(q):
        pf = sum(f[(rho - k + v) % q] for v in range(u + 1))
        hu = sum(h[(rho + v) % q] for v in range(u))
        pd = sum(de[v] for v in range(u))
        total += de[u] * (pf - hu) + h[(rho - k + u) % q] * pd
    return total


def primitive(p):
    q = len(p)
    for g in range(1, q):
        if q % g == 0 and all(p[i] == p[i % g] for i in range(q)):
            return False
    return True


# ------------------------------------------------------- union span over Q

def left_null_basis(q, a, b):
    """Integer basis of {y in Q^q : sum_c y_c (u_{c%a} + v_{c%b}) = 0 for all u,v}."""
    # constraint matrix: columns are the generators of V_a and V_b (q x (a+b))
    rows = []
    for col in range(a + b):
        g = a if col < a else b
        i = col if col < a else col - a
        rows.append([Fraction(1 if c % g == i else 0) for c in range(q + 1)])
    # solve M^T y = 0, i.e. y . generator = 0 for every generator
    mat = []
    for gen in rows:
        mat.append([Fraction(x) for x in gen[:q]])
    # Gaussian elimination on the (a+b) x q matrix, tracking the null space
    piv = 0
    piv_cols = []
    for col in range(q):
        sel = None
        for r in range(piv, len(mat)):
            if mat[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        mat[piv], mat[sel] = mat[sel], mat[piv]
        lead = mat[piv][col]
        mat[piv] = [x / lead for x in mat[piv]]
        for r in range(len(mat)):
            if r != piv and mat[r][col] != 0:
                c = mat[r][col]
                mat[r] = [x - c * y for x, y in zip(mat[r], mat[piv])]
        piv_cols.append(col)
        piv += 1
    free = [c for c in range(q) if c not in piv_cols]
    basis = []
    for fc in free:
        y = [Fraction(0)] * q
        y[fc] = 1
        for r, pc in enumerate(piv_cols):
            y[pc] = -mat[r][fc]
        den = 1
        for v in y:
            den = den * v.denominator // math.gcd(den, v.denominator)
        basis.append([int(v * den) for v in y])
    return basis


def in_span(basis, p):
    return all(sum(y[c] * p[c] for c in range(len(p))) == 0 for y in basis)


# ------------------------------------------------------------------ blocks

def block_A():
    n = 0
    nontriv = 0
    for q in range(2, 8):
        for rho in range(q):
            for k in range(q + 1, 3 * q + 1):
                G = limit_G(q, rho, k)
                for p in words(q):
                    D, E = defect(q, rho, k, p, G)
                    for r in range(1, q + 1):
                        s = k - r
                        if s < 1:
                            continue
                        check(midid_rhs(q, rho, k, p, r) == E[s],
                              "A q=%d rho=%d k=%d r=%d p=%s" % (q, rho, k, r, p))
                        if E[s] != 0:
                            nontriv += 1
                        n += 1
    pin("A", n)
    pin("A_nontriv", nontriv)


def block_B():
    n = 0
    nontriv = 0
    for q in range(2, 9):
        for rho in range(q):
            for k in range(q + 1, 4 * q + 1):
                G = boundary_G(q, rho, k)
                rs = range(1, q + 1) if q <= 7 else (1, q // 2, q)
                for p in words(q):
                    D, E = defect(q, rho, k, p, G)
                    for r in rs:
                        s = k - r
                        if s < 1:
                            continue
                        check(midid_rhs(q, rho, k, p, r) == E[s],
                              "B q=%d rho=%d k=%d r=%d p=%s" % (q, rho, k, r, p))
                        if E[s] != 0:
                            nontriv += 1
                        n += 1
    pin("B", n)
    pin("B_nontriv", nontriv)


def block_C():
    n = 0
    nontriv = 0
    for q in range(2, 8):
        for rho in range(q):
            for k in range(q + 1, 3 * q + 1):
                G = limit_G(q, rho, k)
                for p in words(q):
                    D, E = defect(q, rho, k, p, G)
                    total = sum(E[k - q:k])
                    check(total == block_sum_rhs(q, rho, k, p),
                          "C BLOCK-SUM q=%d rho=%d k=%d p=%s" % (q, rho, k, p))
                    if total != 0:
                        nontriv += 1
                    n += 1
    pin("C", n)
    pin("C_nontriv", nontriv)
    n = 0
    for q in range(2, 8):
        for k in range(q + 1, 3 * q + 1):
            G = limit_G(q, 0, k)
            for p in words(q):
                D, E = defect(q, 0, k, p, G)
                f, _, _ = row(q, 0, k, p)
                for j in range(q):
                    check(E[k - q + j] == -phi(f, k - q + j),
                          "C RHO0 q=%d k=%d j=%d p=%s" % (q, k, j, p))
                    n += 1
    pin("C_rho0", n)


def block_D():
    q = 12
    pairs = ((2, 30), (2, 32), (10, 28), (10, 30))
    census = []
    delta = []
    ident = 0
    lagmax = []
    nones = 0
    for rho, k in pairs:
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        basis = left_null_basis(q, g1, g2)
        G = limit_G(q, rho, k)
        n_span = 0
        n_prim = 0
        d1 = 0
        d2 = 0
        lags = []
        for p in words(q):
            if not in_span(basis, p):
                continue
            n_span += 1
            D, E = defect(q, rho, k, p, G)
            M = E[k - q:k]
            cut = sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))
            check(2 * sum(M) == cut, "D MID-HALF q=%d rho=%d k=%d p=%s" % (q, rho, k, p))
            ident += 1
            f, h, de = row(q, rho, k, p)
            if all(de[i] == de[i % g1] for i in range(q)):
                d1 += 1
            if all(de[i] == de[i % g2] for i in range(q)):
                d2 += 1
            if primitive(p):
                n_prim += 1
                first = next((j for j in range(q) if M[j]), None)
                if first is None:
                    nones += 1
                lags.append(first)
        census.append((rho, k, n_span, n_prim))
        delta.append((d1, d2))
        lagmax.append(max(l for l in lags if l is not None))
    pin("D_census", tuple(census))
    pin("D_ident", ident)
    pin("D_lag", tuple(lagmax))
    pin("D_none", nones)
    pin("D_delta", tuple(delta))
    # off-span control: MID-HALF is not a general identity
    q0, rho0, k0, p0 = 6, 1, 15, (0, 0, 0, 1, 1, 1)
    D0, E0 = defect(q0, rho0, k0, p0, limit_G(q0, rho0, k0))
    off = (sum(E0[k0 - q0:k0]), sum((p0[c] - p0[(c + k0) % q0]) ** 2 for c in range(q0)))
    pin("D_offspan", off)
    check(2 * off[0] != off[1], "D off-span control is an identity")
    # the middle block is not a function of W
    q0, rho0, k0 = 5, 2, 3
    G0 = limit_G(q0, rho0, k0)
    vals = []
    for p0 in ((0, 0, 0, 1, 1), (0, 0, 1, 1, 0)):
        D0, E0 = defect(q0, rho0, k0, p0, G0)
        W = tuple(sum(p0[c] * p0[(c + t) % q0] for c in range(q0)) for t in range(q0))
        check(W == (2, 1, 0, 0, 1), "D W witness %s" % (W,))
        vals.append(E0[1])
    pin("D_wshare", tuple(vals))


def block_F():
    # rho = 0: U = V_{g_2}; Phi is g_2-periodic and one period sums to zero
    n = 0
    for q in range(2, 9):
        for k in range(1, 3 * q + 1):
            g2 = math.gcd(q, k)
            for p in words(q):
                if not all(p[i] == p[i % g2] for i in range(q)):
                    continue
                f, _, _ = row(q, 0, k, p)
                period = sum(f[c] for c in range(g2))
                check(sum(phi(f, t) for t in range(g2)) == (q // g2) * period * period,
                      "F period sum q=%d k=%d p=%s" % (q, k, p))
                check(sum(phi(f, t) for t in range(g2)) == 0,
                      "F period sum is zero q=%d k=%d p=%s" % (q, k, p))
                n += 1
    pin("F", n)
    # the repaired algebraic identity itself, on synthetic g-periodic f with
    # a nonzero period sum (where the factor q/g is observable)
    n = 0
    for q in range(2, 13):
        for g in range(1, q + 1):
            if q % g:
                continue
            for pattern in itertools.product((0, 1), repeat=g):
                period = sum(pattern)
                if period == 0:
                    continue
                f = [pattern[c % g] for c in range(q)]
                check(sum(phi(f, t) for t in range(g)) == (q // g) * period * period,
                      "F algebra q=%d g=%d f=%s" % (q, g, f))
                n += 1
    pin("F_alg", n)


def block_G():
    # the packet family: q <= 5, k in [2q+1,3q], skipping the orbit cases
    cases = 0
    zeros = 0
    for q in range(2, 6):
        for rho in range(q):
            for k in range(2 * q + 1, 3 * q + 1):
                if k % q == 0 or (k - rho) % q == 0:
                    continue
                g1 = math.gcd(q, k)
                G = limit_G(q, rho, k)
                cases += 1
                for p in words(q):
                    D, E = defect(q, rho, k, p, G)
                    allzero = all(E[k - q + j] == 0 for j in range(q))
                    inlocus = all(p[i] == p[i % g1] for i in range(q))
                    check(allzero == inlocus, "G q=%d rho=%d k=%d p=%s" % (q, rho, k, p))
                    if allzero:
                        zeros += 1
    pin("G", (cases, zeros))
    # the extended family, including both orbit cases the packet skips
    cases = 0
    zeros = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(q, 3 * q + 1):
                g1 = math.gcd(q, k)
                G = limit_G(q, rho, k)
                cases += 1
                for p in words(q):
                    D, E = defect(q, rho, k, p, G)
                    allzero = all(E[k - q + j] == 0 for j in range(q))
                    inlocus = all(p[i] == p[i % g1] for i in range(q))
                    check(allzero == inlocus, "G ext q=%d rho=%d k=%d p=%s" % (q, rho, k, p))
                    if allzero:
                        zeros += 1
    pin("G_ext", (cases, zeros))


PINS.update({
    "engine": (0, 8188),
    "A": 126000,
    "A_nontriv": 73164,
    "B": 336456,
    "B_nontriv": 206436,
    "C": 19440,
    "C_nontriv": 9508,
    "C_rho0": 19440,
    "D_census": ((2, 30, 100, 24), (2, 32, 100, 24), (10, 28, 100, 24), (10, 30, 100, 24)),
    "D_ident": 400,
    "D_lag": (2, 4, 4, 2),
    "D_none": 0,
    "D_delta": ((64, 16), (16, 64), (16, 64), (64, 16)),
    "D_offspan": (-1, 6),
    "D_wshare": (-2, -1),
    "F": 1782,
    "F_alg": 8348,
    "G": (30, 66),
    "G_ext": (200, 2336),
})


def main():
    t0 = time.time()
    pin("engine", block_engine())
    block_A()
    block_B()
    block_C()
    block_D()
    block_F()
    block_G()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print("OK %d checks in %.1f s, peak %.1f MB" % (CHECKS, time.time() - t0, peak / 1024.0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
