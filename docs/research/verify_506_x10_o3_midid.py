#!/usr/bin/env python3
"""Exact verifier for x10-o3-midid-506.md (#506 milestone 2, eps=1/20).

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every block value is compared with PINS; a failure raises
CheckError and ``main`` returns nonzero.

  A  Theorem MID-ID: the explicit middle-range identity for E_s at
     s = k-r, 1 <= r <= q, compared with the definitional defect at a
     limit instance (G in the limit regime), for every q-periodic word;
  B  Corollary BLOCK-SUM: the summed identity over the middle block;
  C  Proposition RHO0-MID: at rho = 0, M_j = -Phi(k-q+j);
  D  the union span at q = 12: exact span-word census, the identity
     sum_j M_j = cut_k/2 (Conjecture MID-HALF) on every span word, and the
     first-nonzero lag maximum g_2-2;
  E  the common zero set of the whole middle block is the shift-gcd locus;
  F  semantic mutations (--mutate), each of which must be detected.
"""

import itertools
import math
import resource
import sys
import time
from fractions import Fraction

CHECKS = [0]

PINS = {
    "A": 126000,
    "B": 19440,
    "C": 19440,
    "D_census": ((2, 30, 100, 24), (2, 32, 100, 24), (10, 28, 100, 24), (10, 30, 100, 24)),
    "D_ident": 400,
    "D_maxlag": (2, 4, 4, 2),
    "E": (30, 66),
    "D_offspan": (-1, 6),
}

DEEP_PINS = {}

class CheckError(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise CheckError(msg)
    CHECKS[0] += 1

# ------------------------------------------------------------------ engines

def pair_counts(X):
    """n_11(X, s) on the circle, for every s, by exact big-integer
    correlation (C[t] = sum_i X_i X_{i+t} packed into one integer product)."""
    n = len(X)
    bits = n.bit_length() + 1
    fwd = 0
    rev = 0
    for i, x in enumerate(X):
        if x:
            fwd |= x << (bits * i)
            rev |= x << (bits * (n - 1 - i))
    prod = fwd * rev
    mask = (1 << bits) - 1
    # slot n-1+t holds sum_{i-j=t} X_i X_j; the circular count adds the
    # wrapped pairs, whose slot is n-1-(n-s) = s-1 (palindrome symmetry)
    out = [0] * n
    out[0] = (prod >> (bits * (n - 1))) & mask
    for s in range(1, n):
        out[s] = ((prod >> (bits * (n - 1 + s))) & mask) + ((prod >> (bits * (s - 1))) & mask)
    return out

def naive_counts(X):
    n = len(X)
    return [sum(X[i] * X[(i + s) % n] for i in range(n)) for s in range(n)]

def limit_G(q, rho, k):
    G = rho % q
    while G < 2 * k + 2 * q:
        G += q
    return G

def defect(q, rho, k, p, G):
    """D and E on the 2m circle at the d = q instance."""
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    n = 2 * m
    cs = pair_counts(S)
    ct = pair_counts(T)
    D = [cs[s] - ct[s] for s in range(n)]
    E = [D[(s + q) % n] - D[s] for s in range(n)]
    return D, E

def row(q, rho, k, p, G):
    """The f, h, Delta sequences of the note (q-periodic)."""
    f = [p[(c + k) % q] - p[c] for c in range(q)]
    h = [p[(c + k - rho) % q] - p[c] for c in range(q)]
    Dl = [p[(c + rho) % q] - p[c] for c in range(q)]
    return f, h, Dl

def phi_form(f, t, q):
    return sum(f[c] * f[(c + t) % q] for c in range(q))

def cross_form(Dl, f, t, q):
    return sum(Dl[c] * f[(c + t) % q] for c in range(q))

def mid_id_terms(q, rho, k, p, G, r, mutate=None):
    """Right-hand side of Theorem MID-ID for s = k-r."""
    f, h, Dl = row(q, rho, k, p, G)
    A = G - k
    val = -phi_form(f, k - r, q)
    for u in range(r):
        term = Dl[u] * h[(rho - r + u) % q]
        if mutate == "midid_sign":
            term = -term
        val += term
    val += cross_form(Dl, f, k - r, q)
    for j in range(q - r):
        val -= Dl[j] * f[(rho + r + j - k) % q]
    for j in range(q - r, q):
        if mutate == "midid_swap":
            val -= Dl[j] * f[(rho + r + j - k) % q]
        else:
            val -= Dl[j] * h[(rho + r + j - k) % q]
    return val

def block_sum_terms(q, rho, k, p, mutate=None):
    """Right-hand side of Corollary BLOCK-SUM."""
    f, h, Dl = row(q, rho, k, p, 0)
    tot = 0
    for u in range(q):
        Pf = sum(f[(rho - k + v) % q] for v in range(u + 1))
        Ph = sum(h[(rho + v) % q] for v in range(u))
        Pd = sum(Dl[v] for v in range(u))
        if mutate == "blocksum_drop":
            tot += Dl[u] * Pf - Dl[u] * Ph
        else:
            tot += Dl[u] * Pf - Dl[u] * Ph + h[(rho - k + u) % q] * Pd
    return tot

def words(q):
    return itertools.product((0, 1), repeat=q)

# ------------------------------------------------------------ union span

def span_kernel(q, g1, g2):
    """Integer basis of (V_g1 + V_g2)^perp, by exact rational elimination."""
    rows = []
    for g in (g1, g2):
        for i in range(g):
            rows.append([Fraction(1 if j % g == i else 0) for j in range(q)])
    piv_cols = []
    piv = 0
    for col in range(q):
        sel = None
        for r in range(piv, len(rows)):
            if rows[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        rows[piv], rows[sel] = rows[sel], rows[piv]
        lead = rows[piv][col]
        rows[piv] = [x / lead for x in rows[piv]]
        for r in range(len(rows)):
            if r != piv and rows[r][col] != 0:
                c = rows[r][col]
                rows[r] = [a - c * b for a, b in zip(rows[r], rows[piv])]
        piv_cols.append(col)
        piv += 1
    kernel = []
    free = [c for c in range(q) if c not in piv_cols]
    for fc in free:
        y = [Fraction(0)] * q
        y[fc] = 1
        for r, pc in enumerate(piv_cols):
            y[pc] = -rows[r][fc]
        den = 1
        for v in y:
            den = den * v.denominator // math.gcd(den, v.denominator)
        kernel.append([int(v * den) for v in y])
    return kernel

def span_member(kernel, p):
    return all(sum(y[c] * p[c] for c in range(len(p))) == 0 for y in kernel)

def span_member_gf2(q, g1, g2, p):
    """The WRONG (GF(2)) membership test, kept for the mutation only."""
    basis = []
    for g in (g1, g2):
        for i in range(g):
            basis.append([1 if j % g == i else 0 for j in range(q)])
    rows = [list(b) for b in basis]
    target = list(p)
    piv = 0
    for col in range(q):
        sel = None
        for r in range(piv, len(rows)):
            if rows[r][col]:
                sel = r
                break
        if sel is None:
            continue
        rows[piv], rows[sel] = rows[sel], rows[piv]
        for r in range(len(rows)):
            if r != piv and rows[r][col]:
                rows[r] = [a ^ b for a, b in zip(rows[r], rows[piv])]
        piv += 1
    for r in range(len(rows)):
        pc = next((c for c in range(q) if rows[r][c]), None)
        if pc is not None and target[pc]:
            target = [a ^ b for a, b in zip(target, rows[r])]
    return all(t == 0 for t in target)

def primitive(p):
    q = len(p)
    for g in range(1, q):
        if q % g == 0 and all(p[i] == p[i % g] for i in range(q)):
            return False
    return True

# ------------------------------------------------------------------ blocks

def block_A(mutate=None):
    n = 0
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
                        val = mid_id_terms(q, rho, k, p, G, r, mutate)
                        check(val == E[s], "A MID-ID q=%d rho=%d k=%d r=%d p=%s" % (
                            q, rho, k, r, ''.join(map(str, p))))
                        n += 1
    return n

def block_B(mutate=None):
    n = 0
    for q in range(2, 8):
        for rho in range(q):
            for k in range(q + 1, 3 * q + 1):
                G = limit_G(q, rho, k)
                for p in words(q):
                    D, E = defect(q, rho, k, p, G)
                    total = sum(E[k - q:k])
                    rhs = block_sum_terms(q, rho, k, p, mutate)
                    check(total == rhs, "B BLOCK-SUM q=%d rho=%d k=%d p=%s" % (
                        q, rho, k, ''.join(map(str, p))))
                    n += 1
    return n

def block_C(mutate=None):
    n = 0
    for q in range(2, 8):
        for k in range(q + 1, 3 * q + 1):
            G = limit_G(q, 0, k)
            for p in words(q):
                D, E = defect(q, 0, k, p, G)
                f, _, _ = row(q, 0, k, p, G)
                for j in range(q):
                    val = -phi_form(f, k - q + j, q)
                    if mutate == "rho0_shift":
                        val = -phi_form(f, k - q + j + 1, q)
                    check(val == E[k - q + j], "C RHO0 q=%d k=%d j=%d p=%s" % (
                        q, k, j, ''.join(map(str, p))))
                    n += 1
    return n

def block_D(mutate=None):
    """q = 12: span census, MID-HALF on the span, first-nonzero lag."""
    q = 12
    pairs = ((2, 30), (2, 32), (10, 28), (10, 30))
    census = []
    ident = 0
    maxlag = []
    for rho, k in pairs:
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        kernel = span_kernel(q, g1, g2)
        G = limit_G(q, rho, k)
        n_span = 0
        n_prim = 0
        lags = set()
        for p in words(q):
            if mutate == "union_gf2":
                inside = span_member_gf2(q, g1, g2, p)
            else:
                inside = span_member(kernel, p)
            if not inside:
                continue
            n_span += 1
            D, E = defect(q, rho, k, p, G)
            M = E[k - q:k]
            cutk = sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))
            if mutate == "midhalf_cut":
                check(sum(M) == cutk, "D MID-HALF(cut) q=%d rho=%d k=%d p=%s" % (q, rho, k, ''.join(map(str, p))))
            else:
                check(2 * sum(M) == cutk, "D MID-HALF q=%d rho=%d k=%d p=%s" % (q, rho, k, ''.join(map(str, p))))
            ident += 1
            if primitive(p):
                n_prim += 1
                lags.add(next((j for j in range(q) if M[j]), None))
        census.append((rho, k, n_span, n_prim))
        worst = max(l for l in lags if l is not None)
        if mutate == "lag_pin":
            worst += 1
        check(worst == g2 - 2, "D lag max q=%d rho=%d k=%d g2=%d got %d" % (
            q, rho, k, g2, worst))
        maxlag.append(worst)
    # off-span control: the span identity is not a general form identity
    q0, rho0, k0, p0 = 6, 1, 15, (0, 0, 0, 1, 1, 1)
    D0, E0 = defect(q0, rho0, k0, p0, limit_G(q0, rho0, k0))
    ck0 = sum((p0[c] - p0[(c + k0) % q0]) ** 2 for c in range(q0))
    off = (sum(E0[k0 - q0:k0]), ck0)
    check(off == PINS["D_offspan"], "D off-span control %s" % (off,))
    check(2 * off[0] != off[1], "D off-span control is a non-identity")
    return tuple(census), ident, tuple(maxlag)

def block_E(mutate=None):
    """Common zeros of the whole middle block over all p equal the locus."""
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
                    gl = math.gcd(q, k - rho) if mutate == "common_locus" else g1
                    inlocus = all(p[i] == p[i % gl] for i in range(q))
                    check(allzero == inlocus, "E common zeros q=%d rho=%d k=%d p=%s" % (
                        q, rho, k, ''.join(map(str, p))))
                    if allzero:
                        zeros += 1
    return cases, zeros

# -------------------------------------------------------------- mutations

MUTATIONS = [
    ("midid_sign", lambda: block_A("midid_sign")),
    ("midid_swap", lambda: block_A("midid_swap")),
    ("blocksum_drop", lambda: block_B("blocksum_drop")),
    ("rho0_shift", lambda: block_C("rho0_shift")),
    ("union_gf2", lambda: block_D("union_gf2")),
    ("midhalf_cut", lambda: block_D("midhalf_cut")),
    ("lag_pin", lambda: block_D("lag_pin")),
    ("common_locus", lambda: block_E("common_locus")),
]

def run_mutations():
    caught = 0
    for name, fn in MUTATIONS:
        CHECKS[0] = 0
        try:
            fn()
        except CheckError:
            caught += 1
        else:
            print("SURVIVOR", name)
    return caught

def main():
    t0 = time.time()
    args = sys.argv[1:]
    if "--mutate" in args:
        caught = run_mutations()
        print("mutations caught %d/%d" % (caught, len(MUTATIONS)))
        return 0 if caught == len(MUTATIONS) else 1

    nA = block_A()
    check(nA == PINS["A"], "A pin %d" % nA)
    nB = block_B()
    check(nB == PINS["B"], "B pin %d" % nB)
    nC = block_C()
    check(nC == PINS["C"], "C pin %d" % nC)
    census, ident, maxlag = block_D()
    check(census == PINS["D_census"], "D census %s" % (census,))
    check(ident == PINS["D_ident"], "D ident %d" % ident)
    check(maxlag == PINS["D_maxlag"], "D maxlag %s" % (maxlag,))
    cases, zeros = block_E()
    check((cases, zeros) == PINS["E"], "E pin %s" % ((cases, zeros),))
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print("OK %d checks in %.1f s, peak %.1f MB" % (
        CHECKS[0], time.time() - t0, peak / 1024.0))
    return 0

if __name__ == "__main__":
    sys.exit(main())
