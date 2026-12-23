#!/usr/bin/env python3
"""Exact verifier for x10-o3-midhalf-506.md (#506 milestone 2, eps=1/20).

Standard library only, exact integers and Fractions, no randomness, no
floating point in any decision.  Every block value is compared with PINS; a
failure raises CheckError and ``main`` returns nonzero.

  A  the engines: the big-integer circular pair counter against the naive
     loop, and the audited BLOCK-SUM formula against the definitional defect
     at limit instances, on every word of small q;
  B  Lemma MID-INV: the middle block sum is a translation-invariant
     quadratic form (its symmetrized matrix is circulant);
  C  Lemma HALF-G1: on V_{g1} the block sum vanishes (and cut_k does);
  D  Lemma HALF-G2: on V_{g2} the block sum is cut_k/2;
  E  Theorem MID-HALF on the union span, definitionally at q = 12 (four
     pairs) and at every span word for q <= 8, plus rational span vectors;
  F  the exact symbol divisibility of the difference form by x^{g1}-1 and
     x^{g2}-1 (Theorem MID-HALF's algebraic core);
  G  exact data and refutations around the sharpening: the lag maximum
     g_2-2 at q = 12, and the refuted routes (block equality, twisted sums,
     g_2-periodicity of M_j) with pinned witnesses;
  H  the window cover counts of the pinned sample;
  M  semantic mutations (--mutate), each of which must be detected.
"""

import itertools
import math
import resource
import sys
from fractions import Fraction

CHECKS = [0]

PINS = {
    "A_naive": 2044,
    "A_block": 3448,
    "B": 438,
    "C": 9080,
    "D": 10126,
    "E_q12": 400,
    "E_small": 7852,
    "E_rational": 72,
    "F_cases": 438,
    "F_nonzero": 286,
    "F_digest": 427773,
    "G_census": ((2, 30, 100, 24), (2, 32, 100, 24), (10, 28, 100, 24), (10, 30, 100, 24)),
    "G_maxlag": (2, 4, 4, 2),
    "G_primitive_nonzero": 96,
    "G_blocks": (2, 1, 0),
    "G_diff": -2,
    "G_twist": -15,
    "H": (8803, 2300, 2432, 1078),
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
    """n_11(X, s) on the circle, for every s, by exact big-integer correlation."""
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
    """D and E on the 2m circle at the d = q instance (definitional)."""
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


def row(q, rho, k, p):
    f = [p[(c + k) % q] - p[c] for c in range(q)]
    h = [p[(c + k - rho) % q] - p[c] for c in range(q)]
    dl = [p[(c + rho) % q] - p[c] for c in range(q)]
    return f, h, dl


def block_sum(q, rho, k, p, mutate=None):
    """The audited Corollary BLOCK-SUM right-hand side (exact, any p)."""
    f, h, dl = row(q, rho, k, p)
    tot = 0
    for u in range(q):
        Pf = sum(f[(rho - k + v) % q] for v in range(u + 1))
        Ph = sum(h[(rho + v) % q] for v in range(u))
        Pd = sum(dl[v] for v in range(u))
        if mutate == "blocksum_drop":
            tot += dl[u] * Pf - dl[u] * Ph
        else:
            tot += dl[u] * Pf - dl[u] * Ph + h[(rho - k + u) % q] * Pd
    return tot


def cut(p, t):
    q = len(p)
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))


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


def span_words(q, g1, g2):
    kernel = span_kernel(q, g1, g2)
    return [p for p in words(q) if span_member(kernel, p)]


# ------------------------------------------------------------ forms, symbols

def form_matrix(q, fn):
    """Exact symmetric matrix M with Q(p) = p^T M p, from polarisation."""
    M = [[Fraction(0)] * q for _ in range(q)]
    for u in range(q):
        e = [0] * q
        e[u] = 1
        M[u][u] = fn(tuple(e))
    for u in range(q):
        for v in range(u + 1, q):
            a = [0] * q
            a[u] = 1
            b = [0] * q
            b[v] = 1
            s = [x + y for x, y in zip(a, b)]
            M[u][v] = M[v][u] = Fraction(fn(tuple(s)) - fn(tuple(a)) - fn(tuple(b)), 2)
    return M


def is_circulant(M):
    q = len(M)
    return all(M[u][v] == M[0][(v - u) % q] for u in range(q) for v in range(q))


def sym_poly(P):
    q = len(P)
    return [(P[r] + P[(q - r) % q]) / 2 for r in range(q)]


def poly_div_exact(P, g):
    """Divide P (low to high, deg < q) by x^g - 1; None if the remainder is nonzero."""
    P = list(P)
    while len(P) > 1 and P[-1] == 0:
        P.pop()
    if len(P) <= g:
        return [] if not any(P) else None
    d = len(P) - 1
    Qp = [Fraction(0)] * (d - g + 1)
    for i in range(d, g - 1, -1):
        c = P[i]
        Qp[i - g] = c
        P[i] = Fraction(0)
        P[i - g] += c
    if any(P[i] for i in range(g)):
        return None
    return Qp


def difference_symbol(q, rho, k):
    """The impulse response F_r of Q - cut_k/2 (Q the middle block sum)."""
    M = form_matrix(q, lambda p: block_sum(q, rho, k, p))
    Mc = form_matrix(q, lambda p: Fraction(cut(p, k), 2))
    check(is_circulant(M), "block sum not translation invariant")
    check(is_circulant(Mc), "cut not translation invariant")
    return [M[0][r] - Mc[0][r] for r in range(q)]


# ------------------------------------------------------------------- blocks

def block_A(mutate=None):
    n = 0
    for length in range(2, 11):
        for X in words(length):
            n += 1
            if pair_counts(list(X)) != naive_counts(list(X)):
                raise CheckError("pair counter mismatch")
    check(n == PINS["A_naive"], "A naive pin")
    n = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 1):
                G = limit_G(q, rho, k)
                for p in words(q):
                    n += 1
                    _, E = defect(q, rho, k, p, G)
                    total = sum(E[k - q + j] for j in range(q))
                    val = block_sum(q, rho, k, p, mutate)
                    if mutate == "cut_half":
                        if 2 * val != 2 * cut(p, k):
                            raise CheckError("cut_half mutation not detected")
                    elif val != total:
                        raise CheckError("BLOCK-SUM differs from the definitional block")
    check(n == PINS["A_block"], "A block pin")


def block_B():
    n = 0
    for q in range(2, 11):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                M = form_matrix(q, lambda p, rho=rho, k=k: block_sum(q, rho, k, p))
                check(is_circulant(M), "block sum matrix not circulant")
                n += 1
    check(n == PINS["B"], "B pin")


def block_C():
    n = 0
    for q in range(2, 10):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1 = math.gcd(q, k)
                for base in itertools.product((0, 1), repeat=g1):
                    p = tuple(base[i % g1] for i in range(q))
                    n += 1
                    if block_sum(q, rho, k, p) != 0:
                        raise CheckError("HALF-G1: block sum nonzero on V_g1")
                    if cut(p, k) != 0:
                        raise CheckError("HALF-G1: cut nonzero on V_g1")
    check(n == PINS["C"], "C pin")


def block_D():
    n = 0
    for q in range(2, 10):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g2 = math.gcd(q, k - rho)
                for base in itertools.product((0, 1), repeat=g2):
                    p = tuple(base[i % g2] for i in range(q))
                    n += 1
                    if 2 * block_sum(q, rho, k, p) != cut(p, k):
                        raise CheckError("HALF-G2: block sum != cut_k/2 on V_g2")
    check(n == PINS["D"], "D pin")


def block_E():
    n = 0
    for rho, k in ((2, 30), (2, 32), (10, 28), (10, 30)):
        q = 12
        g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
        G = limit_G(q, rho, k)
        for p in span_words(q, g1, g2):
            n += 1
            _, E = defect(q, rho, k, p, G)
            total = sum(E[k - q + j] for j in range(q))
            if 2 * total != cut(p, k):
                raise CheckError("MID-HALF fails at q = 12")
    check(n == PINS["E_q12"], "E q12 pin")
    n = 0
    for q in range(2, 9):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
                G = limit_G(q, rho, k)
                for p in span_words(q, g1, g2):
                    n += 1
                    _, E = defect(q, rho, k, p, G)
                    total = sum(E[k - q + j] for j in range(q))
                    if 2 * total != cut(p, k):
                        raise CheckError("MID-HALF fails at small q")
    check(n == PINS["E_small"], "E small pin")
    # rational (non 0/1) span vectors: a g1-periodic plus a g2-periodic vector
    n = 0
    state = 12345
    for q in (6, 8, 10, 12):
        for rho in range(q):
            for k in (q + 1, 2 * q + 1):
                if math.gcd(q, k) == q:
                    continue
                g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)

                def nxt():
                    nonlocal state
                    state = (1103515245 * state + 12345) % (1 << 31)
                    return state % 5 - 2

                a = [nxt() for _ in range(g1)]
                b = [nxt() for _ in range(g2)]
                p = tuple(a[i % g1] + b[i % g2] for i in range(q))
                n += 1
                val = block_sum(q, rho, k, p)
                if 2 * val != cut(p, k):
                    raise CheckError("MID-HALF fails on a rational span vector")
    check(n == PINS["E_rational"], "E rational pin")


def block_F():
    cases = 0
    nonzero = 0
    digest = 0
    for q in range(2, 11):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
                F = difference_symbol(q, rho, k)
                R = sym_poly(F)
                cases += 1
                if any(R):
                    nonzero += 1
                for g in (g1, g2):
                    Qp = poly_div_exact(R, g)
                    if Qp is None:
                        raise CheckError("symbol not divisible: %r" % ((q, rho, k, g),))
                    digest = (digest * 31 + sum(abs(c.numerator) for c in Qp)) % 1000003
    check(cases == PINS["F_cases"], "F cases pin")
    check(nonzero == PINS["F_nonzero"], "F nonzero pin")
    check(digest == PINS["F_digest"], "F digest pin")


def block_G():
    q = 12
    census = []
    maxlags = []
    primitive_nonzero = 0
    for rho, k in ((2, 30), (2, 32), (10, 28), (10, 30)):
        g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
        G = limit_G(q, rho, k)
        sw = span_words(q, g1, g2)
        prim = [p for p in sw if minperiod(p) == q]
        census.append((rho, k, len(sw), len(prim)))
        worst = -1
        for p in prim:
            _, E = defect(q, rho, k, p, G)
            M = [E[k - q + j] for j in range(q)]
            first = next(j for j in range(q) if M[j] != 0)
            worst = max(worst, first)
            if any(M[j] for j in range(q)):
                primitive_nonzero += 1
        maxlags.append(worst)
    check(tuple(census) == PINS["G_census"], "G census pin")
    check(tuple(maxlags) == PINS["G_maxlag"], "G maxlag pin")
    check(primitive_nonzero == PINS["G_primitive_nonzero"], "G primitive pin")

    # the refuted routes of the note, with exact witnesses
    q, rho, k = 12, 2, 30
    g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
    G = limit_G(q, rho, k)
    kernel = span_kernel(q, g1, g2)
    p = tuple(1 if c in (3, 4, 7, 10, 11) else 0 for c in range(q))
    check(span_member(kernel, p), "witness not in span")
    _, E = defect(q, rho, k, p, G)
    M = [E[k - q + j] for j in range(q)]
    blocks = [sum(M[t * g2:(t + 1) * g2]) for t in range(q // g2)]
    check(tuple(blocks) == PINS["G_blocks"], "block-equality witness pin")
    check(len(set(blocks)) > 1, "block equality is not refuted by the witness")
    first_diff = next((M[j + g2] - M[j] for j in range(q - g2) if M[j + g2] != M[j]), 0)
    check(first_diff == PINS["G_diff"], "g2-periodicity witness pin")
    zeta = sum(M[j] * (1 if j % 4 == 0 else -1 if j % 4 == 2 else 0) for j in range(q))
    check(zeta == PINS["G_twist"], "twisted-sum witness pin")


def block_H():
    """Window cover counts of the pinned sample (frontperiod Sec. 2.4)."""
    def s0(q, rho, k):
        return k + ((rho - k) % q)

    tot = c0 = c1 = cs = 0
    for q in range(2, 25):
        for rho in range(q):
            G = rho + 6 * q
            L = G
            for k in range(2 * q + 1, G):
                if not (2 * k > G - 2 * q + 1 and 2 * k < G + 2 * q - 1):
                    continue
                if k % q == 0 or k > L - q - 1:
                    continue
                tot += 1
                if 2 * k <= G - q:
                    c0 += 1
                if 2 * k <= G - q + 1:
                    c1 += 1
                if s0(q, rho, k) <= G - q - k:
                    cs += 1
    check((tot, c0, c1, cs) == PINS["H"], "H cover pin")


def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q


# ------------------------------------------------------------------ mutations

def detected_blocksum_drop():
    """The wrong BLOCK-SUM formula that drops the h*Pd term."""
    for q in range(2, 6):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 1):
                G = limit_G(q, rho, k)
                for p in words(q):
                    _, E = defect(q, rho, k, p, G)
                    if block_sum(q, rho, k, p, "blocksum_drop") != sum(E[k - q + j] for j in range(q)):
                        return True
    return False


def detected_cut_half():
    """The wrong claim sum_j M_j = cut_k (instead of cut_k/2)."""
    for rho, k in ((2, 30), (2, 32), (10, 28), (10, 30)):
        q = 12
        g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
        G = limit_G(q, rho, k)
        for p in span_words(q, g1, g2):
            _, E = defect(q, rho, k, p, G)
            if sum(E[k - q + j] for j in range(q)) != cut(p, k):
                return True
    return False


def detected_swap_loci():
    """The wrong assignment of the two lemmas to the other locus."""
    q, rho, k = 12, 2, 30
    g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
    if g1 == g2:
        return False
    # wrong claim: Q = cut/2 on V_g1 and Q = 0 on V_g2
    for base in itertools.product((0, 1), repeat=g1):
        p = tuple(base[i % g1] for i in range(q))
        if block_sum(q, rho, k, p) != Fraction(cut(p, k), 2):
            return True
    for base in itertools.product((0, 1), repeat=g2):
        p = tuple(base[i % g2] for i in range(q))
        if block_sum(q, rho, k, p) != 0:
            return True
    return False


def detected_gf2():
    """The F_2 union test, which accepts the non-member 0000011111 at (10,2,5)."""
    q, g1, g2 = 10, 2, 5
    p = tuple(int(c < 5) for c in range(q))
    kernel = span_kernel(q, g1, g2)
    if span_member(kernel, p):
        return False
    basis = []
    for g in (g1, g2):
        for i in range(g):
            basis.append([1 if j % g == i else 0 for j in range(q)])
    rows = [list(b) for b in basis]
    target = list(p)
    piv = 0
    for col in range(q):
        sel = next((r for r in range(piv, len(rows)) if rows[r][col]), None)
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
    gf2_accepts = all(t == 0 for t in target)
    return gf2_accepts  # detected: the wrong test accepts a non-member


def detected_lag_off_by_one():
    """The wrong lag pin g_2-1 instead of the computed g_2-2 maximum."""
    q = 12
    maxlags = []
    for rho, k in ((2, 30), (2, 32), (10, 28), (10, 30)):
        g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
        G = limit_G(q, rho, k)
        worst = -1
        for p in span_words(q, g1, g2):
            if minperiod(p) != q:
                continue
            _, E = defect(q, rho, k, p, G)
            M = [E[k - q + j] for j in range(q)]
            worst = max(worst, next(j for j in range(q) if M[j] != 0))
        maxlags.append(worst)
    return tuple(maxlags) != tuple(g - 1 for g in (4, 6, 6, 4))


def detected_tail_g1():
    """The wrong tail period g_1 instead of g_2 at (q,rho,k) = (12,2,30)."""
    q, rho, k = 12, 2, 30
    g1, g2 = math.gcd(q, k), math.gcd(q, k - rho)
    G = limit_G(q, rho, k)
    kernel = span_kernel(q, g1, g2)
    p = tuple(1 if c in (3, 4, 7, 10, 11) else 0 for c in range(q))
    check(span_member(kernel, p), "witness not in span")
    _, E = defect(q, rho, k, p, G)
    T = [E[s] for s in range(k, k + q)]
    return any(T[s + g1] != T[s] for s in range(q - g1))


def run_mutations():
    muts = [detected_blocksum_drop, detected_cut_half, detected_swap_loci,
            detected_gf2, detected_lag_off_by_one, detected_tail_g1]
    caught = 0
    for fun in muts:
        if fun():
            caught += 1
            CHECKS[0] += 1
    return caught, len(muts)


# ----------------------------------------------------------------------- main

def main(argv):
    mutate = "--mutate" in argv
    start = __import__("time").time()
    if mutate:
        caught, total = run_mutations()
        check(caught == total, "not every mutation was caught")
        print("mutations caught %d/%d" % (caught, total))
        return 0
    else:
        block_A()
        block_B()
        block_C()
        block_D()
        block_E()
        block_F()
        block_G()
        block_H()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print("OK %d checks in %.1f s, peak %.1f MB" % (CHECKS[0], __import__("time").time() - start, peak))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as error:
        print("FAILED: %s" % error)
        sys.exit(1)
