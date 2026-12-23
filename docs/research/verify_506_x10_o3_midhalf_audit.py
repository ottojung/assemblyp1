#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-midhalf-506.md (#506 milestone 2, eps=1/20).

Written from scratch for the independent audit ``o3midhalfaudit-20261223``.
It shares no code with ``verify_506_x10_o3_midhalf.py``: the circular ``#11``
engine here is a rotation-plus-popcount one for 0/1 words (and a sparse
product histogram for general integer vectors), the block-sum formula is
transcribed independently from the audited Corollary BLOCK-SUM, and the
union span is decided by exact rational elimination written here.

Standard library only, exact integers and ``Fraction``, no randomness (a
fixed linear congruential scan), no floating point in any decision.  Every
pinned value is compared with ``PINS``; a failure raises ``AuditError`` and
``main`` returns nonzero.

  AU1  the two pair-count engines against a direct double loop;
  AU2  the BLOCK-SUM formula against the definitional middle block;
  AU3  Lemma HALF-G1 (Q = 0 on V_g1) and HALF-G2 (Q = cut_k/2 on V_g2),
       including rational (non 0/1) vectors;
  AU4  Theorem MID-HALF on the union span: exhaustively q <= 7, the four
       pinned q = 12 pairs, and rational span vectors;
  AU5  the algebraic core: Q and F = Q - cut_k/2 have circulant matrices
       and the symmetrized symbol of F is divisible by x^g1-1, x^g2-1;
  AU6  the q = 12 census, primitivity, lag maximum and nonvanishing;
  AU7  the refuted sharpening routes at the pinned witness;
  AU8  the pinned-sample middle-window cover counts;
  AU9  Lemma SPAN-STRUCT (h g1-periodic, f g2-periodic) on span words and
       the Delta-periodicity counts;
  AU10 non-vacuity: cut_k != 0 at primitive union words, the merged
       counterexample, rho = 0, and a span word outside both loci.
"""

import math
import resource
import sys
import time
from fractions import Fraction

CHECKS = [0]

PINS = {
    "AU1_words": 1050,
    "AU2_cases": 2069,
    "AU3_cases": 19262,
    "AU4_exhaustive": 3404,
    "AU4_q12": 400,
    "AU4_rational": 216,
    "AU5_cases": 328,
    "AU5_nonzero": 205,
    "AU6_census": ((2, 30, 100, 24), (2, 32, 100, 24), (10, 28, 100, 24), (10, 30, 100, 24)),
    "AU6_maxlag": (2, 4, 4, 2),
    "AU6_primitive_nonzero": 96,
    "AU7_blocks": (2, 1, 0),
    "AU7_diff": -2,
    "AU7_twist": -15,
    "AU8": (8803, 2300, 2432, 1078),
    "AU9_delta_g1": 64,
    "AU9_delta_g2": 16,
    "AU10_merged": (-1, 3),
}


class AuditError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise AuditError(msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- engines

def n11_loop(X):
    """Circular #11 counts by a direct double loop (definitional)."""
    n = len(X)
    out = [0] * n
    for i in range(n):
        if X[i] == 0:
            continue
        for j in range(n):
            if X[j] == 0:
                continue
            out[(j - i) % n] += X[i] * X[j]
    return out


def n11_binary(X):
    """Circular #11 counts for 0/1 words by rotation and popcount."""
    n = len(X)
    mask = 0
    for i, x in enumerate(X):
        if x:
            mask |= 1 << i
    full = (1 << n) - 1
    out = [0] * n
    for s in range(n):
        rot = mask if s == 0 else ((mask >> s) | (mask << (n - s))) & full
        out[s] = (mask & rot).bit_count()
    return out


def n11(X):
    if all(x == 0 or x == 1 for x in X):
        return n11_binary(X)
    return n11_loop(X)


def limit_G(q, rho, k):
    G = rho % q
    while G < 2 * k + 2 * q:
        G += q
    return G


def defect(q, rho, k, p, G):
    """Definitional E_s on the 2m circle at the d = q limit instance."""
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    cs = n11(S)
    ct = n11(T)
    n = 2 * m
    D = [cs[s] - ct[s] for s in range(n)]
    return [D[(s + q) % n] - D[s] for s in range(n)]


def middle(q, rho, k, p, G):
    E = defect(q, rho, k, p, G)
    return sum(E[k - q + j] for j in range(q))


def block_formula(q, rho, k, p):
    """The audited Corollary BLOCK-SUM right-hand side, transcribed here."""
    f = [p[(c + k) % q] - p[c] for c in range(q)]
    h = [p[(c + k - rho) % q] - p[c] for c in range(q)]
    dl = [p[(c + rho) % q] - p[c] for c in range(q)]
    Pf = 0
    H = 0
    Pd = 0
    tot = 0
    for u in range(q):
        # Pf_{u+1}, H_u, Pd_u are the partial sums up to u / below u
        Pf += f[(rho - k + u) % q]
        tot += dl[u] * (Pf - H)
        tot += h[(rho - k + u) % q] * Pd
        H += h[(rho + u) % q]
        Pd += dl[u]
    return tot


def cut(p, t):
    q = len(p)
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))


def is_periodic(X, g):
    return all(X[i] == X[i % g] for i in range(len(X)))


def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and is_periodic(p, d):
            return d
    return q


# ------------------------------------------------------- span membership

def left_kernel(q, g1, g2):
    """Basis of {y : y . (V_g1 + V_g2) = 0} by exact rational elimination.

    The rows are the spanning vectors of V_g1 + V_g2; the kernel of that
    matrix is the orthogonal complement, so p is in the span iff y . p = 0
    for every returned y.
    """
    rows = []
    for g in (g1, g2):
        for i in range(g):
            rows.append([Fraction(1 if j % g == i else 0) for j in range(q)])
    n = len(rows)
    m = q
    piv = 0
    piv_cols = []
    for col in range(m):
        sel = None
        for r in range(piv, n):
            if rows[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        rows[piv], rows[sel] = rows[sel], rows[piv]
        lead = rows[piv][col]
        rows[piv] = [x / lead for x in rows[piv]]
        for r in range(n):
            if r != piv and rows[r][col] != 0:
                c = rows[r][col]
                rows[r] = [a - c * b for a, b in zip(rows[r], rows[piv])]
        piv_cols.append(col)
        piv += 1
    kernel = []
    for fc in range(m):
        if fc in piv_cols:
            continue
        y = [Fraction(0)] * m
        y[fc] = 1
        for r, pc in enumerate(piv_cols):
            y[pc] = -rows[r][fc]
        den = 1
        for val in y:
            den = den * val.denominator // math.gcd(den, val.denominator)
        kernel.append([int(val * den) for val in y])
    return kernel


def span_member(kernel, p):
    return all(sum(y[c] * p[c] for c in range(len(p))) == 0 for y in kernel)


def span_words(q, g1, g2):
    kernel = left_kernel(q, g1, g2)
    return [p for p in words(q) if span_member(kernel, p)]


def words(q):
    for n in range(1 << q):
        yield tuple((n >> i) & 1 for i in range(q))


# ------------------------------------------------------ forms, symbols

def form_matrix(q, fn):
    """The symmetric matrix of the quadratic form fn by polarisation."""
    M = [[Fraction(0)] * q for _ in range(q)]
    for u in range(q):
        e = [0] * q
        e[u] = 1
        M[u][u] = Fraction(fn(tuple(e)))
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


def divisible_by(P, g):
    """Is the polynomial P (low to high) divisible by x^g - 1?"""
    rem = [Fraction(0)] * g
    for i, c in enumerate(P):
        rem[i % g] += c
    return all(c == 0 for c in rem)


# ------------------------------------------------------------------- AU blocks

def au1_engines():
    n = 0
    for length in range(2, 10):
        for X in words(length):
            n += 1
            Xl = list(X)
            direct = [sum(Xl[i] * Xl[(i + s) % length] for i in range(length))
                      for s in range(length)]
            check(n11_loop(Xl) == direct, "general engine differs from the double loop")
            check(n11_binary(Xl) == direct, "binary engine differs from the double loop")
    # integer (non 0/1) vectors
    state = 7
    for length in (5, 6, 7):
        for _ in range(10):
            X = []
            for _ in range(length):
                state = (69069 * state + 1) % (1 << 31)
                X.append(state % 5 - 2)
            n += 1
            direct = [sum(X[i] * X[(i + s) % length] for i in range(length))
                      for s in range(length)]
            check(n11_loop(X) == direct, "general engine differs on an integer vector")
    check(n == PINS["AU1_words"], "AU1 word pin %d" % n)


def au2_blocksum():
    n = 0
    for q in range(2, 6):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 1):
                G = limit_G(q, rho, k)
                tests = list(words(q))
                # basis sums e_u + e_v and a deterministic integer scan
                for u in range(q):
                    for v in range(u, q):
                        tests.append(tuple(1 if c in (u, v) else 0 for c in range(q)))
                state = 11
                for _ in range(6):
                    vec = []
                    for _ in range(q):
                        state = (69069 * state + 1) % (1 << 31)
                        vec.append(state % 5 - 2)
                    tests.append(tuple(vec))
                for p in tests:
                    n += 1
                    if block_formula(q, rho, k, p) != middle(q, rho, k, p, G):
                        raise AuditError("BLOCK-SUM differs at %r" % ((q, rho, k, p),))
    check(n == PINS["AU2_cases"], "AU2 case pin %d" % n)


def au3_loci():
    n = 0
    for q in range(2, 10):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                for base in words(g1):
                    p = tuple(base[i % g1] for i in range(q))
                    n += 1
                    check(block_formula(q, rho, k, p) == 0, "HALF-G1: Q != 0 on V_g1")
                    check(cut(p, k) == 0, "HALF-G1: cut != 0 on V_g1")
                for base in words(g2):
                    p = tuple(base[i % g2] for i in range(q))
                    n += 1
                    check(2 * block_formula(q, rho, k, p) == cut(p, k),
                          "HALF-G2: 2Q != cut on V_g2")
    # rational vectors on the two loci
    state = 5
    for q in (6, 8):
        for rho in range(q):
            for k in (q + 1, 2 * q + 1):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                for g, target in ((g1, "g1"), (g2, "g2")):
                    a = []
                    for _ in range(g):
                        state = (69069 * state + 1) % (1 << 31)
                        a.append(state % 5 - 2)
                    p = tuple(a[i % g] for i in range(q))
                    n += 1
                    if target == "g1":
                        check(block_formula(q, rho, k, p) == 0, "HALF-G1 rational")
                    else:
                        check(2 * block_formula(q, rho, k, p) == cut(p, k), "HALF-G2 rational")
    check(n == PINS["AU3_cases"], "AU3 case pin %d" % n)


def au4_midhalf():
    n = 0
    # exhaustive on the union span at q <= 7, definitional defect
    for q in range(2, 8):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                G = limit_G(q, rho, k)
                for p in span_words(q, g1, g2):
                    n += 1
                    if 2 * middle(q, rho, k, p, G) != cut(p, k):
                        raise AuditError("MID-HALF fails at %r" % ((q, rho, k, p),))
    check(n == PINS["AU4_exhaustive"], "AU4 exhaustive pin %d" % n)
    # the four pinned q = 12 pairs, every binary span word, definitional
    n12 = 0
    for rho, k in ((2, 30), (2, 32), (10, 28), (10, 30)):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        G = limit_G(q, rho, k)
        for p in span_words(q, g1, g2):
            n12 += 1
            if 2 * middle(q, rho, k, p, G) != cut(p, k):
                raise AuditError("MID-HALF fails at q = 12 %r" % ((rho, k, p),))
    check(n12 == PINS["AU4_q12"], "AU4 q12 pin %d" % n12)
    # rational span vectors a + b
    state = 987654321
    nr = 0
    for q in (6, 8, 10, 12):
        for rho in range(q):
            for k in (q + 1, q + 3, 2 * q + 1):
                if k > 2 * q + 1:
                    continue
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                for _ in range(2):
                    a = []
                    for _ in range(g1):
                        state = (69069 * state + 1) % (1 << 31)
                        a.append(state % 5 - 2)
                    b = []
                    for _ in range(g2):
                        state = (69069 * state + 1) % (1 << 31)
                        b.append(state % 5 - 2)
                    p = tuple(a[i % g1] + b[i % g2] for i in range(q))
                    nr += 1
                    check(2 * block_formula(q, rho, k, p) == cut(p, k),
                          "MID-HALF rational span failure")
    check(nr == PINS["AU4_rational"], "AU4 rational pin %d" % nr)


def au5_symbols():
    cases = 0
    nonzero = 0
    for q in range(2, 10):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                MQ = form_matrix(q, lambda p: block_formula(q, rho, k, p))
                check(is_circulant(MQ), "the block sum is not translation invariant")
                MC = form_matrix(q, lambda p: Fraction(cut(p, k), 2))
                check(is_circulant(MC), "cut_k/2 is not translation invariant")
                F = [MQ[0][r] - MC[0][r] for r in range(q)]
                R = sym_poly(F)
                cases += 1
                if any(R):
                    nonzero += 1
                check(divisible_by(R, g1), "symbol not divisible by x^g1-1")
                check(divisible_by(R, g2), "symbol not divisible by x^g2-1")
    check(cases == PINS["AU5_cases"], "AU5 case pin %d" % cases)
    check(nonzero == PINS["AU5_nonzero"], "AU5 nonzero pin %d" % nonzero)


def au6_census():
    q = 12
    census = []
    maxlags = []
    primitive_nonzero = 0
    for rho, k in ((2, 30), (2, 32), (10, 28), (10, 30)):
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        G = limit_G(q, rho, k)
        sw = span_words(q, g1, g2)
        prim = [p for p in sw if minperiod(p) == q]
        census.append((rho, k, len(sw), len(prim)))
        worst = -1
        for p in prim:
            E = defect(q, rho, k, p, G)
            M = [E[k - q + j] for j in range(q)]
            check(cut(p, k) != 0, "cut_k = 0 at a primitive union word")
            nz = [j for j in range(q) if M[j] != 0]
            check(bool(nz), "the middle block vanishes at a primitive union word")
            primitive_nonzero += 1
            worst = max(worst, nz[0])
        maxlags.append(worst)
    check(tuple(census) == PINS["AU6_census"], "AU6 census pin %r" % (tuple(census),))
    check(tuple(maxlags) == PINS["AU6_maxlag"], "AU6 lag pin %r" % (tuple(maxlags),))
    check(primitive_nonzero == PINS["AU6_primitive_nonzero"], "AU6 primitive pin %d" % primitive_nonzero)


def au7_routes():
    q, rho, k = 12, 2, 30
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    G = limit_G(q, rho, k)
    p = tuple(1 if c in (3, 4, 7, 10, 11) else 0 for c in range(q))
    check(span_member(left_kernel(q, g1, g2), p), "witness is not a span word")
    E = defect(q, rho, k, p, G)
    M = [E[k - q + j] for j in range(q)]
    blocks = tuple(sum(M[t * g2:(t + 1) * g2]) for t in range(q // g2))
    check(blocks == PINS["AU7_blocks"], "block-sum witness pin %r" % (blocks,))
    check(len(set(blocks)) > 1, "the aligned block sums are equal")
    diff = next(M[j + g2] - M[j] for j in range(q - g2) if M[j + g2] != M[j])
    check(diff == PINS["AU7_diff"], "g2-periodicity witness pin %r" % (diff,))
    twist = sum(M[j] * (1 if j % 4 == 0 else -1 if j % 4 == 2 else 0) for j in range(q))
    check(twist == PINS["AU7_twist"], "twisted-sum witness pin %r" % (twist,))
    S = [0]
    for x in M:
        S.append(S[-1] + x)
    check(any(S[j + 2] != S[j] for j in range(q - 1)),
          "the witness does not refute S_{j+2} = S_j")


def au8_cover():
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
    check((tot, c0, c1, cs) == PINS["AU8"], "AU8 cover pin %r" % ((tot, c0, c1, cs),))


def au9_spanstruct():
    for q in range(2, 11):
        for rho in range(q):
            for k in range(q + 1, 2 * q + 2):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                for p in span_words(q, g1, g2):
                    f = [p[(c + k) % q] - p[c] for c in range(q)]
                    h = [p[(c + k - rho) % q] - p[c] for c in range(q)]
                    check(is_periodic(h, g1), "h is not g1-periodic on the span")
                    check(is_periodic(f, g2), "f is not g2-periodic on the span")
    # Delta periodicity counts at (q, rho, k) = (12, 2, 30), as in R-O3MI-3
    q, rho, k = 12, 2, 30
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    c1 = c2 = 0
    for p in span_words(q, g1, g2):
        dl = [p[(c + rho) % q] - p[c] for c in range(q)]
        if is_periodic(dl, g1):
            c1 += 1
        if is_periodic(dl, g2):
            c2 += 1
    check(c1 == PINS["AU9_delta_g1"], "Delta g1-periodic count %d" % c1)
    check(c2 == PINS["AU9_delta_g2"], "Delta g2-periodic count %d" % c2)


def au10_nonvacuity():
    # the merged counterexample: a general word is not cut_k/2
    q, rho, k = 6, 1, 15
    p = tuple(int(c) for c in "000111")
    G = limit_G(q, rho, k)
    val = middle(q, rho, k, p, G)
    check((val, cut(p, k) // 2) == PINS["AU10_merged"], "merged counterexample pin %r" % ((val, cut(p, k) // 2),))
    check(val != cut(p, k) / 2, "the merged counterexample does not fail")
    # rho = 0: the plain block sum vanishes identically
    for q in range(2, 8):
        for k in range(q + 1, 2 * q + 1):
            for p in words(q):
                check(block_formula(q, 0, k, p) == 0, "rho = 0 block sum is not zero")
    # a span word outside both loci at (12, 2, 30)
    q, rho, k = 12, 2, 30
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    sw = span_words(q, g1, g2)
    check(any(not is_periodic(p, g1) and not is_periodic(p, g2) for p in sw),
          "the span test is vacuous (all words in a locus)")


def main():
    start = time.time()
    au1_engines()
    au2_blocksum()
    au3_loci()
    au4_midhalf()
    au5_symbols()
    au6_census()
    au7_routes()
    au8_cover()
    au9_spanstruct()
    au10_nonvacuity()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print("OK %d checks in %.1f s, peak %.1f MB" % (CHECKS[0], time.time() - start, peak))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AuditError as error:
        print("FAILED: %s" % error)
        sys.exit(1)
