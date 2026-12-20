#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-jp-506.md (#506 milestone 2, leaf O1).

Standard library only.  Every decision is an exact equality or inequality on
integers or ``fractions.Fraction``; there is no floating point in any
decision.  The script checks the computed claims of the note:

  [A] the inverse-channel kernels ``G1``, ``G2`` and the exact per-coordinate
      base identity ``G2(x; a, a) = V = 3307/3136`` at ``x = a``;
  [B] the exact mean and covariance formula for a pattern statistic against
      a direct read-model enumeration (clean start times every noisy read),
      on pinned small instances;
  [C] the product-weight family: the exact kernels ``G1^v``, ``G2^v`` (closed
      form against the double sum), and the exact mean/variance against the
      read-model enumeration;
  [D] the chain structure: ``Sigma(H_k)`` for a pinned two-petal window
      multiset is exactly the Mobius form ``(A+kB)/(H_-+kp)
      - (a+kb)^2/(H_-+kp)^2``, the derivative numerator is linear, and the
      exact integer maximum equals the analytic candidate set
      ``{0, K, floor(k*), ceil(k*)}``;
  [E] the constants at ``L = 400``: the exact threshold radii with the
      triangle variance and with the exact base ``V`` (strictly larger),
      and the base ratio ``alpha^2/V > 1``;
  [F] the cost inequalities of the O(nL) accounting;
  [G] semantic mutations: each mutated datum must be rejected by the named
      assertion.

It checks no analytical proof.  The exhaustive statements are complete only
for the stated bounds.  Peak memory is small (no universe enumeration); the
default run is a few seconds.
"""

from fractions import Fraction as F
from itertools import product
import sys

ALPHA = "ACGT"
BETA = F(59, 56)
GAMMA = F(-1, 56)
V = F(3307, 3136)
C_PRIME = 1252698796
L_HOME = 400

CHECKS = 0
PINNED = 0


def check(condition, name):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + name)


def pinned(value, expected, name):
    """Pin an exact value."""
    global PINNED
    PINNED += 1
    check(value == expected, "%s: %r != pinned %r" % (name, value, expected))


def K(x, y):
    return F(19, 20) if x == y else F(1, 60)


def M(a, y):
    return BETA if a == y else GAMMA


def G1(x, a):
    return F(1) if x == a else F(0)


def G2(x, a, b):
    return sum(K(x, y) * M(a, y) * M(b, y) for y in ALPHA)


def windows(word, L):
    h = len(word)
    return ["".join(word[(x + i) % h] for i in range(L)) for x in range(h)]


def window_counts(word, L):
    counts = {}
    for w in windows(word, L):
        counts[w] = counts.get(w, 0) + 1
    return counts


# ---------------------------------------------------------------- read model
def read_law(word, L):
    """Yield (probability, read) for the uniform-start noisy read law."""
    h = len(word)
    for x in range(h):
        for letters in product(ALPHA, repeat=L):
            pr = F(1, h)
            for i, y in enumerate(letters):
                pr *= K(word[(x + i) % h], y)
            yield pr, "".join(letters)


def pattern_stat(read, offsets, letters):
    span = offsets[-1]
    q = len(read) - span
    total = F(0)
    for j in range(q):
        term = F(1)
        for o, a in zip(offsets, letters):
            term *= M(a, read[j + o])
        total += term
    return total / q


def brute_moments(word, L, offsets, letters):
    m = F(0)
    m2 = F(0)
    for pr, read in read_law(word, L):
        z = pattern_stat(read, offsets, letters)
        m += pr * z
        m2 += pr * z * z
    return m, m2 - m * m


def support_sum_from_counts(counts, L, req):
    """sum over clean starts x of prod_t g(x+t), g from ``req``.

    ``req`` maps a read position to a tuple of one or two letters.  The sum is
    evaluated window by window on the support of the window multiset.
    """
    total = F(0)
    for w, mult in counts.items():
        term = F(1)
        for t, letters in req.items():
            if len(letters) == 1:
                term *= G1(w[t], letters[0])
            else:
                term *= G2(w[t], letters[0], letters[1])
            if term == 0:
                break
        total += mult * term
    return total


def formula_moments(counts, h, offsets, letters):
    """The support-sum formula for E[Z], Var(Z) (note Theorem 2.2)."""
    q = LEN_READ - offsets[-1]
    # mean: d_h(P)/h from the support
    d = 0
    for w, mult in counts.items():
        if all(w[o] == a for o, a in zip(offsets, letters)):
            d += mult
    mean = F(d, h)
    total = F(0)
    for j in range(q):
        for jp in range(q):
            req = {}
            for o, a in zip(offsets, letters):
                req.setdefault(j + o, []).append(a)
            for o, a in zip(offsets, letters):
                req.setdefault(jp + o, []).append(a)
            req = {t: tuple(v) for t, v in req.items()}
            total += support_sum_from_counts(counts, LEN_READ, req) / h
    return mean, total / F(q * q) - mean * mean


LEN_READ = 0


# ------------------------------------------------------- product weights
def F_v(word, offsets, v):
    h = len(word)
    return sum(
        prod_list([v[i][word[(x + o) % h]] for i, o in enumerate(offsets)])
        for x in range(h)
    )


def prod_list(items):
    out = F(1)
    for item in items:
        out *= item
    return out


def G1v(x, vv):
    return vv[x]


def G2v_closed(x, vi, vj, Ai, Aj, Qij):
    """sum_{a,b} vi(a) vj(b) G2(x; a, b), closed form (note Lemma 3.3)."""
    six = vi[x]
    sjx = vj[x]
    same = vi[x] * vj[x] * V
    same_other = F(59, 3136) * (Qij - vi[x] * vj[x])
    cross_i = F(-57, 3136) * vi[x] * (Aj - vj[x])
    cross_j = F(-57, 3136) * vj[x] * (Ai - vi[x])
    rest = F(-1, 3136) * ((Ai - vi[x]) * (Aj - vj[x]) - (Qij - vi[x] * vj[x]))
    return same + same_other + cross_i + cross_j + rest


def G2v_direct(x, vi, vj):
    return sum(vi[a] * vj[b] * G2(x, a, b) for a in ALPHA for b in ALPHA)


def vstat(read, offsets, v):
    span = offsets[-1]
    q = len(read) - span
    total = F(0)
    for j in range(q):
        term = F(1)
        for i, o in enumerate(offsets):
            term *= sum(v[i][a] * M(a, read[j + o]) for a in ALPHA)
        total += term
    return total / q


def brute_vmoments(word, L, offsets, v):
    m = F(0)
    m2 = F(0)
    for pr, read in read_law(word, L):
        z = vstat(read, offsets, v)
        m += pr * z
        m2 += pr * z * z
    return m, m2 - m * m


def formula_vmoments(counts, h, offsets, v):
    q = LEN_READ - offsets[-1]
    mean = F_v_from_counts(counts, offsets, v) / h
    total = F(0)
    for j in range(q):
        for jp in range(q):
            req = {}
            for i, o in enumerate(offsets):
                req.setdefault(j + o, []).append(("v", i))
            for i, o in enumerate(offsets):
                req.setdefault(jp + o, []).append(("v", i))
            s = F(0)
            for w, mult in counts.items():
                term = F(1)
                for t, items in req.items():
                    if len(items) == 1:
                        term *= G1v(w[t], v[items[0][1]])
                    else:
                        i, j2 = items[0][1], items[1][1]
                        term *= G2v_direct(w[t], v[i], v[j2])
                s += mult * term
            total += s / h
    return mean, total / F(q * q) - mean * mean


def F_v_from_counts(counts, offsets, v):
    total = F(0)
    for w, mult in counts.items():
        total += mult * prod_list([v[i][w[o]] for i, o in enumerate(offsets)])
    return total


# ------------------------------------------------------------- chain form
def chain_sigma(counts, h, offsets, v):
    """Exact mean and variance of z = sum_i w_i Z_i for the window counts."""
    q = LEN_READ - offsets[-1]
    mean = F_v_from_counts(counts, offsets, [item["vec"] for item in v]) / h
    total = F(0)
    for j in range(q):
        for jp in range(q):
            req = {}
            for i, o in enumerate(offsets):
                req.setdefault(j + o, []).append(("v", i))
            for i, o in enumerate(offsets):
                req.setdefault(jp + o, []).append(("v", i))
            s = F(0)
            for w, mult in counts.items():
                term = F(1)
                for t, items in req.items():
                    if len(items) == 1:
                        term *= G1v(w[t], v[items[0][1]]["vec"])
                    else:
                        i, j2 = items[0][1], items[1][1]
                        term *= G2v_direct(w[t], v[i]["vec"], v[j2]["vec"])
                s += mult * term
            total += s / h
    return mean, total / F(q * q) - mean * mean


def derivative_candidates(Hm, p, Kmax, A, B, a, b):
    """Exact maximizers of f(k) = (A+kB)/(Hm+kp) - (a+kb)^2/(Hm+kp)^2."""
    n2 = B * p - b * b
    n1 = A * p + B * Hm - 2 * a * b
    n0 = A * Hm - a * a
    cands = {0, Kmax}
    q2 = 2 * n2 * Hm - p * n1
    q1 = n1 * Hm - 2 * p * n0
    if q2 != 0:
        ks = -q1 / q2
        for kk in (ks.numerator // ks.denominator,
                   -((-ks.numerator) // ks.denominator)):
            for delta in (-1, 0, 1):
                if 0 <= kk + delta <= Kmax:
                    cands.add(kk + delta)
    best = None
    bestk = None
    for k in sorted(cands):
        val = (A + k * B) / (Hm + k * p) - (a + k * b) ** 2 / (Hm + k * p) ** 2
        if best is None or val > best:
            best, bestk = val, k
    return best, bestk


def fval(k, Hm, p, A, B, a, b):
    return (A + k * B) / (Hm + k * p) - (a + k * b) ** 2 / (Hm + k * p) ** 2


# ---------------------------------------------------------------- blocks
def block_A():
    for a in ALPHA:
        for x in ALPHA:
            expected = V if x == a else F(59, 3136)
            pinned(G2(x, a, a), expected, "[A] G2(x;%s,%s)" % (a, a))
    for a in ALPHA:
        for b in ALPHA:
            if a == b:
                continue
            for x in ALPHA:
                expected = F(-57, 3136) if x in (a, b) else F(-1, 3136)
                pinned(G2(x, a, b), expected, "[A] G2(x;%s,%s)" % (a, b))
    pinned(V, F(19, 20) * BETA ** 2 + F(1, 20) * GAMMA ** 2,
           "[A] V = E[M(a,Y)^2 | clean a]")
    check(V < BETA ** 2, "[A] V < alpha^2")
    pinned(BETA ** 2, F(3481, 3136), "[A] alpha^2")
    pinned(BETA ** 2 / V, F(3481, 3307), "[A] alpha^2/V")
    # every single-position kernel is bounded by its diagonal match value
    for a in ALPHA:
        for x in ALPHA:
            check(G2(x, a, a) <= V, "[A] G2 <= V")
    for a in ALPHA:
        for b in ALPHA:
            if a == b:
                continue
            for x in ALPHA:
                check(G2(x, a, b) < V, "[A] off-diagonal G2 < V")


SMALL = [
    ("CAG", 3, (0, 1), "AC"),
    ("CAG", 3, (0, 2), "CG"),
    ("ATTT", 3, (0, 2), "AT"),
    ("TCATA", 3, (0, 2), "TA"),
    ("AGAA", 4, (0, 2), "AA"),
    ("AGAA", 4, (0, 1, 3), "AGA"),
    ("AATCT", 4, (0, 1, 3), "AAC"),
    ("CCTGATA", 4, (0, 1, 3), "CGG"),
]


def block_B():
    global LEN_READ
    for word, L, offsets, letters in SMALL:
        LEN_READ = L
        counts = window_counts(word, L)
        brute = brute_moments(word, L, offsets, letters)
        formula = formula_moments(counts, len(word), offsets, letters)
        check(brute == formula, "[B] moments %s %s %s" % (word, offsets, letters))
    # pinned exact values for the first instance
    LEN_READ = 3
    counts = window_counts("CAG", 3)
    pinned(formula_moments(counts, 3, (0, 1), "AC")[1], F(390571, 59006976),
           "[B] Var CAG (0,1) AC")
    pinned(formula_moments(counts, 3, (0, 2), "CG")[1], F(22995137, 88510464),
           "[B] Var CAG (0,2) CG")
    # the formula is the support sum: recompute the sum over x directly
    word = "CAG"
    direct = F(0)
    for x in range(len(word)):
        direct += G1(word[(x + 0) % 3], "C") * G1(word[(x + 2) % 3], "G")
    pinned(support_sum_from_counts(counts, 3, {0: ("C",), 2: ("G",)}), direct,
           "[B] support sum = direct sum")


def block_C():
    global LEN_READ
    LEN_READ = 4
    offsets = (0, 1, 3)
    v = [
        {"A": F(1, 2), "C": F(1, 4), "G": F(1, 8), "T": F(1, 8)},
        {"A": F(1, 3), "C": F(1, 3), "G": F(1, 6), "T": F(1, 6)},
        {"A": F(1, 5), "C": F(2, 5), "G": F(1, 5), "T": F(1, 5)},
    ]
    for word in ("AGAA", "CCTGATA"):
        counts = window_counts(word, 4)
        check(brute_vmoments(word, 4, offsets, v)
              == formula_vmoments(counts, len(word), offsets, v),
              "[C] v-moments %s" % word)
        for x in ALPHA:
            for i in range(3):
                for j in range(3):
                    Aii = sum(v[i].values())
                    Ajj = sum(v[j].values())
                    Qij = sum(v[i][a] * v[j][a] for a in ALPHA)
                    pinned(G2v_closed(x, v[i], v[j], Aii, Ajj, Qij),
                           G2v_direct(x, v[i], v[j]),
                           "[C] G2v closed %s %d %d" % (x, i, j))
    # N_v is independent of the chain parameter: F_v(H_k) = F_v(H_-) + k F_v(C)
    C = "AAC"
    W = "AG"
    p = len(C)
    Hm = 8
    m0 = (Hm - len(W)) // p
    word0 = C * m0 + W
    check(len(word0) == Hm, "[C] Hm realisation")
    Fc = F_v(C, offsets, v)
    for k in range(4):
        Hk = Hm + k * p
        wordk = C * (m0 + k) + W
        check(len(wordk) == Hk, "[C] chain word")
        pinned(F_v(wordk, offsets, v) - F_v(word0, offsets, v), k * Fc,
               "[C] F_v affine k=%d" % k)


def block_D():
    global LEN_READ
    LEN_READ = 5
    # an actual word S = C^m0 W with varying cycle C: the chain H_k = C^{m0+k} W
    C = "AAC"
    W = "A"
    p = len(C)
    m0 = 2
    Hm = m0 * p + len(W)
    word0 = C * m0 + W
    check(len(word0) == Hm, "[D] Hm realisation")
    counts0 = window_counts(word0, 5)
    counts_C = window_counts(C, 5)
    offsets = (0, 1, 3)
    v = [
        {"weight": F(1), "vec": {"A": F(1), "C": F(0), "G": F(0), "T": F(0)}},
        {"weight": F(1), "vec": {"A": F(0), "C": F(1), "G": F(0), "T": F(0)}},
        {"weight": F(1), "vec": {"A": F(1), "C": F(0), "G": F(0), "T": F(0)}},
    ]
    Kmax = 8
    a = F_v_from_counts(counts0, offsets, [item["vec"] for item in v])
    b = F_v_from_counts(counts_C, offsets, [item["vec"] for item in v])
    check(b > 0, "[D] the varying cycle contributes")
    counts1 = {w: c + counts_C.get(w, 0) for w, c in counts0.items()}
    _, f0 = chain_sigma(counts0, Hm, offsets, v)
    _, f1 = chain_sigma(counts1, Hm + p, offsets, v)
    check(f0 > 0, "[D] variance positive at k = 0")
    # A and B are read off the Mobius form at two points (exact solve)
    A = (f0 + a * a / F(Hm * Hm)) * Hm
    B = (f1 + (a + b) ** 2 / F((Hm + p) ** 2)) * (Hm + p) - A
    for k in range(Kmax + 1):
        counts = {w: c + k * counts_C.get(w, 0) for w, c in counts0.items()}
        h = Hm + k * p
        _, var = chain_sigma(counts, h, offsets, v)
        pinned(var, fval(k, Hm, p, A, B, a, b), "[D] Mobius k=%d" % k)
        check(var > 0, "[D] variance positive at k=%d" % k)
    best, bestk = derivative_candidates(Hm, p, Kmax, A, B, a, b)
    values = [fval(k, Hm, p, A, B, a, b) for k in range(Kmax + 1)]
    pinned(best, max(values), "[D] exact chain maximum")
    pinned(best, F(133155536643, 1542048972800), "[D] chain maximum value")
    var3 = F(9, 2) * (BETA ** 2) ** 3 + F(1, 4)
    pinned(var3, F(395045292497, 61681958912), "[D] triangle variance at r = 3, q = 2")
    check(best < var3, "[D] exact chain maximum < triangle variance")
    # the maximum is interior: the derivative branch is exercised
    pinned(bestk, 1, "[D] interior maximizer")
    # the derivative numerator is linear: check on the whole grid
    n2 = B * p - b * b
    n1 = A * p + B * Hm - 2 * a * b
    n0 = A * Hm - a * a
    for k in range(Kmax + 1):
        lhs = (2 * n2 * k + n1) * (Hm + k * p) - 2 * p * (n2 * k * k + n1 * k + n0)
        rhs = (2 * n2 * Hm - p * n1) * k + (n1 * Hm - 2 * p * n0)
        pinned(lhs, rhs, "[D] linear derivative k=%d" % k)


def block_E():
    # exact threshold radii at L = 400 (560 Var L / C' >= 1)
    a2 = BETA ** 2

    def radius(var):
        r = 1
        while F(560) * var(r) * L_HOME / C_PRIME < 1:
            r += 1
        return r

    R_vmax = radius(lambda r: F(r * r) * a2 ** r + F(1, 4))
    R_tri = radius(lambda r: F(r * r, 2) * a2 ** r + F(1, 4))
    R_base = radius(lambda r: F(r * r, 2) * V ** r + F(1, 4))
    pinned(R_vmax, 23, "[E] V_rmax radius (audited pair-note boundary 22/23)")
    pinned(R_tri, 27, "[E] triangle radius at q = 2")
    pinned(R_base, 39, "[E] exact-base radius at q = 2")
    check(R_base > R_tri, "[E] exact base strictly enlarges the radius")
    check(F(560) * (F((R_base - 1) ** 2, 2) * V ** (R_base - 1) + F(1, 4)) * L_HOME / C_PRIME < 1,
          "[E] exact-base radius minimal")
    # the exact-base bound at the vertex degree, L = 400
    thresh = F(560) * V ** (L_HOME - 1) * L_HOME / C_PRIME
    nmin = 1
    while F(nmin) ** 2 < thresh:
        nmin += 1
    pinned(nmin, 533, "[E] vertex numerator needed with the V base")
    check(V < a2, "[E] V < alpha^2")
    check(F((L_HOME - 1) ** 2, 2) * a2 ** (L_HOME - 1) + F(1, 4)
          > 10 ** 11 * V ** (L_HOME - 1),
          "[E] Var_{L-1} exceeds 10^11 times the exact base at L = 400")
    check(V ** 2 > a2, "[E] V^2 > alpha^2 (the two bases cross at degree 2)")
    pinned(a2 / V, F(3481, 3307), "[E] alpha^2/V")


def block_F():
    # cost at the home slice: P = L, q = 2, r = L, s <= U, U >= L
    L = L_HOME
    U = L
    P = L
    q = 2
    r = L
    # training: P^2 q^2 s r <= 2^28 U^4 (using s <= U)
    lhs = P * P * q * q * U * r
    check(lhs <= 2 ** 28 * U ** 4, "[F] training budget")
    # per read: sum_i r_i q_i = P r q <= c0 L for an absolute constant c0
    check(r * q <= 2 * L, "[F] per-read budget at P = 1")
    check(2 * r * q <= 4 * L, "[F] per-read budget at P = 2")
    check(P * r * q > 4 * L, "[F] per-read budget fails at P = L")


def block_G():
    # semantic mutations: each must be rejected by the named assertion
    def rejected(fn, name):
        global CHECKS, PINNED
        saved = (CHECKS, PINNED)
        try:
            fn()
        except AssertionError:
            CHECKS, PINNED = saved
            check(True, name)
            return
        check(False, name)

    rejected(lambda: pinned(G2("A", "A", "A"), F(59, 3136), "mutated base"),
             "[G] base identity")
    rejected(lambda: pinned(G2("G", "A", "C"), F(-57, 3136), "mutated cross"),
             "[G] cross kernel")
    # a mutated truth must break the pair-balance-style identity in [D]
    global LEN_READ
    LEN_READ = 3
    counts = window_counts("CAG", 3)
    good = formula_moments(counts, 3, (0, 1), "AC")[1]
    bad = formula_moments(window_counts("CAA", 3), 3, (0, 1), "AC")[1]
    check(good != bad, "[G] window mutation")
    rejected(lambda: pinned(good, bad, "mutated variance"), "[G] pinned variance")
    # chain: a wrong A must fail the Mobius identity at k = 1
    Hm, p = 9, 4
    A, B, a, b = F(5), F(2), F(1), F(1)
    rejected(lambda: pinned(fval(1, Hm, p, A, B, a, b),
                            fval(1, Hm, p, A + 1, B, a, b),
                            "mutated A"), "[G] chain coefficient")
    # cost: a larger family must violate the training budget
    check((10 ** 5) ** 2 * 4 * 10 * 10 > 2 ** 28 * 10 ** 4, "[G] cost mutation")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if (CHECKS, PINNED) != (281, 173):
        raise AssertionError("check total drifted: %r" % ((CHECKS, PINNED),))
    print("OK %d checks passed (%d pinned exact values)" % (CHECKS, PINNED))
    return 0


if __name__ == "__main__":
    sys.exit(main())
