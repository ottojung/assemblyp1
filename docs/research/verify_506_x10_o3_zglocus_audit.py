#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-zglocus-506.md (#506, O3).

Written from scratch for the audit in x10-o3-zglocus-506-review.md with no
code shared with the packet verifier verify_506_x10_o3_zglocus.py.  It uses
explicit list-based word construction, the definitional ordered 11-pair
counts n_11 (as cyclic dot products, never the packet's cut-based W_s
formula) and its own exact echelon elimination over the rationals.

Blocks
  A   engine: n_11 by explicit ordered pair enumeration equals the cyclic dot
      product, and 2(n_11(S,s)-n_11(T,s)) = W_s = cut_T(s)-cut_S(s);
  B   Theorem IDEAL-EQUIV, finite corroboration: on a sample of instances
      (every admissible L class, q <= 5, q <= 6 with --deep) the evaluation
      span of the E_s is exactly the ideal of functions vanishing on Z_L
      (rank = 2^q - |Z_L|), and cut_g lies in it iff Z_L is contained in
      locus(g), for every g | q;
  C   certificates at L = G: every family instance is certified with
      multiplier degree <= 2; the per-q degree table and the degree-2 shifts
      are pinned; the four pinned certificates are reproduced coefficient by
      coefficient by this audit's own elimination, re-evaluated at every
      binary p, and every single-coefficient change is detected;
  D   zero-set family: Z_G = locus(g12) at L = G, Z_L inside
      locus(g1) union locus(g2), the k <-> G-k symmetry, locus(g12) inside
      Z_L, the zero totals, the L = G totals and the primitive zeros, every
      count pinned, in both modes;
  E   rho = 0: the exact identity E'_s = -2 R(s) for 1 <= s <= q-1 at every p,
      e = 0 on Z_L, and Z_L = locus(gcd(q,k)) for every admissible L;
  F   transfer: certificate counts on the stable support, the M-IND
      equality of every E_s in the support, and the identity at G+q;
  M   semantic mutations of this audit's own checks, each of which must be
      caught (run with --mutate).

Usage: python3 verify_506_x10_o3_zglocus_audit.py [--deep] [--mutate]
Standard library only, exact integers and Fractions, no randomness.
"""

import math
import sys
from fractions import Fraction

DEEP = False
MUTATE = False
M0 = 6

# ---------------------------------------------------------------------------
# pinned counts (this audit's own pins, recomputed independently)
PINS = {
    ("A",): 2304,
    # certificates at L = G: q -> (instances, degree 0, degree 1, degree 2)
    ("C", "default", "q2"): (20, 20, 0, 0),
    ("C", "default", "q3"): (80, 80, 0, 0),
    ("C", "default", "q4"): (178, 170, 0, 8),
    ("C", "default", "q5"): (314, 314, 0, 0),
    ("C", "default", "deg0"): 584,
    ("C", "default", "deg1"): 0,
    ("C", "default", "deg2"): 8,
    ("C", "default", "total"): 592,
    ("C", "default", "deg2mins"): ((4, 2),) * 8,
    ("C", "deep", "q2"): (20, 20, 0, 0),
    ("C", "deep", "q3"): (80, 80, 0, 0),
    ("C", "deep", "q4"): (178, 170, 0, 8),
    ("C", "deep", "q5"): (314, 314, 0, 0),
    ("C", "deep", "q6"): (488, 460, 0, 28),
    ("C", "deep", "deg0"): 1044,
    ("C", "deep", "deg1"): 0,
    ("C", "deep", "deg2"): 36,
    ("C", "deep", "total"): 1080,
    # zero-set family
    ("D", "default", "B0"): 592,
    ("D", "default", "B1"): 592,
    ("D", "default", "C0"): 1324,
    ("D", "default", "C1"): 1324,
    ("D", "default", "D0"): 1324,
    ("D", "default", "D1"): 1324,
    ("D", "default", "E0"): 1324,
    ("D", "default", "E1"): 1324,
    ("D", "default", "zeros"): 2748,
    ("D", "default", "zerosLG"): 1224,
    ("D", "default", "prim"): 0,
    ("D", "default", "primLG"): 0,
    ("D", "default", "Lvals"): 55,
    ("D", "default", "inst"): 28,
    ("D", "deep", "B0"): 1080,
    ("D", "deep", "B1"): 1080,
    ("D", "deep", "C0"): 2699,
    ("D", "deep", "C1"): 2699,
    ("D", "deep", "D0"): 2699,
    ("D", "deep", "D1"): 2699,
    ("D", "deep", "E0"): 2699,
    ("D", "deep", "E1"): 2699,
    ("D", "deep", "zeros"): 6414,
    ("D", "deep", "zerosLG"): 2476,
    ("D", "deep", "prim"): 0,
    ("D", "deep", "primLG"): 0,
    ("D", "deep", "Lvals"): 87,
    ("D", "deep", "inst"): 40,
    # rho = 0 structural checks
    ("E", "default"): (200, 13840),
    ("E", "deep"): (300, 45840),
    # transfer
    ("F", "ok"): 476,
    ("F", "no_stable"): 60,
    ("F", "no_cert"): 56,
    ("F", "total"): 592,
    # mutations
    ("M", "caught"): 8,
}


def check(cond, name, detail=""):
    if not cond:
        raise AssertionError("%s failed %s" % (name, detail))


def pin(key, value):
    check(key in PINS, "pin-missing", key)
    want = PINS[key]
    check(value == want, "pin %r" % (key,), "%r != %r" % (value, want))


# ---------------------------------------------------------------------------
# words and defect
def pbit(p, q, i):
    return (p >> (i % q)) & 1


def popcount(x):
    return bin(x).count("1")


def mask_of(bits):
    x = 0
    for i, c in enumerate(bits):
        if c:
            x |= 1 << i
    return x


def build_words(q, d, G, k, p, w=None):
    """S = w + v + z and T = w + w as bit masks on the 2m-circle."""
    m = G + d
    if w is None:
        w = [pbit(p, q, j) for j in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    return mask_of(w + v + z), mask_of(w + w)


def build_literal(q, d, G, k, p):
    """Deliberately different, string-based construction of S = w + v + z, T = w + w."""
    m = G + d
    period = "".join(str(pbit(p, q, i)) for i in range(q))
    w = (period * (m // q + 2))[:m]
    P = w[:G]
    v = w[G:m]
    z = "".join(P[(t + k) % G] for t in range(G))
    def to_mask(s):
        x = 0
        for i, ch in enumerate(s):
            if ch == "1":
                x |= 1 << i
        return x
    return to_mask(w + v + z), to_mask(w + w)


def n11_dot(X, s, n):
    """Ordered 11-pairs of X at shift s: popcount(X & rot_left(X, s))."""
    s %= n
    r = ((X << s) | (X >> (n - s))) & ((1 << n) - 1) if s else X
    return popcount(X & r)


def n11_explicit(X, s, n):
    pos = [i for i in range(n) if (X >> i) & 1]
    inset = set(pos)
    return sum(1 for a in pos if (a + s) % n in inset)


def Wvec(X, Y, smax, n):
    out = [0]
    for s in range(1, smax + 1):
        out.append(popcount(Y ^ rotl(Y, s, n)) - popcount(X ^ rotl(X, s, n)))
    return out


def rotl(x, s, n):
    s %= n
    if s == 0:
        return x
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def defect_vec(q, d, G, k, p, smax):
    """D_s = n_11(S,s)-n_11(T,s), 1 <= s <= smax, definitionally."""
    S, T = build_words(q, d, G, k, p)
    n = 2 * (G + d)
    return [0] + [n11_dot(S, s, n) - n11_dot(T, s, n) for s in range(1, smax + 1)]


def form_vec(q, d, G, k, p, smax):
    """E_s = D_{s+q} - D_s, 1 <= s <= smax, from the definitional D."""
    D = defect_vec(q, d, G, k, p, smax + q)
    return [0] + [D[s + q] - D[s] for s in range(1, smax + 1)]


def stable_prefix(q, d, G, k, p):
    """Largest S with E_s(p) = 0 for every 1 <= s <= S (0 if E_1 != 0)."""
    D = defect_vec(q, d, G, k, p, G - 1)
    S = 0
    for s in range(1, G - q):
        if D[s + q] != D[s]:
            break
        S = s
    return S


def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(pbit(p, q, i) == pbit(p, q, i % per) for i in range(q)):
            return per
    return q


def locus_mask(q, g):
    m = 0
    for p in range(1 << q):
        if g % minperiod(p, q) == 0:
            m |= 1 << p
    return m


def cut_g(q, g, p):
    return sum(1 for c in range(q) if pbit(p, q, c) != pbit(p, q, c + g))


def g12_of(q, k, G):
    return math.gcd(math.gcd(q, k), G - k)


def instance_family(q, d, rho):
    G = M0 * d + 2
    G += (rho - G) % q
    m = G + d
    lmin = 5 * m // 6 + 1
    while 6 * lmin <= 5 * m:
        lmin += 1
    return G, lmin


def non_orbit_ks(q, G):
    return [k for k in range(1, G) if k % q and (G - k) % q]


# ---------------------------------------------------------------------------
# exact elimination (own implementation, integer rows kept primitive)
def span_add(basis, pivots, vec):
    v = list(vec)
    for row, pv in zip(basis, pivots):
        if v[pv]:
            a, b = v[pv], row[pv]
            v = [b * x - a * y for x, y in zip(v, row)]
            g = 0
            for x in v:
                g = math.gcd(g, abs(x))
            if g > 1:
                v = [x // g for x in v]
    for i, x in enumerate(v):
        if x:
            basis.append(v)
            pivots.append(i)
            return True
    return False


def in_span(basis, pivots, target):
    v = list(target)
    for row, pv in zip(basis, pivots):
        if v[pv]:
            a, b = v[pv], row[pv]
            v = [b * x - a * y for x, y in zip(v, row)]
    return not any(v)


def mono_columns(q, maxdeg):
    """(mask) monomials in the packet order: degree, then mask ascending."""
    out = []
    for deg in range(maxdeg + 1):
        out.extend(sorted(m for m in range(1 << q) if popcount(m) == deg))
    return out


def mono_eval(q, mask):
    return tuple(1 if (p & mask) == mask else 0 for p in range(1 << q))


def search_degree(q, d, G, k, target, maxdeg=2, smax=None):
    """Least multiplier degree with target in the span, or None."""
    if smax is None:
        smax = G - q - 1
    E = {}
    for s in range(1, smax + 1):
        E[s] = [0] * (1 << q)
    for p in range(1 << q):
        f = form_vec(q, d, G, k, p, smax)
        for s in range(1, smax + 1):
            E[s][p] = f[s]
    E = {s: tuple(v) for s, v in E.items()}
    basis, pivots = [], []
    for deg in range(maxdeg + 1):
        for mask in sorted(m for m in range(1 << q) if popcount(m) == deg):
            mono = mono_eval(q, mask)
            for s in range(1, smax + 1):
                span_add(basis, pivots, [a * b for a, b in zip(mono, E[s])])
        if in_span(basis, pivots, target):
            return deg
    return None


def search_expression(q, d, G, k, target, maxdeg=2, smax=None):
    """(degree, {col: coefficient}) with the packet's column order and pivot rule."""
    if smax is None:
        smax = G - q - 1
    E = {}
    for s in range(1, smax + 1):
        E[s] = [0] * (1 << q)
    for p in range(1 << q):
        f = form_vec(q, d, G, k, p, smax)
        for s in range(1, smax + 1):
            E[s][p] = f[s]
    # the packet's certificate columns are monomial * E'_s with E'_s = 2 E_s
    E = {s: tuple(2 * v for v in vals) for s, vals in E.items()}
    basis, pivots, exprs = [], [], []

    def add(vec, col):
        v = list(vec)
        ex = {col: Fraction(1)}
        for bi, pv in enumerate(pivots):
            if v[pv]:
                c = Fraction(v[pv], basis[bi][pv])
                v = [a - c * b for a, b in zip(v, basis[bi])]
                for cc, co in exprs[bi].items():
                    ex[cc] = ex.get(cc, Fraction(0)) - c * co
                ex = {cc: co for cc, co in ex.items() if co}
        if any(v):
            pv = next(i for i in range(len(v)) if v[i])
            basis.append(v)
            pivots.append(pv)
            exprs.append(ex)

    def reduce_target(vec):
        v = list(vec)
        comb = {}
        for bi, pv in enumerate(pivots):
            if v[pv]:
                c = Fraction(v[pv], basis[bi][pv])
                v = [a - c * b for a, b in zip(v, basis[bi])]
                for cc, co in exprs[bi].items():
                    comb[cc] = comb.get(cc, Fraction(0)) + c * co
        return (not any(v)), {cc: co for cc, co in comb.items() if co}

    for deg in range(maxdeg + 1):
        for mask in sorted(m for m in range(1 << q) if popcount(m) == deg):
            mono = mono_eval(q, mask)
            for s in range(1, smax + 1):
                add([a * b for a, b in zip(mono, E[s])], (s - 1) * (1 << q) + mask)
        ok, comb = reduce_target(target)
        if ok:
            return deg, comb
    return None, {}


def cert_value(cert, q, d, G, k, p):
    """Value at p of sum g_s E_s, E_s = D_{s+q}-D_s (Fractions)."""
    smax = max(s for s, _, _, _ in cert)
    f = form_vec(q, d, G, k, p, smax)
    tot = Fraction(0)
    for s, mask, num, den in cert:
        if (p & mask) == mask:
            tot += Fraction(num, den) * 2 * f[s]
    return tot


# pinned certificates (s, mask, numerator, denominator)
CERT_PINS = {
    (2, 4, 22, 7): [(1, 0, 1, 2)],
    (5, 5, 26, 2): [(2, 0, 2, 1), (3, 0, 1, 1)],
    (4, 4, 21, 19): [
        (1, 0, -5, 2), (1, 1, 5, 4), (1, 4, 1, 1), (1, 2, 1, 4),
        (1, 3, -1, 2), (1, 5, -2, 1),
        (3, 0, -7, 4), (3, 1, 3, 4), (3, 4, 3, 4), (3, 5, -3, 2),
        (16, 0, 2, 1), (16, 4, -3, 2), (16, 1, -3, 2), (16, 5, 3, 1)],
    (6, 6, 31, 28): [
        (1, 0, -9, 2), (1, 1, 21, 4), (1, 2, 7, 2), (1, 4, 2, 1),
        (1, 8, 1, 2), (1, 3, -25, 4), (1, 5, -13, 4), (1, 9, -1, 1),
        (1, 6, -3, 4),
        (2, 0, -2, 1), (2, 1, 9, 4), (2, 2, 7, 2), (2, 4, -1, 1),
        (2, 8, 1, 2), (2, 3, -25, 4), (2, 5, 11, 4), (2, 6, -3, 4),
        (2, 9, -1, 1),
        (3, 0, -3, 2), (3, 1, 3, 2), (3, 2, 5, 4), (3, 4, -7, 4),
        (3, 8, 11, 4), (3, 3, -7, 4), (3, 5, 17, 4), (3, 6, -3, 4),
        (3, 9, -11, 2),
        (4, 0, -7, 2), (4, 1, 9, 2), (4, 2, 3, 1), (4, 4, 3, 2),
        (4, 3, -6, 1), (4, 5, -3, 1),
        (24, 0, 7, 2), (24, 1, -3, 1), (24, 4, -3, 2), (24, 2, -3, 2),
        (24, 3, 3, 1), (24, 5, 3, 1),
        (23, 0, 2, 1), (23, 1, -3, 2), (23, 8, -3, 2), (23, 9, 3, 1)],
}


# ---------------------------------------------------------------------------
# A: engine
def block_A(mut=None):
    n_checks = 0
    for q in range(2, 4):
        for D0 in (1, 2):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + q):
                m = G + d
                n = 2 * m
                for k in range(1, min(G, 7)):
                    for p in range(1 << q):
                        S, T = build_words(q, d, G, k, p)
                        if mut == "swap_vz":
                            w = [pbit(p, q, j) for j in range(m)]
                            P = w[:G]
                            v = w[G:m]
                            z = [P[(t + k) % G] for t in range(G)]
                            S = mask_of(w + z + v)
                        if mut == "w_shift":
                            w2 = [pbit(p, q, j + 1) for j in range(m)]
                            S, T = build_words(q, d, G, k, p, w2)
                        Sl, Tl = build_literal(q, d, G, k, p)
                        check((S, T) == (Sl, Tl), "A:words", (q, d, G, k, p))
                        W = Wvec(S, T, min(m - 1, 6), n)
                        for s in range(1, min(m - 1, 6) + 1):
                            a = n11_explicit(S, s, n)
                            b = n11_explicit(T, s, n)
                            check(a == n11_dot(S, s, n), "A:dotS", (q, d, G, k, p, s))
                            check(b == n11_dot(T, s, n), "A:dotT", (q, d, G, k, p, s))
                            check(2 * (a - b) == W[s], "A:W", (q, d, G, k, p, s))
                            n_checks += 1
    if mut is None:
        pin(("A",), n_checks)
    return n_checks


# ---------------------------------------------------------------------------
# B: Theorem IDEAL-EQUIV, finite corroboration
def block_B(mut=None):
    n_inst = 0
    for q in range(2, (6 if DEEP else 5) + 1):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                ks = non_orbit_ks(q, G)
                sample = [ks[0], ks[-1]] if len(ks) > 1 else ks
                if DEEP and D0 == 2:
                    sample = sample[:1]
                for k in sample:
                    for L in (lmin, G):
                        S = L - q - 1
                        check(S >= 1, "B:E-system nonempty", (q, d, G, k, L))
                        E = {}
                        for p in range(1 << q):
                            f = form_vec(q, d, G, k, p, S)
                            for s in range(1, S + 1):
                                E.setdefault(s, []).append(f[s])
                        Z = 0
                        for p in range(1 << q):
                            if all(E[s][p] == 0 for s in range(1, S + 1)):
                                Z |= 1 << p
                        # the ideal generated by the E_s: close the span
                        # under multiplication by the coordinates p_c
                        basis, pivots = [], []
                        for s in range(1, S + 1):
                            span_add(basis, pivots, E[s])
                        i = 0
                        while i < len(basis):
                            row = basis[i]
                            for c in range(q):
                                span_add(basis, pivots,
                                         [row[x] * ((x >> c) & 1) for x in range(1 << q)])
                            i += 1
                        check(len(pivots) == (1 << q) - popcount(Z),
                              "B:ideal = I(Z_L)", (q, d, G, k, L))
                        for g in range(1, q + 1):
                            if q % g:
                                continue
                            target = tuple(cut_g(q, g, p) for p in range(1 << q))
                            member = in_span(basis, pivots, target)
                            contain = (Z & ~locus_mask(q, g)) == 0
                            if mut == "equiv_g1":
                                contain = (Z & ~locus_mask(q, math.gcd(q, k))) == 0
                            check(member == contain, "B:ideal-equiv", (q, d, G, k, L, g, member, contain))
                        n_inst += 1
    return n_inst


# ---------------------------------------------------------------------------
# C: exact certificates at L = G
def block_C(mut=None):
    qmax = 6 if DEEP else 5
    tag = "deep" if DEEP else "default"
    per_q = {}
    deg2mins = []
    first_deg2 = {}
    for q in range(2, qmax + 1):
        n = deg0 = deg1 = deg2 = 0
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, _ = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    g = g12_of(q, k, G)
                    target = tuple(cut_g(q, g, p) for p in range(1 << q))
                    deg = search_degree(q, d, G, k, target, 1 if mut == "cert_maxdeg1" else 2)
                    check(deg is not None, "C:no certificate", (q, d, G, k))
                    n += 1
                    if deg == 0:
                        deg0 += 1
                    elif deg == 1:
                        deg1 += 1
                    else:
                        deg2 += 1
                        deg2mins.append((q, min(k, G - k)))
                        if q not in first_deg2:
                            first_deg2[q] = (d, G, k)
        per_q[q] = (n, deg0, deg1, deg2)
    if mut is None:
        for q, row in per_q.items():
            pin(("C", tag, "q%d" % q), row)
        check(all(mn in (2, 3) for _, mn in deg2mins), "C:degree-2 shifts", deg2mins)
        pin(("C", tag, "deg0"), sum(r[1] for r in per_q.values()))
        pin(("C", tag, "deg1"), sum(r[2] for r in per_q.values()))
        pin(("C", tag, "deg2"), sum(r[3] for r in per_q.values()))
        pin(("C", tag, "total"), sum(r[0] for r in per_q.values()))
        if tag == "default":
            pin(("C", "default", "deg2mins"), tuple(sorted(deg2mins)))
        # constructive: extract the multipliers at the first degree-2 family
        # instance of every q and re-evaluate the identity at every p
        for q, (d, G, k) in sorted(first_deg2.items()):
            g = g12_of(q, k, G)
            target = tuple(cut_g(q, g, p) for p in range(1 << q))
            deg, comb = search_expression(q, d, G, k, target, 2)
            check(deg == 2, "C:deg2-constructive", (q, d, G, k))
            for p in range(1 << q):
                val = Fraction(0)
                f = form_vec(q, d, G, k, p, max(c // (1 << q) + 1 for c in comb))
                for col, co in comb.items():
                    s, mask = col // (1 << q) + 1, col % (1 << q)
                    if (p & mask) == mask:
                        val += co * 2 * f[s]
                check(val == cut_g(q, g, p), "C:deg2-constructive-id", (q, d, G, k, p))
        # pinned certificates: reproduced by this audit's elimination, exact at
        # every p, and every single-coefficient change is detected.
        for (q, d, G, k), cert in CERT_PINS.items():
            g = g12_of(q, k, G)
            target = tuple(cut_g(q, g, p) for p in range(1 << q))
            deg, comb = search_expression(q, d, G, k, target, 2)
            mine = {}
            for col, co in comb.items():
                mine[(col // (1 << q) + 1, col % (1 << q))] = co
            want = {(s, mask): Fraction(num, den) for s, mask, num, den in cert}
            check(mine == want, "C:pin-repro", (q, d, G, k))
            for p in range(1 << q):
                check(cert_value(cert, q, d, G, k, p) == cut_g(q, g, p),
                      "C:pin-identity", (q, d, G, k, p))
            for s, mask, num, den in cert:
                bad = [(a, b, c + 1 if (a, b) == (s, mask) else c, e) for a, b, c, e in cert]
                caught = any(cert_value(bad, q, d, G, k, p) != cut_g(q, g, p)
                             for p in range(1 << q))
                check(caught, "C:pin-single-coefficient", (q, d, G, k, s, mask))
    return per_q


# ---------------------------------------------------------------------------
# D: the zero-set family
def block_D(mut=None):
    qmax = 6 if DEEP else 5
    tag = "deep" if DEEP else "default"
    c = dict(B=[0, 0], C=[0, 0], D=[0, 0], E=[0, 0], zeros=0, zerosLG=0,
             prim=0, primLG=0, Lvals=0, inst=0)
    for q in range(2, qmax + 1):
        prim_mask = 0
        for p in range(1 << q):
            if minperiod(p, q) == q:
                prim_mask |= 1 << p
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                ks = non_orbit_ks(q, G)
                c["inst"] += 1
                c["Lvals"] += G - lmin + 1
                ZL = {k: {} for k in ks}
                for k in ks:
                    for p in range(1 << q):
                        Smax = stable_prefix(q, d, G, k, p)
                        for L in range(lmin, G + 1):
                            if L - q - 1 <= Smax:
                                ZL[k][L] = ZL[k].get(L, 0) | (1 << p)
                for L in range(lmin, G + 1):
                    for k in ks:
                        Z = ZL[k].get(L, 0)
                        g1, g2 = math.gcd(q, k), math.gcd(q, G - k)
                        g12 = math.gcd(g1, g2)
                        c["zeros"] += popcount(Z)
                        c["prim"] += popcount(Z & prim_mask)
                        if L == G:
                            c["zerosLG"] += popcount(Z)
                            c["primLG"] += popcount(Z & prim_mask)
                            c["B"][0] += 1
                            if Z == locus_mask(q, g12):
                                c["B"][1] += 1
                        c["C"][0] += 1
                        if Z & ~(locus_mask(q, g1) | locus_mask(q, g2)) == 0:
                            c["C"][1] += 1
                        c["E"][0] += 1
                        if locus_mask(q, g12) & ~Z == 0:
                            c["E"][1] += 1
                        kk = G - k
                        if kk in ZL:
                            c["D"][0] += 1
                            if ZL[k].get(L, 0) == ZL[kk].get(L, 0):
                                c["D"][1] += 1
                        if mut == "sym_plus1" and (k + 1) % G in ZL:
                            check(ZL[k].get(L, 0) == ZL[(k + 1) % G].get(L, 0),
                                  "D:sym_plus1", (q, d, G, k, L))
    if mut is None:
        for name in ("B", "C", "D", "E"):
            pin(("D", tag, name + "0"), c[name][0])
            pin(("D", tag, name + "1"), c[name][1])
        pin(("D", tag, "zeros"), c["zeros"])
        pin(("D", tag, "zerosLG"), c["zerosLG"])
        pin(("D", tag, "prim"), c["prim"])
        pin(("D", tag, "primLG"), c["primLG"])
        pin(("D", tag, "Lvals"), c["Lvals"])
        pin(("D", tag, "inst"), c["inst"])
    return c


# ---------------------------------------------------------------------------
# E: rho = 0
def block_E(mut=None):
    qmax = 6 if DEEP else 5
    tag = "deep" if DEEP else "default"
    cases = checks = 0
    for q in range(2, qmax + 1):
        for D0 in (1, 2):
            d = q * D0
            G, lmin = instance_family(q, d, 0)
            check(G % q == 0, "E:G divisible", (q, d, G))
            check(lmin >= 2 * q, "E:L >= 2q", (q, d, G, lmin))
            for k in non_orbit_ks(q, G):
                g1 = math.gcd(q, k)
                check(g12_of(q, k, G) == g1, "E:g12 = g1", (q, G, k))
                loc = locus_mask(q, g1)
                ZL = {L: 0 for L in range(lmin, G + 1)}
                for p in range(1 << q):
                    P = [pbit(p, q, t) for t in range(q)]
                    e = [P[(t + k) % q] - P[t] for t in range(q)]
                    if mut == "rho_shift":
                        e = [P[(t + k + 1) % q] - P[t] for t in range(q)]
                    D = defect_vec(q, d, G, k, p, G - 1)
                    for s in range(1, q):
                        R = sum(e[cc] * e[(cc + s) % q] for cc in range(q))
                        check(2 * (D[s + q] - D[s]) == -2 * R,
                              "E:E' = -2R(s)", (q, d, G, k, p, s))
                        checks += 1
                    Smax = 0
                    for s in range(1, G - q):
                        if D[s + q] != D[s]:
                            break
                        Smax = s
                    for L in range(lmin, G + 1):
                        if L - q - 1 <= Smax:
                            ZL[L] |= 1 << p
                for L in range(lmin, G + 1):
                    check(ZL[L] == loc, "E:Z_L = locus(gcd(q,k))", (q, d, G, k, L))
                cases += 1
    if mut is None:
        pin(("E", tag), (cases, checks))
    return cases, checks


# ---------------------------------------------------------------------------
# F: transfer on the stable support
def block_F(mut=None):
    stats = {"ok": 0, "no_stable": 0, "no_cert": 0, "total": 0}
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, _ = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    stats["total"] += 1
                    g = g12_of(q, k, G)
                    sst = G - q - k
                    if sst < 1:
                        stats["no_stable"] += 1
                        continue
                    target = tuple(cut_g(q, g, p) for p in range(1 << q))
                    deg, comb = search_expression(q, d, G, k, target, 2, smax=sst)
                    if deg is None:
                        stats["no_cert"] += 1
                        continue
                    cert = {}
                    for col, co in comb.items():
                        cert.setdefault(col // (1 << q) + 1, {})[col % (1 << q)] = co
                    for p in range(1 << q):
                        fG = form_vec(q, d, G, k, p, sst)
                        fGq = form_vec(q, d, G + q, k, p, sst)
                        rhs = 0
                        for s, mm in cert.items():
                            check(fG[s] == fGq[s], "F:mind", (q, d, G, k, p, s))
                            e = -2 * fGq[s] if mut == "transfer_sign" else 2 * fGq[s]
                            for mask, co in mm.items():
                                if (p & mask) == mask:
                                    rhs += co * e
                        check(rhs == cut_g(q, g, p), "F:transfer", (q, d, G, k, p))
                    stats["ok"] += 1
    if mut is None:
        for name in ("ok", "no_stable", "no_cert", "total"):
            pin(("F", name), stats[name])
    return stats


# ---------------------------------------------------------------------------
# M: mutations of this audit's own checks
def expect_failure(name, fn):
    try:
        fn()
    except AssertionError:
        return True
    raise AssertionError("M:mutation not caught " + name)


def block_M():
    caught = 0
    expect_failure("swap_vz", lambda: block_A(mut="swap_vz")); caught += 1
    expect_failure("w_shift", lambda: block_A(mut="w_shift")); caught += 1
    expect_failure("equiv_g1", lambda: block_B(mut="equiv_g1")); caught += 1
    expect_failure("cert_maxdeg1", lambda: block_C(mut="cert_maxdeg1")); caught += 1
    expect_failure("sym_plus1", lambda: block_D(mut="sym_plus1")); caught += 1
    expect_failure("rho_shift", lambda: block_E(mut="rho_shift")); caught += 1
    expect_failure("transfer_sign", lambda: block_F(mut="transfer_sign")); caught += 1
    # a pinned certificate coefficient changed
    def m_cert():
        (q, d, G, k), cert = next(iter(CERT_PINS.items()))
        g = g12_of(q, k, G)
        bad = [(a, b, c + 1, e) for a, b, c, e in cert]
        for p in range(1 << q):
            check(cert_value(bad, q, d, G, k, p) == cut_g(q, g, p), "M:cert")
    expect_failure("cert_coeff", m_cert); caught += 1
    pin(("M", "caught"), caught)
    return caught


# ---------------------------------------------------------------------------
def main(argv):
    global DEEP, MUTATE
    DEEP = "--deep" in argv
    MUTATE = "--mutate" in argv
    unknown = [a for a in argv if a not in ("--deep", "--mutate")]
    check(not unknown, "usage", unknown)
    print("A: %d engine cross-checks" % block_A())
    print("B: %d ideal-equivalence instances" % block_B())
    per_q = block_C()
    tag = "deep" if DEEP else "default"
    print("C (%s): per q %s" % (tag, sorted(per_q.items())))
    c = block_D()
    print("D (%s): zeros %d (%d at L=G, %d primitive); B %d/%d C %d/%d D %d/%d E %d/%d" % (
        tag, c["zeros"], c["zerosLG"], c["prim"], c["B"][1], c["B"][0],
        c["C"][1], c["C"][0], c["D"][1], c["D"][0], c["E"][1], c["E"][0]))
    cases, checks = block_E()
    print("E: rho = 0, %d instances, %d E' = -2R(s) checks, Z_L = locus(gcd(q,k)) at every L" % (cases, checks))
    st = block_F()
    print("F: transfer %d, no stable support %d, no certificate %d (total %d)" % (
        st["ok"], st["no_stable"], st["no_cert"], st["total"]))
    if MUTATE:
        print("M: %d/%d mutations caught" % (block_M(), PINS[("M", "caught")]))
    print("OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except AssertionError as exc:
        print("FAIL:", exc)
        sys.exit(1)
