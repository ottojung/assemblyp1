#!/usr/bin/env python3
"""Exact verifier for x10-o3-dind-506.md (#506 milestone 2, exactly eps = 1/20).

O3, c = 2, q not dividing m: the one-step D-independence bridge for M-IND and
the stratified E-FORCE certificate.

Standard library only; exact integers and Fraction; no randomness; no
floating point in any decision. Every count is asserted against a pinned
table (so a silently reduced range fails the run), and every block failure is
fatal (main exits nonzero unless every block result is True).

Usage:
    python3 verify_506_x10_o3_dind.py            # default ranges
    python3 verify_506_x10_o3_dind.py --deep     # extended ranges
    python3 verify_506_x10_o3_dind.py --mutate   # semantic mutation tests
"""

import sys
import time
from fractions import Fraction
from itertools import product

# ===========================================================================
# 1. Exact multilinear forms in p_0..p_{q-1} (dict bitmask -> Fraction).
#    Mask bit i is set when the monomial contains p_i; p_i^2 = p_i, so a
#    product ORs the masks.  The zero form is the empty dict.
# ===========================================================================


def ml_add(a, b):
    c = dict(a)
    for k, v in b.items():
        c[k] = c.get(k, 0) + v
        if c[k] == 0:
            del c[k]
    return c


def ml_sub(a, b):
    return ml_add(a, {k: -v for k, v in b.items()})


def ml_mul(a, b):
    c = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = ka | kb
            c[k] = c.get(k, 0) + va * vb
    return {k: v for k, v in c.items() if v != 0}


def ml_var(i):
    return {1 << i: Fraction(1)}


# ===========================================================================
# 2. Evaluation-vector forms: a form is a tuple of integers, its values at
#    the 2^q binary points in lexicographic order.  Two multilinear forms
#    that agree on the cube are equal, so vector equality is form equality.
# ===========================================================================

_POINTS = {}


def points(q):
    if q not in _POINTS:
        _POINTS[q] = tuple(product((0, 1), repeat=q))
    return _POINTS[q]


def ev_var(q, i):
    return tuple(p[i] for p in points(q))


def ev_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def ev_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def ev_mul(a, b):
    return tuple(x * y for x, y in zip(a, b))


def eval_ml(form, q):
    """Evaluate a multilinear dict form at every binary point."""
    out = []
    for p in points(q):
        val = 0
        for mask, c in form.items():
            term = c
            mm, i = mask, 0
            while mm:
                if mm & 1:
                    term *= p[i]
                mm >>= 1
                i += 1
            val += term
        out.append(int(val))
    return tuple(out)


# ===========================================================================
# 3. The c = 2 normal form bundle.
#
#    m = G + d,  K = G - k,  d = q D0,  G = q T + rho  (0 <= rho < q)
#    w_t = p_{t mod q}                     (0 <= t < m)
#    b = Delta ++ e,   Delta_j = p_{j+rho} - p_j        (j < d)
#                      e_t = f_k(t) (t < K),  f_{k-rho}(t) (t >= K)
#    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}
#
#    encoded either as multilinear dicts (bundle_ml / D_ml) or as
#    evaluation vectors (bundle_ev / D_ev).
# ===========================================================================


def bundle_ev(q, d, G, k, rho, mut=None):
    """(m, w, b) as lists of evaluation-vector forms of length 2^q."""
    m = G + d
    K = G - k
    pv = [ev_var(q, i) for i in range(q)]

    def pw(t):
        return pv[t % q]

    def delta(a):
        v = ev_sub(pw(a + rho), pw(a))
        return tuple(-x for x in v) if mut == "delta_sign" else v

    def f(a, t):
        return ev_sub(pw(t + a), pw(t))

    w = [pw(t) for t in range(m)]
    if mut == "w_shift":
        w = [pw(t + 1) for t in range(m)]
    b = [delta(j) for j in range(d)]
    for t in range(G):
        if mut == "runs_shift":
            b.append(f(k, t))
        else:
            b.append(f(k, t) if t < K else f(k - rho, t))
    return m, w, b


def D_ev(bundle, s, mut=None):
    m, w, b = bundle
    res = None
    for j in range(m):
        term = ev_mul(b[j], ev_add(w[(j - s) % m], w[(j + s) % m]))
        res = term if res is None else ev_add(res, term)
    if mut == "drop_auto":
        return res
    for j in range(m - s):
        term = ev_mul(b[j], b[j + s])
        res = ev_add(res, term)
    return res


def E_ev(bundle, s, q, mut=None):
    if mut == "E_shift":
        return ev_sub(D_ev(bundle, s + q + 1), D_ev(bundle, s))
    return ev_sub(D_ev(bundle, s + q), D_ev(bundle, s))


def bundle_ml(q, d, G, k, rho):
    m = G + d
    K = G - k
    pv = [ml_var(i) for i in range(q)]

    def pw(t):
        return pv[t % q]

    def delta(a):
        return ml_sub(pw(a + rho), pw(a))

    def f(a, t):
        return ml_sub(pw(t + a), pw(t))

    w = [pw(t) for t in range(m)]
    b = [delta(j) for j in range(d)]
    for t in range(G):
        b.append(f(k, t) if t < K else f(k - rho, t))
    return m, w, b


def D_ml(bundle, s):
    m, w, b = bundle
    res = {}
    for j in range(m):
        res = ml_add(res, ml_mul(b[j], ml_add(w[(j - s) % m], w[(j + s) % m])))
    for j in range(m - s):
        res = ml_add(res, ml_mul(b[j], b[j + s]))
    return res


# ===========================================================================
# 4. The definitional circular defect (no formula) on S = w + v + z and
#    T = w + w, both read as 2m-circular words.
# ===========================================================================


def n11(W, s):
    n = len(W)
    return sum(1 for t in range(n) if W[t] == 1 and W[(t + s) % n] == 1)


def D_definitional(q, d, G, k, rho, p, s):
    m = G + d
    w = [p[t % q] for t in range(m)]
    v = w[G:m]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    return n11(S, s) - n11(T, s)


# ===========================================================================
# 5. Helpers.
# ===========================================================================


def minperiod(word):
    q = len(word)
    for t in range(1, q + 1):
        if q % t == 0 and all(word[i] == word[i % t] for i in range(q)):
            return t
    return q


def divisors(q):
    return [t for t in range(1, q) if q % t == 0]


def maximal_proper_divisors(q):
    out = []
    for ell in range(2, q + 1):
        if q % ell:
            continue
        if all(ell % r for r in range(2, int(ell ** 0.5) + 1)):
            out.append(q // ell)
    return sorted(set(out))


def cut_ml(q, t):
    res = {}
    for i in range(q):
        f = ml_sub(ml_var((i + t) % q), ml_var(i))
        res = ml_add(res, ml_mul(f, f))
    return res


def lmin(q, d, G):
    """The minimal admissible L: 5m < 6L, L <= G, L >= 2."""
    m = G + d
    return max(2, 5 * m // 6 + 1, m - G)


def span_contains(vectors, target):
    """Exact: is target in the Q-span of vectors (equal-length int tuples)?"""
    n = len(target)
    cols = [list(v) for v in vectors]
    ncols = len(cols)
    M = [[Fraction(cols[j][i]) for j in range(ncols)] + [Fraction(target[i])] for i in range(n)]
    r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, n):
            if M[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == n:
            break
    for i in range(n):
        if all(M[i][j] == 0 for j in range(ncols)) and M[i][ncols] != 0:
            return False
    return True


def solution_coefficients(vectors, target):
    """Exact solution {index: Fraction} if target is in the span, else None."""
    n = len(target)
    cols = [list(v) for v in vectors]
    ncols = len(cols)
    M = [[Fraction(cols[j][i]) for j in range(ncols)] + [Fraction(target[i])] for i in range(n)]
    r = 0
    where = {}
    for c in range(ncols):
        pr = None
        for i in range(r, n):
            if M[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        where[c] = r
        r += 1
    for i in range(n):
        if all(M[i][j] == 0 for j in range(ncols)) and M[i][ncols] != 0:
            return None
    sol = {c: M[row][ncols] for c, row in where.items()}
    for i in range(n):
        if sum(sol.get(j, Fraction(0)) * cols[j][i] for j in range(ncols)) != target[i]:
            return None
    return sol


def proportional(a, b):
    """c with a = c b, or None.  b must be nonzero."""
    c = None
    for x, y in zip(a, b):
        if y == 0:
            if x != 0:
                return None
            continue
        r = Fraction(x, y)
        if c is None:
            c = r
        elif c != r:
            return None
    return c


# ===========================================================================
# 6. Pins: every count a block reports is asserted against this table.
# ===========================================================================

PINS = {
    "A_default": 91608,
    "B_default": (39791, 53123, 28160, (3, 3, 20, 1, 2, 20)),
    "C_default": (1831, 2622, 625, (2, 2, 14, 1, 0, 13)),
    "D_default": (934, 1972, 104, 0, 836, 1136, 4, (),
                  (((2, 1), 208), ((3, 1), 630), ((4, 1), 1030), ((4, 2), 104))),
    "E_default": (2362, 2362, 28534),
    "F_default": (6132, (2, 2, 14, 1, 1)),
    "A_deep": 1824832,
    "B_deep": (23048, 32424, 13228, (3, 3, 20, 1, 2, 20)),
    "C_deep": (11527, 16932, 5259, (2, 2, 14, 1, 0, 13)),
    "D_deep": (905, 2090, 280, 0, 662, 1428, 8, ((6, 6),),
               (((2, 1), 66), ((3, 1), 198), ((4, 1), 346), ((4, 2), 40),
                ((5, 1), 524), ((6, 1), 676), ((6, 2), 120), ((6, 3), 120))),
    "E_deep": (806, 806, 8691),
    "F_deep": (51060, (2, 2, 14, 1, 1)),
}

PIN_CHECK = True


def pin(name, value):
    """Assert value against the pinned table (skipped only under mutation runs)."""
    if not PIN_CHECK:
        return True
    return PINS.get(name) == value


# ===========================================================================
# 7. Blocks.  Each returns (ok, data); ok is False on any semantic failure or
#    pin mismatch.
# ===========================================================================

DEFAULT = dict(qA=3, D0A=1, GA=12, qB=4, D0B=2, GB=20, qC=3, D0C=1, GC=12,
               qD=4, D0D=2, GD=6, qE=5, D0E=2, GE=8, qF=4, D0F=1, GF=4)
DEEP = dict(qA=4, D0A=2, GA=16, qB=5, D0B=2, GB=8, qC=4, D0C=2, GC=8,
            qD=6, D0D=1, GD=6, qE=5, D0E=2, GE=3, qF=5, D0F=2, GF=4)


def block_A(cfg, mut=None, tag="default"):
    """The fast defect formula equals the definitional circular n_11 defect."""
    qmax, D0max, Gspan = cfg["qA"], cfg["D0A"], cfg["GA"]
    n = 0
    for q in range(2, qmax + 1):
        pts = points(q)
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                rho_def = rho
                if mut == "rho_zero":
                    rho = 0
                m = G + d
                for k in range(0, G):
                    bundle = bundle_ev(q, d, G, k, rho, mut=mut)
                    for s in range(0, m):
                        vec = D_ev(bundle, s, mut=mut)
                        for i, p in enumerate(pts):
                            if vec[i] != D_definitional(q, d, G, k, rho_def, p, s):
                                return False, n
                            n += 1
    return pin(f"A_{tag}", n), n


def block_B(cfg, mut=None, tag="default"):
    """D_s(m+q) = D_s(m) inside s + q <= G - k; counts and first failure pinned.

    At the first failure the form difference is confirmed definitionally."""
    qmax, D0max, Gspan = cfg["qB"], cfg["D0B"], cfg["GB"]
    inside = outside = outside_equal = 0
    first_fail = None
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                for k in range(1, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    b0 = bundle_ev(q, d, G, k, rho)
                    b1 = bundle_ev(q, d, G + q, k, rho)
                    for s in range(1, G + 1):
                        eq = D_ev(b0, s) == D_ev(b1, s)
                        cond = s + q < G - k if mut == "cond_lt" else s + q <= G - k
                        if cond:
                            inside += 1
                            if not eq:
                                return False, (inside, outside, outside_equal, first_fail)
                        else:
                            outside += 1
                            if eq:
                                outside_equal += 1
                            elif first_fail is None:
                                first_fail = (q, d, G, k, rho, s)
                                # confirm definitionally: find p where the values differ
                                v0, v1 = D_ev(b0, s), D_ev(b1, s)
                                i = next(i for i in range(len(v0)) if v0[i] != v1[i])
                                p = points(q)[i]
                                if D_definitional(q, d, G, k, rho, p, s) == \
                                        D_definitional(q, d, G + q, k, rho, p, s):
                                    return False, ("definitional mismatch", first_fail)
    data = (inside, outside, outside_equal, first_fail)
    return pin(f"B_{tag}", data), data


def block_C(cfg, mut=None, tag="default"):
    """Lemma M-IND: E_s(m+q) = E_s(m) for 1 <= s <= m-q-1 and G >= s+q+k."""
    qmax, D0max, Gspan = cfg["qC"], cfg["D0C"], cfg["GC"]
    inside = outside = outside_diff = 0
    first_diff = None
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                m = G + d
                for k in range(1, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    b0 = bundle_ev(q, d, G, k, rho)
                    b1 = bundle_ev(q, d, G + q, k, rho)
                    for s in range(1, m - q):
                        e0 = E_ev(b0, s, q)
                        e1 = E_ev(b1, s, q)
                        if G >= s + q + k:
                            inside += 1
                            if e0 != e1:
                                return False, (inside, outside, outside_diff, first_diff)
                        else:
                            outside += 1
                            if e0 != e1:
                                outside_diff += 1
                                if first_diff is None:
                                    first_diff = (q, d, G, k, rho, s)
    data = (inside, outside, outside_diff, first_diff)
    return pin(f"C_{tag}", data), data


def block_D(cfg, mut=None, tag="default"):
    """No primitive common zero of the E_s on the binary cube; Z statistics.

    Also counts instances where Z is not a union of full minperiod strata."""
    qmax, D0max, Gspan = cfg["qD"], cfg["D0D"], cfg["GD"]
    inst = zeros = nonconst = prim = zrho0 = zrho1 = maxz = 0
    union_viol = {}
    strata = {}
    for q in range(2, qmax + 1):
        pts = points(q)
        STR = {t: {p for p in pts if minperiod(p) == t}
               for t in range(1, q + 1) if q % t == 0}
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                for L in sorted({lmin(q, d, G), G}):
                    if L > G or L - q - 1 < 1:
                        continue
                    for k in range(1, G):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        inst += 1
                        bundle = bundle_ev(q, d, G, k, rho)
                        vecs = [E_ev(bundle, s, q) for s in range(1, L - q)]
                        Z = [pts[i] for i in range(len(pts))
                             if all(v[i] == 0 for v in vecs)]
                        Zs = set(Z)
                        # semantic assertions tied to the imported facts
                        for p in Z:
                            if q % minperiod(p) != 0:
                                return False, ("minperiod does not divide q", q, p)
                            if tuple(1 - x for x in p) not in Zs:
                                return False, ("not closed under complement", q, p)
                        zeros += len(Z)
                        maxz = max(maxz, len(Z))
                        if rho == 0:
                            zrho0 += len(Z)
                        else:
                            zrho1 += len(Z)
                        for p in Z:
                            mp = minperiod(p)
                            strata[(q, mp)] = strata.get((q, mp), 0) + 1
                            if (mp >= 1 if mut == "prim_ge" else mp == q):
                                prim += 1
                            if len(set(p)) > 1:
                                nonconst += 1
                        if prim != 0:
                            return False, ("primitive common zero", q, d, G, k, L)
                        if any(not STR[t] <= Zs for t in {minperiod(p) for p in Z}):
                            union_viol[q] = union_viol.get(q, 0) + 1
    data = (inst, zeros, nonconst, prim, zrho0, zrho1, maxz,
            tuple(sorted(union_viol.items())), tuple(sorted(strata.items())))
    return pin(f"D_{tag}", data), data


CERT_PINS = {
    # (q, d, G, k, L, s): exact c with E_s = c * sep_{q/ell}
    (2, 2, 14, 1, 14, 1): Fraction(1),
    (3, 3, 16, 2, 16, 2): Fraction(1, 2),
    (4, 4, 21, 19, 21, 3): Fraction(1),
    (4, 4, 27, 25, 26, 3): Fraction(-1),
    (5, 5, 32, 1, 32, 2): Fraction(-1),
}


def block_E(cfg, mut=None, tag="default"):
    """Stratified E-FORCE certificates: sep_{q/ell} in span{E_s} mod (p_i^2 - p_i).

    Also re-derives the impossibility of the plain certificate at
    (q,d,G,k,L) = (4,4,27,25,26): at p = 0101 every E_s vanishes and
    cut_A = 4, so no certificate of any degree exists."""
    qmax, D0max, Gspan = cfg["qE"], cfg["D0E"], cfg["GE"]
    inst = cert = hits = 0
    # pin every recorded single-multiplier identity, also outside the scan range
    for (q, d, G, k, L, s), want in sorted(CERT_PINS.items()):
        t = maximal_proper_divisors(q)[0]
        target = eval_ml(cut_ml(q, t), q)
        c = proportional(E_ev(bundle_ev(q, d, G, k, G % q), s, q), target)
        if c != want:
            return False, ("cert-pin", q, d, G, k, L, s, c)
    for q in range(2, qmax + 1):
        mp = maximal_proper_divisors(q)
        if len(mp) != 1:
            continue
        t = q if mut == "sep_q" else mp[0]
        target = eval_ml(cut_ml(q, t), q)
        if not any(target):
            return False, ("the separator is the zero form", q, t)
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                for L in sorted({lmin(q, d, G), G}):
                    if L > G or L - q - 1 < 1:
                        continue
                    for k in range(1, G):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        inst += 1
                        bundle = bundle_ev(q, d, G, k, rho)
                        vecs = [E_ev(bundle, s, q, mut=mut) for s in range(1, L - q)]
                        witness = False
                        for s, es in enumerate(vecs, start=1):
                            c = proportional(es, target)
                            if c not in (None, 0):
                                hits += 1
                                witness = True
                                want = CERT_PINS.get((q, d, G, k, L, s))
                                if want is not None and c != want:
                                    return False, ("cert-pin", q, d, G, k, L, s, c)
                        # a proportional witness already certifies the span
                        if witness or span_contains(vecs, target):
                            cert += 1
    # the plain-certificate impossibility at the counterexample instance
    q, d, G, k, L = 4, 4, 27, 25, 26
    rho = G % q
    p = (0, 1, 0, 1)
    i = points(q).index(p)
    if any(E_ev(bundle_ev(q, d, G, k, rho), s, q)[i] != 0 for s in range(1, L - q)):
        return False, ("counterexample is not a zero",)
    if eval_ml(cut_ml(q, k), q)[i] != 4:
        return False, ("cut_A at the counterexample is not 4",)
    # and there the zero set is exactly the 2-periodic stratum
    Z = {p for p in points(q)
         if all(E_ev(bundle_ev(q, d, G, k, rho), s, q)[points(q).index(p)] == 0
                for s in range(1, L - q))}
    if Z != {p for p in points(q) if minperiod(p) <= 2}:
        return False, ("zero set at the counterexample is not the 2-periodic stratum", sorted(Z))
    data = (inst, cert, hits)
    if cert != inst:
        return False, ("not every scanned instance is certified", data)
    return pin(f"E_{tag}", data), data


def block_F(cfg, mut=None, tag="default"):
    """The naive symmetry D_s = D_{m-s} is false (form level)."""
    qmax, D0max, Gspan = cfg["qF"], cfg["D0F"], cfg["GF"]
    n = 0
    first = None
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                m = G + d
                for k in range(1, G):
                    bundle = bundle_ev(q, d, G, k, rho)
                    for s in range(1, m):
                        n += 1
                        if D_ev(bundle, s) != D_ev(bundle, m - s) and first is None:
                            first = (q, d, G, k, s)
    data = (n, first)
    return pin(f"F_{tag}", data), data


BLOCKS = dict(A=block_A, B=block_B, C=block_C, D=block_D, E=block_E, F=block_F)

# ===========================================================================
# 8. Semantic mutation tests: each mutates a decision inside a block on a
#    small range with pins disabled; the block must fail by its own semantic
#    assertions, not by a count pin.
# ===========================================================================

MUTATIONS = [
    # (block, mutation, small config, pins enabled?)
    ("A", "rho_zero", dict(qA=2, D0A=1, GA=4), False),
    ("A", "delta_sign", dict(qA=2, D0A=1, GA=4), False),
    ("A", "drop_auto", dict(qA=2, D0A=1, GA=4), False),
    ("A", "w_shift", dict(qA=2, D0A=1, GA=4), False),
    ("A", "runs_shift", dict(qA=2, D0A=1, GA=4), False),
    ("B", "cond_lt", dict(qB=2, D0B=1, GB=4), True),
    ("D", "prim_ge", dict(qD=2, D0D=1, GD=4), False),
    ("E", "sep_q", dict(qE=4, D0E=1, GE=2), False),
    ("E", "E_shift", dict(qE=4, D0E=1, GE=2), False),
]


def run_mutations():
    global PIN_CHECK
    caught = 0
    for block, mut, small, pins in MUTATIONS:
        PIN_CHECK = False
        if pins:
            # a range mutation is caught when the reported data changes
            ok0, data0 = BLOCKS[block](small, tag="mut")
            ok1, data1 = BLOCKS[block](small, mut=mut, tag="mut")
            hit = (data1 != data0)
            msg = f"data changed {data0} -> {data1}" if hit else f"SURVIVED (same data {data1})"
        else:
            ok1, data1 = BLOCKS[block](small, mut=mut, tag="mut")
            hit = not ok1
            msg = f"{'caught' if hit else 'SURVIVED'}  {str(data1)[:110]}"
        PIN_CHECK = True
        caught += hit
        print(f"  mutation {block}:{mut}: {msg}")
    return caught, len(MUTATIONS)


def main(argv):
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    cfg = DEEP if deep else DEFAULT
    tag = "deep" if deep else "default"
    t0 = time.time()
    ok_all = True
    for name in "ABCDEF":
        ok, data = BLOCKS[name](cfg, tag=tag)
        ok_all = ok_all and ok
        print(f"Block {name}: {'OK' if ok else 'FAIL'}  {data}")
    if mutate:
        caught, total = run_mutations()
        ok_all = ok_all and caught == total
        print(f"Mutations: {caught}/{total} caught")
    print(f"total {time.time() - t0:.1f} s")
    print("OK" if ok_all else "FAIL")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
