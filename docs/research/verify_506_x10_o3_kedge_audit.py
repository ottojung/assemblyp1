#!/usr/bin/env python3
"""Independent exact verifier for x10-o3-kedge-506.md (#506 milestone 2, eps=1/20).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o3_kedge.py.  Standard library only, exact integer
arithmetic, no randomness, no floating point in any decision.

Objects (the c = 2 normal form at L = G):
  q >= 2, d a positive multiple of q, G >= 1, m = G + d,
  p a binary q-periodic word, w the length-m prefix of p,
  P = w[:G], v = w[G:m], z = rot_k(P), S = w + v + z, T = w + w,
  b = (v z) - w, Delta_a = p_{a+rho} - p_a, rho = G mod q, K = G - k,
  D_s = n_11(S, s) - n_11(T, s) on the 2m-circle.

The verifier checks, exhaustively over every p of each listed instance:
  * the C2-DEFECT formula against the definitional circular pair count;
  * the slip structure b = Delta ++ e (e in x-coordinates on [K, G));
  * START-VANISH (every p), TAIL-VANISH (every p; the stratum is all of
    the cube at q | k), CROSS, and Theorem K-EDGE for every s <= K+q;
  * the K-EDGE family at k = q explicitly (the packet scan starts at 2q);
  * the CLAIM-S-QK consequence (E-zero => cut_rho = 0 and b = 0);
  * the imported statements used, as spot checks: Theorem D-ZERO at its
    full D-system scope (s = 1..m) and Theorem LOCUS-ZERO.

Every count is pinned.  --mutate runs deliberately corrupted variants of
the checks; each must be detected.
"""

import sys
from itertools import product
from math import gcd

PINS = {
    "DEF": 27132,
    "SLIP": 35260,
    "START": 58236,
    "TAIL": 58236,
    "CROSS": 58236,
    "KEDGE": 58236,
    "KEDGEQ": 115917,
    "CORO": 232,
    "COROKQ": 264,
    "DZERO": 1008,
    "LOCUS": 7056,
    "ARRAYS": 2,
    "total": 419815,
}


class AuditError(Exception):
    pass


def demand(tag, got, want):
    if got != want:
        raise AuditError("%s: got %r, want %r" % (tag, got, want))
    return got


def periodic(p, n):
    q = len(p)
    return [p[i % q] for i in range(n)]


def cut(p, g):
    q = len(p)
    return sum(1 for c in range(q) if p[c] != p[(c + g) % q])


def minperiod(p):
    q = len(p)
    for t in range(1, q + 1):
        if q % t == 0 and all(p[i] == p[i % t] for i in range(q)):
            return t
    return q


def ones_at_lag(X, s):
    n = len(X)
    return sum(1 for i in range(n) if X[i] and X[(i + s) % n])


def normal_form(q, d, G, k, p):
    m = G + d
    rho = G % q
    w = periodic(p, m)
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    R = v + z
    b = [R[j] - w[j] for j in range(m)]
    Delta = [p[(a + rho) % q] - p[a % q] for a in range(d)]
    return m, rho, w, P, v, z, b, Delta


def defect_by_definition(q, d, G, k, p):
    m = G + d
    w = periodic(p, m)
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    return [ones_at_lag(S, s) - ones_at_lag(T, s) for s in range(m + 1)]


def defect_by_formula(m, w, b, s):
    linear = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return linear + quad


def split(m, w, b, d, k, s):
    start = range(d)
    tail = range(m - k, m)
    lin_start = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in start)
    quad_start = sum(b[j] * b[j + s] for j in start if j + s < d)
    lin_tail = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in tail)
    quad_tail = sum(b[j] * b[j + s] for j in tail if j + s < m)
    cross_st = sum(b[j] * b[j + s] for j in start
                   if j + s < m and j + s >= m - k)
    cross_ts = sum(b[j] * b[j + s] for j in tail if j + s < d)
    return lin_start, quad_start, lin_tail, quad_tail, cross_st, cross_ts


def words(q):
    return product((0, 1), repeat=q)


def sampled_words(q, cap=24):
    """A deterministic sample for q where 2^q exceeds cap."""
    allw = list(words(q))
    if len(allw) <= cap:
        return allw
    step = max(1, len(allw) // cap)
    out = allw[::step][:cap]
    if allw[-1] not in out:
        out.append(allw[-1])
    return out


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------

def block_def():
    n = 0
    for q in (2, 3, 4):
        for d in (q, 2 * q, 3 * q):
            for G in (d + 1, 5 * d + 1, 7 * d + 2):
                for k in sorted({x for x in (q, 2 * q, G - 1) if 1 <= x < G}):
                    m = G + d
                    for p in words(q):
                        mm, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
                        demand("DEF m", mm, m)
                        exact = defect_by_definition(q, d, G, k, p)
                        for s in range(1, m):
                            demand("DEF formula", defect_by_formula(m, w, b, s), exact[s])
                            n += 1
    return n


def block_slip():
    n = 0
    nonzero_sign = 0
    for q in (2, 3, 4, 5):
        for d in (q, 2 * q):
            for G in (d + 1, 5 * d + 2):
                rho = G % q
                for k in range(q, G, q):
                    K = G - k
                    for p in words(q):
                        m, rho2, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
                        demand("SLIP rho", rho2, rho)
                        for j in range(d):
                            demand("SLIP start", b[j], Delta[j])
                        for x in range(K, G):
                            # holds for every p, not only on the stratum
                            demand("SLIP end", b[d + x], -Delta[(x - rho) % d])
                            if any(Delta) and rho:
                                nonzero_sign += 1
                        for x in range(K):
                            if cut(p, gcd(q, k)) == 0:
                                demand("SLIP zero", b[d + x], 0)
                        n += G
                    if K < 0:
                        raise AuditError("SLIP K negative")
    demand("SLIP nondegenerate", nonzero_sign > 0, True)
    return n


def _split_family():
    for q in (2, 3, 4, 5):
        for d in (q, 2 * q):
            Gs = sorted({g for g in (q + 1, 2 * q + 1, 5 * d + 1, 7 * d + 2, d - 1)
                         if g >= q + 1})
            for G in Gs:
                for k in range(q, G, q):
                    yield q, d, G, k


def block_vanish():
    counts = {"START": 0, "TAIL": 0, "CROSS": 0, "KEDGE": 0}
    for q, d, G, k in _split_family():
        K = G - k
        m = G + d
        rho = G % q
        for p in words(q):
            mm, rho2, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            exact = defect_by_definition(q, d, G, k, p)
            cr = cut(p, rho)
            for s in range(1, K + q + 1):
                ls, qs, lt, qt, qst, qts = split(m, w, b, d, k, s)
                demand("START", ls + qs, 0)
                demand("TAIL", lt + qt, 0)
                if s <= K:
                    demand("CROSS st", qst, 0)
                    demand("CROSS ts", qts, 0)
                    demand("KEDGE prefix", exact[s], 0)
                if s == K + q:
                    demand("CROSS edge", qst, -cr)
                    demand("CROSS edge ts", qts, 0)
                    demand("KEDGE edge", exact[s], -cr)
                counts["START"] += 1
                counts["TAIL"] += 1
                counts["CROSS"] += 1
                counts["KEDGE"] += 1
    return counts


def block_kedge_kq():
    """Theorem K-EDGE at k = q, which the packet theorem scan omits."""
    n = 0
    for q in (2, 3, 4, 5):
        for d in (q, 2 * q, 3 * q):
            for G in (3 * q + 1, 5 * d + 1, 7 * d + 2):
                k = q
                K = G - k
                rho = G % q
                for p in words(q):
                    exact = defect_by_definition(q, d, G, k, p)
                    cr = cut(p, rho)
                    for s in range(1, K + 1):
                        demand("KEDGEQ prefix", exact[s], 0)
                        n += 1
                    demand("KEDGEQ edge", exact[K + q], -cr)
                    n += 1
    # a sample at larger q
    for q in (6, 7, 8):
        for d in (q, 2 * q):
            for G in (5 * d + 1, 7 * d + 3):
                for k in range(q, G, q):
                    K = G - k
                    rho = G % q
                    for p in sampled_words(q):
                        exact = defect_by_definition(q, d, G, k, p)
                        cr = cut(p, rho)
                        for s in range(1, K + 1):
                            demand("KEDGEQ sample prefix", exact[s], 0)
                            n += 1
                        demand("KEDGEQ sample edge", exact[K + q], -cr)
                        n += 1
    return n


def block_arrays():
    """The two exactly pinned D prefixes of the note, recomputed."""
    pinned = [
        (4, 4, 21, 8, (1, 0, 1, 1),
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 2, -4, 2, 0, 3]),
        (3, 6, 22, 9, (1, 1, 0),
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 2, -4, 2, 3, -6, 3, 4, -8, 4, 5]),
    ]
    n = 0
    for q, d, G, k, p, want in pinned:
        got = defect_by_definition(q, d, G, k, p)
        demand("ARRAYS %r" % (p,), got[:len(want)], want)
        n += 1
    return n


def block_coro(min_k=2):
    n = 0
    for q in (2, 3, 4, 5):
        for d in (q, 2 * q):
            for G in (5 * d + 1, 6 * d + 1):
                for k in range(min_k * q, G, q):
                    rho = G % q
                    for p in words(q):
                        exact = defect_by_definition(q, d, G, k, p)
                        if all(exact[s + q] - exact[s] == 0 for s in range(1, G - q)):
                            m, rho2, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
                            demand("CORO cut", cut(p, rho), 0)
                            demand("CORO b", b, [0] * m)
                            n += 1
    return n


def block_dzero():
    n = 0
    for q in (2, 3, 4):
        for d in (q, 2 * q):
            for G in (d + 1, 5 * d + 1, 6 * d + 2):
                for k in range(q, G, q):
                    for p in words(q):
                        exact = defect_by_definition(q, d, G, k, p)
                        m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
                        full_zero = all(exact[s] == 0 for s in range(1, m + 1))
                        b_zero = all(x == 0 for x in b)
                        divides = gcd(q, gcd(k, G)) % minperiod(p) == 0
                        demand("DZERO full=b", full_zero, b_zero)
                        demand("DZERO full=locus", full_zero, divides)
                        n += 1
    return n


def block_locus():
    n = 0
    for q in (2, 3, 4):
        for d in (q, 2 * q):
            for G in (d + 1, 5 * d + 1, 6 * d + 2):
                for k in range(q, G, q):
                    g12 = gcd(q, gcd(k, G))
                    for p in words(q):
                        if minperiod(p) == 0 or g12 % minperiod(p) != 0:
                            continue
                        exact = defect_by_definition(q, d, G, k, p)
                        for s in range(1, G - q):
                            demand("LOCUS E", exact[s + q] - exact[s], 0)
                            n += 1
    return n


# ---------------------------------------------------------------------------
# mutations of this verifier's own checks
# ---------------------------------------------------------------------------

def _must_fail(tag, fn):
    try:
        fn()
    except AuditError:
        return 1
    raise AuditError("mutation survived: " + tag)


def mutations():
    n = 0

    def start_no_wrap():
        q, d, G, k, s = 3, 6, 31, 6, 2
        for p in words(q):
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            bad = sum(b[j] * (p[(j - s) % q] if j < s else w[(j - s) % m])
                      + b[j] * w[(j + s) % m] for j in range(d))
            qs = sum(b[j] * b[j + s] for j in range(d) if j + s < d)
            demand("M start wrap", bad + qs, 0)

    n += _must_fail("start_no_wrap", start_no_wrap)

    def start_short_quad():
        q, d, G, k, s = 3, 6, 31, 6, 2
        for p in words(q):
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            ls = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(d))
            qs = sum(b[j] * b[j + s] for j in range(d) if j + s < d - 1)
            demand("M start quad", ls + qs, 0)

    n += _must_fail("start_short_quad", start_short_quad)

    def tail_quad_from_s():
        q, d, G, k, s = 3, 3, 16, 6, 5
        for p in words(q):
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            lt = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m])
                     for j in range(m - k, m))
            qt = sum(b[j] * b[j + s] for j in range(m - k, m)
                     if j + s < m and j >= m - k + s)
            demand("M tail quad", lt + qt, 0)

    n += _must_fail("tail_quad_from_s", tail_quad_from_s)

    def tail_sign_plus():
        q, d, G, k, s = 4, 4, 21, 8, 3
        K = G - k
        rho = G % q
        for p in words(q):
            m, rho2, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            lt = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m])
                     for j in range(m - k, m))
            qt = sum(b[j] * b[j + s] for j in range(m - k, m) if j + s < m)
            # corrupt the tail values only
            bad_b = {m - r: Delta[r % d] for r in range(1, k + 1)}
            bad = lt - sum((b[j] - bad_b[j]) * (w[(j - s) % m] + w[(j + s) % m])
                           for j in bad_b) + qt
            demand("M tail sign", bad, 0)

    n += _must_fail("tail_sign_plus", tail_sign_plus)

    def cross_wrong_cut():
        q, d, G, k = 4, 4, 21, 8
        K = G - k
        s = K + q
        m = G + d
        rho = G % q
        for p in words(q):
            m, rho2, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            qst = sum(b[j] * b[j + s] for j in range(d)
                      if j + s < m and j + s >= m - k)
            demand("M cross cut", qst, -cut(p, (rho + 1) % q))

    n += _must_fail("cross_wrong_cut", cross_wrong_cut)

    def cross_boundary_strict():
        q, d, G, k = 3, 3, 16, 6
        K = G - k
        s = K + q
        m = G + d
        for p in words(q):
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            qst = sum(b[j] * b[j + s] for j in range(d)
                      if j + s < m and j + s > m - k)
            demand("M cross bound", qst, -cut(p, rho))

    n += _must_fail("cross_boundary_strict", cross_boundary_strict)

    def edge_checked_against_zero():
        q, d, G, k = 4, 4, 21, 8
        K = G - k
        for p in words(q):
            exact = defect_by_definition(q, d, G, k, p)
            demand("M edge zero", exact[K + q], 0)

    n += _must_fail("edge_checked_against_zero", edge_checked_against_zero)

    def edge_at_K():
        q, d, G, k = 3, 3, 16, 6
        K = G - k
        rho = G % q
        for p in words(q):
            exact = defect_by_definition(q, d, G, k, p)
            demand("M edge at K", exact[K], -cut(p, rho))

    n += _must_fail("edge_at_K", edge_at_K)

    def coro_wrong_cut():
        q, d, G, k = 4, 4, 21, 8
        rho = G % q
        for p in words(q):
            exact = defect_by_definition(q, d, G, k, p)
            if all(exact[s + q] - exact[s] == 0 for s in range(1, G - q)):
                m, rho2, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
                demand("M coro cut", cut(p, rho), 1)
                demand("M coro b", b, [0] * m)

    n += _must_fail("coro_wrong_cut", coro_wrong_cut)

    def circular_quadratic():
        q, d, G, k = 3, 3, 17, 4
        m = G + d
        for p in words(q):
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            exact = defect_by_definition(q, d, G, k, p)
            for s in range(1, m):
                lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m])
                          for j in range(m))
                circ = sum(b[j] * b[(j + s) % m] for j in range(m))
                demand("M circular", lin + circ, exact[s])

    n += _must_fail("circular_quadratic", circular_quadratic)

    def linear_sign():
        q, d, G, k = 3, 3, 17, 4
        m = G + d
        for p in words(q):
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            exact = defect_by_definition(q, d, G, k, p)
            for s in range(1, m):
                lin = sum(b[j] * (w[(j - s) % m] - w[(j + s) % m])
                          for j in range(m))
                quad = sum(b[j] * b[j + s] for j in range(m - s))
                demand("M linear", lin + quad, exact[s])

    n += _must_fail("linear_sign", linear_sign)

    def dzero_wrong_gcd():
        q, d, G, k = 4, 4, 21, 2
        for p in words(q):
            exact = defect_by_definition(q, d, G, k, p)
            m, rho, w, P, v, z, b, Delta = normal_form(q, d, G, k, p)
            full_zero = all(exact[s] == 0 for s in range(1, m + 1))
            wrong = gcd(q, k) % minperiod(p) == 0
            demand("M dzero gcd", full_zero, wrong)

    n += _must_fail("dzero_wrong_gcd", dzero_wrong_gcd)

    return n


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv):
    mutate = "--mutate" in argv
    counts = {}
    counts["DEF"] = block_def()
    counts["SLIP"] = block_slip()
    vanish = block_vanish()
    counts["START"] = vanish["START"]
    counts["TAIL"] = vanish["TAIL"]
    counts["CROSS"] = vanish["CROSS"]
    counts["KEDGE"] = vanish["KEDGE"]
    counts["KEDGEQ"] = block_kedge_kq()
    counts["CORO"] = block_coro(2)
    counts["COROKQ"] = block_coro(1)
    counts["DZERO"] = block_dzero()
    counts["LOCUS"] = block_locus()
    counts["ARRAYS"] = block_arrays()
    counts["total"] = sum(v for key, v in counts.items() if key != "total")
    for key in sorted(counts):
        print("%-8s %d" % (key, counts[key]))
    for key in ("DEF", "SLIP", "START", "TAIL", "CROSS", "KEDGE", "KEDGEQ",
                "CORO", "COROKQ", "DZERO", "LOCUS", "total"):
        demand("pin " + key, counts[key], PINS[key])
    if mutate:
        n = mutations()
        demand("mutations", n, 12)
        print("mutations caught: %d/%d" % (n, 12))
    print("OK (%d checks)" % counts["total"])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
