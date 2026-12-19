#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-dind-506.md (#506 milestone 2, eps = 1/20).

O3, c = 2, q not dividing m: the one-step D-independence bridge and the
stratified E-FORCE certificate.

This is a FROM-SCRATCH re-implementation (no code reuse from
verify_506_x10_o3_dind.py). It re-derives every count exactly and asserts it
against an independently pinned table, so a silently reduced range fails.
Every block failure is fatal. No randomness, no floating point in decisions,
standard library only.

Design for the memory cap (< 1.5 GB peak):
  * sparse multilinear forms (dict bitmask -> int), p_i^2 = p_i;
  * evaluation vectors of length 2^q (q <= 6 -> 64 points), streamed;
  * one instance at a time, no large accumulations;
  * block A deep streams 1.8M cheap checks without retaining anything.

Usage:
    python3 verify_506_x10_o3_dind_audit.py            # default ranges
    python3 verify_506_x10_o3_dind_audit.py --deep     # extended ranges
    python3 verify_506_x10_o3_dind_audit.py --mutate   # semantic mutation tests
"""

import sys
import time
from fractions import Fraction
from itertools import product

# ---------------------------------------------------------------------------
# 1. Exact multilinear forms in p_0..p_{q-1}, dict bitmask -> int.
#    p_i^2 = p_i so a product ORs masks. The zero form is {}.
# ---------------------------------------------------------------------------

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
    return {1 << i: 1}


def evalf(form, p):
    v = 0
    for mask, c in form.items():
        t = c
        mm = mask
        i = 0
        while mm:
            if mm & 1:
                t *= p[i]
            mm >>= 1
            i += 1
        v += t
    return v


def evvec(form, q):
    """Values of the form on all 2^q binary points, lexicographic order."""
    out = []
    for p in product((0, 1), repeat=q):
        out.append(evalf(form, p))
    return tuple(out)


# ---------------------------------------------------------------------------
# 2. The c = 2 normal form bundle (from the note's Sec. 1).
#    m = G + d,  K = G - k,  d = q D0,  G = q T + rho (0 <= rho < q)
#    w_t = p_{t mod q},  b = Delta ++ e,
#    Delta_j = p_{j+rho} - p_j,
#    e_t = f_k(t) (t < K), f_{k-rho}(t) (t >= K),
#    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}
# ---------------------------------------------------------------------------

def build_bundle(q, d, G, k, rho, mut=None):
    m = G + d
    K = G - k
    pv = [ml_var(i) for i in range(q)]

    def pw(t):
        return pv[t % q]

    def delta(a):
        v = ml_sub(pw(a + rho), pw(a))
        return v if mut != "delta_sign" else ml_sub(pw(a), pw(a + rho))

    def f(a, t):
        return ml_sub(pw(t + a), pw(t))

    b = [delta(j) for j in range(d)]
    for t in range(G):
        if mut == "runs_shift":
            b.append(f(k, t))
        else:
            b.append(f(k, t) if t < K else f(k - rho, t))
    return m, b


def D_form(q, d, G, k, rho, s, mut=None):
    m, b = build_bundle(q, d, G, k, rho, mut=mut)
    pv = [ml_var(i) for i in range(q)]
    w = [pv[t % q] for t in range(m)]
    res = {}
    for j in range(m):
        res = ml_add(res, ml_mul(b[j], ml_add(w[(j - s) % m], w[(j + s) % m])))
    if mut == "drop_auto":
        return res
    for j in range(m - s):
        res = ml_add(res, ml_mul(b[j], b[j + s]))
    return res


def E_form(q, d, G, k, rho, s, mut=None):
    if mut == "E_shift":
        return ml_sub(D_form(q, d, G, k, rho, s + q + 1), D_form(q, d, G, k, rho, s))
    return ml_sub(D_form(q, d, G, k, rho, s + q), D_form(q, d, G, k, rho, s))


# ---------------------------------------------------------------------------
# 3. The definitional circular n_11 defect (no formula).
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# 4. Helpers.
# ---------------------------------------------------------------------------

def minperiod(word):
    q = len(word)
    for t in range(1, q + 1):
        if q % t == 0 and all(word[i] == word[i % t] for i in range(q)):
            return t
    return q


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
    """Minimal admissible L: 5m < 6L, L <= G, L >= 2."""
    m = G + d
    return max(2, 5 * m // 6 + 1, m - G)


def proportional(a, b):
    """c with a = c b (as value vectors), or None; b nonzero."""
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


def span_contains(vectors, target):
    """Exact: is target in the Q-span of vectors (equal-length int tuples)?"""
    n = len(target)
    ncols = len(vectors)
    M = [[Fraction(vectors[j][i]) for j in range(ncols)] + [Fraction(target[i])]
         for i in range(n)]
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
                M[i] = [a - f * bb for a, bb in zip(M[i], M[r])]
        r += 1
        if r == n:
            break
    for i in range(n):
        if all(M[i][j] == 0 for j in range(ncols)) and M[i][ncols] != 0:
            return False
    return True


# ---------------------------------------------------------------------------
# 5. Independently pinned expected values (re-derived by running this file,
#    then transcribed here so any silent range reduction fails the run).
# ---------------------------------------------------------------------------

PINS = {
    # Block A: number of definitional defect comparisons
    "A_default": 91608,
    "A_deep": 1824832,
    # Block B: (inside_equal_count, outside_count, outside_equal_count,
    #           first_outside_failure (q,d,G,k,rho,s) or None)
    "B_default": (39791, 53123, 28160, (3, 3, 20, 1, 2, 20)),
    "B_deep": (23048, 32424, 13228, (3, 3, 20, 1, 2, 20)),
    # Block C: (inside_equal_count, outside_count, outside_diff_count,
    #           first_outside_diff (q,d,G,k,rho,s) or None)
    "C_default": (1831, 2622, 625, (2, 2, 14, 1, 0, 13)),
    "C_deep": (11527, 16932, 5259, (2, 2, 14, 1, 0, 13)),
    # Block D: (instances, zeros, nonconst, primitive, rho0, rho1, maxZ,
    #           union_viol tuple sorted, strata tuple sorted)
    "D_default": (934, 1972, 104, 0, 836, 1136, 4, (),
                  (((2, 1), 208), ((3, 1), 630), ((4, 1), 1030), ((4, 2), 104))),
    # NOTE (repair R-O3D-1): the note's row 12 states the first q=6
    # union-of-strata violation is (6,6,38,9,37); independent recomputation
    # gives (6,6,38,3,37) at stratum 3 (4 of the 6 period-3 words in Z).
    "D_deep": (905, 2090, 280, 0, 662, 1428, 8, ((6, 6),),
               (((2, 1), 66), ((3, 1), 198), ((4, 1), 346), ((4, 2), 40),
                ((5, 1), 524), ((6, 1), 676), ((6, 2), 120), ((6, 3), 120))),
    # Block E: (instances, certified, single-multiplier hits)
    "E_default": (2362, 2362, 28534),
    "E_deep": (806, 806, 8691),
    # Block F: (symmetry checks, first counterexample (q,d,G,k,s) or None)
    "F_default": (6132, (2, 2, 14, 1, 1)),
    "F_deep": (51060, (2, 2, 14, 1, 1)),
}

# Exact single-multiplier pins: (q,d,G,k,L,s) -> c with E_s = c sep_{q/ell}
CERT_PINS = {
    (2, 2, 14, 1, 14, 1): Fraction(1),
    (3, 3, 16, 2, 16, 2): Fraction(1, 2),
    (4, 4, 21, 19, 21, 3): Fraction(1),
    (4, 4, 27, 25, 26, 3): Fraction(-1),
    (5, 5, 32, 1, 32, 2): Fraction(-1),
}


def pin(name, value):
    """Assert value against the pinned table (missing entry = not checked)."""
    if name not in PINS:
        return True
    return PINS.get(name) == value


# ---------------------------------------------------------------------------
# 6. Blocks.
# ---------------------------------------------------------------------------

DEFAULT = dict(qA=3, D0A=1, GA=12, qB=4, D0B=2, GB=20, qC=3, D0C=1, GC=12,
               qD=4, D0D=2, GD=6, qE=5, D0E=2, GE=8, qF=4, D0F=1, GF=4)
DEEP = dict(qA=4, D0A=2, GA=16, qB=5, D0B=2, GB=8, qC=4, D0C=2, GC=8,
            qD=6, D0D=1, GD=6, qE=5, D0E=2, GE=3, qF=5, D0F=2, GF=4)


def block_A(cfg, mut=None, tag="default"):
    """Fast defect formula vs definitional circular n_11 difference."""
    qmax, D0max, Gspan = cfg["qA"], cfg["D0A"], cfg["GA"]
    n = 0
    for q in range(2, qmax + 1):
        pts = list(product((0, 1), repeat=q))
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                rho_def = rho
                if mut == "rho_zero":
                    rho = 0
                m = G + d
                for k in range(0, G):
                    for s in range(0, m):
                        fv = evvec(D_form(q, d, G, k, rho, s, mut=mut), q)
                        for i, p in enumerate(pts):
                            if fv[i] != D_definitional(q, d, G, k, rho_def, p, s):
                                return False, n
                            n += 1
    return pin(f"A_{tag}", n), n


def block_B(cfg, mut=None, tag="default"):
    """D_s(m+q) = D_s(m) inside s + q <= G - k; first failure outside."""
    qmax, D0max, Gspan = cfg["qB"], cfg["D0B"], cfg["GB"]
    inside = outside = outside_equal = 0
    first_fail = None
    pts_cache = {}
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + Gspan):
                rho = G % q
                pts = pts_cache.setdefault(q, list(product((0, 1), repeat=q)))
                for k in range(1, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    cond_k_ok = True
                    b0 = D_form  # placeholder; build per s
                    for s in range(1, G + 1):
                        eq = (evvec(D_form(q, d, G, k, rho, s), q) ==
                              evvec(D_form(q, d, G + q, k, rho, s), q))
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
                                v0 = evvec(D_form(q, d, G, k, rho, s), q)
                                v1 = evvec(D_form(q, d, G + q, k, rho, s), q)
                                i = next(i for i in range(len(v0)) if v0[i] != v1[i])
                                p = pts[i]
                                if (D_definitional(q, d, G, k, rho, p, s) ==
                                        D_definitional(q, d, G + q, k, rho, p, s)):
                                    return False, ("definitional mismatch", first_fail)
    data = (inside, outside, outside_equal, first_fail)
    return pin(f"B_{tag}", data), data


def block_C(cfg, mut=None, tag="default"):
    """Lemma M-IND: E_s(m+q) = E_s(m) for G >= s + q + k."""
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
                    for s in range(1, m - q):
                        e0 = evvec(E_form(q, d, G, k, rho, s), q)
                        e1 = evvec(E_form(q, d, G + q, k, rho, s), q)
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
    """Common zero set of the E_s: no primitive zero, strata union stats."""
    qmax, D0max, Gspan = cfg["qD"], cfg["D0D"], cfg["GD"]
    inst = zeros = nonconst = prim = zrho0 = zrho1 = maxz = 0
    union_viol = {}
    strata = {}
    for q in range(2, qmax + 1):
        pts = list(product((0, 1), repeat=q))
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
                        vecs = [evvec(E_form(q, d, G, k, rho, s), q)
                                for s in range(1, L - q)]
                        Z = [pts[i] for i in range(len(pts))
                             if all(v[i] == 0 for v in vecs)]
                        Zs = set(Z)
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
                        mps = {minperiod(p) for p in Z}
                        if any(not STR[t] <= Zs for t in mps):
                            union_viol[q] = union_viol.get(q, 0) + 1
    data = (inst, zeros, nonconst, prim, zrho0, zrho1, maxz,
            tuple(sorted(union_viol.items())), tuple(sorted(strata.items())))
    return pin(f"D_{tag}", data), data


def block_E(cfg, mut=None, tag="default"):
    """Stratified certificates: sep_{q/ell} in span{E_s} mod (p_i^2 - p_i).

    Re-derives the plain-certificate impossibility at (4,4,27,25,26):
    at p = 0101 every E_s vanishes and cut_A = 4, so no certificate of any
    degree exists; and there the zero set is exactly the 2-periodic stratum.
    """
    qmax, D0max, Gspan = cfg["qE"], cfg["D0E"], cfg["GE"]
    inst = cert = hits = 0
    for (q, d, G, k, L, s), want in sorted(CERT_PINS.items()):
        t = maximal_proper_divisors(q)[0]
        target = evvec(cut_ml(q, t), q)
        c = proportional(evvec(E_form(q, d, G, k, G % q, s), q), target)
        if c != want:
            return False, ("cert-pin", q, d, G, k, L, s, c)
    for q in range(2, qmax + 1):
        mp = maximal_proper_divisors(q)
        if len(mp) != 1:
            continue
        t = q if mut == "sep_q" else mp[0]
        target = evvec(cut_ml(q, t), q)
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
                        vecs = [evvec(E_form(q, d, G, k, rho, s, mut=mut), q)
                                for s in range(1, L - q)]
                        witness = False
                        for sidx, es in enumerate(vecs, start=1):
                            c = proportional(es, target)
                            if c not in (None, 0):
                                hits += 1
                                witness = True
                                want = CERT_PINS.get((q, d, G, k, L, sidx))
                                if want is not None and c != want:
                                    return False, ("cert-pin", q, d, G, k, L, sidx, c)
                        if witness or span_contains(vecs, target):
                            cert += 1
    # plain-certificate impossibility + exact zero set at the counterexample
    q, d, G, k, L = 4, 4, 27, 25, 26
    rho = G % q
    pts = list(product((0, 1), repeat=q))
    p = (0, 1, 0, 1)
    i = pts.index(p)
    if any(evvec(E_form(q, d, G, k, rho, s), q)[i] != 0 for s in range(1, L - q)):
        return False, ("counterexample is not a zero",)
    if evvec(cut_ml(q, k), q)[i] != 4:
        return False, ("cut_A at the counterexample is not 4",)
    Z = {p for p in pts
         if all(evvec(E_form(q, d, G, k, rho, s), q)[pts.index(p)] == 0
                for s in range(1, L - q))}
    if Z != {p for p in pts if minperiod(p) <= 2}:
        return False, ("zero set at the counterexample is not the 2-periodic stratum",
                       sorted(Z))
    data = (inst, cert, hits)
    if cert != inst:
        return False, ("not every scanned instance is certified", data)
    return pin(f"E_{tag}", data), data


def block_F(cfg, mut=None, tag="default"):
    """The naive symmetry D_s = D_{m-s} is false (form level).

    With mut="sym_assert" the statement is negated: require D_s == D_{m-s}
    for every s (the opposite of the recorded result). This must fail at the
    first counterexample -- a statement-level mutation.
    """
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
                    for s in range(1, m):
                        n += 1
                        d0 = evvec(D_form(q, d, G, k, rho, s), q)
                        dm = evvec(D_form(q, d, G, k, rho, m - s), q)
                        if mut == "sym_assert":
                            if d0 != dm:
                                return False, ("symmetry asserted but false", q, d, G, k, s)
                        elif d0 != dm and first is None:
                            first = (q, d, G, k, s)
    data = (n, first)
    return pin(f"F_{tag}", data), data


BLOCKS = dict(A=block_A, B=block_B, C=block_C, D=block_D, E=block_E, F=block_F)


# ---------------------------------------------------------------------------
# 7. Semantic mutation tests (statement-level, beyond the packet's 8).
# ---------------------------------------------------------------------------

MUTATIONS = [
    # (block, mutation, small config, kind)  kind in {"fail", "change"}
    # "fail": the block must fail on the mutation (semantic mutation caught).
    # "change": the reported data must change (range narrowing).
    ("A", "rho_zero", dict(qA=2, D0A=1, GA=4), "fail"),
    ("A", "delta_sign", dict(qA=2, D0A=1, GA=4), "fail"),
    ("A", "drop_auto", dict(qA=2, D0A=1, GA=4), "fail"),
    ("A", "runs_shift", dict(qA=2, D0A=1, GA=4), "fail"),
    ("B", "cond_lt", dict(qB=2, D0B=1, GB=4), "change"),
    ("D", "prim_ge", dict(qD=2, D0D=1, GD=4), "fail"),
    ("E", "sep_q", dict(qE=4, D0E=1, GE=2), "fail"),
    ("E", "E_shift", dict(qE=4, D0E=1, GE=2), "fail"),
    # Statement-level mutations (beyond the packet's 8 semantic ones):
    ("F", "sym_assert", dict(qF=2, D0F=1, GF=4), "fail"),
]


def run_mutations():
    caught = 0
    total = 0
    for block, mut, small, kind in MUTATIONS:
        total += 1
        if kind == "change":
            ok0, data0 = BLOCKS[block](small, tag="mut")
            ok1, data1 = BLOCKS[block](small, mut=mut, tag="mut")
            hit = ok0 and ok1 and (data1 != data0)
            msg = f"data changed {data0} -> {data1}" if hit else f"SURVIVED ({data1})"
        else:
            ok, _ = BLOCKS[block](small, mut=mut, tag="mut")
            hit = not ok
            msg = "caught (block failed)" if hit else "SURVIVED"
        status = "OK" if hit else "MISSED"
        print(f"  mutation {block}:{mut}: {msg}  [{status}]")
        caught += hit
    return caught, total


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
