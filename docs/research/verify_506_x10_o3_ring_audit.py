#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-ring-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for the audit by a different agent; no code is shared
with the packet verifier verify_506_x10_o3_ring.py.  Words are plain Python
lists of 0/1 ints (never bitmask words in the E-ID and cut blocks), the defect
is the definitional circular n_11 difference on S = w + v + z and T = w + w,
and the span of the E_s is decided on *evaluation vectors* over every binary
q-periodic p (a different method from the packet's symbolic matrix rank).
Standard library only, exact integers and Fractions, no randomness, no
floating point in any decision.

Blocks
  A   Lemma E-ID at every in-scope instance, every u (including 0), every k,
      every 0 <= s <= G-q.  Default m <= 24, --wide m <= 30, --deep m <= 32.
  B   The binarity boundary: B1 every binary anagram z of P in the complete
      range m <= 16 (space cap 800), B2 the non-binary gap-word witness,
      B3 a pinned anagram that is not a rotation.
  C   The ring form of E-ID at the packet's three pins (own Laurent
      dictionaries) and its exact term-by-term equivalence with E-ID.
  D   The span statement: cut_A in the Q-span of {E_s : 1 <= s <= L-q-1},
      decided by exact elimination on the values at all binary p.
  E   A single proportional witness E_s = c cut_A, c != 0, same instances;
      the two pinned coefficients are asserted exactly.
  F   The semantic content at the pins: the zero sets of E_s and cut_A on
      all binary p coincide.
  H   Lemma CUT-JQ against the definitional defect, m <= 16.
  I   The false general identities D_{jq} = -j cut_A and E_{jq} = -cut_A:
      an exact counterexample for each (and the true rho = 0 subcase E_q).
  G   (--mutate) statement-level self-tests: every deliberately wrong
      variant of a checked statement must be rejected by the same code path.
"""

import itertools
import math
import sys
import time
from fractions import Fraction as Fr
from operator import mul

FLAGS = set(sys.argv[1:])
WIDE = "--wide" in FLAGS
DEEP = "--deep" in FLAGS
MUTATE = "--mutate" in FLAGS

T0 = time.time()

# ---------------------------------------------------------------------------
# words as flat lists


def inf_period(u, d):
    """Minimal period of the infinite word u^infty (divides d)."""
    for q in range(1, d + 1):
        if d % q:
            continue
        if all(u[i] == u[i % q] for i in range(d)):
            return q
    return d


def finite_period(u):
    """Minimal period of the finite word u in the weak sense w[i] = w[i+p]."""
    n = len(u)
    for p in range(1, n + 1):
        if all(u[i] == u[i + p] for i in range(n - p)):
            return p
    return n


def n11(X, s):
    """Circular 1-1 pair count at lag s of a binary word (list)."""
    N = len(X)
    s %= N
    if s == 0:
        return sum(X)
    return sum(map(mul, X, X[s:] + X[:s]))


def rot(P, k):
    G = len(P)
    k %= G
    if k == 0:
        return list(P)
    return P[k:] + P[:k]


def instance(m, d, u):
    """Normal-form data from the d-periodic word p = u^infty."""
    G = m - d
    q = inf_period(u, d)
    rho = G % q
    p = [u[t % d] for t in range(m + q)]
    w = p[:m]
    P = w[:G]
    v = w[G:m]
    Delta = [p[j + rho] - p[j] for j in range(q)]
    return dict(m=m, d=d, G=G, q=q, rho=rho, p=p, w=w, P=P, v=v, Delta=Delta)


def defects(S, T, G):
    return [n11(S, s) - n11(T, s) for s in range(G + 1)]


def eid_residual(inst, k, z=None):
    """Yield (s, lhs, rhs) for every 0 <= s <= G-q; z defaults to rot_k(P)."""
    G, q, w, P, v, Delta = (inst[x] for x in ("G", "q", "w", "P", "v", "Delta"))
    if z is None:
        z = rot(P, k)
    S = w + v + z
    T = w + w
    D = defects(S, T, G)
    e = [z[t] - P[t] for t in range(G)]
    C = [sum(e[t] * e[t + x] for t in range(G - x)) for x in range(G + 1)]
    for s in range(G - q + 1):
        dl = sum(Delta[j] * (e[s + j] - e[G - s - q + j]) for j in range(q))
        yield s, D[s + q] - D[s], C[s + q] - C[s] + dl


def eid_holds(inst, k, z=None):
    bad = [s for s, lhs, rhs in eid_residual(inst, k, z) if lhs != rhs]
    return (not bad), (bad[0] if bad else None)


def in_scope(m, L, d):
    G = m - d
    return L <= G and 5 * m < 6 * L


def scan_A(mmax, hold=True):
    """Count E-ID checks; optionally stop at the first failure.

    Returns (total, cases, first_fail, zero_u, per_m) where per_m maps
    m -> [all checks, checks with u = 0].
    """
    total = 0
    cases = 0
    first_fail = None
    zero_u = 0
    per_m = {}
    for m in range(7, mmax + 1):
        all_m = 0
        zero_m = 0
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if not in_scope(m, L, d):
                    continue
                for um in range(0, 1 << d):
                    u = [(um >> i) & 1 for i in range(d)]
                    inst = instance(m, d, u)
                    for k in range(G):
                        ok, bad = eid_holds(inst, k)
                        cnt = G - inst["q"] + 1
                        if um == 0:
                            zero_u += cnt
                            zero_m += cnt
                        if not ok:
                            first_fail = (m, L, d, um, k, bad)
                            if hold:
                                return total, cases, first_fail, zero_u, per_m
                        total += cnt
                        all_m += cnt
                        cases += 1
        per_m[m] = [all_m, zero_m]
    return total, cases, first_fail, zero_u, per_m


# ---------------------------------------------------------------------------
# block B: binarity boundary


def anagram_scan(mmax, cap=800, hold=True):
    checks = 0
    insts = 0
    nonrot = 0
    for m in range(7, mmax + 1):
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if not in_scope(m, L, d):
                    continue
                for um in range(0, 1 << d):
                    u = [(um >> i) & 1 for i in range(d)]
                    inst = instance(m, d, u)
                    P = inst["P"]
                    ones = sum(P)
                    if math.comb(G, ones) > cap:
                        continue
                    for idx in itertools.combinations(range(G), ones):
                        z = [0] * G
                        for t in idx:
                            z[t] = 1
                        if z != rot(P, 1):
                            nonrot += 1
                        ok, bad = eid_holds(inst, 0, z)
                        if not ok:
                            if hold:
                                return checks, insts, nonrot, (m, L, d, um, z, bad)
                            raise AssertionError("anagram E-ID failure")
                        checks += 1
                    insts += 1
    return checks, insts, nonrot, None


def block_B_witness():
    m, L, d, u, k = 13, 11, 2, [1, 0], 3
    inst = instance(m, d, u)
    G, q, Delta = inst["G"], inst["q"], inst["Delta"]
    S = inst["w"] + inst["v"] + rot(inst["P"], k)
    T = inst["w"] + inst["w"]
    D = defects(S, T, G)
    ep = [-1, 0, 1] + [0] * (G - 3)
    band = sum(ep[t] * ep[t + q] for t in range(G - q)) - sum(ep[t] * ep[t] for t in range(G))
    dl = sum(Delta[j] * (ep[j] - ep[G - q + j]) for j in range(q))
    return (D[q] - D[0], band + dl)


def binary_z_scan(mmax=13):
    """E-ID for every binary z (not only anagrams or rotations)."""
    checks = 0
    for m in range(7, mmax + 1):
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if not in_scope(m, L, d):
                    continue
                for um in range(0, 1 << d):
                    u = [(um >> i) & 1 for i in range(d)]
                    inst = instance(m, d, u)
                    for z in range(1 << G):
                        zz = [(z >> t) & 1 for t in range(G)]
                        ok, bad = eid_holds(inst, 0, zz)
                        assert ok, ("binary-z E-ID failure", (m, L, d, um, zz, bad))
                        checks += 1
    return checks


def block_J(mmax=20):
    """Spot checks of the imported ROT-CLS-(1) cases (not a re-audit)."""
    zero_lv = 0
    checked_11 = 0
    zeros_11 = 0
    h2_lv = 0
    for m in range(7, mmax + 1):
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if not in_scope(m, L, d):
                    continue
                h = m - L
                for um in range(0, 1 << d):
                    u = [(um >> i) & 1 for i in range(d)]
                    inst = instance(m, d, u)
                    q, rho, w, P, v = (inst[x] for x in ("q", "rho", "w", "P", "v"))
                    for k in range(G):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        z = rot(P, k)
                        S = w + v + z
                        T = w + w
                        D = defects(S, T, G)
                        lag_valid = all(D[s] == 0 for s in range(1, L))
                        if rho == 0 and lag_valid:
                            zero_lv += 1
                        if rho != 0 and h < 2 * d:
                            s0 = G - d
                            if 1 <= s0 < L:
                                checked_11 += 1
                                if D[s0] == 0:
                                    zeros_11 += 1
                        if rho != 0 and h >= 2 * d and lag_valid:
                            h2_lv += 1
    return zero_lv, checked_11, zeros_11, h2_lv


def block_B3():
    m, L, d, u = 19, 16, 3, [0, 1, 0]
    inst = instance(m, d, u)
    P = inst["P"]
    z = [1] * sum(P) + [0] * (inst["G"] - sum(P))
    assert z != rot(P, 1)
    ok, bad = eid_holds(inst, 0, z)
    return ok, bad


def block_B_finite_period():
    """The failed-approach diagnosis: q from the finite word 010 is 2, not 3."""
    u, d = [0, 1, 0], 3
    qf = finite_period(u)
    qi = inf_period(u, d)
    m, L = 19, 16
    inst = instance(m, d, u)
    P = inst["P"]
    z = [1] * sum(P) + [0] * (inst["G"] - sum(P))
    # rerun E-ID with the wrong (finite-word) period, keeping everything else.
    wrong_q = qf
    G = inst["G"]
    rho_w = G % wrong_q
    p_flat = [u[t % d] for t in range(m + wrong_q)]
    w = p_flat[:m]
    Pw = w[:G]
    v = w[G:m]
    Delta_w = [p_flat[j + rho_w] - p_flat[j] for j in range(wrong_q)]
    S = w + v + z
    T = w + w
    D = defects(S, T, G)
    e = [z[t] - Pw[t] for t in range(G)]
    C = [sum(e[t] * e[t + x] for t in range(G - x)) for x in range(G + 1)]
    bad = None
    for s in range(G - wrong_q + 1):
        dl = sum(Delta_w[j] * (e[s + j] - e[G - s - wrong_q + j]) for j in range(wrong_q))
        if D[s + wrong_q] - D[s] != C[s + wrong_q] - C[s] + dl:
            bad = s
            break
    return qf, qi, bad


# ---------------------------------------------------------------------------
# block C: ring form, own Laurent dictionaries


def ring_residual(inst, k):
    m, G, q, w, P, v, Delta = (inst[x] for x in ("m", "G", "q", "w", "P", "v", "Delta"))
    z = rot(P, k)
    e = [z[t] - P[t] for t in range(G)]
    b = [Delta[j % q] for j in range(m - G)] + e

    def poly(word):
        out = {}
        for i, c in enumerate(word):
            if c:
                out[i] = out.get(i, 0) + c
        return {i: c for i, c in out.items() if c}

    def add(a, b):
        out = dict(a)
        for i, c in b.items():
            out[i] = out.get(i, 0) + c
            if out[i] == 0:
                del out[i]
        return out

    def mul(a, b):
        out = {}
        for i, ai in a.items():
            for j, bj in b.items():
                out[i + j] = out.get(i + j, 0) + ai * bj
        return {i: c for i, c in out.items() if c}

    def rev(a):
        return {-i: c for i, c in a.items()}

    def shift(a, s):
        return {i + s: c for i, c in a.items()}

    W = poly(w)
    B = poly(b)
    E = poly(e)
    Dl = poly(Delta)
    A = add(mul(add({0: 1}, {m: 1}), add(mul(B, rev(W)), mul(rev(B), W))), mul(B, rev(B)))
    EE = mul(E, rev(E))
    lhs = mul(add({q: 1}, {0: -1}), add(A, {i: -c for i, c in EE.items()}))
    rhs = add(mul(shift(rev(E), G), Dl), {i: -c for i, c in mul(shift(E, q), rev(Dl)).items()})
    return add(lhs, {i: -c for i, c in rhs.items()}), G, q, e


def block_C_pins():
    pins = [(19, 16, 3, [1, 0, 0], 2), (23, 20, 3, [0, 1, 1], 19), (14, 12, 2, [0, 1], 1)]
    coefs = 0
    for m, L, d, u, k in pins:
        inst = instance(m, d, u)
        R, G, q, e = ring_residual(inst, k)
        for t in range(q, G + 1):
            assert R.get(t, 0) == 0, ("ring form fails", (m, L, d, u, k, t))
            coefs += 1
        # exact term-by-term equivalence with E-ID
        for s, lhs, rhs in eid_residual(inst, k):
            t = s + q
            assert R.get(t, 0) == -(lhs - rhs), ("ring/E-ID equivalence fails", t)
    return coefs


# ---------------------------------------------------------------------------
# blocks D/E/F: the span statement by evaluation vectors


def p_values(q, d, G, k, L):
    """Values of E_s (s = 1..L-q-1) and cut_A at every binary q-periodic p."""
    Es = [[] for _ in range(L - q - 1)]
    tgt = []
    for mask in range(1 << q):
        p = [(mask >> i) & 1 for i in range(q)]
        w = [p[t % q] for t in range(G + d)]
        P = w[:G]
        v = w[G:G + d]
        z = rot(P, k)
        S = w[:G + d] + z
        T = w[:G + d] + w[:G + d]
        D = defects(S, T, G)
        for idx in range(L - q - 1):
            s = idx + 1
            Es[idx].append(D[s + q] - D[s])
        tgt.append(sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q)))
    return Es, tgt


def rank(rows, ncols):
    rows = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def span_members(target, forms):
    n = len(target)
    rows = [[forms[s][i] for s in range(len(forms))] for i in range(n)]
    r0 = rank(rows, len(forms))
    aug = [rows[i] + [target[i]] for i in range(n)]
    return rank(aug, len(forms) + 1) == r0


def proportional_coeff(vec, target):
    c = None
    for a, b in zip(vec, target):
        if b == 0:
            if a != 0:
                return None
        else:
            v = Fr(a, b)
            if c is None:
                c = v
            elif c != v:
                return None
    return c


def span_cases(qmax, D0max, Tsteps):
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + Tsteps):
                for rho in range(q):
                    G = q * T + rho
                    m = G + d
                    Ls = sorted({max(2, (5 * m) // 6 + 1), G})
                    for L in Ls:
                        if not in_scope(m, L, d) or L - q - 1 < 1:
                            continue
                        for k in range(1, min(G, 2 * q + 1)):
                            if k % q == 0 or (G - k) % q == 0:
                                continue
                            out.append((q, D0, T, rho, L, k))
    return out


def block_DE(cases, want_proportional=504):
    n_span = 0
    n_prop = 0
    pins = {}
    for case in cases:
        q, D0, T, rho, L, k = case
        G = q * T + rho
        Es, tgt = p_values(q, q * D0, G, k, L)
        assert span_members(tgt, Es), ("cut_A not in span", case)
        n_span += 1
        hit = None
        for s, vec in enumerate(Es, start=1):
            c = proportional_coeff(vec, tgt)
            if c is not None and c != 0:
                hit = (s, c)
                break
        assert hit is not None, ("no proportional E_s", case)
        n_prop += 1
        if (q, D0, T, rho, k) in ((3, 1, 5, 1, 2), (6, 1, 5, 1, 2)):
            pins[(q, D0, T, rho, k, L)] = hit
    return n_span, n_prop, pins


def block_F_pins():
    checks = 0
    pins = [((3, 1, 5, 1, 16, 2), 2, Fr(1, 2)), ((6, 1, 5, 1, 31, 2), 3, Fr(1, 2))]
    for (q, D0, T, rho, L, k), s, cexp in pins:
        G = q * T + rho
        Es, tgt = p_values(q, q * D0, G, k, L)
        c = proportional_coeff(Es[s - 1], tgt)
        assert c == cexp, ("pinned coefficient changed", (q, D0, T, rho, k, s), c)
        for a, b in zip(Es[s - 1], tgt):
            assert (a == 0) == (b == 0)
            checks += 1
    return checks


# ---------------------------------------------------------------------------
# block H: Lemma CUT-JQ


def block_H(mmax=16):
    checks = 0
    for m in range(7, mmax + 1):
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if not in_scope(m, L, d):
                    continue
                for um in range(0, 1 << d):
                    u = [(um >> i) & 1 for i in range(d)]
                    inst = instance(m, d, u)
                    q, rho, w, P, v, p = (inst[x] for x in ("q", "rho", "w", "P", "v", "p"))
                    Qrho = sum(abs(p[c] - p[c + rho]) for c in range(q))
                    for k in range(G):
                        z = rot(P, k)
                        y = v + z
                        S = w + v + z
                        T = w + w
                        for j in range(1, (m - 1) // q + 1):
                            s = j * q
                            if s >= m:
                                break
                            D = n11(S, s) - n11(T, s)
                            Y1 = sum(abs(y[t] - y[t + s]) for t in range(m - s))
                            c1 = sum(abs(w[m - s + a] - y[a]) for a in range(s))
                            c2 = sum(abs(y[m - s + a] - w[a]) for a in range(s))
                            assert 2 * D == -Y1 + 2 * j * Qrho - c1 - c2, ("CUT-JQ fails", (m, L, d, um, k, j))
                            checks += 1
    return checks


# ---------------------------------------------------------------------------
# block I: the false general identities


def cut_A_word(p, k):
    q = len(p)
    return sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))


def block_I():
    """Exact counterexamples: D_{jq} = -j cut_A and E_{jq} = -cut_A are false."""
    q, D0, T, rho, k, p = 2, 1, 5, 1, 1, [1, 0]
    d = q * D0
    G = q * T + rho
    m = G + d
    w = [p[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = rot(P, k)
    S = w + v + z
    T2 = w + w
    D = defects(S, T2, G)
    ca = cut_A_word(p, k)
    # rho != 0: D_q != -cut_A and E_q != -cut_A.
    assert D[q] != -ca, "D_{jq} = -j cut_A was not falsified"
    assert D[2 * q] - D[q] != -ca, "E_{jq} = -cut_A was not falsified"
    bad_D = (q, D0, T, rho, k, p, D[q], -ca)
    bad_E = (q, D0, T, rho, k, p, D[2 * q] - D[q], -ca)
    # rho = 0: the subcase that is true (E-RHO0): D_q = E_q = -cut_A.
    rho0 = 0
    G0 = q * T + rho0
    m0 = G0 + d
    w0 = [p[t % q] for t in range(m0)]
    P0 = w0[:G0]
    v0 = w0[G0:m0]
    z0 = rot(P0, k)
    D0v = defects(w0 + v0 + z0, w0 + w0, G0)
    ca0 = cut_A_word(p, k)
    assert D0v[q] == -ca0 and D0v[2 * q] - D0v[q] == -ca0
    return bad_D, bad_E


# ---------------------------------------------------------------------------
# block G: statement-level self-tests


def block_G():
    results = []

    # E-ID without the Delta boundary must fail somewhere at m = 19 pin.
    m, d, u = 19, 3, [0, 1, 0]
    inst = instance(m, d, u)
    bad = False
    for k in range(inst["G"]):
        G, q, w, P, v = (inst[x] for x in ("G", "q", "w", "P", "v"))
        z = rot(P, k)
        S = w + v + z
        T = w + w
        D = defects(S, T, G)
        e = [z[t] - P[t] for t in range(G)]
        C = [sum(e[t] * e[t + x] for t in range(G - x)) for x in range(G + 1)]
        if any(D[s + q] - D[s] != C[s + q] - C[s] for s in range(G - q + 1)):
            bad = True
            break
    results.append(("E-ID without Delta", bad))

    # circular quadratic band must fail at the m = 13 witness instance.
    m, d, u, k = 13, 2, [1, 0], 3
    inst = instance(m, d, u)
    G, q, w, P, v, Delta = (inst[x] for x in ("G", "q", "w", "P", "v", "Delta"))
    z = rot(P, k)
    S = w + v + z
    T = w + w
    D = defects(S, T, G)
    e = [z[t] - P[t] for t in range(G)]
    bad = False
    for s in range(G - q + 1):
        band = sum(e[t] * e[(t + s + q) % G] for t in range(G)) - sum(
            e[t] * e[(t + s) % G] for t in range(G))
        dl = sum(Delta[j] * (e[s + j] - e[G - s - q + j]) for j in range(q))
        if D[s + q] - D[s] != band + dl:
            bad = True
            break
    results.append(("circular Q", bad))

    # the finite-word period 2 at u = 010, d = 3 makes E-ID fail (diagnosis).
    qf, qi, bad = block_B_finite_period()
    results.append(("finite-word period is caught by E-ID", qf == 2 and qi == 3 and bad is not None))

    # CUT-JQ with the sign of 2 j Q(rho) flipped must fail.
    m, d, u, k, j = 19, 3, [0, 1, 0], 1, 3
    inst = instance(m, d, u)
    G, q, rho, w, P, v, p = (inst[x] for x in ("G", "q", "rho", "w", "P", "v", "p"))
    s = j * q
    z = rot(P, k)
    y = v + z
    S = w + v + z
    T = w + w
    D = n11(S, s) - n11(T, s)
    Y1 = sum(abs(y[t] - y[t + s]) for t in range(m - s))
    c1 = sum(abs(w[m - s + a] - y[a]) for a in range(s))
    c2 = sum(abs(y[m - s + a] - w[a]) for a in range(s))
    Qrho = sum(abs(p[c] - p[c + rho]) for c in range(q))
    results.append(("CUT-JQ sign", 2 * D != -Y1 - 2 * j * Qrho - c1 - c2))

    # the span target cut_{k+1} must be outside the span at a pin.
    q, D0, T, rho, L, k = 6, 1, 5, 1, 31, 2
    G = q * T + rho
    Es, tgt = p_values(q, q * D0, G, k, L)
    wrong = []
    for mask in range(1 << q):
        pw = [(mask >> i) & 1 for i in range(q)]
        wrong.append(sum((pw[c] - pw[(c + k + 1) % q]) ** 2 for c in range(q)))
    results.append(("wrong cut target", not span_members(wrong, Es)))

    # the pinned coefficient must be 1/2, not 1/3 (q = 3 pin, s = 2).
    Es3, tgt3 = p_values(3, 3, 16, 2, 16)
    c = proportional_coeff(Es3[1], tgt3)
    results.append(("pinned coefficient 1/2", c == Fr(1, 2)))
    results.append(("pinned coefficient is not 1/3", c != Fr(1, 3)))

    # anagram block is not the rotation scan: some checked anagram is not a rotation.
    _, _, nonrot, _ = anagram_scan(16, cap=800)
    results.append(("anagram is not rotation", nonrot > 0))

    # the non-binary witness is not reproduced by the real gap word.
    m, L, d, u, k = 13, 11, 2, [1, 0], 3
    inst = instance(m, d, u)
    G, q, Delta = inst["G"], inst["q"], inst["Delta"]
    z = rot(inst["P"], k)
    e = [z[t] - inst["P"][t] for t in range(G)]
    S = inst["w"] + inst["v"] + z
    T = inst["w"] + inst["w"]
    D = defects(S, T, G)
    band = sum(e[t] * e[t + q] for t in range(G - q)) - sum(e[t] * e[t] for t in range(G))
    dl = sum(Delta[j] * (e[j] - e[G - q + j]) for j in range(q))
    results.append(("real gap word satisfies E-ID at s = 0", D[q] - D[0] == band + dl))

    for name, caught in results:
        if not caught:
            raise AssertionError("self-test not caught: " + name)
    return "%d/%d statement-level self-tests caught" % (len(results), len(results))


# ---------------------------------------------------------------------------


def main():
    mmax = 32 if DEEP else (30 if WIDE else 24)
    tA = time.time()
    total, cases, fail, zero_u, per_m = scan_A(mmax, hold=True)
    assert fail is None, ("E-ID failure", fail)
    expected = {24: (58694, 18406), 30: (240966, 57656), 32: (406744, 83231)}[mmax]
    assert (total, zero_u) == expected, ((total, zero_u), expected)
    prefix = lambda lim, i: sum(per_m[x][i] for x in per_m if x <= lim)
    # cross-checks against the earlier audited ranges and the packet's counts
    assert (prefix(18, 0), prefix(20, 0), prefix(22, 0)) == (10300, 23138, 39152)
    assert prefix(20, 0) - prefix(20, 1) == 15192
    if mmax >= 30:
        assert prefix(30, 0) - prefix(30, 1) == 183310
    hi = min(mmax, 30)
    print("A  E-ID m <= %d: %d checks over %d (instance,k) pairs (%d from u = 0; "
          "nonzero-u m <= 20: %d, m <= %d: %d)  [%.1fs]"
          % (mmax, total, cases, zero_u, prefix(20, 0) - prefix(20, 1),
             hi, prefix(hi, 0) - prefix(hi, 1), time.time() - tA))

    checks, insts, nonrot, fail = anagram_scan(16, cap=800, hold=True)
    assert fail is None, ("anagram failure", fail)
    assert (checks, insts) == (960, 38) and nonrot > 0
    print("B1 anagram E-ID m <= 16: %d checks over %d instances (%d non-rotations)"
          % (checks, insts, nonrot))
    assert block_B_witness() == (0, -2)
    print("B2 non-binary gap word: true shift 0, e-only RHS -2")
    ok, bad = block_B3()
    assert ok and bad is None
    print("B3 pinned anagram non-rotation satisfies E-ID")
    nB4 = binary_z_scan(13)
    assert nB4 == 32640
    print("B4 every binary z (not only anagrams), m <= 13: %d checks" % nB4)

    nC = block_C_pins()
    assert nC == 43
    print("C  ring form: %d coefficient identities at 3 pins" % nC)

    cases = span_cases(7 if DEEP else 6, 2, 2)
    assert len(cases) == (912 if DEEP else 504), len(cases)
    n_span, n_prop, pins = block_DE(cases)
    print("D  span of E_s contains cut_A: %d instances" % n_span)
    print("E  single proportional witness: %d instances" % n_prop)
    assert pins[(3, 1, 5, 1, 2, 16)] == (2, Fr(1, 2))
    assert pins[(6, 1, 5, 1, 2, 31)] == (3, Fr(1, 2))
    print("   pins: E_2 = cut_A/2 at q=3,d=3,G=16,k=2; E_3 = cut_A/2 at q=6,d=6,G=31,k=2")

    nF = block_F_pins()
    assert nF == 72
    print("F  zero sets agree: %d binary p checks at 2 pins" % nF)

    nH = block_H(16)
    assert nH == 5852
    print("H  CUT-JQ: %d (instance,k,j) checks" % nH)

    zero_lv, checked_11, zeros_11, h2_lv = block_J(20)
    assert (zero_lv, checked_11, zeros_11, h2_lv) == (0, 66, 0, 0)
    print("J  imports spot-checked at m <= 20: %d ROT-CLS-11 forms, %d zeros; "
          "%d lag-valid non-orbit at rho = 0; %d at h >= 2d"
          % (checked_11, zeros_11, zero_lv, h2_lv))

    bad_D, bad_E = block_I()
    print("I  counterexamples at q=%d,d=%d,G=%d,k=%d,p=%s: D_q = %s != %s;  E_q = %s != %s"
          % (bad_D[0], bad_D[0] * bad_D[1], bad_D[0] * bad_D[2] + bad_D[3], bad_D[4],
             bad_D[5], bad_D[6], bad_D[7], bad_E[6], bad_E[7]))

    if MUTATE:
        print("G  " + block_G())

    print("OK  [%.1fs total]" % (time.time() - T0))


if __name__ == "__main__":
    main()
