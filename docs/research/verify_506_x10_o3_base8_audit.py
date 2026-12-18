#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-base8-506.md
(#506 milestone 2, exactly eps = 1/20, O3, c = 2, q not dividing m).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o3_base8.py.  A q-periodic binary word p is a tuple
of q letters.  The defect is the *definitional* pair count
    D_s = n_11(S, s) - n_11(T, s)
on the two length-2m circular words S = w + v + z and T = w + w, with
w = the length-m prefix of p^inf, P = w[:G], v = w[G:m], z = rot_k(P) and
s = G - d; no algebraic normal form is used to evaluate it.  The packet
verifier evaluates the C2-DEFECT formula, extracts the quadratic form by
polarization and sums subsets recursively.

Blocks (each range is pinned by an exact form count, so a reduced range
fails the run):
  S  SLIP-ZERO at rho = 0 (the base at rho = 0): D = -(T-D0) cut_A,
     D <= 0 and the kernel, including the boundary m = 6d.
  W  WINDOW-BASE: (iii) the window at 5D0+1 is the base minus cut_A;
     (ii) the fixed-k T-difference; (i) the fixed-K monotonicity and its
     equality case; (iv) the domination of every window point T* by the
     window at T = 5D0+1, over the full T* range [3D0, T-2D0].
  M  MID-CLOSED at rho = 0 (unconditional there), on the middle range.
  C  CORNER-G at d = q by a method different from both the proof and the
     packet verifier: the definitional defect, identity and both
     directions of the equality case.
  K  COMP-INV D(1-p) = D(p), zero row sums, and the cut criterion.
  B  BASE-1 and the base at T = 5D0 on reduced ranges (labels only).
  J  E-ID by a different method: the definitional lag defect and the
     direct e_t, Delta_j, over the full packet range q <= 4, 7 <= m <= 18.
  R  pinned regressions of the accepted state.

Usage:
  python3 docs/research/verify_506_x10_o3_base8_audit.py
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]


def check(cond, msg):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- words
def word(mask, q):
    return tuple((mask >> t) & 1 for t in range(q))


def prefix(p, length):
    q = len(p)
    return [p[t % q] for t in range(length)]


def minperiod(p):
    if MUT.get("period"):
        return len(p)
    q = len(p)
    for per in range(1, q + 1):
        if q % per == 0 and all(p[t] == p[t % per] for t in range(q)):
            return per
    return q


def orbit(G, k, q):
    if MUT.get("orbit"):
        return k % q != 0 and (G - k) % q != 0
    return k % q == 0 or (G - k) % q == 0


def k_invariant(p, k):
    q = len(p)
    return all(p[a] == p[(a + k) % q] for a in range(q))


def K_invariant(p, K):
    q = len(p)
    return all(p[a] == 0 or p[(a - K) % q] == 1 for a in range(q))


# ---------------------------------------------------------------- defect
def parts(m, d, k, p):
    """The normal-form words (w, P, v, z) and G."""
    G = m - d
    w = prefix(p, m)
    P = w[:G]
    v = w[G:]
    z = [P[(t + k) % G] for t in range(G)]
    return G, w, P, v, z


def defect(m, d, k, p):
    """Definitional D_{G-d} = n_11(S, s) - n_11(T, s), s = G - d."""
    G, w, P, v, z = parts(m, d, k, p)
    S = w + v + z
    T = w + w
    s = G - d
    N = 2 * m
    total = 0
    for t in range(N):
        u = (t + s) % N
        if MUT.get("swap"):
            total += T[t] * T[u] - S[t] * S[u]
        else:
            total += S[t] * S[u] - T[t] * T[u]
    return total


def defect_lag(m, d, k, p, s):
    """Definitional D_s at an arbitrary lag 0 <= s < m."""
    G, w, P, v, z = parts(m, d, k, p)
    S = w + v + z
    T = w + w
    N = 2 * m
    total = 0
    for t in range(N):
        u = (t + s) % N
        total += S[t] * S[u] - T[t] * T[u]
    return total


def cut_A(p, k):
    if MUT.get("cut"):
        k += 1
    q = len(p)
    return sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))


def e_word(m, d, k, p):
    """e_t = z_t - P_t for t in [0, G)."""
    G, w, P, v, z = parts(m, d, k, p)
    return G, [z[t] - P[t] for t in range(G)]


def delta_word(p, rho):
    q = len(p)
    return [p[(j + rho) % q] - p[j] for j in range(q)]


# ---------------------------------------------------------------- forms
def form_matrix_exact(m, d, k, q):
    """Same, keeping halves (M_ij = (D(e_i+e_j) - D(e_i) - D(e_j) + D(0))/2)."""
    base = word(0, q)
    zero = defect(m, d, k, base)
    diag = []
    for i in range(q):
        vec = [0] * q
        vec[i] = 1
        diag.append(defect(m, d, k, tuple(vec)))
    M = [[Fraction(0)] * q for _ in range(q)]
    for i in range(q):
        M[i][i] = diag[i] - zero
    for i in range(q):
        for j in range(i + 1, q):
            vec = [0] * q
            vec[i] = vec[j] = 1
            val = defect(m, d, k, tuple(vec)) - diag[i] - diag[j] + zero
            M[i][j] = M[j][i] = Fraction(val, 2)
    return M, zero


def form_value(M, zero, p):
    q = len(p)
    return sum(M[i][j] * p[i] * p[j] for i in range(q) for j in range(q)) + zero


def cut_weight(M, mask, q):
    return sum(M[a][b] for a in range(q) for b in range(q)
               if (mask >> a) & 1 and not (mask >> b) & 1)


def d_at(q, D0, rho, T, k):
    d = q * D0
    return d, q * T + rho, q * T + rho + d


def ceil_div(a, b):
    return -((-a) // b)


# ---------------------------------------------------------------- blocks
def block_S(qmax, d0max):
    """SLIP-ZERO at rho = 0: D = -(T-D0) cut_A, D <= 0, kernel; includes the
    boundary m = 6d at T = 5D0."""
    forms = 0
    zeros = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            for T in range(5 * D0, 5 * D0 + 3):
                d, G, m = d_at(q, D0, 0, T, 0)
                for k in range(1, G):
                    for mask in range(1 << q):
                        p = word(mask, q)
                        forms += 1
                        val = defect(m, d, k, p)
                        ca = cut_A(p, k)
                        if MUT.get("slip"):
                            check(val == -(T + 1 - D0) * ca,
                                  f"S SLIP-ZERO q={q} D0={D0} T={T} k={k} mask={mask}")
                        else:
                            check(val == -(T - D0) * ca,
                                  f"S SLIP-ZERO q={q} D0={D0} T={T} k={k} mask={mask}")
                        check(val <= 0, f"S sign q={q} D0={D0} T={T} k={k} mask={mask}")
                        if val == 0:
                            zeros += 1
                            check(gcd(q, k) % minperiod(p) == 0,
                                  f"S kernel q={q} D0={D0} T={T} k={k} mask={mask}")
    return forms, zeros


def block_W(qmax, d0max, qmax_full):
    """WINDOW-BASE (i)-(iv) on every mask."""
    n_iii = n_ii = n_i = n_iv = 0
    n_strict = 0
    eq_i = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                G0 = 5 * d + rho
                # (iii) the window at 5D0+1 is the base minus cut_A
                for k in range(2 * d, min(2 * d + q, G0)):
                    for mask in range(1 << q):
                        p = word(mask, q)
                        n_iii += 1
                        lhs = defect(G0 + q + d, d, k, p) - defect(G0 + d, d, k, p)
                        check(lhs == -cut_A(p, k),
                              f"W iii q={q} D0={D0} rho={rho} k={k} mask={mask}")
                # (ii) the fixed-k T-difference and (i) the fixed-K monotonicity
                for k in range(2 * d, min(2 * d + q, q * (5 * D0) + rho)):
                    for T in range(5 * D0 + 1, 5 * D0 + 3):
                        dT, GT, mT = d_at(q, D0, rho, T, k)
                        _, Gw, mw = d_at(q, D0, rho, 5 * D0 + 1, k)
                        for mask in range(1 << q):
                            p = word(mask, q)
                            n_ii += 1
                            lhs = defect(mT, d, k, p) - defect(mw, d, k, p)
                            check(lhs == -(T - 5 * D0 - 1) * cut_A(p, k),
                                  f"W ii q={q} D0={D0} rho={rho} k={k} T={T} mask={mask}")
                for T in range(5 * D0, 5 * D0 + 3):
                    G = q * T + rho
                    for K in range(d, q * T + rho - 2 * d + 1):
                        k = G - K
                        if k < 0:
                            continue
                        for mask in range(1 << q):
                            p = word(mask, q)
                            n_i += 1
                            step = (defect(G + q + d, d, k + q, p)
                                    - defect(G + d, d, k, p))
                            check(step <= 0,
                                  f"W i q={q} D0={D0} rho={rho} T={T} K={K} mask={mask}")
                            if step == 0:
                                eq_i += 1
                                check(minperiod(p) <= gcd(q, K),
                                      f"W i equality q={q} D0={D0} rho={rho} T={T} K={K} mask={mask}")
    # (iv) the domination for every window point over the full T* range
    for q in range(2, qmax_full + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                Tmax = 5 * D0 + 5
                Gmax = q * Tmax + rho
                seen = set()
                for K in range(d, Gmax - 4 * d - rho + 1):
                    Ts = max(5 * D0, ceil_div(K + 2 * d - rho, q))
                    ks = q * Ts + rho - K
                    seen.add(Ts)
                    if Ts > 5 * D0:
                        check(2 * d <= ks < 2 * d + q,
                              f"W iv window q={q} D0={D0} rho={rho} K={K}")
                        check(5 * D0 <= Ts <= max(5 * D0, Tmax - 2 * D0),
                              f"W iv T* range q={q} D0={D0} rho={rho} K={K} Ts={Ts}")
                        for mask in range(1 << q):
                            p = word(mask, q)
                            n_iv += 1
                            lhs = defect(q * Ts + rho + d, d, ks, p)
                            rhs = defect(q * (5 * D0 + 1) + rho + d, d, ks, p)
                            if MUT.get("window"):
                                check(lhs >= rhs,
                                      f"W iv q={q} D0={D0} rho={rho} K={K} mask={mask}")
                            else:
                                check(lhs <= rhs,
                                      f"W iv q={q} D0={D0} rho={rho} K={K} mask={mask}")
                                if lhs < rhs:
                                    n_strict += 1
                if q <= 4 and D0 <= 2:
                    check(min(seen) == 5 * D0,
                          f"W iv T* minimum q={q} D0={D0} rho={rho}: {sorted(seen)}")
                    check(max(seen) <= max(5 * D0, Tmax - 2 * D0),
                          f"W iv T* maximum q={q} D0={D0} rho={rho}: {sorted(seen)}")
                    if Tmax >= 7 * D0:
                        check(seen >= set(range(5 * D0, Tmax - 2 * D0)),
                              f"W iv T* coverage q={q} D0={D0} rho={rho}: {sorted(seen)}")
    if not MUT.get("window"):
        check(n_strict > 0, "W iv strict domination exercised")
    return n_iii, n_ii, n_i, eq_i, n_iv


def block_M(qmax, d0max):
    """MID-CLOSED at rho = 0: the middle range 4d < k <= G-d is closed."""
    forms = 0
    mid = 0
    zeros_off = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            G0 = 5 * d
            for T in range(5 * D0, 5 * D0 + 4):
                G = q * T
                m = G + d
                for k in range(1, G):
                    inmid = 4 * d < k <= G - d
                    for mask in range(1 << q):
                        p = word(mask, q)
                        forms += 1
                        mid += 1 if inmid else 0
                        val = defect(m, d, k, p)
                        check(val <= 0, f"M sign q={q} D0={D0} T={T} k={k} mask={mask}")
                        if not orbit(G, k, q) and val == 0:
                            zeros_off += 1
                            check(minperiod(p) < q,
                                  f"M kernel q={q} D0={D0} T={T} k={k} mask={mask}")
    # the same conclusion for rho > 0 at T > 5D0: evidence for the
    # conditional MID-CLOSED (the base itself is scanned in block B).
    mid_pos = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(1, q):
                for T in (5 * D0 + 1, 5 * D0 + 2):
                    G = q * T + rho
                    m = G + d
                    for k in range(4 * d + rho + 1, G - d + 1):
                        for mask in range(1 << q):
                            p = word(mask, q)
                            mid_pos += 1
                            val = defect(m, d, k, p)
                            check(val <= 0,
                                  f"M+ sign q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            if not orbit(G, k, q) and val == 0:
                                check(minperiod(p) < q,
                                      f"M+ kernel q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
    return forms, mid, zeros_off, mid_pos


def block_C(qmax):
    """CORNER-G at d = q, definitionally: identity and both equality directions."""
    forms = 0
    eq = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(0, q):
                for T in (5, 6, 7):
                    G = q * T + rho
                    for mask in range(1 << q):
                        p = word(mask, q)
                        forms += 1
                        diff = defect(G + q + q, q, k, p) - defect(G + q, q, k, p)
                        check(diff == -cut_A(p, k),
                              f"C identity q={q} rho={rho} k={k} T={T} mask={mask}")
                        check((diff == 0) == k_invariant(p, k),
                              f"C equality q={q} rho={rho} k={k} T={T} mask={mask}")
                        if diff == 0:
                            eq += 1
    return forms, eq


def block_K(qmax, d0max):
    """COMP-INV, zero row sums, cut criterion."""
    n_inv = n_rows = n_cut = 0
    cuts_nonneg = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    for k in range(1, min(G, 3 * q) + 1):
                        allp = (1 << q) - 1
                        for mask in range(1 << q):
                            p = word(mask, q)
                            n_inv += 1
                            check(defect(m, d, k, p) == defect(m, d, k, word(mask ^ allp, q)),
                                  f"K COMP-INV q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                        M, zero = form_matrix_exact(m, d, k, q)
                        check(zero == 0, f"K constant q={q} D0={D0} rho={rho} T={T} k={k}")
                        for a in range(q):
                            n_rows += 1
                            check(sum(M[a]) == 0,
                                  f"K row sum q={q} D0={D0} rho={rho} T={T} k={k} a={a}")
                            for b in range(a + 1, q):
                                check(M[a][b] == M[b][a], "K symmetric")
                        for mask in range(1 << q):
                            p = word(mask, q)
                            n_cut += 1
                            direct = defect(m, d, k, p)
                            check(direct == form_value(M, zero, p),
                                  f"K form q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            pair = -sum(M[a][b] * (p[a] - p[b]) ** 2
                                        for a in range(q) for b in range(a + 1, q))
                            check(direct == pair,
                                  f"K cut identity q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            wcut = cut_weight(M, mask, q)
                            check(wcut == -direct,
                                  f"K cut weight q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            check((direct <= 0) == (wcut >= 0),
                                  f"K cut criterion q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}")
                            if wcut >= 0:
                                cuts_nonneg += 1
    return n_inv, n_rows, n_cut, cuts_nonneg


def block_B(qmax_base1, qmax_base, d0max):
    """BASE-1 and the base at T = 5D0 on reduced ranges: value and kernel."""
    n_base1 = z_base1 = 0
    n_base = z_base = 0
    for q in range(2, qmax_base1 + 1):
        for rho in range(q):
            d, G, m = d_at(q, 1, rho, 5, 0)
            for k in range(1, G):
                for mask in range(1 << q):
                    p = word(mask, q)
                    n_base1 += 1
                    val = defect(m, d, k, p)
                    check(val <= 0, f"B BASE-1 sign q={q} rho={rho} k={k} mask={mask}")
                    if not orbit(G, k, q) and val == 0:
                        z_base1 += 1
                        check(minperiod(p) < q,
                              f"B BASE-1 kernel q={q} rho={rho} k={k} mask={mask}")
    for q in range(2, qmax_base + 1):
        for D0 in range(1, d0max + 1):
            for rho in range(q):
                d, G, m = d_at(q, D0, rho, 5 * D0, 0)
                for k in range(1, G):
                    for mask in range(1 << q):
                        p = word(mask, q)
                        n_base += 1
                        val = defect(m, d, k, p)
                        check(val <= 0, f"B base sign q={q} D0={D0} rho={rho} k={k} mask={mask}")
                        if not orbit(G, k, q) and val == 0:
                            z_base += 1
                            check(minperiod(p) < q,
                                  f"B base kernel q={q} D0={D0} rho={rho} k={k} mask={mask}")
    return n_base1, z_base1, n_base, z_base


def block_J(mmax, qmax):
    """E-ID by a different method: definitional D_s and direct e, Delta."""
    forms = 0
    expected = 0
    for m in range(7, mmax + 1):
        for q in range(2, qmax + 1):
            for D0 in range(1, (m - 1) // q + 1):
                d = q * D0
                G = m - d
                expected += (1 << q) * G * max(0, G - q + 1)
    for m in range(7, mmax + 1):
        for q in range(2, qmax + 1):
            for D0 in range(1, (m - 1) // q + 1):
                d = q * D0
                G = m - d
                rho = G % q
                for k in range(0, G):
                    for s in range(0, G - q + 1):
                        for mask in range(1 << q):
                            p = word(mask, q)
                            forms += 1
                            _, e = e_word(m, d, k, p)
                            Delta = delta_word(p, rho)
                            lhs = defect_lag(m, d, k, p, s + q) - defect_lag(m, d, k, p, s)
                            rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
                            rhs -= sum(e[t] * e[t + s] for t in range(G - s))
                            if MUT.get("boundary"):
                                rhs += sum(Delta[j % q] * (e[s + j] - e[G - s - q + j])
                                           for j in range(0))
                            elif MUT.get("delta"):
                                rhs -= sum(Delta[j % q] * (e[s + j] - e[G - s - q + j])
                                           for j in range(q))
                            else:
                                rhs += sum(Delta[j % q] * (e[s + j] - e[G - s - q + j])
                                           for j in range(q))
                            check(lhs == rhs,
                                  f"J E-ID m={m} q={q} D0={D0} k={k} s={s} mask={mask}")
    check(forms == expected, f"J range {forms} != {expected}")
    return forms


def block_R():
    """Pinned regressions of the accepted state."""
    # R1: the band equality witness (R-O3B7-6), q=4, D0=1, rho=2, T=5, k=1, p=1100.
    q, D0, rho, T, k = 4, 1, 2, 5, 1
    d, G, m = d_at(q, D0, rho, T, k)
    p = word(3, q)
    check(p == (1, 1, 0, 0), "R1 word 1100")
    check(defect(m, d, k, p) == -8, "R1 D(G)")
    check(defect(m + q, d, k + q, p) == -8, "R1 D(G+q)")
    check(defect(m + q, d, k + q, p) - defect(m, d, k, p) == 0, "R1 zero step")
    check((G - k) % q == 1 and not K_invariant(p, G - k), "R1 not K-invariant")
    check(not k_invariant(p, k), "R1 not k-invariant")
    # R2: the T-dependence of the window form, q=2, D0=1, rho=0, k=5, p=10.
    q, D0, rho, mask = 2, 1, 0, 1
    vals = []
    for T in (5, 6, 7):
        d, G, m = d_at(q, D0, rho, T, 2 * q * D0 + 1)
        vals.append(defect(m, d, 2 * q * D0 + 1, word(mask, q)))
    check(vals == [-8, -10, -12], f"R2 window T-dependence {vals}")
    # R3: the pinned m = 19 G-difference counterexample (rotcls5 Sec. 2.4).
    q, d, k, G, m, mask = 3, 3, 14, 16, 19, 2
    p = word(mask, q)
    check(defect(m, d, k, p) == -8, "R3 D(G)")
    check(defect(m + q, d, k, p) == -9, "R3 D(G+q)")
    check(cut_A(p, k) == 2, "R3 cut_A")
    check(defect(m + q, d, k, p) - defect(m, d, k, p) != -cut_A(p, k), "R3 failure")
    # R4: the corner at the rho = 0 boundary is SLIP-ZERO-consistent.
    q, D0 = 3, 2
    d, G, m = d_at(q, D0, 0, 5 * D0, 0)
    for k in range(1, G):
        for mask in range(1 << q):
            p = word(mask, q)
            check(defect(m, d, k, p) == -(5 * D0 - D0) * cut_A(p, k),
                  f"R4 boundary SLIP-ZERO k={k} mask={mask}")


# ---------------------------------------------------------------- main
# ranges and their exact form counts (asserted: a reduced range fails)
R = {
    "S_q": 5, "S_d0": 3,
    "W_q": 5, "W_d0": 2, "W_qfull": 4,
    "M_q": 6, "M_d0": 2,
    "C_q": 6,
    "K_q": 4, "K_d0": 2,
    "B1_q": 8, "B_q": 6, "B_d0": 2,
    "J_m": 18, "J_q": 4,
}
EXPECT = {
    "S": (24804, 7578),
    "W": (2288, 4576, 31656, 10056, 1128),
    "M": (45088, 7680, 3024, 16848),
    "C": (10344, 2544),
    "K": (4128, 1188, 4128, 4128),
    "B": (138196, 2022, 53248, 2214),
    "J": 42936,
}

MUT = {}


def run_all():
    s = block_S(R["S_q"], R["S_d0"])
    w = block_W(R["W_q"], R["W_d0"], R["W_qfull"])
    mid = block_M(R["M_q"], R["M_d0"])
    c = block_C(R["C_q"])
    kk = block_K(R["K_q"], R["K_d0"])
    b = block_B(R["B1_q"], R["B_q"], R["B_d0"])
    j = block_J(R["J_m"], R["J_q"])
    block_R()
    check(s == EXPECT["S"], f"S count {s}")
    check(w == EXPECT["W"], f"W count {w}")
    check(mid == EXPECT["M"], f"M count {mid}")
    check(c == EXPECT["C"], f"C count {c}")
    check(kk == EXPECT["K"], f"K count {kk}")
    check(b == EXPECT["B"], f"B count {b}")
    check(j == EXPECT["J"], f"J count {j}")
    return s, w, mid, c, kk, b, j


MUTATIONS = {
    "swap": "defect counts T instead of S",
    "cut": "cut_A uses k+1",
    "period": "minperiod forced to q",
    "orbit": "orbit condition inverted",
    "window": "window (iv) evaluated at k*+1",
    "delta": "E-ID Delta sign flipped",
    "boundary": "E-ID boundary term dropped",
    "slip": "SLIP-ZERO lag T -> T+1",
}


def run_mutations():
    caught = 0
    for key in MUTATIONS:
        MUT.clear()
        MUT[key] = True
        CHECKS[0] = 0
        try:
            run_all()
        except AssertionError:
            caught += 1
        else:
            raise AssertionError(f"mutation not caught: {key} ({MUTATIONS[key]})")
        MUT.clear()
    print(f"mutations caught: {caught}/{len(MUTATIONS)}")
    print("OK")


def main(argv):
    if "--mutate" in argv:
        run_mutations()
        return 0
    s, w, mid, c, kk, b, j = run_all()
    print(f"S: forms {s[0]}, zeros {s[1]}")
    print(f"W: iii {w[0]}, ii {w[1]}, i {w[2]} (equal-steps {w[3]}), iv {w[4]}")
    print(f"M: forms {mid[0]}, middle-range {mid[1]}, off-orbit zeros {mid[2]}, "
          f"middle rho>0 T>5D0 {mid[3]}")
    print(f"C: forms {c[0]}, equalities {c[1]}")
    print(f"K: inv {kk[0]}, row sums {kk[1]}, cut {kk[2]}, nonneg cuts {kk[3]}")
    print(f"B: BASE-1 {b[0]} (off-orbit zeros {b[1]}), base {b[2]} (off-orbit zeros {b[3]})")
    print(f"J: E-ID {j}")
    print(f"{CHECKS[0]} checks")
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
