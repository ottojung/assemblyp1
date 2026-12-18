#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-base6-506.md (#506 milestone 2, eps = 1/20).

Standard library only.  Exact integers/Fractions, no randomness, no floating
point in any decision.  The circular words are built from the binary q-periodic
word p = u^infty and the defect is the C2-DEFECT formula at lag s = G-d
(regressed against the definitional n_11 count).

Blocks
  A  goal 1, the base statement at G0 = 5d + rho:  D_{G0}(p) <= 0 for every
     binary q-periodic p and every k in [1,G0), and D_{G0}(p) = 0 implies
     minperiod(p) < q for non-orbit k.  COMPUTED exact, not a proof.
  C  the reductions that are REFUTED by the data: the D0-linearity of the base
     weights, the D0-monotonicity of the base form, and the comparison with
     the rho = 0 (proved) instance.  These refute only the attempted
     reductions, never the base statement.
  D  goal 2: the fixed-K step identity.  For K = G-k in (0,d) the slip
     function e is literally unchanged by G -> G+q (with k -> k+q), so
     D(G+q,k+q) - D(G,k) is the G-independent full-period sum deltaD(K);
     Rem(K) = deltaD(K) + cut_A is G-independent and
     C = D + (T-D0) cut_A satisfies C(G+q,k+q) - C(G,k) = Rem(K).
  Ds computed sign: deltaD(K) <= 0 on the cube (so D does not increase along
     the family).
  E  regressions of the accepted state (SLIP-ZERO at rho = 0, the pinned
     m = 19 and q = 2, m = 25 failures of the G-difference identity beyond
     k > G-d, and the corrected X_t index: the note-literal one is refuted).
  F  mutation tests (--mutate): each mutation is applied to a helper in
     memory and the corresponding check must fail.

Usage:
  python3 docs/research/verify_506_x10_o3_base6.py            # default
  python3 docs/research/verify_506_x10_o3_base6.py --extended # longer ranges
  python3 docs/research/verify_506_x10_o3_base6.py --mutate   # mutation tests
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]
EXTENDED = False
MUT = {}


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


def lcm(a, b):
    return a * b // gcd(a, b)


# ---------------------------------------------------------------- words
def minperiod_mask(mask, q):
    for per in range(1, q + 1):
        if q % per:
            continue
        if all(((mask >> t) & 1) == ((mask >> (t % per)) & 1) for t in range(q)):
            return per
    return q


def pmask(mask, q, t):
    return (mask >> (t % q)) & 1


# ---------------------------------------------------------------- defect
def defect_c2(m, d, u, k):
    """Lemma C2-DEFECT at lag s = G-d (binary alphabet)."""
    G = m - d
    w = [u[t % d] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    b = [v[t] - w[t] for t in range(d)] + [z[t] - w[d + t] for t in range(G)]
    s = G - d
    tot = 0
    for j in range(m):
        tot += b[j] * (w[(j - s) % m] + w[(j + s) % m])
    for j in range(m - s):
        tot += b[j] * b[j + s]
    return tot


def defect_definitional(m, d, u, k):
    """n_11(S,s) - n_11(T,s) on the two length-2m circular words."""
    G = m - d
    w = [u[t % d] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    s = G - d
    N = 2 * m
    return sum(S[t] * S[(t + s) % N] - T[t] * T[(t + s) % N] for t in range(N))


def form_matrix(m, d, q, k):
    """Symmetric M with D(p) = p^T M p on {0,1}^q, and the constant term."""

    def ev(vec):
        return defect_c2(m, d, [vec[t % q] for t in range(d)], k)

    zero = ev([0] * q)
    diag = []
    for i in range(q):
        e = [0] * q
        e[i] = 1
        diag.append(ev(e))
    M = [[Fraction(0)] * q for _ in range(q)]
    for i in range(q):
        M[i][i] = Fraction(diag[i] - zero)
    for i in range(q):
        for j in range(i + 1, q):
            e = [0] * q
            e[i] = 1
            e[j] = 1
            M[i][j] = M[j][i] = Fraction(ev(e) - diag[i] - diag[j] + zero, 2)
    return M, zero


def scaled(M):
    den = 1
    for row in M:
        for x in row:
            den = lcm(den, x.denominator)
    return [[int(x * den) for x in row] for row in M], den


def allvals(M, zero, q):
    """p^T M p + zero for every mask, as exact integers after one scaling."""
    N, den = scaled(M)
    val = [0] * (1 << q)
    val[0] = zero * den
    for mask in range(1, 1 << q):
        low = mask & -mask
        r = low.bit_length() - 1
        rest = mask ^ low
        s = N[r][r]
        rr = rest
        while rr:
            lo = rr & -rr
            i = lo.bit_length() - 1
            rr ^= lo
            s += (1 if MUT.get("cross") else 2) * N[r][i]
        val[mask] = val[rest] + s
    return val, den


def edge_weights(M, q):
    """w with M = -Laplacian(w): M_ij = w_ij (i != j), M_ii = -sum_j w_ij."""
    w = {(i, j): M[i][j] for i in range(q) for j in range(i + 1, q)}
    for i in range(q):
        if M[i][i] != -sum(w[(min(i, j), max(i, j))] for j in range(q) if j != i):
            return None
    return w


def cutA_matrix(q, k):
    """A_k with cut_A(p) = p^T A_k p = sum_c (p_c - p_{c+k})^2."""
    if MUT.get("cut"):
        k += 1
    A = [[Fraction(0)] * q for _ in range(q)]
    for c in range(q):
        j = (c + k) % q
        if c == j:
            continue
        A[c][j] -= 1
        A[j][c] -= 1
        A[c][c] += 1
        A[j][j] += 1
    return A


def cutA_mask(mask, q, k):
    return sum((pmask(mask, q, c) - pmask(mask, q, c + k)) ** 2 for c in range(q))


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def base_instance(q, D0, rho):
    d = q * D0
    G = 5 * d + rho
    return d, G, G + d


# ---------------------------------------------------------------- fixed-K family
def slip_e(p, q, rho, K, t):
    """e_t along k = G-K: f_k(t) - [t>=K] Delta_{t-K}, f_k(t) = p_{t+rho-K}-p_t."""
    f = p[(t + rho - K) % q] - p[t % q]
    if t >= K:
        f -= p[(t - K + rho) % q] - p[(t - K) % q]
    return f


def deltaD_formula(p, q, rho, K):
    """D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0} (PROVED)."""
    n = sum(p[a] * (1 - p[(a - K) % q]) for a in range(q))
    return (-2 if not MUT.get("p3") else 2) * n


# ---------------------------------------------------------------- blocks
def block_A(qmax, d0max):
    """Base statement, full cube scan (COMPUTED exact)."""
    forms = 0
    zeros = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            for rho in range(q):
                d, G, m = base_instance(q, D0, rho)
                for k in range(1, G):
                    M, zero = form_matrix(m, d, q, k)
                    val, den = allvals(M, zero, q)
                    ck(max(val) <= 0, f"A nonpositive q={q} D0={D0} rho={rho} k={k}")
                    if not orbit(q, G, k):
                        for mask in range(1 << q):
                            if val[mask] == 0:
                                zeros += 1
                                ck(minperiod_mask(mask, q) < q,
                                   f"A kernel q={q} D0={D0} rho={rho} k={k} mask={mask}")
                    forms += 1
    return forms, zeros


def block_C():
    """The refuted reductions (exact witnesses)."""
    out = {}
    # C1: w(D0) is not 4*D0*cycle + w(1).
    q, rho, k = 3, 1, 5
    ws = {}
    for D0 in (1, 2):
        d, G, m = base_instance(q, D0, rho)
        M, _ = form_matrix(m, d, q, k)
        ws[D0] = edge_weights(M, q)
    cyc = {}
    for c in range(q):
        j = (c + k) % q
        if c == j:
            continue
        key = (min(c, j), max(c, j))
        cyc[key] = cyc.get(key, 0) + 1
    diff = {e: ws[2][e] - ws[1][e] for e in ws[1]}
    pred = {e: 4 * cyc.get(e, 0) for e in cyc}
    ck(diff == {(0, 1): 3, (0, 2): 4, (1, 2): 4}, "C1 witness")
    ck(pred == {(0, 1): 4, (0, 2): 4, (1, 2): 4}, "C1 witness 2")
    ck(any(diff[e] != pred[e] for e in diff), "C1 refutation")
    # orbit-k failure: q = 2, rho = 1, k = 4 has w = 2 at D0 = 1 and 0 at D0 = 2
    q2, rho2, k2 = 2, 1, 4
    w1 = {}
    for D0 in (1, 2):
        d2, G2, m2 = base_instance(q2, D0, rho2)
        M2, _ = form_matrix(m2, d2, q2, k2)
        w1[D0] = edge_weights(M2, q2)[(0, 1)]
    ck(w1 == {1: Fraction(2), 2: Fraction(0)}, "C1 orbit witness")
    out["C1"] = (q, rho, k, {e: str(diff[e]) for e in sorted(diff)},
                 {e: pred[e] for e in sorted(pred)}, "orbit q=2 w=2,0")
    # C2: -D(D0) does not increase monotonically in D0 on the cube.
    q, rho, k, D0 = 4, 1, 6, 1
    d1, G1, m1 = base_instance(q, D0, rho)
    d2, G2, m2 = base_instance(q, D0 + 1, rho)
    M1, z1 = form_matrix(m1, d1, q, k)
    M2, z2 = form_matrix(m2, d2, q, k)
    inc = [[M2[i][j] - M1[i][j] for j in range(q)] for i in range(q)]
    val, den = allvals(inc, z2 - z1, q)
    mx = max(val)
    ck(mx > 0, "C2 refutation")
    out["C2"] = (q, rho, k, D0, str(Fraction(mx, den)), val.index(mx))
    # C3: D(5d+rho) is not <= D(5d) (the rho = 0 proved value) as a form.
    q, D0, rho, k = 3, 1, 1, 4
    d = q * D0
    M1, z1 = form_matrix(5 * d + rho + d, d, q, k)
    M0, z0 = form_matrix(5 * d + d, d, q, k)
    E = [[M1[i][j] - M0[i][j] for j in range(q)] for i in range(q)]
    val, den = allvals(E, z1 - z0, q)
    mx = max(val)
    ck(mx > 0, "C3 refutation")
    out["C3"] = (q, D0, rho, k, str(Fraction(mx, den)), val.index(mx))
    return out


def block_D(qmax, d0max, tmax):
    """Goal 2, the fixed-K step identity and its consequences."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for K in range(1, d):
                    T0 = 5 * D0 + (1 if rho == 0 else 0)
                    for T in range(T0, T0 + tmax):
                        G = q * T + rho
                        m = G + d
                        k = G - K
                        M, z = form_matrix(m, d, q, k)
                        M2, z2 = form_matrix(m + q, d, q, k + q)
                        A = cutA_matrix(q, k)
                        ck(A == cutA_matrix(q, k + q), "D cut_A periodic")
                        for mask in range(1 << q):
                            p = [pmask(mask, q, t) for t in range(q)]
                            ck(sum(A[i][j] * p[i] * p[j] for i in range(q) for j in range(q))
                               == cutA_mask(mask, q, k), f"D cut_A embedding q={q} k={k} mask={mask}")
                        diff = [[M2[i][j] - M[i][j] for j in range(q)] for i in range(q)]
                        Rem = [[diff[i][j] + A[i][j] for j in range(q)] for i in range(q)]
                        for mask in range(1 << q):
                            p = [pmask(mask, q, t) for t in range(q)]
                            # e-invariance along the family
                            for t in range(q):
                                e1 = (p[(t + k) % q] - p[t]) - (1 if t >= G - k else 0) * (
                                    p[(t + k) % q] - p[(t + k - rho) % q])
                                e2 = (p[(t + k + q) % q] - p[t]) - (1 if t >= G + q - (k + q) else 0) * (
                                    p[(t + k + q) % q] - p[(t + k + q - rho) % q])
                                ck(e1 == e2 == slip_e(p, q, rho, K, t),
                                   f"D e-invariance q={q} rho={rho} K={K} t={t}")
                            ck(deltaD_formula(p, q, rho, K)
                               == sum(diff[i][j] * p[i] * p[j] for i in range(q) for j in range(q)),
                               f"D delta formula q={q} D0={D0} rho={rho} K={K} T={T} mask={mask}")
                        # G-independence of the remainder as a form
                        M3, z3 = form_matrix(m + 2 * q, d, q, k + 2 * q)
                        Rem2 = [[M3[i][j] - M2[i][j] + A[i][j] for j in range(q)] for i in range(q)]
                        ck(Rem == Rem2, f"D G-independence q={q} D0={D0} rho={rho} K={K} T={T}")
                        # C(G+q,k+q) - C(G,k) = Rem
                        C1 = [[M[i][j] + (T - D0) * A[i][j] for j in range(q)] for i in range(q)]
                        C2 = [[M2[i][j] + (T + 1 - D0) * A[i][j] for j in range(q)] for i in range(q)]
                        ck([[C2[i][j] - C1[i][j] for j in range(q)] for i in range(q)] == Rem,
                           f"D C-step q={q} D0={D0} rho={rho} K={K} T={T}")
                        forms += 1
    return forms


def block_D_sign(qmax, d0max):
    """Computed sign: D(G+q,k+q) <= D(G,k) on the cube."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                G = q * 5 * D0 + rho
                m = G + d
                for K in range(1, d):
                    k = G - K
                    M, z = form_matrix(m, d, q, k)
                    M2, z2 = form_matrix(m + q, d, q, k + q)
                    val, den = allvals([[M2[i][j] - M[i][j] for j in range(q)] for i in range(q)], z2 - z, q)
                    ck(max(val) <= 0, f"D-sign q={q} D0={D0} rho={rho} K={K}")
                    forms += 1
    return forms


def block_E():
    """Regressions of the accepted state (no refuted claim is reintroduced)."""
    # E1: SLIP-ZERO at rho = 0.
    for q in [2, 3, 4, 5]:
        for D0 in [1, 2]:
            d = q * D0
            for T in [5 * D0 + 1, 5 * D0 + 2]:
                G = q * T
                m = G + d
                for k in [1, q - 1, q + 1]:
                    M, zero = form_matrix(m, d, q, k)
                    A = cutA_matrix(q, k)
                    for i in range(q):
                        for j in range(q):
                            ck(M[i][j] == -(T - D0) * A[i][j], "E1 SLIP-ZERO")
    # E2: the pinned m = 19 counterexample of the G-difference identity.
    d, q, k = 3, 3, 14
    u = [0, 1, 0]
    G = 16
    m = G + d
    ck(defect_c2(m, d, u, k) == -8, "E2 D(G)")
    ck(defect_c2(m + q, d, u, k) == -9, "E2 D(G+q)")
    ck(cutA_mask(sum(u[i] << i for i in range(q)), q, k) == 2, "E2 cut_A")
    ck(defect_c2(m, d, u, k) == defect_definitional(m, d, u, k), "E2 definitional")
    # E3: the q = 2, m = 25 counterexample (R-O3R5-4).
    q, d, rho, T, k = 2, 4, 1, 10, 19
    G = q * T + rho
    m = G + d
    p = [1, 0]
    ck(defect_c2(m + q, d, p * (d // q), k) - defect_c2(m, d, p * (d // q), k) == 0, "E3 diff")
    ck(cutA_mask(1, q, k) == 2, "E3 cut_A")
    # E4: the R-O3R5-1 pinned instance: the literal X_t is refuted, the
    # corrected index is exact (fixed-k remainder).
    q, D0, rho, T, k = 2, 1, 1, 5, 10
    d = q * D0
    G = q * T + rho
    p = [1, 0]
    m = G + d
    lhs = defect_c2(m + q, d, p * (d // q), k) - defect_c2(m, d, p * (d // q), k) + cutA_mask(1, q, k)
    ck(remainder_formula(p, q, d, G, k, literal=False) == lhs, "E4 corrected")
    ck(remainder_formula(p, q, d, G, k, literal=True) != lhs, "E4 literal refuted")
    return 4


def remainder_formula(p, q, d, G, k, literal=False):
    """The transcribed fixed-k remainder Rem = D(G+q,k)-D(G,k)+cut_A."""
    rho = G % q
    Delta = [p[(j + rho) % q] - p[j] for j in range(q)]
    Isum = 0
    for t in range(d):
        if G - k <= t < G + q - k:
            X = p[t % q] + p[(t + rho + k) % q]
            if t >= d - k:
                X -= Delta[(t + k - rho) % q] if literal else Delta[(t + k - d) % q]
            Isum += Delta[(t + k - rho) % q] * X
    M0 = range(max(d, G - k), G - 2 * d)
    M1 = range(max(d, G + q - k), G + q - 2 * d)
    Mdiff = 2 * sum(Delta[(t + k - rho) % q] * p[(t + d) % q] for t in M0)
    Mdiff -= 2 * sum(Delta[(t + k - rho) % q] * p[(t + d) % q] for t in M1)
    return Isum + Mdiff


# ---------------------------------------------------------------- mutations
def mutations():
    """Each entry: mutate a helper in memory, the check must fail."""
    results = []
    orig = {name: globals()[name] for name in
            ("defect_c2", "cutA_matrix", "minperiod_mask", "deltaD_formula")}

    def run(name, flag, check):
        if flag:
            MUT[name] = True
        try:
            check()
            caught = False
        except AssertionError:
            caught = True
        finally:
            MUT.pop(name, None)
        results.append((name, caught))

    # M1: defect lag off by one (caught by the definitional equality).
    def bad_defect(m, d, u, k):
        return orig["defect_c2"](m, d, u, k + 1)

    def check_def():
        ck(defect_c2(25, 4, [1, 0, 0, 1], 19) == defect_definitional(25, 4, [1, 0, 0, 1], 19), "M1")

    globals()["defect_c2"] = bad_defect
    try:
        check_def()
        caught = False
    except AssertionError:
        caught = True
    finally:
        globals()["defect_c2"] = orig["defect_c2"]
    results.append(("defect lag k -> k+1", caught))

    # M2: allvals cross-term factor 2 dropped (caught by a pinned value).
    def check_val():
        M, zero = form_matrix(13, 2, 2, 10)
        val, den = allvals(M, zero, 2)
        ck([Fraction(v, den) for v in val] == [0, -8, -8, 0], "M2")

    run("cross", True, check_val)

    # M3: cut_A uses k+1 (caught by the C-step identity).
    def check_cut():
        q, D0, rho, K, T = 3, 1, 1, 2, 5
        d = q * D0
        G = q * T + rho
        m = G + d
        k = G - K
        M, z = form_matrix(m, d, q, k)
        M2, z2 = form_matrix(m + q, d, q, k + q)
        A = cutA_matrix(q, k)
        for mask in range(1 << q):
            p = [pmask(mask, q, t) for t in range(q)]
            ck(sum(A[i][j] * p[i] * p[j] for i in range(q) for j in range(q)) == cutA_mask(mask, q, k), "M3 embed")
        Rem = [[M2[i][j] - M[i][j] + A[i][j] for j in range(q)] for i in range(q)]
        C1 = [[M[i][j] + (T - D0) * A[i][j] for j in range(q)] for i in range(q)]
        C2 = [[M2[i][j] + (T + 1 - D0) * A[i][j] for j in range(q)] for i in range(q)]
        ck([[C2[i][j] - C1[i][j] for j in range(q)] for i in range(q)] == Rem, "M3")

    run("cut", True, check_cut)

    # M4: minperiod always q (caught by a pinned period-2 word).
    def bad_period(mask, q):
        return q

    globals()["minperiod_mask"] = bad_period
    try:
        ck(minperiod_mask(0b0101, 4) == 2, "M4")
        caught = False
    except AssertionError:
        caught = True
    finally:
        globals()["minperiod_mask"] = orig["minperiod_mask"]
    results.append(("minperiod always q", caught))

    # M5: deltaD R3 period sum sign flipped (caught by the form comparison).
    def check_delta():
        q, D0, rho, K, T = 3, 1, 1, 2, 5
        d = q * D0
        G = q * T + rho
        m = G + d
        k = G - K
        M, z = form_matrix(m, d, q, k)
        M2, z2 = form_matrix(m + q, d, q, k + q)
        for mask in range(1 << q):
            p = [pmask(mask, q, t) for t in range(q)]
            lhs = sum((M2[i][j] - M[i][j]) * p[i] * p[j] for i in range(q) for j in range(q))
            ck(deltaD_formula(p, q, rho, K) == lhs, "M5")

    run("p3", True, check_delta)

    # M6: pinned m = 19 value -8 -> -7 (caught).
    try:
        ck(defect_c2(19, 3, [0, 1, 0], 14) == -7, "M6")
        caught = False
    except AssertionError:
        caught = True
    results.append(("pinned m=19 value -8 -> -7", caught))

    # M7: base bound <= 0 weakened to < 0 (zeros exist, e.g. p = 0).
    try:
        M, zero = form_matrix(13, 2, 2, 10)
        val, den = allvals(M, zero, 2)
        ck(max(val) < 0, "M7")
        caught = False
    except AssertionError:
        caught = True
    results.append(("base bound <= 0 weakened to < 0", caught))

    return results


# ---------------------------------------------------------------- main
def main():
    global EXTENDED
    EXTENDED = "--extended" in sys.argv
    if "--mutate" in sys.argv:
        res = mutations()
        caught = sum(1 for _, c in res if c)
        for name, c in res:
            print(("caught  " if c else "MISSED  ") + name)
        print(f"mutation tests: {caught}/{len(res)} caught")
        print("OK" if caught == len(res) else "FAIL")
        return 0 if caught == len(res) else 1

    a = block_A(10, 2) if not EXTENDED else block_A(12, 3)
    c = block_C()
    d = block_D(5, 2, 2)
    ds = block_D_sign(6, 2)
    e = block_E()
    print("A base forms/zeros:", a)
    print("C refuted reductions:", c)
    print("D fixed-K forms:", d)
    print("D sign forms:", ds)
    print("E regressions:", e)
    print("CHECKS:", CHECKS[0])
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
