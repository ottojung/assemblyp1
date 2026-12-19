#!/usr/bin/env python3
"""Exact verifier for x10-o3-dindfix-506.md (#506 milestone 2, exactly eps = 1/20).

O3, c = 2, q not dividing m: D-independence for 1 <= s <= G-k (Theorem D-IND),
M-IND as its corollary, and the kernel-lag bridge for k <= d-q.

Standard library only; exact integers; no randomness; no
floating point in any decision.  Every count is asserted against a pinned
table (so a silently reduced range fails the run), and every block failure is
fatal (main exits nonzero unless every block result is True).

Usage:
    python3 verify_506_x10_o3_dindfix.py            # default ranges
    python3 verify_506_x10_o3_dindfix.py --deep     # extended ranges
    python3 verify_506_x10_o3_dindfix.py --mutate   # semantic mutation tests
"""

import sys
import time
from itertools import product

# ===========================================================================
# 1. Forms as evaluation vectors over the 2^q binary points p in {0,1}^q.
#    A multilinear form vanishing on the cube is zero, so vector equality is
#    form equality.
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


def ev_neg(a):
    return tuple(-x for x in a)


def ev_zero(q):
    return (0,) * (1 << q)


def ev_zero_like(v):
    return (0,) * len(v)


def ev_is_zero(a):
    return all(x == 0 for x in a)


# ===========================================================================
# 2. The c = 2 normal form bundle.
#
#    m = G + d,  K = G - k,  d = q D0,  G = q T + rho  (0 <= rho < q)
#    w_t = p_{t mod q}                     (0 <= t < m)
#    b = Delta ++ e,   Delta_j = p_{j+rho} - p_j        (j < d)
#                      e_t = f_k(t) (t < K),  f_{k-rho}(t) (t >= K)
#    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}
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
        return ev_neg(v) if mut == "delta_sign" else v

    def f(a, t):
        return ev_sub(pw(t + a), pw(t))

    w = [pw(t) for t in range(m)]
    if mut == "w_shift":
        w = [pw(t + 1) for t in range(m)]
    rr = 0 if mut == "rho_zero" else rho
    b = [delta(j) for j in range(d)]
    for t in range(G):
        if mut == "runs_shift":
            b.append(f(k, t))
        else:
            b.append(f(k, t) if t < K else f(k - rr, t))
    return m, w, b


def D_ev(bundle, s, mut=None):
    m, w, b = bundle
    res = ev_zero_like(w[0])
    for j in range(m):
        res = ev_add(res, ev_mul(b[j], ev_add(w[(j - s) % m], w[(j + s) % m])))
    if mut == "drop_auto":
        return res
    for j in range(m - s):
        res = ev_add(res, ev_mul(b[j], b[j + s]))
    return res


def E_ev(bundle, s, q, mut=None):
    if mut == "E_shift":
        return ev_sub(D_ev(bundle, s + q + 1), D_ev(bundle, s))
    return ev_sub(D_ev(bundle, s + q), D_ev(bundle, s))


# ===========================================================================
# 3. The definitional circular defect on S = w + v + z and T = w + w,
#    both read as 2m-circular words (no form formula).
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
# 4. Helpers.
# ===========================================================================


def minperiod(word):
    q = len(word)
    for t in range(1, q + 1):
        if q % t == 0 and all(word[i] == word[i % t] for i in range(q)):
            return t
    return q


def is_orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def cut_ev(q, t):
    res = ev_zero(q)
    for i in range(q):
        f = ev_sub(ev_var(q, (i + t) % q), ev_var(q, i))
        res = ev_add(res, ev_mul(f, f))
    return res


def lmin(q, d, G):
    """The minimal admissible L: 5m < 6L, L <= G, L >= 2."""
    m = G + d
    return max(2, 5 * m // 6 + 1, m - G)


# ===========================================================================
# 5. Pins: every count a block reports is asserted against this table.
# ===========================================================================

PINS = {
    "DEF_default": 9628,
    "A_default": (37140, 37140, 18534, (2, 2, 15, 2, 1, 14)),
    "A0_default": (39791, 53123, 28160, 0, (3, 3, 20, 1, 2, 20)),
    "B_default": (8051, 8051),
    "C_default": (11527, 16932, 5259, (2, 2, 14, 1, 0, 13)),
    "D_default": (81, 81),
    "E_default": (3, 3, 20, 1, 2, 20, (0, 1, 1), -14, -13),
    "DEF_deep": 43512,
    "A_deep": (35656, 35656, 14898, (2, 2, 15, 2, 1, 14)),
    "B_deep": (13813, 13813),
    "C_deep": (10526, 15992, 5714, (2, 2, 14, 1, 0, 13)),
    "D_deep": (168, 168),
    "E_deep": (3, 3, 20, 1, 2, 20, (0, 1, 1), -14, -13),
}

PIN_CHECK = True


def pin(name, value):
    if not PIN_CHECK:
        return True
    return PINS.get(name) == value


# ===========================================================================
# 6. Blocks.  Each returns (ok, data); ok is False on any semantic failure or
#    pin mismatch.
# ===========================================================================

# Ranges (kept in sync with the note's tables):
DEF_CFG = dict(qmax=3, D0max=1, Gspan=2)
A_CFG = dict(qmax=4, D0max=2, Gspan=10)
A0_CFG = dict(qmax=4, D0max=2, Gspan=20)
B_CFG = dict(qmax=4, D0max=2, Gspan=5)
C_CFG = dict(qmax=4, D0max=2, Gspan=8)
D_CFG = dict(qmax=4, D0max=3, Sspan=3)


def block_DEF(cfg, mut=None, tag="default"):
    """D_ev equals the definitional 2m-circular n_11 defect; every (k,s,p)."""
    n = 0
    for q in range(2, cfg["qmax"] + 1):
        pts = points(q)
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                m = G + d
                for k in range(0, G):
                    bundle = bundle_ev(q, d, G, k, rho, mut=mut)
                    for s in range(0, m):
                        vec = D_ev(bundle, s, mut=mut)
                        for i, p in enumerate(pts):
                            if vec[i] != D_definitional(q, d, G, k, rho, p, s):
                                return False, (n, q, d, G, k, s)
                            n += 1
    return pin("DEF_" + tag, n), n


def block_A(cfg, mut=None, tag="default"):
    """Theorem D-IND: D_s(m+q) = D_s(m) for 1 <= s <= G-k (all k).

    Also counts the checks outside the range and pins the first failure there."""
    inside = outside = outside_equal = 0
    first_fail = None
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                for k in range(1, G):
                    K = G - k
                    b0 = bundle_ev(q, d, G, k, rho)
                    b1 = bundle_ev(q, d, G + q, k, rho)
                    for s in range(1, G + 1):
                        eq = D_ev(b0, s) == D_ev(b1, s)
                        cond = s <= K + q if mut == "cond_plus_q" else s <= K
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
    data = (inside, outside, outside_equal, first_fail)
    return pin("A_" + tag, data), data


def block_A0(cfg, mut=None, tag="default"):
    """The recorded range s+q <= G-k over the dind packet's default range.

    Reproduces the audited pin (39791, 53123, 28160, (3,3,20,1,2,20)) of
    verify_506_x10_o3_dind.py Block B, and counts the failures with s <= G-k
    (zero) versus s > G-k."""
    inside = outside = outside_equal = 0
    first_fail = None
    fail_le = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                for k in range(1, G):
                    if is_orbit(q, G, k):
                        continue
                    b0 = bundle_ev(q, d, G, k, rho)
                    b1 = bundle_ev(q, d, G + q, k, rho)
                    K = G - k
                    for s in range(1, G + 1):
                        eq = D_ev(b0, s) == D_ev(b1, s)
                        if s + q <= K:
                            inside += 1
                            if not eq:
                                return False, (inside, outside, outside_equal, first_fail)
                        else:
                            outside += 1
                            if eq:
                                outside_equal += 1
                            elif first_fail is None:
                                first_fail = (q, d, G, k, rho, s)
                            if s <= K and not eq:
                                fail_le += 1
    data = (inside, outside, outside_equal, fail_le, first_fail)
    return pin("A0_" + tag, data), data


def block_B(cfg, mut=None, tag="default"):
    """The proof's decomposition, at the level of forms.

    Checks D_s(m) = P1 + P2 + R (exact form identity), every non-Type-P piece
    R at m+q equals its value at m, and the period sum rho_s = 0."""
    inst = lags = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                for k in range(1, G):
                    if is_orbit(q, G, k):
                        continue
                    for s in range(1, G - k + 1):
                        inst += 1
                        ok, data = _decomp_instance(q, d, G, k, rho, s, mut)
                        if not ok:
                            return False, (inst, lags, data)
                        lags += 1
    return pin("B_" + tag, (inst, lags)), (inst, lags)


def _decomp_instance(q, d, G, k, rho, s, mut=None):
    m = G + d
    K = G - k
    B2 = m - k
    pw = [ev_var(q, i) for i in range(q)]

    def P(t):
        return pw[t % q]

    def F(a):
        return ev_sub(P(a + k), P(a))

    def delta(a):
        return ev_sub(P(a + rho), P(a))

    b0 = [F(j - d) for j in range(m)]
    b = bundle_ev(q, d, G, k, rho)
    bb = b[2]
    c = [ev_sub(bb[j], b0[j]) for j in range(m)]
    if mut == "c_drop":
        c = [ev_zero(q) for _ in range(m)]
    # Type-P sums
    P1 = ev_zero(q)
    for j in range(m):
        P1 = ev_add(P1, ev_mul(b0[j], ev_add(P(j - s), P(j + s))))
    P2 = ev_zero(q)
    for j in range(m - s):
        P2 = ev_add(P2, ev_mul(b0[j], b0[j + s]))
    # remaining pieces
    R = {}
    R["c_lin"] = ev_zero(q)
    for j in range(m):
        R["c_lin"] = ev_add(R["c_lin"], ev_mul(c[j], ev_add(P(j - s), P(j + s))))
    R["t1corr"] = ev_zero(q)
    for j in range(s):
        R["t1corr"] = ev_add(R["t1corr"], ev_mul(bb[j], delta(j - s)))
    R["t2corr"] = ev_zero(q)
    t2off = 0 if mut == "t2corr_shift" else rho
    for j in range(m - s, m):
        R["t2corr"] = ev_sub(R["t2corr"], ev_mul(bb[j], delta(j + s - t2off)))
    R["c_b0"] = ev_zero(q)
    for j in range(m - s):
        R["c_b0"] = ev_add(R["c_b0"], ev_mul(c[j], b0[j + s]))
    R["b0_c"] = ev_zero(q)
    for j in range(m - s):
        R["b0_c"] = ev_add(R["b0_c"], ev_mul(b0[j], c[j + s]))
    R["c_c"] = ev_zero(q)
    for j in range(m - s):
        R["c_c"] = ev_add(R["c_c"], ev_mul(c[j], c[j + s]))
    # identity D = P1 + P2 + sum R
    tot = ev_add(P1, P2)
    for v in R.values():
        tot = ev_add(tot, v)
    if tot != D_ev(b, s):
        return False, ("decomposition", q, d, G, k, rho, s)
    # every R piece is invariant from m to m+q
    G2 = G + q
    m2 = G2 + d
    B22 = m2 - k

    def P2f(t):
        return pw[t % q]

    def F2(a):
        return ev_sub(P2f(a + k), P2f(a))

    def delta2(a):
        return ev_sub(P2f(a + rho), P2f(a))

    b02 = [F2(j - d) for j in range(m2)]
    b2b = bundle_ev(q, d, G2, k, rho)[2]
    c2 = [ev_sub(b2b[j], b02[j]) for j in range(m2)]
    R2 = {}
    R2["c_lin"] = ev_zero(q)
    for j in range(m2):
        R2["c_lin"] = ev_add(R2["c_lin"], ev_mul(c2[j], ev_add(P2f(j - s), P2f(j + s))))
    R2["t1corr"] = ev_zero(q)
    for j in range(s):
        R2["t1corr"] = ev_add(R2["t1corr"], ev_mul(b2b[j], delta2(j - s)))
    R2["t2corr"] = ev_zero(q)
    for j in range(m2 - s, m2):
        R2["t2corr"] = ev_sub(R2["t2corr"], ev_mul(b2b[j], delta2(j + s - t2off)))
    R2["c_b0"] = ev_zero(q)
    for j in range(m2 - s):
        R2["c_b0"] = ev_add(R2["c_b0"], ev_mul(c2[j], b02[j + s]))
    R2["b0_c"] = ev_zero(q)
    for j in range(m2 - s):
        R2["b0_c"] = ev_add(R2["b0_c"], ev_mul(b02[j], c2[j + s]))
    R2["c_c"] = ev_zero(q)
    for j in range(m2 - s):
        R2["c_c"] = ev_add(R2["c_c"], ev_mul(c2[j], c2[j + s]))
    for key in R:
        if ev_is_zero(ev_sub(R[key], R2[key])) is False:
            # compare against m or m+2q depending on the mutation
            Gx = G + 2 * q if mut == "trans_two_q" else G2
            mx = Gx + d
            px = [ev_var(q, i) for i in range(q)]
            def Px(t):
                return px[t % q]
            def Fx(a):
                return ev_sub(Px(a + k), Px(a))
            def dx(a):
                return ev_sub(Px(a + rho), Px(a))
            b0x = [Fx(j - d) for j in range(mx)]
            bx = bundle_ev(q, d, Gx, k, rho)[2]
            cx = [ev_sub(bx[j], b0x[j]) for j in range(mx)]
            Rx = {}
            Rx["c_lin"] = ev_zero(q)
            for j in range(mx):
                Rx["c_lin"] = ev_add(Rx["c_lin"], ev_mul(cx[j], ev_add(Px(j - s), Px(j + s))))
            Rx["t1corr"] = ev_zero(q)
            for j in range(s):
                Rx["t1corr"] = ev_add(Rx["t1corr"], ev_mul(bx[j], dx(j - s)))
            Rx["t2corr"] = ev_zero(q)
            for j in range(mx - s, mx):
                Rx["t2corr"] = ev_sub(Rx["t2corr"], ev_mul(bx[j], dx(j + s - rho)))
            Rx["c_b0"] = ev_zero(q)
            for j in range(mx - s):
                Rx["c_b0"] = ev_add(Rx["c_b0"], ev_mul(cx[j], b0x[j + s]))
            Rx["b0_c"] = ev_zero(q)
            for j in range(mx - s):
                Rx["b0_c"] = ev_add(Rx["b0_c"], ev_mul(b0x[j], cx[j + s]))
            Rx["c_c"] = ev_zero(q)
            for j in range(mx - s):
                Rx["c_c"] = ev_add(Rx["c_c"], ev_mul(cx[j], cx[j + s]))
            if not ev_is_zero(ev_sub(R[key], Rx[key])):
                return False, ("piece not invariant", key, q, d, G, k, rho, s)
    # the period sum rho_s = sum_c F(c)(pi(c-s) + pi(c+s) + F(c+s)) is zero
    rho_form = ev_zero(q)
    for c in range(q):
        term = ev_add(ev_add(P(c - s), P(c + s)), F(c + s))
        if mut == "period_drop_auto":
            term = ev_add(P(c - s), P(c + s))
        rho_form = ev_add(rho_form, ev_mul(F(c), term))
    if not ev_is_zero(rho_form):
        return False, ("period sum nonzero", q, k, rho, s)
    return True, None


def block_C(cfg, mut=None, tag="default"):
    """Corollary M-IND: E_s(m+q) = E_s(m) for 1 <= s <= m-q-1, s+q <= G-k."""
    inside = outside = outside_diff = 0
    first_diff = None
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                m = G + d
                for k in range(1, G):
                    if is_orbit(q, G, k):
                        continue
                    b0 = bundle_ev(q, d, G, k, rho)
                    b1 = bundle_ev(q, d, G + q, k, rho)
                    for s in range(1, m - q):
                        e0 = E_ev(b0, s, q)
                        e1 = E_ev(b1, s, q)
                        cond = s + q <= G - k + q if mut == "mind_cond_plus_q" else s + q <= G - k
                        if cond:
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
    return pin("C_" + tag, data), data


def block_D(cfg, mut=None, tag="default"):
    """The kernel-lag bridge: E_s(m') = -cut_A at m' = s+2d for k <= d-q.

    Checks every side condition exactly and counts the instances.  Also
    checks the transfer back to the original instance on the s = G (mod q)
    slice (E_s(m) = -cut_A), where M-IND steps from m to m'."""
    bridge = 0
    transfer = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(2, cfg["D0max"] + 1):
            d = q * D0
            for k in range(1, d - q + 1):
                for s in range(4 * d + 1, 4 * d + 1 + cfg["Sspan"]):
                    Gp = s + d
                    mp = Gp + d
                    rhop = Gp % q
                    if not (mp > 6 * d and 1 <= k <= Gp - d and s + q <= Gp - k
                            and s <= Gp - q - 1 and s < mp):
                        return False, ("side condition", q, d, s, k)
                    lag = s if mut == "bridge_lag_s" else s + q
                    b = bundle_ev(q, d, Gp, k, rhop)
                    Es = ev_sub(D_ev(b, lag), D_ev(b, s))
                    target = ev_neg(cut_ev(q, k))
                    if Es != target:
                        return False, ("bridge", q, d, s, k, lag)
                    bridge += 1
                    # transfer to the original instance
                    G0 = 6 * d + 2 + ((Gp - (6 * d + 2)) % q)
                    if s % q != G0 % q:
                        continue
                    if not (s + q <= G0 - k and s <= G0 - q - 1):
                        continue
                    b0 = bundle_ev(q, d, G0, k, G0 % q)
                    if E_ev(b0, s, q) != target:
                        return False, ("transfer", q, d, G0, s, k)
                    transfer += 1
    return pin("D_" + tag, (bridge, transfer)), (bridge, transfer)


def block_E(cfg, mut=None, tag="default"):
    """Sharpness: s = G-k works at the pinned instance, s = G-k+1 fails.

    The failure is confirmed definitionally at an explicit p."""
    q, d, G, k = 3, 3, 20, 1
    rho = G % q
    m = G + d
    K = G - k
    b0 = bundle_ev(q, d, G, k, rho)
    b1 = bundle_ev(q, d, G + q, k, rho)
    if D_ev(b0, K) != D_ev(b1, K):
        return False, ("s = G-k fails", q, d, G, k)
    v0 = D_ev(b0, K + 1)
    v1 = D_ev(b1, K + 1)
    if v0 == v1:
        return False, ("s = G-k+1 does not fail", q, d, G, k)
    i = next(i for i in range(len(v0)) if v0[i] != v1[i])
    p = points(q)[i]
    a = D_definitional(q, d, G, k, rho, p, K + 1)
    bb = D_definitional(q, d, G + q, k, rho, p, K + 1)
    if a == bb:
        return False, ("definitional mismatch", q, d, G, k, p)
    data = (q, d, G, k, rho, K + 1, p, a, bb)
    return pin("E_" + tag, data), data


BLOCKS = dict(DEF=block_DEF, A=block_A, A0=block_A0, B=block_B, C=block_C,
              D=block_D, E=block_E)

# ===========================================================================
# 7. Semantic mutation tests: each mutates a decision inside a block on a
#    small range with pins disabled; the block must fail by its own semantic
#    assertions, not by a count pin.
# ===========================================================================

MUTATIONS = [
    ("DEF", "delta_sign", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "drop_auto", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "runs_shift", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "rho_zero", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "w_shift", dict(qmax=2, D0max=1, Gspan=2)),
    ("A", "cond_plus_q", dict(qmax=3, D0max=1, Gspan=4)),
    ("B", "c_drop", dict(qmax=2, D0max=1, Gspan=2)),
    ("B", "period_drop_auto", dict(qmax=2, D0max=1, Gspan=2)),
    ("B", "t2corr_shift", dict(qmax=3, D0max=1, Gspan=2)),
    ("C", "mind_cond_plus_q", dict(qmax=3, D0max=1, Gspan=2)),
    ("D", "bridge_lag_s", dict(qmax=2, D0max=2, Sspan=1)),
]


def run_mutations():
    global PIN_CHECK
    caught = 0
    for block, mut, small in MUTATIONS:
        PIN_CHECK = False
        if block == "C":
            cfg = dict(qmax=small["qmax"], D0max=small["D0max"], Gspan=small["Gspan"])
        elif block == "D":
            cfg = dict(qmax=small["qmax"], D0max=small["D0max"], Sspan=small["Sspan"])
        else:
            cfg = small
        ok, data = BLOCKS[block](cfg, mut=mut, tag="mut")
        PIN_CHECK = True
        hit = not ok
        caught += hit
        print(f"  mutation {block}:{mut}: {'caught' if hit else 'SURVIVED'}  {str(data)[:100]}")
    return caught, len(MUTATIONS)


def main(argv):
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    t0 = time.time()
    ok_all = True
    configs = {
        "DEF": (dict(qmax=3, D0max=2, Gspan=2) if deep else DEF_CFG),
        "A": (dict(qmax=5, D0max=2, Gspan=6) if deep else A_CFG),
        "A0": A0_CFG,
        "B": (dict(qmax=4, D0max=2, Gspan=8) if deep else B_CFG),
        "C": (dict(qmax=5, D0max=2, Gspan=4) if deep else C_CFG),
        "D": (dict(qmax=5, D0max=3, Sspan=4) if deep else D_CFG),
        "E": {},
    }
    tag = "deep" if deep else "default"
    for name in ("DEF", "A", "A0", "B", "C", "D", "E"):
        block_tag = "default" if name == "A0" else tag
        ok, data = BLOCKS[name](configs[name], tag=block_tag)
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
