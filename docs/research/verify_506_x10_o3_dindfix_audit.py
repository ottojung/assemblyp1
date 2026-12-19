#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-dindfix-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for this audit; no code is shared with the packet
verifier verify_506_x10_o3_dindfix.py.  The two differ in representation:

  * this verifier keeps exact sparse multilinear polynomials in
    p_0..p_{q-1}, reduced by p_i^2 = p_i.  The reduced form is canonical, so
    equality of two dicts is equality as functions on the whole binary cube
    (and, for the period sum, equality as a polynomial);
  * the defect is built from the *definitional* 2m-circular pair counts
    n_11(S,s) - n_11(T,s) with S = w+v+z, T = w+w and explicit modular
    indexing, not from the C2-DEFECT expansion;
  * the packet verifier evaluates forms as vectors over the 2^q points and
    builds D_s from C2-DEFECT.

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every count is pinned in PINS (a missing pin fails the run),
and every block failure is fatal: main returns nonzero unless every block is
True.

Usage:
    python3 verify_506_x10_o3_dindfix_audit.py              # default ranges
    python3 verify_506_x10_o3_dindfix_audit.py --deep       # extended ranges
    python3 verify_506_x10_o3_dindfix_audit.py --mutate     # semantic mutations
    python3 verify_506_x10_o3_dindfix_audit.py --record     # print observed pins
"""

import sys
import time
import resource

# ===========================================================================
# 1. Exact sparse multilinear polynomials over p_0..p_{q-1}, p_i^2 = p_i.
#    A monomial is a sorted tuple of distinct variable indices.
# ===========================================================================


def pvar(i):
    return {(i,): 1}


PZERO = {}


def padd(a, b):
    out = dict(a)
    for mono, coef in b.items():
        out[mono] = out.get(mono, 0) + coef
    return {mono: coef for mono, coef in out.items() if coef}


def pneg(a):
    return {mono: -coef for mono, coef in a.items()}


def psub(a, b):
    return padd(a, pneg(b))


def pmul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            # multiplicities collapse: p_i * p_i = p_i
            mono = tuple(sorted(set(ma) | set(mb)))
            out[mono] = out.get(mono, 0) + ca * cb
    return {mono: coef for mono, coef in out.items() if coef}


def psum(terms):
    out = {}
    for term in terms:
        out = padd(out, term)
    return out


def pev(poly, point):
    total = 0
    for mono, coef in poly.items():
        value = coef
        for i in mono:
            value *= point[i]
        total += value
    return total


# ===========================================================================
# 2. The c = 2 bundle, definitionally.
#
#    m = G+d, w_t = p_{t mod q}, P = w[:G], v = w[G:m],
#    z = rot_k(P), S = w+v+z, T = w+w, b = (v+z) - w.
#    No E-FIX and no C2-DEFECT is used here.
# ===========================================================================


def pletter(t):
    return pvar(t)


def word_w(q, m):
    return [pletter(t % q) for t in range(m)]


def bundle(q, d, G, k):
    """(m, w, b) with b = A - w, A = v+z, all definitional."""
    m = G + d
    w = word_w(q, m)
    v = w[G:m]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    A = v + z
    b = [psub(A[j], w[j]) for j in range(m)]
    return m, w, b


def n11(W, s):
    """#{t : W_t = W_{t+s} = 1} as a polynomial, W a list of monomials."""
    n = len(W)
    return psum(pmul(W[t], W[(t + s) % n]) for t in range(n))


_TWORD = {}


def tword(q, m):
    key = (q, m)
    if key not in _TWORD:
        w = word_w(q, m)
        _TWORD[key] = w + w
    return _TWORD[key]


def D_def(q, d, G, k, s):
    """The definitional defect n_11(S,s) - n_11(T,s) as a polynomial."""
    m, w, b = bundle(q, d, G, k)
    S = w + w[G:m] + [w[:G][(t + k) % G] for t in range(G)]
    return psub(n11(S, s), n11(tword(q, m), s))


def cut_A(q, k):
    out = PZERO
    for i in range(q):
        f = psub(pvar((i + k) % q), pvar(i))
        out = padd(out, pmul(f, f))
    return out


# ===========================================================================
# 3. The fast form (E-FIX + C2-DEFECT), my own implementation, for the
#    definitional cross-check only.
# ===========================================================================


def delta(q, a, rho, mut=None):
    if mut == "delta_sign":
        return psub(pvar(a % q), pvar((a + rho) % q))
    if mut == "rho_zero":
        return PZERO
    return psub(pvar((a + rho) % q), pvar(a % q))


def fk(q, a, t):
    return psub(pvar((t + a) % q), pvar(t % q))


def b_fast(q, d, G, k, rho, mut=None):
    K = G - k
    b = [delta(q, j, rho, mut) for j in range(d)]
    for t in range(G):
        if mut == "tail_switch":
            b.append(fk(q, k, t))
        elif t < K:
            b.append(fk(q, k, t))
        else:
            b.append(fk(q, k - rho, t))
    return b


def D_fast(q, d, G, k, rho, s, mut=None):
    m = G + d
    b = b_fast(q, d, G, k, rho, mut)
    res = PZERO
    for j in range(m):
        # circular w: w_t = p_{t mod q} for t in [0, m)
        wm = padd(pletter(((j - s) % m) % q), pletter(((j + s) % m) % q))
        res = padd(res, pmul(b[j], wm))
    if mut != "drop_auto":
        for j in range(m - s):
            res = padd(res, pmul(b[j], b[j + s]))
    return res


# ===========================================================================
# 4. The proof's decomposition, checked as an identity of polynomials.
# ===========================================================================


def decompose(q, d, G, k, rho, s, mut=None):
    """Checks (2.2), the invariance of every R piece, rho_s = 0, and the
    period-sum computation (P1+P2)(m+q) - (P1+P2)(m) = rho_s."""
    m = G + d
    K = G - k
    _, _, b = bundle(q, d, G, k)
    b0 = [fk(q, k, j - d) for j in range(m)]
    if mut == "c_drop":
        c = [PZERO for _ in range(m)]
    else:
        c = [psub(b[j], b0[j]) for j in range(m)]

    def P(t):
        return pletter(t % q)

    def F(a):
        return psub(P(a + k), P(a))

    def dl(a):
        return delta(q, a, rho)

    P1 = psum(pmul(b0[j], padd(P(j - s), P(j + s))) for j in range(m))
    P2 = psum(pmul(b0[j], b0[j + s]) for j in range(m - s))
    R = {}
    R["c_lin"] = psum(pmul(c[j], padd(P(j - s), P(j + s))) for j in range(m))
    R["t1corr"] = psum(pmul(b[j], dl(j - s)) for j in range(s))
    R["t2corr"] = pneg(psum(pmul(b[j], dl(j + s - rho))
                           for j in range(m - s, m)))
    R["c_b0"] = psum(pmul(c[j], b0[j + s]) for j in range(m - s))
    R["b0_c"] = psum(pmul(b0[j], c[j + s]) for j in range(m - s))
    R["c_c"] = psum(pmul(c[j], c[j + s]) for j in range(m - s))
    total = padd(padd(P1, P2), psum(R.values()))
    if total != D_def(q, d, G, k, s):
        return False, ("decomposition", q, d, G, k, rho, s)

    # every R piece at m+q equals its value at m
    G2 = G + q
    m2 = G2 + d
    _, _, b2 = bundle(q, d, G2, k)
    b02 = [fk(q, k, j - d) for j in range(m2)]
    c2 = [psub(b2[j], b02[j]) for j in range(m2)]
    R2 = {}
    R2["c_lin"] = psum(pmul(c2[j], padd(P(j - s), P(j + s))) for j in range(m2))
    R2["t1corr"] = psum(pmul(b2[j], dl(j - s)) for j in range(s))
    R2["t2corr"] = pneg(psum(pmul(b2[j], dl(j + s - rho))
                            for j in range(m2 - s, m2)))
    R2["c_b0"] = psum(pmul(c2[j], b02[j + s]) for j in range(m2 - s))
    R2["b0_c"] = psum(pmul(b02[j], c2[j + s]) for j in range(m2 - s))
    R2["c_c"] = psum(pmul(c2[j], c2[j + s]) for j in range(m2 - s))
    for key in R:
        if R[key] != R2[key]:
            return False, ("piece not invariant", key, q, d, G, k, rho, s)

    # the period sum rho_s as a polynomial
    terms = []
    for cc in range(q):
        term = padd(padd(P(cc - s), P(cc + s)), F(cc + s))
        if mut == "period_drop_auto":
            term = padd(P(cc - s), P(cc + s))
        terms.append(pmul(F(cc), term))
    rho_form = psum(terms)
    if rho_form != PZERO:
        return False, ("period sum nonzero", q, k, rho, s)

    # the period sum really is the change of P1+P2 from m to m+q
    P1b = psum(pmul(b02[j], padd(P(j - s), P(j + s))) for j in range(m2))
    P2b = psum(pmul(b02[j], b02[j + s]) for j in range(m2 - s))
    change = psub(padd(P1b, P2b), padd(P1, P2))
    if change != rho_form:
        return False, ("period sum mismatch", q, d, G, k, rho, s)
    return True, None


# ===========================================================================
# 5. Pins.  Filled from the independent runs of this verifier; a missing pin
#    fails the run.
# ===========================================================================

PINS = {
    "DEF_default": (1443, 9628),
    "A_default": (37140, 37140, 18534, (2, 2, 15, 2, 1, 14)),
    "A0_default": (39791, 53123, 28160, 0, (3, 3, 20, 1, 2, 20)),
    "B_default": 8051,
    "C_default": (11527, 16932, 5259, (2, 2, 14, 1, 0, 13)),
    "D_default": (81, 81),
    "E_default": (3, 3, 20, 1, 2, 20, (0, 1, 1), -14, -13, 4),
    "SIDE_default": (18, 6, (3, 6, 4, 26), 18, 0),
    "W_default": (1, 2, 0, False, False, True, True),
    "DEF_deep": (6487, 43512),
    "A_deep": (35656, 35656, 14898, (2, 2, 15, 2, 1, 14)),
    "B_deep": 13813,
    "C_deep": (10526, 15992, 5714, (2, 2, 14, 1, 0, 13)),
    "D_deep": (168, 168),
    "SIDE_deep": (32, 12, (3, 6, 4, 26), 32, 0),
    "ALG_default": (5, 5),
}

PIN_CHECK = True
RECORDED = {}


def pin(name, value):
    RECORDED[name] = value
    if not PIN_CHECK:
        return True
    if name not in PINS:
        return False
    return PINS[name] == value


# ===========================================================================
# 6. Blocks.
# ===========================================================================


def block_DEF(cfg, mut=None, tag="default"):
    """D_fast (E-FIX + C2-DEFECT) equals the definitional defect, every k, s."""
    triples = 0
    points_covered = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                m = G + d
                for k in range(0, G):
                    for s in range(0, m):
                        if D_fast(q, d, G, k, rho, s, mut) != D_def(q, d, G, k, s):
                            return False, (triples, q, d, G, k, s)
                        triples += 1
                        points_covered += 1 << q
    data = (triples, points_covered)
    return pin("DEF_" + tag, data), data


def block_A(cfg, mut=None, tag="default"):
    """Theorem D-IND: D_s(m+q) = D_s(m) for 1 <= s <= G-k, every k."""
    inside = outside = outside_equal = 0
    first_fail = None
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                for k in range(1, G):
                    K = G - k
                    for s in range(1, G + 1):
                        eq = D_def(q, d, G, k, s) == D_def(q, d, G + q, k, s)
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
                                first_fail = (q, d, G, k, G % q, s)
    data = (inside, outside, outside_equal, first_fail)
    return pin("A_" + tag, data), data


def block_A0(cfg, mut=None, tag="default"):
    """The recorded range s+q <= G-k over the dind packet's default range."""
    inside = outside = outside_equal = 0
    first_fail = None
    fail_le = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                for k in range(1, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    K = G - k
                    for s in range(1, G + 1):
                        eq = D_def(q, d, G, k, s) == D_def(q, d, G + q, k, s)
                        if s + q <= K:
                            inside += 1
                            if not eq:
                                return False, (inside, outside, outside_equal,
                                               fail_le, first_fail)
                        else:
                            outside += 1
                            if eq:
                                outside_equal += 1
                            elif first_fail is None:
                                first_fail = (q, d, G, k, G % q, s)
                            if s <= K and not eq:
                                fail_le += 1
    data = (inside, outside, outside_equal, fail_le, first_fail)
    return pin("A0_" + tag, data), data


def block_B(cfg, mut=None, tag="default"):
    """The decomposition, every R piece invariant, rho_s = 0, period change."""
    inst = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                rho = G % q
                for k in range(1, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    for s in range(1, G - k + 1):
                        ok, data = decompose(q, d, G, k, rho, s, mut)
                        if not ok:
                            return False, (inst, data)
                        inst += 1
    return pin("B_" + tag, inst), inst


def block_C(cfg, mut=None, tag="default"):
    """Corollary M-IND: E_s(m+q) = E_s(m) for s+q <= G-k, 1 <= s <= m-q-1."""
    inside = outside = outside_diff = 0
    first_diff = None
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(1, cfg["D0max"] + 1):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + cfg["Gspan"]):
                m = G + d
                for k in range(1, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    for s in range(1, m - q):
                        e0 = psub(D_def(q, d, G, k, s + q), D_def(q, d, G, k, s))
                        e1 = psub(D_def(q, d, G + q, k, s + q),
                                  D_def(q, d, G + q, k, s))
                        cond = (s + q <= G - k + q if mut == "mind_cond_plus_q"
                                else s + q <= G - k)
                        if cond:
                            inside += 1
                            if e0 != e1:
                                return False, (inside, outside, outside_diff, first_diff)
                        else:
                            outside += 1
                            if e0 != e1:
                                outside_diff += 1
                                if first_diff is None:
                                    first_diff = (q, d, G, k, G % q, s)
    data = (inside, outside, outside_diff, first_diff)
    return pin("C_" + tag, data), data


def block_D(cfg, mut=None, tag="default"):
    """The kernel-lag bridge for k <= d-q: both steps and the transfer."""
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
                    if not (mp > 6 * d and 1 <= k <= Gp - d
                            and s + q <= Gp - k and s <= Gp - q - 1 and s < mp):
                        return False, ("side condition", q, d, s, k)
                    # L = G' is admissible at the shifted instance
                    if not (Gp >= 2 and 5 * mp < 6 * Gp):
                        return False, ("L admissibility", q, d, s, k)
                    # step (i): G-DIFF-POS at the shifted instance
                    if psub(D_def(q, d, Gp + q, k, s + q),
                            D_def(q, d, Gp, k, s)) != pneg(cut_A(q, k)):
                        return False, ("g-diff-pos", q, d, s, k)
                    # step (ii): D-IND at lag s+q
                    if D_def(q, d, Gp + q, k, s + q) != D_def(q, d, Gp, k, s + q):
                        return False, ("d-ind at s+q", q, d, s, k)
                    # conclusion
                    lag = s if mut == "bridge_lag_s" else s + q
                    Es = psub(D_def(q, d, Gp, k, lag), D_def(q, d, Gp, k, s))
                    target = pneg(cut_A(q, k))
                    if Es != target:
                        return False, ("bridge", q, d, s, k, lag)
                    bridge += 1
                    # transfer by M-IND steps from the smallest instance
                    G0 = 6 * d + 2 + ((Gp - (6 * d + 2)) % q)
                    if s % q != G0 % q:
                        continue
                    if not (s + q <= G0 - k and s <= G0 - q - 1):
                        continue
                    G = G0
                    cur = psub(D_def(q, d, G, k, s + q), D_def(q, d, G, k, s))
                    while G < Gp:
                        if not (G >= s + q + k):
                            return False, ("m-ind step out of range", q, d, G, s, k)
                        nxt = psub(D_def(q, d, G + q, k, s + q),
                                   D_def(q, d, G + q, k, s))
                        if cur != nxt:
                            return False, ("transfer step", q, d, G, s, k)
                        cur = nxt
                        G += q
                    if cur != target:
                        return False, ("transfer final", q, d, Gp, s, k)
                    transfer += 1
    data = (bridge, transfer)
    return pin("D_" + tag, data), data


def block_E(cfg, mut=None, tag="default"):
    """Sharpness at (3,3,20,1,2,20): s = K agrees, s = K+1 fails, at p = 011."""
    q, d, G, k = 3, 3, 20, 1
    K = G - k
    eqK = D_def(q, d, G, k, K) == D_def(q, d, G + q, k, K)
    v0 = D_def(q, d, G, k, K + 1)
    v1 = D_def(q, d, G + q, k, K + 1)
    eqK1 = v0 == v1
    if mut == "swap":
        eqK, eqK1 = eqK1, eqK
    if not eqK:
        return False, ("s = K differs", q, d, G, k)
    if eqK1:
        return False, ("s = K+1 agrees", q, d, G, k)
    p = (0, 1, 1)
    e0, e1 = pev(v0, p), pev(v1, p)
    if (e0, e1) != (-14, -13):
        return False, ("point values", e0, e1)
    diff = psub(v0, v1)
    data = (q, d, G, k, G % q, K + 1, p, e0, e1, len(diff))
    return pin("E_" + tag, data), data


def block_SIDE(cfg, mut=None, tag="default"):
    """Whether the bridge hypotheses are needed: one step past each."""
    past_k = past_k_fail = 0
    first_past = None
    s_eq_4d = s_eq_4d_fail = 0
    for q in range(2, cfg["qmax"] + 1):
        for D0 in range(2, cfg["D0max"] + 1):
            d = q * D0
            for s in range(4 * d + 1, 4 * d + 1 + cfg["Sspan"]):
                Gp = s + d
                mp = Gp + d
                # one step past k <= d-q: the D-IND range no longer covers
                k = d - q + 1
                if k >= 1 and mp > 6 * d and s <= Gp - q - 1 and s < mp:
                    past_k += 1
                    E = psub(D_def(q, d, Gp, k, s + q), D_def(q, d, Gp, k, s))
                    if E != pneg(cut_A(q, k)):
                        past_k_fail += 1
                        if first_past is None:
                            first_past = (q, d, k, s)
                # s = 4d: the G-DIFF-POS hypothesis m > 6d is not available
                s0 = 4 * d
                G0p = s0 + d
                m0p = G0p + d
                k = 1
                if s0 <= G0p - q - 1 and s0 < m0p:
                    s_eq_4d += 1
                    E = psub(D_def(q, d, G0p, k, s0 + q),
                            D_def(q, d, G0p, k, s0))
                    if E != pneg(cut_A(q, k)):
                        s_eq_4d_fail += 1
    data = (past_k, past_k_fail, first_past, s_eq_4d, s_eq_4d_fail)
    return pin("SIDE_" + tag, data), data


def block_W(cfg, mut=None, tag="default"):
    """The R-O3S-3 witness (3,3,2,1,13) is outside the bridge hypotheses."""
    q, d, k, rho, s = 3, 3, 2, 1, 13
    D0 = d // q
    in_bridge = (D0 >= 2 and 1 <= k <= d - q)
    if in_bridge:
        return False, ("witness unexpectedly in range", q, d, k)
    Gp = s + d
    e13_16 = psub(D_def(q, d, Gp, k, s + q), D_def(q, d, Gp, k, s))
    e13_19 = psub(D_def(q, d, Gp + q, k, s + q), D_def(q, d, Gp + q, k, s))
    # E_{G'} at G' is the boundary lag s+q = m' (d = q): a D-identity
    boundary = psub(D_def(q, d, Gp, k, s + q + q), D_def(q, d, Gp, k, s + q))
    data = (D0, k, d - q, s + q <= Gp - k, e13_16 == e13_19,
            boundary == pneg(cut_A(q, k)), e13_19 == pneg(cut_A(q, k)))
    return pin("W_" + tag, data), data


def block_ALG(cfg, mut=None, tag="default"):
    """The reindexing identities of the period-sum step.

    The note (Sec. 2.4) writes rho_s = (A - B) + (C - D) with
    A = sum p_{c+k} p_{c-s}, B = sum p_c p_{c+s+k}, C = sum p_{c+k} p_{c+s+k},
    D = sum p_c p_{c-s}, and says the first bracket vanishes by c -> c-s-k in
    its second sum and the second by c -> c-s in its second sum.  Both are
    checked literally, plus the direct reindexings A = B (c -> c+s in A) and
    C = D (c -> c-k in C).  The two-step form works because
    sum p_c p_{c+t} = sum p_c p_{c-t} for every t.
    """
    literal = 0
    direct = 0
    for q, k, s in ((4, 1, 1), (5, 2, 1), (6, 1, 1), (6, 2, 3), (7, 3, 2)):
        def S(f):
            return psum(f(c) for c in range(q))

        A = S(lambda c: pmul(pvar((c + k) % q), pvar((c - s) % q)))
        B = S(lambda c: pmul(pvar(c % q), pvar((c + s + k) % q)))
        C = S(lambda c: pmul(pvar((c + k) % q), pvar((c + s + k) % q)))
        D = S(lambda c: pmul(pvar(c % q), pvar((c - s) % q)))
        # the note's displayed substitutions, applied to the second sums
        Bn = S(lambda c: pmul(pvar((c - s - k) % q), pvar(c % q)))
        Dn = S(lambda c: pmul(pvar((c - s) % q), pvar((c - 2 * s) % q)))
        if A != Bn or C != Dn:
            return False, ("note substitution fails", q, k, s)
        literal += 1
        # the direct reindexings
        if A != B or C != D:
            return False, ("direct reindexing fails", q, k, s)
        direct += 1
    data = (literal, direct)
    return pin("ALG_" + tag, data), data


BLOCKS = {
    "DEF": block_DEF,
    "A": block_A,
    "A0": block_A0,
    "B": block_B,
    "C": block_C,
    "D": block_D,
    "E": block_E,
    "SIDE": block_SIDE,
    "W": block_W,
    "ALG": block_ALG,
}


# ===========================================================================
# 7. Semantic mutations of this verifier's own decisions.
# ===========================================================================

MUTATIONS = [
    ("DEF", "delta_sign", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "drop_auto", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "tail_switch", dict(qmax=2, D0max=1, Gspan=2)),
    ("DEF", "rho_zero", dict(qmax=2, D0max=1, Gspan=2)),
    ("A", "cond_plus_q", dict(qmax=3, D0max=1, Gspan=12)),
    ("B", "c_drop", dict(qmax=2, D0max=1, Gspan=2)),
    ("B", "period_drop_auto", dict(qmax=2, D0max=1, Gspan=2)),
    ("C", "mind_cond_plus_q", dict(qmax=3, D0max=1, Gspan=2)),
    ("D", "bridge_lag_s", dict(qmax=2, D0max=2, Sspan=1)),
    ("E", "swap", {}),
]


def run_mutations():
    global PIN_CHECK
    caught = 0
    for block, mut, small in MUTATIONS:
        PIN_CHECK = False
        ok, data = BLOCKS[block](small, mut=mut, tag="mut")
        PIN_CHECK = True
        hit = not ok
        caught += hit
        print("  mutation %s:%s: %s  %s"
              % (block, mut, "caught" if hit else "SURVIVED", str(data)[:100]))
    return caught, len(MUTATIONS)


# ===========================================================================
# 8. Main.
# ===========================================================================


def main(argv):
    global PIN_CHECK
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    record = "--record" in argv
    only = None
    for i, a in enumerate(argv):
        if a == "--blocks" and i + 1 < len(argv):
            only = set(argv[i + 1].split(","))
    if record:
        PIN_CHECK = False
    t0 = time.time()
    ok_all = True
    configs = {
        "DEF": (dict(qmax=3, D0max=2, Gspan=2) if deep
                else dict(qmax=3, D0max=1, Gspan=2)),
        "A": (dict(qmax=5, D0max=2, Gspan=6) if deep
              else dict(qmax=4, D0max=2, Gspan=10)),
        "A0": dict(qmax=4, D0max=2, Gspan=20),
        "B": (dict(qmax=4, D0max=2, Gspan=8) if deep
              else dict(qmax=4, D0max=2, Gspan=5)),
        "C": (dict(qmax=5, D0max=2, Gspan=4) if deep
              else dict(qmax=4, D0max=2, Gspan=8)),
        "D": (dict(qmax=5, D0max=3, Sspan=4) if deep
              else dict(qmax=4, D0max=3, Sspan=3)),
        "E": {},
        "SIDE": (dict(qmax=5, D0max=3, Sspan=4) if deep
                 else dict(qmax=4, D0max=3, Sspan=3)),
        "W": {},
        "ALG": {},
    }
    tag = "deep" if deep else "default"
    for name in ("DEF", "A", "A0", "B", "C", "D", "E", "SIDE", "W", "ALG"):
        if only is not None and name not in only:
            continue
        block_tag = "default" if name in ("A0", "E", "W", "ALG") else tag
        ok, data = BLOCKS[name](configs[name], tag=block_tag)
        ok_all = ok_all and ok
        print("Block %s: %s  %s" % (name, "OK" if ok else "FAIL", data))
    if mutate:
        caught, total = run_mutations()
        ok_all = ok_all and caught == total
        print("Mutations: %d/%d caught" % (caught, total))
    if record:
        print("\nPINS = {")
        for name in sorted(RECORDED):
            print("    %r: %r," % (name, RECORDED[name]))
        print("}")
    peak_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print("total %.1f s, peak memory %.1f MB" % (time.time() - t0, peak_mb))
    print("OK" if ok_all else "FAIL")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
