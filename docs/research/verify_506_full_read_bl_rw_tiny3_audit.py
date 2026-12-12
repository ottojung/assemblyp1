#!/usr/bin/env python3
"""Independent exact audit verifier for full-read-bl-rw-tiny3-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
Finite checks are evidence for the listed instances/identities only,
except the exhaustive index/vertex closures in [C], which cover all
period pairs in the proof and all 4^8 vertices v for |Sigma|=4.
The all-parameter statements are audited in the accompanying note.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def ceil_log2_int(n):
    """ceil(log2(n)) for integer n>=1."""
    assert n >= 1
    return (n - 1).bit_length()


def ceil_log2_ratio(p, q):
    """ceil(log2(p/q)) for p>=q>=1 (the domain used here: 2L/c>=2)."""
    assert p >= q >= 1
    k = 0
    while q * (1 << k) < p:
        k += 1
    return k


def t_b_max(L):
    return Fraction(7 + ceil_log2_int(16 * L), 3)


DDEN = Fraction(2402, 75)
CONST_BND = DDEN * 6125  # 588490/3


def bnd_ratio(m, d, L1, h1, L):
    """(Phi_BND/T_B^max)/(kappa*cap) lower bound, from gamma=m/(L1*h)."""
    h = d * h1
    gamma = Fraction(m, L1 * h)
    phi_lb = gamma * gamma / DDEN
    kappa_cap = Fraction(6125 * L, (10 ** 9) * h ** 4)
    return (phi_lb / t_b_max(L)) / kappa_cap


def m_need_bnd(d, L1, h1):
    L = d * L1
    m = 1
    while bnd_ratio(m, d, L1, h1, L) < 1:
        m += 1
    return m


def check_ln2_letter():
    # ln2 = 2*atanh(1/3); partial sum + geometric tail bound (ratio < x^2).
    x = Fraction(1, 3)
    N = 10
    partial = Fraction(0)
    for n in range(N):
        partial += x ** (2 * n + 1) / (2 * n + 1)
    partial *= 2
    first_tail = x ** (2 * N + 1) / (2 * N + 1)
    tail_ub = 2 * first_tail / (1 - x * x)  # each later ratio < x^2
    lo, hi = partial, partial + tail_ub
    assert lo > Fraction(69, 100) and hi < Fraction(7, 10), (lo, hi)
    print(f"    NUMERIC-INT ln2 bracket ({lo} < ln2 < {hi} subset of (69/100,7/10)) (exact)")

    # LET constants, re-derived.
    coeff = Fraction(98, 225) ** 2 * Fraction(250, 253)
    assert coeff == Fraction(19208, 102465)
    assert Fraction(196, 225) * Fraction(1, 2) == Fraction(98, 225)
    thresh = coeff * Fraction(10 ** 9, 6125)
    assert thresh == Fraction(627200000, 20493)
    floor_l = thresh.numerator // thresh.denominator
    assert floor_l == 30605
    assert Fraction(30605) <= thresh < Fraction(30606)

    def letter_ok(L, h):
        return Fraction(98, 225) ** 2 * 250 * (10 ** 9) * h ** 4 >= 253 * 6125 * L ** 5

    assert letter_ok(30605, 30605) and not letter_ok(30606, 30606)
    # Equivalence to coeff form, and monotonicity used for L<=30605 (h>=L).
    for L in (11857, 20000, 30605, 30606):
        for h in (L, L + 1, 2 * L):
            assert letter_ok(L, h) == (coeff * (10 ** 9) * h ** 4 >= 6125 * L ** 5)
    for L in (11857, 30605):
        assert letter_ok(L, L)  # hence for every h>=L at fixed L (h^4 grows)
    print(f"    NUMERIC-INT letter coeff={coeff} thresh={thresh} floor={floor_l} (exact)")

    # Theorem R(i) constant chains used by the substitution (wholeread [C] scope):
    # 8750/52500=1/6; 196*6*(4/3)=1568; 48*(37/3)=592; with ln2>69/100.
    assert Fraction(8750, 52500) == Fraction(1, 6)
    assert 196 * 6 * Fraction(4, 3) == 1568
    assert 48 * Fraction(37, 3) == 592
    Cw_kappa = Fraction(2 ** 60, 10 ** 9)
    assert Fraction(1568) / (Cw_kappa * Fraction(69, 100)) < 1
    assert Fraction(592) / (Cw_kappa * Fraction(69, 100)) <= Fraction(1, 4)
    for u in range(3, 80):
        assert 6 * u + 19 <= Fraction(37 * u, 3)
        assert Fraction(6 * u + 19, 8) >= Fraction(7, 10) * (u + 1)
        assert Fraction(u + 1) <= Fraction(4 * u, 3)
    print("[ok] [A] ln2 bracket, LET coeff/threshold/floor 30605, Theorem R(i) constant chains (exact)")


def check_B():
    assert DDEN == 32 + Fraction(2, 75)
    assert CONST_BND == Fraction(588490, 3) and CONST_BND < 214375
    # Denominator bound: gamma<1/(50h), h>=2 => 32+(8/3)gamma <= 2402/75.
    for h in (2, 3, 11857):
        assert 32 + Fraction(8, 3) * Fraction(1, 50 * h) <= DDEN
    # T_B(u) decreasing in u for fixed C=ceil(log2(16L)).
    for C in (0, 5, 26, 100):
        vals = [Fraction(u + 4 + C, u) for u in range(3, 25)]
        assert all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))
        assert vals[0] == Fraction(7 + C, 3)
    # Ratio algebra: independent gamma-based ratio == displayed BND ratio.
    for d in (1, 4, 10, 490):
        for L1 in (10, 1000, 100000):
            for e in (1, 2, 5):
                h1, L = L1 + e, d * L1
                for m in (1, 2, 5, 50):
                    lhs = Fraction(m * m * d * h1 * h1 * (10 ** 9))
                    rhs = CONST_BND * t_b_max(L) * L1 ** 3
                    assert (bnd_ratio(m, d, L1, h1, L) >= 1) == (lhs >= rhs)
                    assert bnd_ratio(m, d, L1, h1, L) == lhs / rhs
    # Tiny-note condition (m>=1) implies BND; factor identity.
    for (d, L1, e, m) in [(490, 100000, 1, 1), (490, 1000, 1, 1), (100, 5000, 2, 3)]:
        h1, L = L1 + e, d * L1
        tiny_lhs, tiny_rhs = d * (10 ** 9), 214375 * t_b_max(L) * L1
        if tiny_lhs >= tiny_rhs:
            assert bnd_ratio(m, d, L1, h1, L) >= 1
        factor = Fraction(m * m * h1 * h1, L1 * L1) * Fraction(214375) / CONST_BND
        assert bnd_ratio(m, d, L1, h1, L) == factor * Fraction(tiny_lhs, tiny_rhs)
    # Strictness: a parameter tuple with BND true (at its m_need) and tiny false.
    strict = None
    for d in (1, 2, 4, 10):
        for L1 in (1000, 10000, 100000):
            h1, L = L1 + 1, d * L1
            mn = m_need_bnd(d, L1, h1)
            tiny = d * (10 ** 9) >= 214375 * t_b_max(L) * L1
            if not tiny and bnd_ratio(mn, d, L1, h1, L) >= 1:
                strict = (d, L1, mn)
                break
        if strict:
            break
    assert strict is not None
    assert m_need_bnd(10, 100000, 100001) == 5
    assert m_need_bnd(490, 100000, 100001) == 1
    # minimality of the two shipped samples
    assert bnd_ratio(4, 10, 100000, 100001, 10 * 100000) < 1
    print(f"    NUMERIC-INT BND strictness witness (d,L1,m_need)={strict}: BND true, tiny-note condition false (exact)")
    print("[ok] [B] BND: Dden<=2402/75, const=588490/3<214375, (h1/L1)^2 algebra, m_need samples, tiny=>BND (m>=1) (exact)")


def closure_classes(p, q):
    parent = list(range(8))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(8):
        for step in (p, q):
            if i + step < 8:
                a, b = find(i), find(i + step)
                if a != b:
                    parent[a] = b
    classes = {}
    for i in range(8):
        classes.setdefault(find(i), []).append(i)
    return classes


def check_C():
    allpairs = [(p, q) for p in range(2, 9) for q in range(p + 1, 9) if p + q <= 9]
    assert allpairs == [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (4, 5)]
    gcd1 = [(p, q) for (p, q) in allpairs if gcd(p, q) == 1]
    rest = [(p, q) for (p, q) in allpairs if gcd(p, q) > 1]
    assert gcd1 == [(2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 5)]
    assert rest == [(2, 4), (2, 6), (3, 6)] and all(q % p == 0 for p, q in rest)
    for (p, q) in gcd1:
        assert len(closure_classes(p, q)) == 1, (p, q)

    # Exhaustive over all v in {0,1,2,3}^8: border formula vs direct
    # shortest-walk distance in B(Sigma,8), period<->border, ell(z)+ell(z')>=10.
    min_sum = 100
    sharp = 0
    for v in product(range(4), repeat=8):
        borders = [b for b in range(8) if v[:b] == v[8 - b:]]
        for b in borders + [b for b in range(8) if b not in borders]:
            p = 8 - b
            is_period = all(v[i] == v[i + p] for i in range(b))
            assert is_period == (b in borders)
        ells = []
        for z in range(4):
            cand = [8 - b for b in borders if v[b] == z]
            ell_border = min(cand) if cand else 9
            w = v[1:] + (z,)
            dist = None
            for t in range(9):
                m = 8 - t
                if w[8 - m:] == v[:m]:
                    dist = t
                    break
            assert dist is not None
            assert 1 + dist == ell_border, (v, z, ells)
            ells.append(ell_border)
        for z in range(4):
            for zp in range(z + 1, 4):
                s = ells[z] + ells[zp]
                if s < min_sum:
                    min_sum = s
                if s == 10:
                    sharp += 1
                assert s >= 10, (v, z, zp, ells)
    assert min_sum == 10 and sharp > 0

    v = (0, 0, 1, 0, 0, 1, 0, 0)
    borders = sorted(b for b in range(8) if v[:b] == v[8 - b:])
    assert borders == [0, 1, 2, 5]
    assert sorted(set(8 - b for b in borders)) == [3, 6, 7, 8]

    def ell_of(vv, z):
        cand = [8 - b for b in range(8) if vv[:b] == vv[8 - b:] and vv[b] == z]
        return min(cand) if cand else 9

    assert ell_of(v, 1) == 3 and ell_of(v, 0) == 7
    print(f"    NUMERIC-INT exhaustive |Sigma|=4, all 4^8 v: border==direct-distance ell, min ell(z)+ell(z')={min_sum}, sharp pairs={sharp} (exact)")
    print("[ok] [C] period pairs (9), six gcd-1 closures to one class, multiples exactly (2,4),(2,6),(3,6); exhaustive ell check (exact)")


def ab_matrices(Q, P, r, sigma):
    M = len(Q)

    def A(X, Y):
        mat = [[0] * sigma for _ in range(sigma)]
        for o in range(M - r):
            mat[X[o]][Y[o + r]] += 1
        return mat

    def B(X, Y):
        mat = [[0] * sigma for _ in range(sigma)]
        for o in range(M - r, M):
            mat[X[o]][Y[o + r - M]] += 1
        return mat

    def sub(X, Y):
        return [[X[i][j] - Y[i][j] for j in range(sigma)] for i in range(sigma)]

    def add(X, Y):
        return [[X[i][j] + Y[i][j] for j in range(sigma)] for i in range(sigma)]

    Aqq, App, Aqp, Apq = A(Q, Q), A(P, P), A(Q, P), A(P, Q)
    Bqq, Bqp, Bpq = B(Q, Q), B(Q, P), B(P, Q)
    D = sub(add(Aqp, Apq), add(App, Aqq))
    sp = add(sub(App, Aqq), sub(add(Bqp, Bpq), [[2 * Bqq[i][j] for j in range(sigma)] for i in range(sigma)]))
    parts = (sub(App, Aqq), sub(Bqp, Bqq), sub(Bpq, Bqq))
    return D, sp, parts


def check_D():
    tstar_new = Fraction(49 * (10 ** 9), 200) / CONST_BND
    tstar_old = Fraction(4, 9) * (10 ** 9) * 49 / (200 * DDEN * 6125)
    assert tstar_new == Fraction(1500000, 1201)
    assert tstar_old == Fraction(4, 9) * tstar_new and tstar_new / tstar_old == Fraction(9, 4)
    assert Fraction(7 + 3739, 3) <= tstar_new < Fraction(7 + 3740, 3)
    assert ceil_log2_int(16 * (2 ** 3735)) == 3739
    assert ceil_log2_int(16 * (2 ** 3735 + 1)) == 3740
    print(f"    NUMERIC-INT block tstar_new={tstar_new} tstar_old(4334c733)={tstar_old} ratio={tstar_new/tstar_old} Cmin=3740 L>2^3735 (exact)")

    # Brute-force Sp bound, D expansion, and Lemma BA(i) on binary templates.
    checked = 0
    for M in range(1, 7):
        words = list(product(range(2), repeat=M))
        for Q in words:
            for P in words:
                t = sum(1 for o in range(M) if P[o] != Q[o])
                delta = [[(1 if P[o] == x else 0) - (1 if Q[o] == x else 0) for x in range(2)] for o in range(M)]
                for r in range(1, M):
                    D, sp, parts = ab_matrices(Q, P, r, 2)
                    # component bounds used in the text proof
                    assert all(abs(parts[0][x][y]) <= 2 * t for x in range(2) for y in range(2))
                    assert all(abs(parts[1][x][y]) <= t for x in range(2) for y in range(2))
                    assert all(abs(parts[2][x][y]) <= t for x in range(2) for y in range(2))
                    assert all(abs(sp[x][y]) <= 4 * t for x in range(2) for y in range(2)), (Q, P, r, sp, t)
                    for x in range(2):
                        for y in range(2):
                            rhs = -sum(delta[o][x] * delta[o + r][y] for o in range(M - r))
                            assert D[x][y] == rhs
                    checked += 1
                    # BA(i): brute lag counts for a=2,3 (only when c(P)==c(Q) is not
                    # needed for the algebraic identity K=aD-Sp itself)
                    if M <= 4:
                        for a in (2, 3):
                            g = list(Q) * (a - 1) + list(P)
                            S = list(Q) * a + list(P)
                            for x in range(2):
                                for y in range(2):
                                    cg = sum(1 for i in range(len(g)) if g[i] == x and g[(i + r) % len(g)] == y)
                                    cs = sum(1 for i in range(len(S)) if S[i] == x and S[(i + M + r) % len(S)] == y)
                                    K = a * cs - (a + 1) * cg
                                    assert K == a * D[x][y] - sp[x][y], (Q, P, r, a, x, y)
    # Trace identity in the all-D-zero branch (binary, M<=5, sum delta = 0).
    for M in range(1, 6):
        words = list(product(range(2), repeat=M))
        for Q in words:
            for P in words:
                if Counter(Q) != Counter(P):
                    continue
                delta = [[(1 if P[o] == x else 0) - (1 if Q[o] == x else 0) for x in range(2)] for o in range(M)]
                rhs = sum(d[0] * d[0] + d[1] * d[1] for d in delta)
                lhs = 0
                for r in range(1, M):
                    D, _, _ = ab_matrices(Q, P, r, 2)
                    lhs += sum(D[x][x] for x in range(2)) * 2  # D+D^T trace = 2 tr D
                assert lhs == rhs, (Q, P, lhs, rhs)
                if P != Q:
                    assert rhs >= 2
    print(f"    NUMERIC-INT block brute: |Sp|<=4t, D=-delta(x)delta(y) expansion, BA(i) K=aD-Sp (a=2,3,M<=4), trace identity ({checked} (Q,P,r) triples) (exact)")

    # Proof-gap witness for the m_max=0 branch AS WRITTEN (parameters only,
    # NOT a word pair): a/d<=4 and m=0 BND-open do not imply T>tstar.
    a_, dblock = 4, 1000
    L_ = a_ * dblock
    assert Fraction(a_, dblock) <= 4
    assert 0 < CONST_BND * t_b_max(L_) * a_ ** 3  # m_max=0 BND inequality holds trivially
    assert t_b_max(L_) <= tstar_new
    print(f"    NUMERIC-INT BT2-m0 proof-gap witness (parameters only, not a pair): a={a_} d={dblock} T_Bmax={t_b_max(L_)}<=tstar, m=0 BND-open; text premises alone do not force T>tstar (exact)")
    print("[ok] [D] block threshold corrected to 1500000/1201 (old was 4/9 of it), Cmin=3740, Sp/D/BA brute, m0-branch gap located (exact)")


def check_E():
    # Monotonicity identity and increase on a deterministic grid.
    for (g1, g2) in [(Fraction(1, 10 ** 6), Fraction(2, 10 ** 6)), (Fraction(1, 100), Fraction(3, 100)), (Fraction(1, 10), Fraction(1, 3))]:
        for (A, B) in [(Fraction(1, 5), Fraction(1600) + Fraction(34, 15)), (Fraction(5), Fraction(1601)), (Fraction(1600 * 7, 12000), Fraction(1600))]:
            lhs = g1 * g1 * (A + B * g2) - g2 * g2 * (A + B * g1)
            rhs = (g1 - g2) * (A * (g1 + g2) + B * g1 * g2)
            assert lhs == rhs and lhs < 0
            assert g1 * g1 / (A + B * g1) < g2 * g2 / (A + B * g2)

    def lin9_ratio_lb(c, d, L1, h1):
        L, h = d * L1, d * h1
        assert 1 <= c <= L  # so 2L/c>=2 and ceil_log2_ratio is in its domain
        gamma0 = Fraction(1, L1 * h)
        Bw = ceil_log2_ratio(2 * L, c)
        Twmax = Fraction(6 + Bw, 3)
        A0 = Fraction(1600 * (c + 1), L)
        B0 = Fraction(1600) + Fraction(34, 15)
        phi_lb = gamma0 * gamma0 / (A0 + B0 * gamma0)
        cap = Fraction(6125 * L, (10 ** 9) * h ** 4)
        return (phi_lb / Twmax) / cap, Bw

    expected = {
        (1, 4, 3000, 3001): Fraction(8648642880320, 74125061493),
        (1, 1, 3000, 3001): Fraction(540540180020, 67065531827),
        (2, 4, 3000, 3001): Fraction(432432144016, 5294352833),
        (1000, 4, 3000, 3001): Fraction(8648642880320, 19429884945163),
        (10, 490, 100000, 100001): Fraction(147004410044100147, 660007200850),
    }
    for (c, d, L1, h1), exp in expected.items():
        r, Bw = lin9_ratio_lb(c, d, L1, h1)
        assert r == exp, (c, d, L1, h1, r, exp)
        print(f"    NUMERIC-INT LIN9 ratio_lb c={c} d={d} L1={L1} B_w={Bw}: {r} >=1:{r >= 1} (exact)")
    assert lin9_ratio_lb(1, 4, 3000, 3001)[0] >= 1
    assert lin9_ratio_lb(1000, 4, 3000, 3001)[0] < 1

    # Full chain on one passing sample: f<=c/L+gamma, Phi formula, T_w^max, cap.
    c, d, L1, h1 = 1, 4, 3000, 3001
    L, h = d * L1, d * h1
    gamma0 = Fraction(1, L1 * h)
    gamma = 3 * gamma0
    f = Fraction(c, L) + gamma
    phi_actual = (gamma / 2) ** 2 / (400 * (f + Fraction(1, L)) + Fraction(17, 30) * gamma)
    _, Bw = lin9_ratio_lb(c, d, L1, h1)
    Twmax = Fraction(6 + Bw, 3)
    A0 = Fraction(1600 * (c + 1), L)
    B0 = Fraction(1600) + Fraction(34, 15)
    phi_lb_at_gamma = gamma * gamma / (A0 + B0 * gamma)
    assert phi_actual >= phi_lb_at_gamma
    assert phi_actual / Twmax >= (gamma0 * gamma0 / (A0 + B0 * gamma0)) / Twmax
    assert phi_actual / Twmax >= Fraction(6125 * L, (10 ** 9) * h ** 4)
    print("[ok] [E] LIN9: monotonicity identity/grid, exact sample ratios, full f-bound->Phi->cap chain on passing sample (exact)")


def word_from_seq(seq):
    bits = []
    for x in seq:
        bits += [0] if x == 1 else [1] + [0] * 8
    return bits


def make_seq(n):
    # Pattern specification transcribed from the shipped verifier [G];
    # all counts below are recomputed independently here.
    seq = []
    remaining = {1: n, 2: n}
    turn = 1
    pattern = [2, 3, 1, 2, 2, 3, 2, 1]
    idx = 0
    while sum(remaining.values()) > 0:
        r = min(pattern[idx % len(pattern)], remaining[turn])
        idx += 1
        seq += [turn] * r
        remaining[turn] -= r
        turn = 3 - turn
        if sum(remaining.values()) == 0:
            break
        if remaining[turn] == 0:
            seq += [3 - turn] * remaining[3 - turn]
            remaining[3 - turn] = 0
            break
    assert Counter(seq) == {1: n, 2: n}
    return seq


def is_primitive(X):
    n = len(X)
    return all(not (n % p == 0 and all(X[i] == X[i % p] for i in range(n))) for p in range(1, n))


def analyse_fig8(seq_g, seq_S):
    g, S = word_from_seq(seq_g), word_from_seq(seq_S)
    L, h = len(g), len(S)
    g0 = h - L
    d = gcd(L, h)
    L1, h1 = L // d, h // d

    def c9(X):
        n = len(X)
        return Counter(tuple(X[(i + j) % n] for j in range(9)) for i in range(n))

    cg, cS = c9(g), c9(S)
    assert all(Fraction(cS.get(w, 0), h) == Fraction(cg.get(w, 0), L) for w in set(cg) | set(cS))
    # SUPP instances: cg divisible by L1, sum t_w = d, distinct <= d.
    assert all(v % L1 == 0 for v in cg.values()) and all(v % h1 == 0 for v in cS.values())
    assert sum(v // L1 for v in cg.values()) == d
    assert len(cg) <= d and len(cg) == len(cS)

    def lagcount(X, t):
        n = len(X)
        mat = [[0, 0] for _ in range(2)]
        for i in range(n):
            mat[X[i]][X[(i + t) % n]] += 1
        return mat

    maxm = 0
    for s in range(1, L):
        CS, Cg = lagcount(S, g0 + s), lagcount(g, s)
        for a in (0, 1):
            for b in (0, 1):
                m = L1 * CS[b][a] - h1 * Cg[b][a]
                maxm = max(maxm, abs(m))
    return L, h, d, L1, h1, maxm, is_primitive(g), is_primitive(S), len(cg)


def check_G():
    expected = {("blocked", 20): 399, ("runs", 20): 219, ("blocked", 40): 1599, ("runs", 40): 1115}
    for L1 in (20, 40):
        h1 = L1 + 1
        for label, sg, sS in [
            ("blocked", [1] * L1 + [2] * L1, [1] * h1 + [2] * h1),
            ("runs", make_seq(L1), make_seq(h1)),
        ]:
            L, h, d, L1v, h1v, maxm, pg, pS, ndist = analyse_fig8(sg, sS)
            assert pg and pS and d == 10 and L1v == L1
            assert maxm == expected[(label, L1)], (label, L1, maxm)
            assert maxm > Fraction(L1v, 50)  # not tiny
            assert m_need_bnd(d, L1v, h1v) == 1
            print(f"    NUMERIC-INT fig8 {label} L1={L1}: L={L} h={h} d={d} distinct9={ndist} max|m|={maxm} tiny_bound={Fraction(L1v,50)} prim=({pg},{pS}) (exact; finite evidence only)")
    print("[ok] [G] fig8 instances reproduced: E9, primitive, SUPP divisibility, max|m| not tiny (finite evidence only)")


def main():
    check_ln2_letter()
    check_B()
    check_C()
    check_D()
    check_E()
    check_G()
    print("OK: all tiny3-audit checks passed")


if __name__ == "__main__":
    raise SystemExit(main())
