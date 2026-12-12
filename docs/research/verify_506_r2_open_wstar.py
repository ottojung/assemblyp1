#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-open-wstar-506.md (#506 milestone 2).

Standard library only.  Blocks A-I are exact integer / Fraction arithmetic.
Block J first checks the true read law exactly, then prints a clearly
labelled floating-point EVIDENCE block (Chernoff exponents at small L); the
float ratios are corroboration only and prove nothing.

What is NOT checked here: the analytical arguments of the note (the sparse
variance ledger, the lcm quantisation, the de Bruijn singleton-fibre
arguments) beyond the finite instances and the endpoint arithmetic listed
below.  Universal statements are the proofs in the note.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import math

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


ALPH = "ACGT"
KDIAG = Fraction(19, 20)
KOFF = Fraction(1, 60)
LAMBDA = Fraction(14, 15)


def K(a, b):
    return KDIAG if a == b else KOFF


def windows(w, L):
    h = len(w)
    ww = w + w[: L - 1]
    return [ww[i : i + L] for i in range(h)]


def primitive(w):
    h = len(w)
    return all(h % p or w[:p] * (h // p) != w for p in range(1, h))


def lag_counts(w, d):
    h = len(w)
    c = Counter()
    for s in range(h):
        c[(w[s], w[(s + d) % h])] += 1
    return c


def best_singleton(w, L):
    """Exact BEST-theorem test of the singleton own-length L-spectrum fibre.

    For the order-(L-1) de Bruijn multigraph of w (Eulerian, connected),
    the number of Euler-circuit rotation classes is
        T_r * prod_v (outdeg(v)-1)! / prod_e m_e!
    when w is primitive; the fibre is a singleton iff this is 1.
    Returns (value, T_r, lhs, rhs) with lhs = T_r*prod(outdeg-1)! and
    rhs = prod m_e!  (the equality lhs == rhs characterises value == 1).
    """
    h = len(w)
    verts = {}
    edges = Counter()
    for win in windows(w, L):
        edges[win] += 1
        for v in (win[:-1], win[1:]):
            if v not in verts:
                verts[v] = len(verts)
    nv = len(verts)
    outdeg = [0] * nv
    adj = [[0] * nv for _ in range(nv)]
    for e, m in edges.items():
        u, v = verts[e[:-1]], verts[e[1:]]
        outdeg[u] += m
        if u != v:
            adj[u][v] += m
    r = 0
    idx = [i for i in range(nv) if i != r]
    mat = []
    for u in idx:
        row = []
        for v in idx:
            row.append(sum(adj[u]) if u == v else -adj[u][v])
        mat.append(row)
    Tr = abs(bareiss_det(mat))
    lhs = Tr
    for d in outdeg:
        lhs *= math.factorial(d - 1)
    rhs = 1
    for m in edges.values():
        rhs *= math.factorial(m)
    check(lhs % rhs == 0, "BEST lhs divisible by rhs")
    return lhs // rhs, Tr, lhs, rhs


def bareiss_det(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
        if prev == 0:
            return 0
    return sign * A[n - 1][n - 1]


def read_weights(w, L):
    """Integers 57^L * S_W(y) for every y in ALPH^L, where

        S_W(y) = sum_x R_{W_x}(y),
        R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A).

    For a non-A position of w the residual factor is 57 on a match, 1 when
    y_i is a different non-A letter, and 1/57 when y_i = A.  Hence
    57^L R_w(y) = 57^{L + eq(w,y) - nA(w,y)} is a nonnegative integer
    (eq = matches on non-A positions, nA = non-A positions with y_i = A),
    and the common factor 57^L cancels after normalization.
    """
    wins = windows(w, L)
    out = []
    for y in product(ALPH, repeat=L):
        tot = 0
        for win in wins:
            eq = sum(1 for i in range(L) if win[i] != "A" and y[i] == win[i])
            nA = sum(1 for i in range(L) if win[i] != "A" and y[i] == "A")
            tot += 57 ** (L + eq - nA)
        out.append(tot)
    return out


def chernoff_ratio(P, Q):
    """Float Chernoff exponent of the normalized laws P/sum(P), Q/sum(Q)."""

    def bc(s):
        return sum((pi ** (1 - s)) * (qi ** s) for pi, qi in zip(P, Q))

    lo, hi = 0.0, 1.0
    for _ in range(60):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if -math.log(bc(m1)) < -math.log(bc(m2)):
            lo = m1
        else:
            hi = m2
    return -math.log(bc((lo + hi) / 2))


def main():
    # ---------------- A: channel constants and q0 moments ----------------
    check(KDIAG - KOFF == Fraction(56, 60), "channel gap")
    check(KOFF == (1 - LAMBDA) / 4, "Koff = (1-lambda)/4")
    check(KDIAG == LAMBDA + (1 - LAMBDA) / 4, "Kdiag = lambda+(1-lambda)/4")
    for a in ALPH:
        m1 = sum(K(a, y) for y in ALPH)
        check(m1 == 1, "row sums 1")
    # r^a_i(y) = K(y|a)/K(y|A): E_q0 r = 1, E_q0 r^2 = 46327/855 <= 55
    e1 = Fraction(0)
    e2 = Fraction(0)
    for y in ALPH:
        r = K(y, "C") / K(y, "A")
        e1 += K(y, "A") * r
        e2 += K(y, "A") * r * r
    check(e1 == 1, "E r = 1")
    check(e2 == Fraction(46327, 855), "E r^2 exact")
    check(e2 <= 55, "E r^2 <= 55")

    # ---------------- B: exact window-count variance identity ----------------
    # Var_X(N_a(X)) = L f (1-f) + 2 sum_{d=1}^{L-1} (L-d) (p_d(a,a) - f^2),
    # p_d(a,a) = #{s : W_s = W_{s+d} = a}/h.
    def var_direct(w, L, a):
        h = len(w)
        vals = []
        for x in range(h):
            vals.append(sum(1 for i in range(L) if w[(x + i) % h] == a))
        mean = Fraction(sum(vals), h)
        return sum((Fraction(v) - mean) ** 2 for v in vals) / h

    def var_formula(w, L, a):
        h = len(w)
        f = Fraction(w.count(a), h)
        tot = L * f * (1 - f)
        for d in range(1, L):
            pd = Fraction(sum(1 for s in range(h) if w[s] == a and w[(s + d) % h] == a), h)
            tot += 2 * (L - d) * (pd - f * f)
        return tot

    for w in ("AACGTAC", "AACCAA", "ACGTACGT"):
        for L in range(2, min(len(w), 6) + 1):
            for a in sorted(set(w)):
                check(var_formula(w, L, a) == var_direct(w, L, a),
                      f"window-variance identity {w} L={L} a={a}")

    # ---------------- C: sparse-truth ledger arithmetic ----------------
    # V <= (k+2)L + L^2 d ; case 1 (L^2 d <= (k+2)L): V + L Delta <= 3(k+2)L ;
    # case 2: V + L Delta <= 3 L^2 d.  Constant min(lambda^2/(24(k+2)), lambda^2/24).
    for k in range(1, 9):
        c1 = LAMBDA * LAMBDA / (24 * (k + 2))   # case-1 coefficient of L d^2
        c2 = LAMBDA * LAMBDA / 24               # case-2 coefficient of d
        # d^2 >= g^2/(4H^4) turns case 1 into lambda^2 L g^2/(96(k+2)H^4)
        check(c1 / 4 == LAMBDA * LAMBDA / (96 * (k + 2)), "case-1 constant")
        # case 2: lambda^2 d/24 >= lambda^2 L g^2/(48 H^4) because Lg <= H^2
        check(Fraction(1, 48) >= Fraction(1, 96 * (k + 2)), "case-2 dominates")
    check(LAMBDA * LAMBDA / (96 * 6) == Fraction(49, 32400), "k=4 constant 49/32400")
    # The V_S <= L/4 + k^2 <= (k+2)L step needs k = O(L); otherwise the
    # audited lcm bound (98/225) g^2/H^4 dominates the theorem's target.
    check((Fraction(98, 225)) / (LAMBDA * LAMBDA / 96) == 48, "lcm/target ratio = 48")
    Lbig = 400
    for k in range(1, 2001):
        if k * k <= (k + 1) * Lbig:
            check(Lbig // 4 + k * k <= (k + 2) * Lbig, f"V_S line at k={k}")
        else:
            check(Fraction(98, 225) >= LAMBDA * LAMBDA * Lbig / (96 * (k + 2)),
                  f"lcm bound dominates at k={k}")
    check(Lbig // 4 + 401 ** 2 <= 403 * Lbig, "audit boundary k=401 holds")
    check(Lbig // 4 + 402 ** 2 > 404 * Lbig, "audit boundary k=402 fails")
    check(Fraction(98, 225) >= LAMBDA * LAMBDA * Lbig / (96 * 1002),
          "lcm bound dominates at k=1000")

    # ---------------- D: F_L / T_L membership data ----------------
    L = 400
    FL = "A" * (L - 1) + "CGT" + "A" * (L - 3) + "C"
    TL = "A" * L + "CGT" + "A" * (L - 3) + "C"
    check(len(FL) == 2 * L and len(TL) == 2 * L + 1, "lengths")
    check(math.gcd(2 * L, 2 * L + 1) == 1, "gcd = 1")
    for w in (FL, TL):
        check(primitive(w), "primitive")
        check(w.count("G") == 1, "unique G")
    check(Counter(FL) == Counter({"A": 2 * L - 4, "C": 2, "G": 1, "T": 1}), "F counts")
    check(Counter(TL) == Counter({"A": 2 * L - 3, "C": 2, "G": 1, "T": 1}), "T counts")
    # R2 upper bound: (2L+1)^2 3136^L < L^2 3307^L
    check((2 * L + 1) ** 2 * 3136 ** L < L ** 2 * 3307 ** L, "R2 bound at L=400")
    # induction factor (3307/3136)(801/803)^2 > 1 and (2L+1)/(2L+3) increasing
    check(Fraction(3307, 3136) * Fraction(801, 803) ** 2 > 1, "induction factor")
    check(Fraction(801, 803) < Fraction(803, 805), "ratio increasing")
    # dmin witnesses: F has A^{L-1}C, A^{L-2}CG (Hamming 2); T has A^L, A^{L-1}C (Hamming 1)
    w1, w2 = "A" * (L - 1) + "C", "A" * (L - 2) + "CG"
    check(sum(a != b for a, b in zip(w1, w2)) == 2, "F dmin witness = 2")
    w3, w4 = "A" * L, "A" * (L - 1) + "C"
    check(sum(a != b for a, b in zip(w3, w4)) == 1, "T dmin witness = 1")
    # every R2_open' threshold exceeds 2 at L >= 400 (exact integer form)
    check(25 * 3 < 8 * 400 - 25 and 100 * 3 < 29 * 400 - 100 and 50 * 3 < 13 * 400 - 50,
          "R2_open' thresholds > 2")

    # ---------------- E: window identity Sum_T = Sum_S + A^L ----------------
    for Lt in (27, 50):
        S = "A" * (Lt - 1) + "CGT" + "A" * (Lt - 3) + "C"
        T = "A" * Lt + "CGT" + "A" * (Lt - 3) + "C"
        cs, ct = Counter(windows(S, Lt)), Counter(windows(T, Lt))
        diff = ct - cs
        check(diff == Counter({"A" * Lt: 1}), f"window identity L={Lt}")
        check(cs - ct == Counter(), f"no S-only window L={Lt}")
        # singleton fibre, exactly
        vS = best_singleton(S, Lt)[0]
        vT = best_singleton(T, Lt)[0]
        check(vS == 1 and vT == 1, f"singleton fibre L={Lt}")

    # ---------------- F: variance ledger for the family ---------------
    # incidence <= 5 per position, ordered overlapping pairs <= 30L at L = 400
    Lf = 400
    terms = []
    for t in range(0, Lf - 2):
        terms.append(("s", t, {t}))
        terms.append(("u", t, {t, t + 1, t + 2}))
    terms += [("p1", 0, {Lf - 1}), ("p2", 0, {Lf - 2, Lf - 1}),
              ("p3", 0, {0, 1, Lf - 1}), ("p4", 0, {0, Lf - 2})]
    inc = Counter()
    for _, _, ps in terms:
        for p in ps:
            inc[p] += 1
    check(max(inc.values()) <= 5, "position incidence <= 5")
    overlap_pairs = 0
    for _, _, p1 in terms:
        for _, _, p2 in terms:
            if p1 & p2:
                overlap_pairs += 1
    check(overlap_pairs <= 30 * Lf, "ordered overlapping pairs <= 30L")
    check(30 * 166375 == 4991250, "30*55^3")
    check(45600 <= 115 * 398, "1/115 minimum")
    # equal-length lcm bound 98/(225(2L)^2) dominates c_W/(L B^2) for B >= 2L
    check(98 * 172800 >= 49 * 900, "equal-length lcm covers c_W")
    # letter-matching closure 2lambda^4/h_T^2 covers c_W/(L B^2) for h_T <= B
    check(Fraction(76832, 50625) >= Fraction(49, 43200), "letter-matching covers c_W")

    # ---------------- G: lcm quantisation on F_L / T_L ----------------
    h1, h2 = 2 * L, 2 * L + 1
    g = math.gcd(h1, h2)
    lcm = h1 * h2 // g
    check(g == 1 and lcm == h1 * h2, "lcm")
    dG = Fraction(1, h1) - Fraction(1, h2)
    check(dG == Fraction(1, lcm), "G-frequency quantum = 1/lcm")
    dA = Fraction(2 * L - 4, h1) - Fraction(2 * L - 3, h2)
    dC = Fraction(2, h1) - Fraction(2, h2)
    dG = Fraction(1, h1) - Fraction(1, h2)
    check(abs(dA) == Fraction(4, lcm)
          and abs(dC) + abs(dG) + abs(dG) == Fraction(4, lcm)
          and abs(dA) + abs(dC) + abs(dG) + abs(dG) == Fraction(8, lcm),
          "letter l1 = 8/lcm (A 4/lcm + C+G+T 4/lcm)")

    # ---------------- H: proportional two-block pair ----------------
    # S = A^L C^L (h = 2L); T = A^L C^L A^{L-1} C^{L-1} (h' = 4L-2).
    Lp = 12
    S = "A" * Lp + "C" * Lp
    T = "A" * Lp + "C" * Lp + "A" * (Lp - 1) + "C" * (Lp - 1)
    hS, hT = len(S), len(T)
    check(hS == 2 * Lp and hT == 4 * Lp - 2, "two-block lengths")
    gp = math.gcd(hS, hT)
    check(gp == 2, "two-block gcd")
    a, b = hS // gp, hT // gp
    check(math.gcd(a, b) == 1 and a == Lp and b == 2 * Lp - 1, "coprime reduced lengths")
    # proportional compositions: c_S = a d, c_T = b d with sum d = g = 2
    dvec = Counter({"A": 1, "C": 1})
    check(sum(dvec.values()) == gp, "sum d = g")
    check(all(Counter(S)[x] == a * dvec[x] and Counter(T)[x] == b * dvec[x] for x in ALPH),
          "proportional compositions c_S = a d, c_T = b d")
    # lag-(L-1) pair frequencies differ
    lag = Lp - 1
    pS, pT = lag_counts(S, lag), lag_counts(T, lag)
    keys = set(pS) | set(pT)
    differ = [k for k in keys if pS.get(k, 0) * hT != pT.get(k, 0) * hS]
    check(bool(differ), "lag-(L-1) pair frequencies differ (proportional pair)")
    # exact quantum: (A,C) count difference is a nonzero multiple of g/(hS hT)
    for k in differ:
        num = pS.get(k, 0) * hT - pT.get(k, 0) * hS
        check(num % gp == 0 and num != 0, "difference multiple of g/(hS hT)")

    # ---------------- I: count-matching rival of F_L at L = 12 ----------------
    Lq = 12
    F = "A" * (Lq - 1) + "CGT" + "A" * (Lq - 3) + "C"
    W = ("A" * 9 + "C" + "A" + "CGT" + "A" * 9 + "C" + "A" * 21 + "CGT")
    check(len(F) == 2 * Lq and len(W) == 4 * Lq, "survivor lengths")
    check(Counter(W) == Counter({k: 2 * v for k, v in Counter(F).items()}), "survivor letter counts = 2 F")
    check(lag_counts(W, 1) == Counter({k: 2 * v for k, v in lag_counts(F, 1).items()}),
          "survivor adjacencies = 2 F")
    for d in (Lq - 1, Lq - 2):
        cw, cf = lag_counts(W, d), lag_counts(F, d)
        check(all(cw[k] * len(F) == cf[k] * len(W) for k in set(cw) | set(cf)),
              f"survivor lag-{d} frequencies equal F")
    check(primitive(W), "survivor primitive")
    val, Tr, lhs, rhs = best_singleton(W, Lq)
    check(val == 1, "survivor singleton fibre (BEST)")

    # ---------------- J: labelled float EVIDENCE (not proof) ----------------
    # Exact read-law checks first (the audit's counterexample and
    # normalization), then the float Chernoff ratios.
    w0, L0 = "AC", 2
    ys0 = ["".join(t) for t in product(ALPH, repeat=L0)]
    sums0 = dict(zip(ys0, read_weights(w0, L0)))
    check(sums0["AA"] == 114, "57^L * S_w(AA) = 114")
    check(Fraction(sums0["AA"], 57 ** L0) == Fraction(2, 57), "S_w(AA) = 2/57")
    old0 = sum(57 ** sum(1 for i in range(L0) if yy[i] == win[i])
               for yy in ("AA",) for win in windows(w0, L0))
    check(old0 == 114, "the audited formula returns 114, not 2/57")
    for w0 in ("AC", "AAC", "ACGT"):
        L0 = len(w0)
        tot = Fraction(0)
        for y, s in zip(product(ALPH, repeat=L0), read_weights(w0, L0)):
            qq = Fraction(1)
            for c in y:
                qq *= KDIAG if c == "A" else KOFF
            tot += qq * s
        check(tot == len(w0) * 57 ** L0, f"read law normalizes for {w0}")

    # q_W(y) = q0(y) S_W(y) / h_W with q0(y) = prod_i K(y_i|A); the Chernoff
    # exponent at the optimal s is the float value reported.
    def q0(y):
        p = 1.0
        for c in y:
            p *= 19 / 20 if c == "A" else 1 / 60
        return p

    def readlaw(w, L):
        sums = read_weights(w, L)
        ys = ["".join(t) for t in product(ALPH, repeat=L)]
        vals = [q0(y) * s / len(w) for y, s in zip(ys, sums)]
        tot = sum(vals)
        return [v / tot for v in vals]

    print("[J] float evidence: Chernoff exponent C and C/(L g^2/h^4)")
    pairs = [
        ("F_L/T_L", lambda L: ("A" * (L - 1) + "CGT" + "A" * (L - 3) + "C",
                               "A" * L + "CGT" + "A" * (L - 3) + "C")),
        ("two-block prop", lambda L: ("A" * L + "C" * L,
                                      "A" * L + "C" * L + "A" * (L - 1) + "C" * (L - 1))),
        ("2L/4L equal freq", lambda L: ("A" * L + "C" * L,
                                        "A" * (L + 2) + "C" * (L - 2) + "A" * (L - 2) + "C" * (L + 2))),
    ]
    for name, mk in pairs:
        for Lt in (4, 5, 6):
            S, T = mk(Lt)
            C = chernoff_ratio(readlaw(S, Lt), readlaw(T, Lt))
            g = math.gcd(len(S), len(T))
            hm = max(len(S), len(T))
            print(f"    {name:18s} L={Lt}: C={C:.6g}  C/(L g^2/h^4)={C / (Lt * g * g / hm ** 4):.4g}")

    print(f"OK: {CHECKS} exact checks passed (blocks A-I and the read-law checks in J), block J ratios are float evidence")


if __name__ == "__main__":
    main()
