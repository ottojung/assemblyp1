#!/usr/bin/env python3
"""Independent exact verifier for the audit of `r2-open-wstar-506.md` (#506 milestone 2).

Auditor's own re-derivation; imports neither the audited verifier nor any shipped
verifier.  Standard library only.  Exact `int`/`Fraction` arithmetic in blocks
A-F and H-I.  Block G is a clearly labelled floating-point EVIDENCE block that
recomputes the audited note's labelled evidence with the correct read law and
also exhibits the audited read-sum formula's error; it proves nothing.

What is NOT checked: the universal analytic arguments of the audited note beyond
the finite instances and the arithmetic identities listed here.  The audit note
`r2-open-wstar-audit-506.md` records the verdicts and the scope findings.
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
KD = Fraction(19, 20)
KO = Fraction(1, 60)
LAM = Fraction(14, 15)


def K(a, b):
    return KD if a == b else KO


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


def debruijn_data(w, L):
    """Vertices, out-degrees, adjacency multiplicities and edge multiplicities."""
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
    return verts, edges, outdeg, adj


def best_numerator(w, L):
    """t_r * prod_v (outdeg(v)-1)! for the de Bruijn graph of w at level L."""
    verts, edges, outdeg, adj = debruijn_data(w, L)
    nv = len(verts)
    idx = list(range(1, nv))
    mat = [[sum(adj[u]) if u == v else -adj[u][v] for v in idx] for u in idx]
    Tr = abs(bareiss_det(mat))
    lhs = Tr
    for d in outdeg:
        lhs *= math.factorial(d - 1)
    return lhs, edges


def euler_circuits_bruteforce(w, L):
    """Count Euler circuits of the de Bruijn multigraph with labelled edges,
    as linear sequences starting with edge 0.  BEST says this equals
    t_r * prod_v (outdeg(v)-1)!."""
    labels = windows(w, L)
    m = len(labels)
    succ = [[] for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if labels[i][1:] == labels[j][:-1]:
                succ[i].append(j)
    count = 0

    def dfs(used, last, depth):
        nonlocal count
        if depth == m:
            count += 1
            return
        for j in succ[last]:
            if not (used >> j) & 1:
                dfs(used | (1 << j), j, depth + 1)

    dfs(1, 0, 1)
    return count


def var_direct(w, L, a):
    h = len(w)
    vals = [sum(1 for i in range(L) if w[(x + i) % h] == a) for x in range(h)]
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


def main():
    # ---------------- A: channel constants and q0 moments (re-derived) ------
    check(KD - KO == Fraction(56, 60), "channel gap 56/60")
    check(KO == (1 - LAM) / 4, "Koff = (1-lambda)/4")
    check(KD == LAM + (1 - LAM) / 4, "Kdiag = lambda + (1-lambda)/4")
    for a in ALPH:
        check(sum(K(a, y) for y in ALPH) == 1, "row sums one")
    e1 = sum(K(y, "A") * K(y, "C") / K(y, "A") for y in ALPH)
    e2 = sum(K(y, "A") * (K(y, "C") / K(y, "A")) ** 2 for y in ALPH)
    check(e1 == 1, "E_q0 r = 1")
    check(e2 == Fraction(46327, 855), "E_q0 r^2 = 46327/855")
    check(e2 <= 55, "E_q0 r^2 <= 55")
    check(115 * 115 * 4991250 == 66009281250, "C_1 numeral")
    check(2 * Fraction(14, 15) ** 4 == Fraction(76832, 50625), "2 lambda^4")

    # ---------------- B: Lemma 3.1, exact window-variance identity ----------
    for w in ("AACC", "ACGTACGT", "AAAAC", "AACCAA", "ACGT", "A" * 7 + "C"):
        for L in range(2, len(w) + 4):  # includes L = h and L > h
            for a in ALPH:
                check(var_formula(w, L, a) == var_direct(w, L, a),
                      f"Lemma 3.1 identity {w} L={L} a={a}")

    # The obstruction is Theta(L^2) only while L is not close to h.
    w2 = "A" * 50 + "C" * 50
    check(var_direct(w2, 50, "A") > 100, "clustered variance is large at L = h/2")
    check(var_direct(w2, 99, "A") == Fraction(1, 4), "at L = h-1 it is only 1/4")
    check(var_direct(w2, 100, "A") == 0, "at L = h it is zero")

    # ---------------- C: Theorem 3.2 arithmetic -----------------------------
    for k in range(1, 9):
        c1 = LAM * LAM / (24 * (k + 2))  # case-1 coefficient of L d^2
        check(c1 / 4 == LAM * LAM / (96 * (k + 2)), "case-1 constant")
        check(Fraction(1, 48) >= Fraction(1, 96 * (k + 2)), "case 2 dominates case 1")
    check(LAM * LAM / (96 * 6) == Fraction(49, 32400), "k = 4 constant 49/32400")
    # The line V_S <= L/4 + k^2 <= (k+2)L needs k = O(L).
    L0 = 400
    check(Fraction(L0, 4) + 401 ** 2 <= 403 * L0, "V_S line holds at k = 401")
    check(not (Fraction(L0, 4) + 402 ** 2 <= 404 * L0), "V_S line fails at k = 402")
    # Where it fails, the imported lcm bound already dominates the theorem's target.
    k_big = 1000
    check(LAM * LAM / (96 * (k_big + 2)) * L0 < Fraction(98, 225),
          "lcm bound dominates the target for large k")

    # ---------------- D: F_L / T_L membership at L = 400 --------------------
    L = 400
    FL = "A" * (L - 1) + "CGT" + "A" * (L - 3) + "C"
    TL = "A" * L + "CGT" + "A" * (L - 3) + "C"
    check(len(FL) == 2 * L and len(TL) == 2 * L + 1, "F/T lengths")
    check(math.gcd(2 * L, 2 * L + 1) == 1, "gcd(2L,2L+1) = 1")
    for w in (FL, TL):
        check(primitive(w), "F/T primitive")
        check(w.count("G") == 1, "F/T unique G")
    check(Counter(FL) == Counter({"A": 2 * L - 4, "C": 2, "G": 1, "T": 1}), "F counts")
    check(Counter(TL) == Counter({"A": 2 * L - 3, "C": 2, "G": 1, "T": 1}), "T counts")
    check((2 * L + 1) ** 2 * 3136 ** L < L ** 2 * 3307 ** L, "R2 inequality at L = 400")
    check(Fraction(3307, 3136) * Fraction(801, 803) ** 2 > 1, "induction factor > 1")
    check(Fraction(801, 803) < Fraction(803, 805), "ratio increasing")
    w1, w2 = "A" * (L - 1) + "C", "A" * (L - 2) + "CG"
    check(sum(a != b for a, b in zip(w1, w2)) == 2, "F dmin witness = 2")
    w3, w4 = "A" * L, "A" * (L - 1) + "C"
    check(sum(a != b for a, b in zip(w3, w4)) == 1, "T dmin witness = 1")
    check(25 * 3 < 8 * 400 - 25 and 100 * 3 < 29 * 400 - 100 and 50 * 3 < 13 * 400 - 50,
          "R2_open' thresholds > 2 at L = 400")

    # ---------------- E: L = 12 count-matching survivor ---------------------
    Lq = 12
    Fq = "A" * (Lq - 1) + "CGT" + "A" * (Lq - 3) + "C"
    W = "A" * 9 + "C" + "A" + "CGT" + "A" * 9 + "C" + "A" * 21 + "CGT"
    check(len(Fq) == 2 * Lq and len(W) == 4 * Lq, "survivor lengths")
    check(Counter(W) == Counter({k: 2 * v for k, v in Counter(Fq).items()}),
          "survivor letters = 2 F")
    check(lag_counts(W, 1) == Counter({k: 2 * v for k, v in lag_counts(Fq, 1).items()}),
          "survivor adjacencies = 2 F")
    for d in (Lq - 1, Lq - 2):
        cw, cf = lag_counts(W, d), lag_counts(Fq, d)
        check(all(cw[k] * len(Fq) == cf[k] * len(W) for k in set(cw) | set(cf)),
              f"survivor lag-{d} frequencies equal F")
        check(bool(set(cw) | set(cf)), f"lag-{d} nonempty")
    check(primitive(W), "survivor primitive")
    # Validate the BEST implementation on a small graph with labelled parallel edges.
    check(euler_circuits_bruteforce("AAAAAC", 3) == best_numerator("AAAAAC", 3)[0],
          "BEST numerator validated by brute force")
    num, edges = best_numerator(W, Lq)
    rhs = 1
    for m in edges.values():
        rhs *= math.factorial(m)
    check(num == rhs, "survivor singleton fibre: BEST count = 1")
    check(len(edges) == 35 and max(edges.values()) == 10, "survivor graph is nontrivial")

    # ---------------- F: Proposition 6.1 arithmetic -------------------------
    # N_q = C_q u L B^2 against X5(2)'s N* >= c_B B^4 u / L.
    for B_over_L in (2, 3, 10):
        ratio = Fraction(1, B_over_L ** 2)
        check(ratio <= Fraction(1, 4), "N_q / (C_q N*) <= 1/(4 c_B)")
    for cp in (Fraction(1, 2), 1, 3):
        check(cp - (cp + 1) == -1, "union-bound exponent at n = (c'+1) ln2 u L B^2 / c_W")
    check(Fraction(49, 43200) == LAM * LAM / 768, "c_W = 49/43200 from lambda^2/768")

    # ---------------- G: labelled float EVIDENCE, corrected read law -------
    # True law: q_W(y) = q0(y) (1/h) sum_x prod_{i: W_x[i] != A} K(y_i|W_x[i])/K(y_i|A).
    # The audited evidence block instead uses 57^{#matches(y,W_x)}, which treats a
    # matched A as a non-A letter (factor 57) and a mismatched A (true factor 1/57)
    # as 1.  Exhibit the discrepancy exactly on w = AC, L = 2, y = AA.
    def true_residual_sum(w, L, y):
        tot = Fraction(0)
        for win in windows(w, L):
            r = Fraction(1)
            for i in range(L):
                if win[i] != "A":
                    r *= K(y[i], win[i]) / K(y[i], "A")
            tot += r
        return tot

    def audited_sum(w, L, y):
        return sum(57 ** sum(1 for i in range(L) if y[i] == win[i]) for win in windows(w, L))

    check(true_residual_sum("AC", 2, "AA") == Fraction(2, 57), "true residual sum AA/AC")
    check(audited_sum("AC", 2, "AA") == 114, "audited formula gives 114, not 2/57")

    def true_law(w, L):
        law = {}
        for t in product(ALPH, repeat=L):
            y = "".join(t)
            q0 = Fraction(1)
            for c in y:
                q0 *= K(c, "A")
            law[y] = q0 * true_residual_sum(w, L, y) / len(w)
        return law

    def chernoff(P, Q):
        def bc(s):
            return sum((p ** (1 - s)) * (q ** s) for p, q in zip(P, Q))

        lo, hi = 0.0, 1.0
        for _ in range(70):
            m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            if -math.log(bc(m1)) < -math.log(bc(m2)):
                lo = m1
            else:
                hi = m2
        return -math.log(bc((lo + hi) / 2))

    families = [
        ("F_L/T_L", lambda L: ("A" * (L - 1) + "CGT" + "A" * (L - 3) + "C",
                                "A" * L + "CGT" + "A" * (L - 3) + "C")),
        ("two-block prop", lambda L: ("A" * L + "C" * L,
                                       "A" * L + "C" * L + "A" * (L - 1) + "C" * (L - 1))),
        ("2L/4L equal freq", lambda L: ("A" * L + "C" * L,
                                        "A" * (L + 2) + "C" * (L - 2) + "A" * (L - 2) + "C" * (L + 2))),
    ]
    print("[G] float EVIDENCE only: corrected Chernoff ratios C/(L g^2/H^4)")
    for name, mk in families:
        for Lf in (4, 5, 6):
            S, T = mk(Lf)
            ys = ["".join(t) for t in product(ALPH, repeat=Lf)]
            pS, pT = true_law(S, Lf), true_law(T, Lf)
            check(abs(sum(pS.values()) - 1) == 0, "corrected law normalised S")
            check(abs(sum(pT.values()) - 1) == 0, "corrected law normalised T")
            C = chernoff([pS[y] for y in ys], [pT[y] for y in ys])
            g = math.gcd(len(S), len(T))
            Hm = max(len(S), len(T))
            print(f"    {name:18s} L={Lf}: C={C:.6g}  ratio={C / (Lf * g * g / Hm ** 4):.4g}")

    # ---------------- H: lcm quantisation on F_L / T_L ----------------------
    h1, h2 = 2 * L, 2 * L + 1
    g = math.gcd(h1, h2)
    lcm = h1 * h2 // g
    check(g == 1 and lcm == h1 * h2, "F/T lcm")
    check(Fraction(1, h1) - Fraction(1, h2) == Fraction(1, lcm), "G quantum = 1/lcm")
    check(abs(Fraction(2, h1) - Fraction(2, h2))
          + abs(Fraction(1, h1) - Fraction(1, h2))
          + abs(Fraction(1, h1) - Fraction(1, h2)) == Fraction(4, lcm), "letter l1 = 4/lcm")

    # ---------------- I: proportional two-block pair ------------------------
    Lp = 12
    S = "A" * Lp + "C" * Lp
    T = S + "A" * (Lp - 1) + "C" * (Lp - 1)
    hS, hT = len(S), len(T)
    check(hS == 2 * Lp and hT == 4 * Lp - 2, "two-block lengths")
    gp = math.gcd(hS, hT)
    check(gp == 2, "two-block gcd")
    a, b = hS // gp, hT // gp
    check(math.gcd(a, b) == 1 and a == Lp and b == 2 * Lp - 1, "coprime reduced lengths")
    dvec = Counter({"A": 1, "C": 1})
    check(sum(dvec.values()) == gp, "sum d = g")
    check(all(Counter(S)[x] == a * dvec[x] and Counter(T)[x] == b * dvec[x] for x in ALPH),
          "proportional compositions")
    lag = Lp - 1
    pS, pT = lag_counts(S, lag), lag_counts(T, lag)
    differ = [k for k in set(pS) | set(pT) if pS.get(k, 0) * hT != pT.get(k, 0) * hS]
    check(bool(differ), "lag-(L-1) frequencies differ")
    for k in differ:
        num = pS.get(k, 0) * hT - pT.get(k, 0) * hS
        check(num % gp == 0 and num != 0, "difference is a nonzero multiple of g/(hS hT)")

    print(f"r2-open-wstar audit checks passed ({CHECKS} exact checks; block G is float evidence)")


if __name__ == "__main__":
    main()
