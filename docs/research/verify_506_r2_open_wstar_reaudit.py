#!/usr/bin/env python3
"""Independent re-audit verifier for the repaired R2_open' W* note (#506).

This script was written by the re-auditor from the definitions.  It imports
neither the repaired verifier ``verify_506_r2_open_wstar.py`` nor any other
shipped verifier.  Standard library only.

Blocks A-E, G-I are exact integer / Fraction arithmetic.  Block F is float
evidence (Chernoff exponents at small L), clearly labelled; it proves nothing.
The universal statements of the repaired note are its proofs, not these
finite checks.

What is checked:
  A  channel constants and q0 moments;
  B  the window-count variance identity on words/levels not used by the
     repaired verifier;
  C  the sparse-ledger arithmetic, including the k-regime split at L = 400
     and the audit boundaries k = 401 / 402;
  D  F_L/T_L membership data at L = 400 and the R2 inequality;
  E  the true read law against its exact Fraction definition, including the
     audit counterexample w = AC, L = 2, y = AA;
  F  the float Chernoff ratios of the repaired note's Block J table;
  G  the L = 12 count-matching survivor, its BEST count and graph invariants;
  H  the lcm quantisation on F_L/T_L (G quantum and the full letter l1);
  I  the constants used by the conditional reduction, and the reduced-length
     arithmetic in the repaired note's Sec. 5.1.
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
LAM = Fraction(14, 15)


def K(a, b):
    return KDIAG if a == b else KOFF


def windows(w, L):
    h = len(w)
    ww = w + w[: L - 1]
    return [ww[i : i + L] for i in range(h)]


def primitive(w):
    h = len(w)
    return all(h % p or w[:p] * (h // p) != w for p in range(1, h))


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def bareiss(M):
    """Exact integer determinant (Bareiss)."""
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
    return sign * A[n - 1][n - 1]


def best_data(w, L):
    """BEST count of the own-length L-spectrum fibre of w.

    Returns (fibre_size, tree_count, lhs, rhs, n_windows, n_vertices,
    max_multiplicity), where the fibre size is
    t_r * prod_v (outdeg(v)-1)! / prod_e m_e! (the number of Euler-circuits
    modulo permutations of parallel edges, i.e. words up to rotation).
    """
    wins = windows(w, L)
    edges = Counter(wins)
    verts = {}
    for win in wins:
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
    idx = [i for i in range(nv) if i != 0]
    mat = []
    for u in idx:
        row = []
        for v in idx:
            row.append(sum(adj[u]) if u == v else -adj[u][v])
        mat.append(row)
    trees = abs(bareiss(mat))
    lhs = trees
    for d in outdeg:
        lhs *= math.factorial(d - 1)
    rhs = 1
    for m in edges.values():
        rhs *= math.factorial(m)
    return lhs // rhs if rhs else None, trees, lhs, rhs, len(edges), nv, max(edges.values())


# ---------------------------------------------------------------- read law
def residual(w, y):
    """Exact R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)."""
    val = Fraction(1)
    for wi, yi in zip(w, y):
        if wi != "A":
            val *= K(yi, wi) / K(yi, "A")
    return val


def S_exact(w, y):
    return sum(residual(win, y) for win in windows(w, len(y)))


def S_weight_int(w, L):
    """57^L * S_W(y) from the integer formula of the repaired verifier."""
    out = {}
    for y in ("".join(t) for t in product(ALPH, repeat=L)):
        tot = 0
        for win in windows(w, L):
            eq = sum(1 for i in range(L) if win[i] != "A" and y[i] == win[i])
            nA = sum(1 for i in range(L) if win[i] != "A" and y[i] == "A")
            tot += 57 ** (L + eq - nA)
        out[y] = tot
    return out


def read_law(w, L):
    """Float q_W(y) = q0(y) S_W(y) / h_W, from the exact integer weights.

    The common factor 57^L cancels in the normalization, so this is the true
    read law up to float rounding; block E checks the law exactly.
    """
    h = len(w)
    out = {}
    for y, iw in S_weight_int(w, L).items():
        nA = y.count("A")
        q0 = (19 / 20) ** nA * (1 / 60) ** (L - nA)
        out[y] = q0 * iw / h
    tot = sum(out.values())
    return {y: v / tot for y, v in out.items()}


def chernoff_float(P, Q):
    """Float sup_{0<s<1} -log sum_y P(y)^(1-s) Q(y)^s (golden section)."""
    ys = list(P)

    def neglog_bc(s):
        tot = 0.0
        for y in ys:
            p, q = float(P[y]), float(Q[y])
            if p and q:
                tot += p ** (1 - s) * q ** s
        return -math.log(tot)

    lo, hi = 0.0, 1.0
    phi = (math.sqrt(5) - 1) / 2
    a, b = hi - phi * (hi - lo), lo + phi * (hi - lo)
    fa, fb = neglog_bc(a), neglog_bc(b)
    for _ in range(120):
        if fa < fb:
            lo, a, fa = a, b, fb
            b = lo + phi * (hi - lo)
            fb = neglog_bc(b)
        else:
            hi, b, fb = b, a, fa
            a = hi - phi * (hi - lo)
            fa = neglog_bc(a)
    return neglog_bc((lo + hi) / 2)


def main():
    # ---------------- A: channel constants and q0 moments ----------------
    check(KDIAG - KOFF == Fraction(56, 60), "channel gap")
    check(KOFF == (1 - LAM) / 4, "Koff = (1-lambda)/4")
    check(KDIAG == LAM + (1 - LAM) / 4, "Kdiag = lambda+(1-lambda)/4")
    for a in ALPH:
        check(sum(K(a, y) for y in ALPH) == 1, "K row sums 1")
    e1 = sum(K(y, "A") * K(y, "C") / K(y, "A") for y in ALPH)
    e2 = sum(K(y, "A") * (K(y, "C") / K(y, "A")) ** 2 for y in ALPH)
    check(e1 == 1, "E_q0 r = 1")
    check(e2 == Fraction(46327, 855), "E_q0 r^2 = 46327/855")
    check(e2 <= 55, "E_q0 r^2 <= 55")

    # ---------------- B: window-variance identity ----------------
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

    for w in ("AACCAA", "ACGTACGT", "AAAAC", "ACGT"):
        for L in range(2, len(w) + 3):
            for a in sorted(set(w)):
                check(var_formula(w, L, a) == var_direct(w, L, a),
                      f"window-variance identity {w} L={L} a={a}")
    # The audit's numbers for the obstruction at h = 100, quoted by the repair.
    Wlong = "A" * 50 + "C" * 50
    check(var_formula(Wlong, 50, "A") == Fraction(417, 2),
          "h=100, L=50 variance is 208.5")
    check(var_formula(Wlong, 99, "A") == Fraction(1, 4), "h=100, L=99 variance 1/4")
    check(var_formula(Wlong, 100, "A") == 0, "h=100, L=100 variance 0")
    check(var_formula(Wlong, 99, "A") == var_direct(Wlong, 99, "A"), "L=99 direct")
    check(var_formula(Wlong, 100, "A") == var_direct(Wlong, 100, "A"), "L=100 direct")

    # ---------------- C: sparse-ledger arithmetic ----------------
    for k in range(1, 9):
        c1 = LAM * LAM / (24 * (k + 2))
        check(c1 / 4 == LAM * LAM / (96 * (k + 2)), "case-1 constant")
        check(Fraction(1, 48) >= Fraction(1, 96 * (k + 2)), "case-2 dominates")
    check(LAM * LAM / (96 * 6) == Fraction(49, 32400), "k=4 constant")
    check(Fraction(98, 225) / (LAM * LAM / 96) == 48, "lcm/target ratio 48")
    check(LAM * LAM / 192 == Fraction(49, 10800), "lambda^2/192 = 49/10800")
    check(LAM * LAM / 3072 == Fraction(49, 172800), "lambda^2/3072 = 49/172800")
    check(LAM * LAM / 768 == Fraction(49, 43200), "lambda^2/768 = 49/43200")
    check(30 * 55 ** 3 == 4991250, "30*55^3 = 4991250")
    check(115 ** 2 * 4991250 == 66009281250, "C_1 = 66009281250")
    check(2 * 143498438 >= 115 * 2495625 and 2 * (143498438 - 1) < 115 * 2495625,
          "143498438 = ceil(115*2495625/2)")
    Lbig = 400
    for k in range(1, 2001):
        # The note's split: k+2 >= L/48 -> lcm; otherwise k^2 <= (k+1)L.
        if k + 2 >= Fraction(Lbig, 48):
            check(Fraction(98, 225) >= LAM * LAM * Lbig / (96 * (k + 2)),
                  f"lcm dominates target at k={k}")
        else:
            check(k * k <= (k + 1) * Lbig, f"k^2 <= (k+1)L at k={k}")
            check(Lbig // 4 + k * k <= (k + 2) * Lbig, f"V_S line at k={k}")
    check(Lbig // 4 + 401 ** 2 <= 403 * Lbig, "k=401 V_S holds")
    check(Lbig // 4 + 402 ** 2 > 404 * Lbig, "k=402 V_S fails")
    check(Fraction(98, 225) >= LAM * LAM * Lbig / (96 * 402), "lcm covers k=402")
    check(Fraction(98, 225) >= LAM * LAM * Lbig / (96 * 1002), "lcm covers k=1000")
    check(Fraction(400, 48) > 8 and Fraction(400, 48) < 9, "split threshold between k=6 and 7")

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
    check((2 * L + 1) ** 2 * 3136 ** L < L ** 2 * 3307 ** L, "R2 inequality")
    check(Fraction(3307, 3136) * Fraction(2 * L + 1, 2 * L + 3) ** 2 > 1,
          "R2 induction factor")
    w1, w2 = "A" * (L - 1) + "C", "A" * (L - 2) + "CG"
    check(sum(a != b for a, b in zip(w1, w2)) == 2, "F dmin witness 2")
    w3, w4 = "A" * L, "A" * (L - 1) + "C"
    check(sum(a != b for a, b in zip(w3, w4)) == 1, "T dmin witness 1")
    check(2 * 25 < 8 * L - 25 and 2 * 100 < 29 * L - 100 and 2 * 50 < 13 * L - 50,
          "dmin 2 below every R2_open' threshold at L=400")

    # ---------------- E: the true read law ----------------
    for w in ("AC", "AAC", "ACGTA", "AACC"):
        Lw = len(w)
        ints = S_weight_int(w, Lw)
        for y, iw in ints.items():
            se = S_exact(w, y)
            check(Fraction(iw, 57 ** Lw) == se, f"integer read weight = 57^L S at {w},{y}")
        # exact normalization sum_y q0(y) S_w(y) = h
        tot = Fraction(0)
        for y in ("".join(t) for t in product(ALPH, repeat=Lw)):
            q0 = Fraction(1)
            for c in y:
                q0 *= KDIAG if c == "A" else KOFF
            tot += q0 * S_exact(w, y)
        check(tot == len(w), f"normalization at {w}")
    check(S_exact("AC", "AA") == Fraction(2, 57), "audit counterexample S = 2/57")
    check(57 ** 2 * S_exact("AC", "AA") == 114, "57^L S = 114")
    old = sum(57 ** sum(1 for i in range(2) if "AA"[i] == win[i])
              for win in windows("AC", 2))
    check(old == 114, "old formula returns 114")

    # ---------------- F: float Chernoff ratios (evidence) ----------------
    print("[F] float evidence: Chernoff exponent C and C/(L g^2/H^4)")
    families = [
        ("F_L/T_L", lambda L: ("A" * (L - 1) + "CGT" + "A" * (L - 3) + "C",
                                "A" * L + "CGT" + "A" * (L - 3) + "C")),
        ("two-block prop", lambda L: ("A" * L + "C" * L,
                                       "A" * L + "C" * L + "A" * (L - 1) + "C" * (L - 1))),
        ("2L/4L equal freq", lambda L: ("A" * L + "C" * L,
                                        "A" * (L + 2) + "C" * (L - 2) + "A" * (L - 2) + "C" * (L + 2))),
    ]
    expected = {
        ("F_L/T_L", 4): 52.94, ("F_L/T_L", 5): 68.26, ("F_L/T_L", 6): 84.1,
        ("two-block prop", 4): 18.6, ("two-block prop", 5): 33.95, ("two-block prop", 6): 54.05,
        ("2L/4L equal freq", 4): 13.84, ("2L/4L equal freq", 5): 13.7, ("2L/4L equal freq", 6): 13.64,
    }
    ratios = []
    for name, mk in families:
        for Lf in (4, 5, 6):
            S, T = mk(Lf)
            C = chernoff_float(read_law(S, Lf), read_law(T, Lf))
            g = math.gcd(len(S), len(T))
            hm = max(len(S), len(T))
            ratio = C / (Lf * g * g / hm ** 4)
            ratios.append(ratio)
            print(f"    {name:18s} L={Lf}: C={C:.8g}  ratio={ratio:.8g}")
            check(abs(ratio - expected[(name, Lf)]) < 0.006,
                  f"ratio reproduces the note's 4-digit value {name} L={Lf}")
    check(min(ratios) > 13.0, "smallest corrected ratio well above the lcm scale")
    # The rotation caveat: a rotation has the same window law, hence C = 0.
    Fsmall = "AAA" + "CGT" + "A" + "C"
    Frot = Fsmall[3:] + Fsmall[:3]
    check(Counter(windows(Fsmall, 5)) == Counter(windows(Frot, 5)),
          "rotation has the same window multiset")
    check(chernoff_float(read_law(Fsmall, 5), read_law(Frot, 5)) < 1e-12,
          "Chernoff exponent of a rotation pair is 0")

    # ---------------- G: L = 12 count-matching survivor ----------------
    Lq = 12
    F = "A" * (Lq - 1) + "CGT" + "A" * (Lq - 3) + "C"
    W = "A" * 9 + "C" + "A" + "CGT" + "A" * 9 + "C" + "A" * 21 + "CGT"
    check(len(F) == 2 * Lq and len(W) == 4 * Lq, "survivor lengths")
    check(Counter(W) == Counter({k: 2 * v for k, v in Counter(F).items()}),
          "survivor letters = 2 F")
    lag = lambda w, d: Counter((w[s], w[(s + d) % len(w)]) for s in range(len(w)))
    check(lag(W, 1) == Counter({k: 2 * v for k, v in lag(F, 1).items()}),
          "survivor adjacencies = 2 F")
    for d in (Lq - 1, Lq - 2):
        cw, cf = lag(W, d), lag(F, d)
        check(all(cw[k] * len(F) == cf[k] * len(W) for k in set(cw) | set(cf)),
              f"survivor lag-{d} frequency = F")
    check(primitive(W), "survivor primitive")
    size, trees, lhs, rhs, nwin, nvert, maxmult = best_data(W, Lq)
    check(lhs == rhs, "survivor BEST lhs = rhs")
    check(size == 1, "survivor singleton fibre")
    check(lhs == rhs == 58060800, "survivor BEST count 58060800")
    check(nwin == 35 and nvert == 33 and maxmult == 10,
          "survivor graph invariants (35 windows, 33 vertices, max multiplicity 10)")
    # Independent validation of the BEST test by brute force: group all words
    # of length 6 by their L=2 spectrum.  If the BEST quotient is 1 (the test
    # used in the notes), the group must be a single rotation class.
    groups = {}
    for t in ("".join(p) for p in product(ALPH, repeat=6)):
        groups.setdefault(tuple(sorted(Counter(windows(t, 2)).items())), []).append(t)
    tested = 0
    for spec, words in groups.items():
        classes = {min(rotations(t)) for t in words}
        l1, l2 = best_data(words[0], 2)[2:4]
        if l1 == l2:
            tested += 1
            check(len(classes) == 1, "BEST quotient 1 implies one rotation class")
    check(tested > 0, "some groups have BEST quotient 1")
    # Family window identity and singleton fibre at small L.
    for Ls in (7, 12):
        S = "A" * (Ls - 1) + "CGT" + "A" * (Ls - 3) + "C"
        T = "A" * Ls + "CGT" + "A" * (Ls - 3) + "C"
        check(Counter(windows(T, Ls)) - Counter(windows(S, Ls)) == Counter({"A" * Ls: 1}),
              f"Sum_T = Sum_S + A^L at L={Ls}")
        check(Counter(windows(S, Ls)) - Counter(windows(T, Ls)) == Counter(),
              f"no S-only window at L={Ls}")
        check(best_data(S, Ls)[0] == 1 and best_data(T, Ls)[0] == 1,
              f"family singleton fibre at L={Ls}")

    # ---------------- H: lcm quantisation on F_L/T_L ----------------
    h1, h2 = 2 * L, 2 * L + 1
    g = math.gcd(h1, h2)
    lcm = h1 * h2 // g
    check(g == 1 and lcm == h1 * h2, "lcm")
    cS, cT = Counter(FL), Counter(TL)
    deltas = {a: Fraction(cS[a], h1) - Fraction(cT[a], h2) for a in ALPH}
    check(deltas["G"] == Fraction(1, lcm), "G quantum = 1/lcm")
    check(sum(abs(v) for v in deltas.values()) == Fraction(8, lcm),
          "full letter l1 = 8/lcm")
    check(sum(abs(deltas[a]) for a in "CGT") == Fraction(4, lcm),
          "C+G+T part = 4/lcm (the repaired verifier's block G value)")
    check(deltas["A"] == Fraction(-4, lcm), "A delta = -4/lcm")

    # ---------------- I: reduction constants and Sec. 5.1 arithmetic ----------------
    cW = Fraction(49, 43200)
    two_lam4 = 2 * LAM ** 4
    B = 2 * L
    check(Fraction(98, 225 * (2 * L) ** 2) >= cW / (L * B ** 2),
          "equal-length lcm dominates c_W/(LB^2)")
    check(two_lam4 / B ** 2 >= cW / (L * B ** 2),
          "letter-matching closure dominates c_W/(LB^2)")
    check(two_lam4 * L >= cW, "2lambda^4 L >= c_W")
    check(two_lam4 == Fraction(76832, 50625), "2lambda^4 = 76832/50625")
    # Letter-matching reduced lengths a = h_S/g, b = h_T/g (coprime):
    # the proved general lower bound is 2lambda^4/lcm^2, and its ratio to
    # the lcm scale g^2/H^4 is 2lambda^4 max(a,b)^4/(a^2 b^2).
    def ratio(a, b):
        return two_lam4 * max(a, b) ** 4 / (a * a * b * b)

    check(ratio(1, 1) == two_lam4, "a=b=1 gives 2lambda^4")
    check(ratio(1, 1000) > 1000 ** 2, "a=1 grows quadratically")
    check(abs(ratio(1000, 1001) - two_lam4 * Fraction(1001 ** 2, 1000 ** 2)) == 0,
          "comparable large reduced lengths stay at a constant")
    check(ratio(1000, 1001) < Fraction(102, 100) * two_lam4,
          "bounded ratio 2lambda^4(1001/1000)^2 < 1.02*2lambda^4")
    check(math.gcd(1000, 1001) == 1, "1000 and 1001 are coprime")
    # F_L: h_S = 2L, g = 2L/k for k | 2L; reduced lengths (1, k).
    check(ratio(1, 6) == two_lam4 * 36, "F_L reduced lengths (1,6) grow as k^2")
    check(ratio(1, 1) == two_lam4, "F_L at k=1 is the constant regime")

    print(f"OK: {CHECKS} re-audit checks passed (block F is float evidence only)")


if __name__ == "__main__":
    main()
