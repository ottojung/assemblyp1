#!/usr/bin/env python3
"""Exact verifier for docs/research/b-gt-l-lemmaw-506.md (#506, milestone 2, Lemma W packet).

Standard library and fractions.Fraction only. Exact rational arithmetic; no
randomness; no floating point in any decision (float() is never called).
Every mean/variance below is obtained by enumeration under the literal read
law q_W(y) = (1/|W|) sum_r prod_i K(W_{r+i}, y_i), K(a,a)=19/20,
K(a,b)=1/60 (a!=b), eps=1/20 exactly, or by the start-conditioned factorisation
of that law (proved in the note), cross-checked against literal enumeration
at small L. Membership of the two-run pair (S_L, g_L) in C_506(L) is an
audited import (psound-wide-506.md Proposition 4.1) and is NOT recomputed
here; membership of the finite obstruction pairs IS recomputed by exhaustive
fibre search (Parikh vector forced by D_L, then all words with that Parikh
vector). Citational/analytical steps (Bernstein, Pinsker, dispatch) are
labelled imports in the note; this script checks the finite rational inputs.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


ALPHA = "ACGT"
KAPPA = Fraction(19, 20)      # K(a,a)
KOFF = Fraction(1, 60)        # K(a,b), a != b
# M = K^{-1}: diagonal 59/56, off-diagonal -1/56.
MDIAG = Fraction(59, 56)
MOFF = Fraction(-1, 56)
V = Fraction(3307, 3136)      # sum_a M(t,a)^2 K(s,a) for s == t
U0 = Fraction(59, 3136)       # same, for s != t


def K(a, b):
    return KAPPA if a == b else KOFF


def M(a, b):
    return MDIAG if a == b else MOFF


def S_L(L):
    return "A" * (L + 5) + "C"


def g_L(L):
    return "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def windows(W, k):
    """Cyclic length-k windows of W as strings, one per start."""
    n = len(W)
    return ["".join(W[(r + i) % n] for i in range(k)) for r in range(n)]


def Dk(W, k):
    return Counter(windows(W, k))


def rotations(W):
    n = len(W)
    return {W[r:] + W[:r] for r in range(n)}


def primitive(W):
    n = len(W)
    return all(W[r:] + W[:r] != W for r in range(1, n))


def separat_w(L):
    return {
        "A^L": "A" * L,
        "CA^{L-1}": "C" + "A" * (L - 1),
        "A^{L-1}C": "A" * (L - 1) + "C",
        "CA^{L-2}C": "C" + "A" * (L - 2) + "C",
    }


# ---------------------------------------------------------------- block A
def block_A():
    # M is the inverse of K (all 16 entries of M K = I and K M = I).
    for a in ALPHA:
        for b in ALPHA:
            s = sum(M(a, c) * K(c, b) for c in ALPHA)
            check(s == (1 if a == b else 0), f"A MK {a}{b}")
            s = sum(K(a, c) * M(c, b) for c in ALPHA)
            check(s == (1 if a == b else 0), f"A KM {a}{b}")
    # Second-moment factors: sum_a M(t,a)^2 K(s,a) = V if s==t else U0.
    for s in ALPHA:
        for t in ALPHA:
            val = sum(M(t, a) ** 2 * K(s, a) for a in ALPHA)
            check(val == (V if s == t else U0), f"A factor {s}{t}")
    # First-moment factors: sum_a M(t,a) K(s,a) = 1[s==t].
    for s in ALPHA:
        for t in ALPHA:
            val = sum(M(t, a) * K(s, a) for a in ALPHA)
            check(val == (1 if s == t else 0), f"A meanfactor {s}{t}")
    # ln 2 < 7/10 via ln2 = 2 atanh(1/3), geometric tail bound (exact).
    N = 40
    partial = sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(N))
    # tail <= x^{2N+1}/((2N+1)(1-x^2)), x=1/3, times 2.
    x = Fraction(1, 3)
    tail = 2 * x ** (2 * N + 1) / ((2 * N + 1) * (1 - x * x))
    check(2 * partial < Fraction(7, 10), "A ln2 lower")
    check(2 * partial + tail < Fraction(7, 10), "A ln2 upper < 7/10")
    check(2 * partial + tail > Fraction(69, 100), "A ln2 upper > 69/100")


# ---------------------------------------------------------------- block B
def literal_q(W, L):
    """Literal read law q_W(y) over all 4^L reads y (small L only)."""
    n = len(W)
    q = {}
    for y in product(ALPHA, repeat=L):
        tot = Fraction(0)
        for r in range(n):
            p = Fraction(1)
            for i in range(L):
                p *= K(W[(r + i) % n], y[i])
            tot += p
        q["".join(y)] = tot / n
    return q


def block_B():
    # Direct enumeration of E[T_w] and E[T_w^2] under the literal law,
    # small L, cross-checked against the match-count factorisation.
    for L in (3, 4, 5):
        S, g = S_L(L), g_L(L)
        h, m = len(S), len(g)
        ws = separat_w(L)
        ws["mid"] = "A" if L == 1 else "A" + "C" + "A" * (L - 2)
        for W, nm in ((S, "S"), (g, "g")):
            q = literal_q(W, L)
            check(sum(q.values()) == 1, f"B q sums to 1 L={L} {nm}")
            nW = len(W)
            pW = {w: Fraction(c, nW) for w, c in Dk(W, L).items()}
            for name, w in ws.items():
                ET = Fraction(0)
                ET2 = Fraction(0)
                for y, qy in q.items():
                    t = Fraction(1)
                    for i in range(L):
                        t *= M(w[i], y[i])
                    ET += qy * t
                    ET2 += qy * t * t
                check(ET == pW.get(w, Fraction(0)), f"B E[T]={name} L={L} {nm}")
                # factorised form: (1/nW) sum_r V^{match} U0^{L-match}
                fact = Fraction(0)
                for win in windows(W, L):
                    mm = sum(1 for a, b in zip(win, w) if a == b)
                    fact += V ** mm * U0 ** (L - mm)
                fact /= nW
                check(ET2 == fact, f"B E[T^2]={name} L={L} {nm}")
        # Pair CC and triple CAC probabilities by literal summation.
        qS = literal_q(S, L)
        qS_pair = sum(qy for y, qy in qS.items() if y[0] == "C" and y[L - 1] == "C")
        check(qS_pair == Fraction(L + 118, 3600 * (L + 6)), f"B pair literal L={L}")
        qS_tri = sum(qy for y, qy in qS.items()
                     if y[0] == "C" and y[1] == "A" and y[L - 1] == "C")
        check(qS_tri == Fraction(57 * L + 6670, 216000 * (L + 6)), f"B triple literal L={L}")


# ---------------------------------------------------------------- block C
def match_counter(W, L, w):
    c = Counter()
    for win in windows(W, L):
        c[sum(1 for a, b in zip(win, w) if a == b)] += 1
    return c


def expected_match_counters(L):
    """Match-count distributions dictated by the classification in the note."""
    S = {
        "A^L": {L: 6, L - 1: L},
        "CA^{L-1}": {L: 1, L - 1: 6, L - 2: L - 1},
        "A^{L-1}C": {L: 1, L - 1: 6, L - 2: L - 1},
        "CA^{L-2}C": {L - 1: 2, L - 2: 6, L - 3: L - 2},
    }
    g = {
        "A^L": {L: 13, L - 1: 2 * L - 2, L - 2: 1},
        "CA^{L-1}": {L: 1, L - 1: 14, L - 2: 2 * L - 3},
        "A^{L-1}C": {L: 1, L - 1: 14, L - 2: 2 * L - 3},
        "CA^{L-2}C": {L: 1, L - 1: 2, L - 2: 13, L - 3: 2 * L - 4},
    }
    return S, g


def block_C():
    for L in range(4, 31):
        S, g = S_L(L), g_L(L)
        h, m = len(S), len(g)
        check((h, m) == (L + 6, 2 * L + 12), f"C lengths L={L}")
        # Blindness: D_k(g) = 2 D_k(S) for every k <= L-1.
        for k in range(1, L):
            ds, dg = Dk(S, k), Dk(g, k)
            check(set(ds) == set(dg), f"C Dk support L={L} k={k}")
            for w in ds:
                check(dg[w] == 2 * ds[w], f"C Dk doubling L={L} k={k} {w}")
        # Width L: exactly four differing coordinates, counts 6/13, 1/1, 1/1, 0/1.
        ds, dg = Dk(S, L), Dk(g, L)
        diffs = {}
        for w in set(ds) | set(dg):
            if ds.get(w, 0) * m != dg.get(w, 0) * h:
                diffs[w] = (ds.get(w, 0), dg.get(w, 0))
        expect = {
            "A" * L: (6, 13),
            "C" + "A" * (L - 1): (1, 1),
            "A" * (L - 1) + "C": (1, 1),
            "C" + "A" * (L - 2) + "C": (0, 1),
        }
        check(diffs == expect, f"C D_L diffs L={L}")
        # Normalised gaps are exactly 1/m on those four, 0 elsewhere (spot:
        # every other coordinate has equal normalised values by construction).
        for w, (cs, cg) in expect.items():
            check(abs(Fraction(cs, h) - Fraction(cg, m)) == Fraction(1, m),
                  f"C gap 1/m L={L} {w}")
        # Single-C position counts in g: 1 at the ends, 2 in the middle.
        for j in range(L):
            w = "A" * j + "C" + "A" * (L - 1 - j)
            want = 1 if j in (0, L - 1) else 2
            check(dg.get(w, 0) == want, f"C single-C count L={L} j={j}")
            check(ds.get(w, 0) == 1, f"C single-C S count L={L} j={j}")
        # Match counters and closed forms for E[T_w^2].
        expS, expg = expected_match_counters(L)
        ws = separat_w(L)
        for name, w in ws.items():
            for W, exp, nW in ((S, expS[name], h), (g, expg[name], m)):
                got = dict(match_counter(W, L, w))
                check(got == {k2: v for k2, v in exp.items() if v > 0},
                      f"C match counter L={L} {name}")
                E2 = sum(Fraction(cnt) * V ** mm * U0 ** (L - mm)
                         for mm, cnt in got.items()) / nW
                # closed form from the same counter (identity of the sum)
                E2b = sum(Fraction(cnt) * V ** mm * U0 ** (L - mm)
                          for mm, cnt in exp.items() if cnt > 0) / nW
                check(E2 == E2b, f"C E[T^2] closed form L={L} {name}")
                p = Fraction(Dk(W, L).get(w, 0), nW)
                var = E2 - p * p
                check(var > 0, f"C Var>0 L={L} {name}")
                # exponential lower bound used in the asymptotics:
                # E[T^2] >= (smallest leading term)/nW with V^L factor.
                check(E2 >= Fraction(1, nW) * V ** (L - 1) * U0,
                      f"C E[T^2] exp lower L={L} {name}")


# ---------------------------------------------------------------- block D
def noisy_marginal(W, J, x):
    """q_W(J,x) from clean window counts at J through K^{tensor |J|}."""
    n = len(W)
    cnt = Counter()
    for r in range(n):
        cnt[tuple(W[(r + j) % n] for j in J)] += 1
    tot = Fraction(0)
    for xp, c in cnt.items():
        p = Fraction(c, n)
        for i, cp in enumerate(xp):
            p *= K(cp, x[i])
        tot += p
    return tot


def block_D():
    for L in range(10, 121):
        S, g = S_L(L), g_L(L)
        h = L + 6
        # Pair (0, L-1), cell CC.
        qS = noisy_marginal(S, (0, L - 1), ("C", "C"))
        qg = noisy_marginal(g, (0, L - 1), ("C", "C"))
        check(qS == Fraction(L + 118, 3600 * h), f"D pair qS L={L}")
        check(qg == Fraction(L + 1686, 3600 * h), f"D pair qg L={L}")
        check(qg - qS == Fraction(98, 225 * h), f"D pair gap L={L}")
        check(qS <= Fraction(1, 450), f"D pair qS bound L={L}")
        check(qg <= Fraction(53, 1800), f"D pair qg bound L={L}")
        check(qS + Fraction(98, 225 * h) == qg, f"D pair consistency L={L}")
        # Bernoulli variances and Pinsker/KL sandwich inputs.
        varS = qS * (1 - qS)
        varg = qg * (1 - qg)
        check(varS <= qS and varg <= qg, f"D Bernoulli var L={L}")
        gap = Fraction(98, 225 * h)
        check(2 * gap * gap <= gap * gap / (qg * (1 - qg)), f"D KL sandwich L={L}")
        # Triple (0,1,L-1), cell CAC.
        tS = noisy_marginal(S, (0, 1, L - 1), ("C", "A", "C"))
        tg = noisy_marginal(g, (0, 1, L - 1), ("C", "A", "C"))
        check(tS == Fraction(57 * L + 6670, 216000 * h), f"D triple qS L={L}")
        check(tg == Fraction(57 * L + 96046, 216000 * h), f"D triple qg L={L}")
        check(tg - tS == Fraction(931, 2250 * h), f"D triple gap L={L}")
        check(tS <= Fraction(181, 86400), f"D triple qS bound L={L}")
        check(tg <= Fraction(12077, 432000), f"D triple qg bound L={L}")
        # Clean triple counts (Lemma TriCell table, re-derived by enumeration).
        cs = Counter(tuple(S[(r + j) % h] for j in (0, 1, L - 1)) for r in range(h))
        check(cs[("A", "A", "A")] == L + 3 and cs[("C", "A", "A")] == 1
              and cs[("A", "C", "A")] == 1 and cs[("A", "A", "C")] == 1
              and sum(cs.values()) == h and len(cs) == 4, f"D triple counts S L={L}")
        cg = Counter(tuple(g[(r + j) % (2 * L + 12)] for j in (0, 1, L - 1))
                     for r in range(2 * L + 12))
        check(cg[("A", "A", "A")] == 2 * L + 7 and cg[("C", "A", "C")] == 1
              and cg[("C", "A", "A")] == 1 and cg[("A", "C", "A")] == 2
              and cg[("A", "A", "C")] == 1 and sum(cg.values()) == 2 * L + 12
              and len(cg) == 5, f"D triple counts g L={L}")
        # Clean pair tables.
        cpS = Counter((S[r], S[(r + L - 1) % h]) for r in range(h))
        check(cpS[("C", "C")] == 0 and cpS[("C", "A")] == 1 and cpS[("A", "C")] == 1
              and cpS[("A", "A")] == L + 4, f"D pair table S L={L}")
        cpg = Counter((g[r], g[(r + L - 1) % (2 * L + 12)]) for r in range(2 * L + 12))
        check(cpg[("C", "C")] == 1 and cpg[("C", "A")] == 1 and cpg[("A", "C")] == 1
              and cpg[("A", "A")] == 2 * L + 9, f"D pair table g L={L}")


# ---------------------------------------------------------------- block E
def bernstein_required(q, gap):
    """Sufficient n (per unit u) for one-sided Bernstein at t=gap/2:
    n >= (7/10) u (2 sigma^2 + gap/3) / (gap/2)^2, sigma^2 = q(1-q)."""
    sig2 = q * (1 - q)
    return Fraction(7, 10) * (2 * sig2 + gap / 3) / (gap / 2) ** 2


CSP = 2 ** 20


def block_E():
    # Simple-vs-simple midpoint separation at C_SP * N* lower-bound scale,
    # both directions (truth S and truth g), pair CC and triple CAC.
    for L in range(10, 2001):
        h = L + 6
        B = 2 * L + 12
        nstar_lb_per_u = Fraction(B ** 4, 52500 * L)  # N* >= B^4 u/(52500 L)
        cells = [
            (Fraction(L + 118, 3600 * h), Fraction(L + 1686, 3600 * h),
             Fraction(98, 225 * h)),
            (Fraction(57 * L + 6670, 216000 * h), Fraction(57 * L + 96046, 216000 * h),
             Fraction(931, 2250 * h)),
        ]
        for qi, (qS, qg, gap) in enumerate(cells):
            for q in (qS, qg):
                req = bernstein_required(q, gap)
                check(req <= CSP * nstar_lb_per_u,
                      f"E Bernstein L={L} cell={qi} q={q}")
        # analytic-ratio sanity: required/(L^2) bounded, nstar_lb grows L^3.
        check(Fraction(B ** 4, 52500 * L) >= Fraction(L ** 3, 52500),
              f"E scale L={L}")


# ---------------------------------------------------------------- block F
def block_F():
    # Noisy width-L exact-match coordinate A^L: q formulas, gap, SNR decay.
    a_exp = {}
    for L in range(10, 61):
        S, g = S_L(L), g_L(L)
        h, m = len(S), len(g)
        a = Fraction(19, 20) ** L
        b = Fraction(19, 20) ** (L - 1) * Fraction(1, 60)
        c = Fraction(19, 20) ** (L - 2) * Fraction(1, 3600)
        qS_form = (6 * a + L * b) / h
        qg_form = (13 * a + (2 * L - 2) * b + c) / m
        # direct: sum over clean starts of prod_i K(window_i, A)
        qS_dir = sum(
            _prod([K(ch, "A") for ch in win]) for win in windows(S, L)) / h
        qg_dir = sum(
            _prod([K(ch, "A") for ch in win]) for win in windows(g, L)) / m
        check(qS_dir == qS_form, f"F qS(A^L) L={L}")
        check(qg_dir == qg_form, f"F qg(A^L) L={L}")
        gap = qg_form - qS_form
        check(gap == (a - 2 * b + c) / (2 * h), f"F gap form L={L}")
        check(gap > 0, f"F gap positive L={L}")
        # SNR^2 per read = gap^2/qS decays exponentially: <= a * 100 / h^2.
        check(gap * gap / qS_form <= 100 * a / (h * h), f"F SNR decay L={L}")
        a_exp[L] = a


def _prod(xs):
    p = Fraction(1)
    for x in xs:
        p *= x
    return p


# ---------------------------------------------------------------- block G
def block_G():
    # Width-9 section-5 2-sigma criterion with the EXACT Var_S(T_{A^L}):
    # necessary condition Var <= n0 gap^2/4, n0 = C c_B B^4 t/L,
    # C=2e15, t=3, c_B=1/52500, B=m=2L+12, gap=1/m.
    C = 2 * 10 ** 15
    cm = Fraction(C * 3, 52500)

    def cond(L):
        h, m = L + 6, 2 * L + 12
        E2 = (6 * V ** L + L * U0 * V ** (L - 1)) / h
        var = E2 - Fraction(6, h) ** 2
        n0 = cm * Fraction(m ** 4, L)
        rhs = n0 * Fraction(1, m * m) / 4
        return var, rhs

    var670, rhs670 = cond(670)
    check(var670 <= rhs670, "G 2sigma condition still holds at L=670")
    for L in range(671, 801):
        var, rhs = cond(L)
        check(var > rhs, f"G 2sigma condition fails at L={L}")
    # Binomial lower bound ingredient: V^L >= binom(L,6) (171/3136)^6.
    x = Fraction(171, 3136)
    check(V == 1 + x, "G V = 1+171/3136")
    for L in (10, 100, 679, 1500):
        from math import comb
        check(V ** L >= comb(L, 6) * x ** 6, f"G binomial bound L={L}")


# ---------------------------------------------------------------- block H
def marginal(W, J):
    """Normalised clean marginal at coordinate set J (Counter, Fractions)."""
    n = len(W)
    cnt = Counter(tuple(W[(r + j) % n] for j in J) for r in range(n))
    return {k: Fraction(c, n) for k, c in cnt.items()}


def all_subsets(L, rmax):
    out = []
    for r in range(1, rmax + 1):
        out += list(combinations(range(L), r))
    return out


def fibre_is_singleton(W, L):
    """Exhaustive own-length L-fibre check. D_L forces the Parikh vector
    (sum of letter counts over all cyclic L-windows equals L * counts),
    so enumerate exactly the words with that Parikh vector."""
    n = len(W)
    DL = Dk(W, L)
    parikh = Counter()
    for win, c in DL.items():
        for ch in win:
            parikh[ch] += c
    check(all(v % L == 0 for v in parikh.values()), "H Parikh divisibility")
    counts = {ch: parikh.get(ch, 0) // L for ch in ALPHA}
    check(sum(counts.values()) == n, "H Parikh sum")
    # words with this Parikh vector, via combinations for the letters present
    letters = [ch for ch in ALPHA if counts[ch] > 0]
    results = []

    def rec(idx, chosen, current):
        if idx == len(letters):
            results.append("".join(current))
            return
        ch = letters[idx]
        rest = [p for p in range(n) if current[p] == "."]
        for comb in combinations(rest, counts[ch]):
            nxt = list(current)
            for p in comb:
                nxt[p] = ch
            rec(idx + 1, chosen, nxt)

    rec(0, None, ["."] * n)
    fibre = [w for w in results if Dk(w, L) == DL]
    return fibre, rotations(W)


def block_H():
    # Order-2 obstruction: both-in-class pair.
    S1, g1 = "AACACC", "AACCAC"
    for L in (4, 5):
        for W, nm in ((S1, "S1"), (g1, "g1")):
            check(primitive(W), f"H primitive {nm}")
            fibre, rots = fibre_is_singleton(W, L)
            check(set(fibre) == rots, f"H {nm} in C_506({L})")
        for J in all_subsets(L, 2):
            check(marginal(S1, J) == marginal(g1, J), f"H order2 equal L={L} {J}")
        check(any(marginal(S1, J) != marginal(g1, J)
                  for J in combinations(range(L), 3)), f"H order3 differs L={L}")
    # Order-2 cross-length variants (candidate need not be in class).
    for L, g2 in ((4, "AACAACCACACC"), (5, "AACACCAACCAC")):
        check(primitive(g2), f"H cross primitive L={L}")
        for J in all_subsets(L, 2):
            check(marginal(S1, J) == marginal(g2, J), f"H cross order2 L={L} {J}")
        check(any(marginal(S1, J) != marginal(g2, J)
                  for J in combinations(range(L), 3)), f"H cross order3 differs L={L}")
    # Order-3 obstruction: identical triple marginals, order-4 differs.
    S2, g2 = "AAACAACCCACC", "AAACCACCCAAC"
    check(S2 != g2 and rotations(S2).isdisjoint(rotations(g2)), "H quad distinct classes")
    for L in (6, 7):
        for W, nm in ((S2, "S2"), (g2, "g2")):
            check(primitive(W), f"H quad primitive {nm}")
            fibre, rots = fibre_is_singleton(W, L)
            check(set(fibre) == rots, f"H {nm} in C_506({L})")
        for J in all_subsets(L, 3):
            check(marginal(S2, J) == marginal(g2, J), f"H order3 equal L={L} {J}")
        J4 = (0, 1, 2, 4)
        mS, mg = marginal(S2, J4), marginal(g2, J4)
        check(mS.get(("C", "C", "A", "C"), Fraction(0)) == Fraction(1, 12),
              f"H quad CCAC S L={L}")
        check(mg.get(("C", "C", "A", "C"), Fraction(0)) == Fraction(1, 6),
              f"H quad CCAC g L={L}")
        check(mS != mg, f"H order4 differs L={L}")


def main():
    block_A()
    print(f"A ok ({CHECKS})")
    block_B()
    print(f"B ok ({CHECKS})")
    block_C()
    print(f"C ok ({CHECKS})")
    block_D()
    print(f"D ok ({CHECKS})")
    block_E()
    print(f"E ok ({CHECKS})")
    block_F()
    print(f"F ok ({CHECKS})")
    block_G()
    print(f"G ok ({CHECKS})")
    block_H()
    print(f"H ok ({CHECKS})")
    print(f"ALL {CHECKS} exact checks pass")


if __name__ == "__main__":
    main()
