#!/usr/bin/env python3
"""Independent audit verifier for docs/research/b-gt-l-lemmaw-506.md (#506, milestone 2).

Written from scratch for the independent audit; shares no code with the
branch verifier docs/research/verify_506_b_gt_l_lemmaw.py. Standard library
and fractions.Fraction only. Exact rational arithmetic; no randomness; no
floating point in any decision.

Read law (literal, as in the packet): single-strand oriented uniform-start
cyclic windows of a circular word W,

    q_W(y) = (1/|W|) sum_{r in Z_|W|} prod_i K(W_{r+i}, y_i),

K(a,a) = 19/20, K(a,b) = 1/60 for a != b, epsilon = 1/20 exactly.

Every decision is exact. Membership in C_506(L) is decided by exhaustive
own-length L-spectrum fibre enumeration (the L-spectrum forces the Parikh
vector, so enumerating that Parikh class and filtering by the spectrum is
complete).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

CHECKS = 0
NOTES = []


def ck(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


def note(msg):
    NOTES.append(msg)


ALPHA = "ACGT"
KD = Fraction(19, 20)   # K(a,a)
KO = Fraction(1, 60)    # K(a,b), a != b


def K(a, b):
    return KD if a == b else KO


def M(a, b):
    # candidate inverse of K; checked in block A
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


# The two second-moment factors, computed from the definition (not hard-coded).
V = sum(M("A", a) ** 2 * K("A", a) for a in ALPHA)   # s == t
U0 = sum(M("A", a) ** 2 * K("C", a) for a in ALPHA)  # s != t


def S_L(L):
    return "A" * (L + 5) + "C"


def g_L(L):
    return "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def windows(W, k):
    """Cyclic length-k windows of W, one per start."""
    n = len(W)
    return ["".join(W[(r + i) % n] for i in range(k)) for r in range(n)]


def spectrum(W, k):
    return Counter(windows(W, k))


def rotations(W):
    n = len(W)
    return {W[p:] + W[:p] for p in range(n)}


def primitive(W):
    n = len(W)
    return all(W[p:] + W[:p] != W for p in range(1, n))


def match_counts(W, w):
    L = len(w)
    c = Counter()
    for win in windows(W, L):
        c[sum(1 for a, b in zip(win, w) if a == b)] += 1
    return c


def E_T2_enum(W, w):
    h = len(W)
    L = len(w)
    return sum(Fraction(cnt) * V ** mm * U0 ** (L - mm)
               for mm, cnt in match_counts(W, w).items()) / h


def literal_law(W, L):
    """Literal read law over all 4^L reads (small L only)."""
    n = len(W)
    out = {}
    for y in product(ALPHA, repeat=L):
        tot = Fraction(0)
        for r in range(n):
            p = Fraction(1)
            for i in range(L):
                p *= K(W[(r + i) % n], y[i])
            tot += p
        out[y] = tot / n
    return out


def prod_M(w, y):
    p = Fraction(1)
    for a, b in zip(w, y):
        p *= M(a, b)
    return p


# ---------------------------------------------------------------- block A
def block_A():
    ck(V == Fraction(3307, 3136), "A V = 3307/3136")
    ck(U0 == Fraction(59, 3136), "A U0 = 59/3136")
    ck(V == 1 + Fraction(171, 3136), "A V = 1 + 171/3136")
    ck(V > 1, "A V > 1")
    ck(Fraction(59, 56) ** 2 > V, "A V < alpha^2")
    for a in ALPHA:
        for b in ALPHA:
            ck(sum(M(a, c) * K(c, b) for c in ALPHA) == (1 if a == b else 0),
               f"A M K = I {a}{b}")
            ck(sum(K(a, c) * M(c, b) for c in ALPHA) == (1 if a == b else 0),
               f"A K M = I {a}{b}")
    for s in ALPHA:
        for t in ALPHA:
            ck(sum(M(t, a) * K(s, a) for a in ALPHA) == (1 if s == t else 0),
               f"A first moment {s}{t}")
            ck(sum(M(t, a) ** 2 * K(s, a) for a in ALPHA)
               == (V if s == t else U0), f"A second moment {s}{t}")
    # ln 2 = 2 atanh(1/3), exact geometric tail bound.
    N = 40
    x = Fraction(1, 3)
    partial = sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(N))
    tail = 2 * x ** (2 * N + 1) / ((2 * N + 1) * (1 - x * x))
    ck(2 * partial < Fraction(7, 10), "A ln2 lower < 7/10")
    ck(2 * partial + tail < Fraction(7, 10), "A ln2 upper < 7/10")
    ck(2 * partial + tail > Fraction(69, 100), "A ln2 upper > 69/100")


# ---------------------------------------------------------------- block B
def block_B():
    for L in (3, 4, 5):
        S, g = S_L(L), g_L(L)
        words = {
            "A^L": "A" * L,
            "CA^(L-1)": "C" + "A" * (L - 1),
            "A^(L-1)C": "A" * (L - 1) + "C",
            "CA^(L-2)C": "C" + "A" * (L - 2) + "C",
            "mid": "A" + "C" + "A" * (L - 2),
        }
        for W, nm in ((S, "S"), (g, "g")):
            q = literal_law(W, L)
            ck(sum(q.values()) == 1, f"B law sums to 1 L={L} {nm}")
            nW = len(W)
            pW = {w: Fraction(c, nW) for w, c in spectrum(W, L).items()}
            for wn, w in words.items():
                ET = sum(qy * prod_M(w, y) for y, qy in q.items())
                ET2 = sum(qy * prod_M(w, y) ** 2 for y, qy in q.items())
                ck(ET == pW.get(w, Fraction(0)),
                   f"B E[T]={wn} L={L} {nm}")
                ck(ET2 == E_T2_enum(W, w), f"B E[T^2]={wn} L={L} {nm}")
            h = nW
            pair = sum(qy for y, qy in q.items() if y[0] == "C" and y[L - 1] == "C")
            tri = sum(qy for y, qy in q.items()
                      if y[0] == "C" and y[1] == "A" and y[L - 1] == "C")
            if nm == "S":
                ck(pair == Fraction(L + 118, 3600 * (L + 6)),
                   f"B pair CC literal S L={L}")
                ck(tri == Fraction(57 * L + 6670, 216000 * (L + 6)),
                   f"B triple CAC literal S L={L}")
            else:
                ck(pair == Fraction(L + 1686, 3600 * (L + 6)),
                   f"B pair CC literal g L={L}")
                ck(tri == Fraction(57 * L + 96046, 216000 * (L + 6)),
                   f"B triple CAC literal g L={L}")


# ---------------------------------------------------------------- block C
# The note's match-count tables, encoded as: mismatch depth d -> count a*L + b.
# (match = L - d)
S_TABLES = {
    "A^L": {0: (0, 6), 1: (1, 0)},
    "end": {0: (0, 1), 1: (0, 6), 2: (1, -1)},
    "both": {1: (0, 2), 2: (0, 6), 3: (1, -2)},
}
G_TABLES = {
    "A^L": {0: (0, 13), 1: (2, -2), 2: (0, 1)},
    "end": {0: (0, 1), 1: (0, 14), 2: (2, -3)},
    "both": {0: (0, 1), 1: (0, 2), 2: (0, 13), 3: (2, -4)},
}
CLAIMED_LIMIT = {"A^L": 1, "end": 2, "both": 3}


def block_C():
    r = U0 / V
    for L in range(4, 31):
        S, g = S_L(L), g_L(L)
        h, m = L + 6, 2 * L + 12
        ck((len(S), len(g)) == (h, m), f"C lengths L={L}")
        ck(m == 2 * h, f"C m = 2h L={L}")
        ck(m == h * m // __import__("math").gcd(h, m), f"C lcm = m L={L}")
        ck(primitive(S) and primitive(g), f"C primitive L={L}")
        for k in range(1, L):
            dS, dg = spectrum(S, k), spectrum(g, k)
            ck(set(dS) == set(dg), f"C k-support L={L} k={k}")
            ck(all(dg[w] == 2 * dS[w] for w in dS), f"C doubling L={L} k={k}")
        dS, dg = spectrum(S, L), spectrum(g, L)
        diffs = {w: (dS.get(w, 0), dg.get(w, 0))
                 for w in set(dS) | set(dg)
                 if dS.get(w, 0) * m != dg.get(w, 0) * h}
        expect = {
            "A" * L: (6, 13),
            "C" + "A" * (L - 1): (1, 1),
            "A" * (L - 1) + "C": (1, 1),
            "C" + "A" * (L - 2) + "C": (0, 1),
        }
        ck(diffs == expect, f"C width-L differences L={L}")
        for w, (cs, cg) in expect.items():
            ck(abs(Fraction(cs, h) - Fraction(cg, m)) == Fraction(1, m),
               f"C gap 1/m L={L}")
        # exact gap lemma on this pair (Lemma G, audited import)
        for w in set(dS) | set(dg):
            d = Fraction(dS.get(w, 0), h) - Fraction(dg.get(w, 0), m)
            ck(d == 0 or abs(d) >= Fraction(1, m), f"C Lemma G L={L}")
        for j in range(L):
            w = "A" * j + "C" + "A" * (L - 1 - j)
            ck(dS.get(w, 0) == 1, f"C S single-C L={L} j={j}")
            ck(dg.get(w, 0) == (1 if j in (0, L - 1) else 2),
               f"C g single-C L={L} j={j}")
        # match counters and closed forms from the note's tables
        words = {
            "A^L": "A" * L,
            "end": "C" + "A" * (L - 1),
            "both": "C" + "A" * (L - 2) + "C",
        }
        for name, w in words.items():
            for W, table, nW, cl in ((S, S_TABLES[name], h, 1),
                                    (g, G_TABLES[name], m, 2)):
                got = dict(match_counts(W, w))
                exp = {L - d: a * L + b for d, (a, b) in table.items()
                       if a * L + b > 0}
                ck(got == exp, f"C match counter L={L} {name}")
                E2 = sum(Fraction(c) * V ** mm * U0 ** (L - mm)
                         for mm, c in exp.items()) / nW
                ck(E2 == E_T2_enum(W, w), f"C E2 closed form L={L} {name}")
                p = Fraction(spectrum(W, L).get(w, 0), nW)
                ck(E2 - p * p > 0, f"C Var > 0 L={L} {name}")
                # exact asymptotic: E2/V^L = sum_d cnt_d r^d / nW -> c_w,
                # with the exact O(1/L) remainder C0/(c(cL+e)).
                lim = sum(Fraction(a) * r ** d for d, (a, b) in table.items()) / cl
                ck(lim == r ** CLAIMED_LIMIT[name],
                   f"C asymptotic limit L={L} {name}")
                e = 6 if cl == 1 else 12
                C0 = cl * sum(Fraction(b) * r ** d for d, (a, b) in table.items()) \
                    - e * sum(Fraction(a) * r ** d for d, (a, b) in table.items())
                ck(E2 / V ** L - lim == C0 / (cl * (cl * L + e)),
                   f"C O(1/L) remainder L={L} {name}")
        # the separate-word check: end word CA^(L-1) has the same table as A^(L-1)C
        ck(dict(match_counts(S, "A" * (L - 1) + "C")) == dict(match_counts(S, "C" + "A" * (L - 1))),
           f"C end words symmetric L={L}")


# ---------------------------------------------------------------- block D
def marginal(W, J):
    n = len(W)
    c = Counter(tuple(W[(r + j) % n] for j in J) for r in range(n))
    return {k: Fraction(v, n) for k, v in c.items()}


def noisy_marginal(W, J, x):
    p = marginal(W, J)
    tot = Fraction(0)
    for pat, prob in p.items():
        q = prob
        for a, b in zip(pat, x):
            q *= K(a, b)
        tot += q
    return tot


def block_D():
    # channel factors into the triple cell (C,A,C)
    cell = ("C", "A", "C")
    fac = {}
    for pat in (("A", "A", "A"), ("C", "A", "A"), ("A", "A", "C"),
                ("A", "C", "A"), ("C", "A", "C")):
        f = Fraction(1)
        for a, b in zip(pat, cell):
            f *= K(a, b)
        fac[pat] = f
    ck(fac[("A", "A", "A")] == Fraction(19, 72000), "D factor AAA")
    ck(fac[("C", "A", "A")] == Fraction(361, 24000), "D factor CAA")
    ck(fac[("A", "A", "C")] == Fraction(361, 24000), "D factor AAC")
    ck(fac[("A", "C", "A")] == Fraction(1, 216000), "D factor ACA")
    ck(fac[("C", "A", "C")] == Fraction(6859, 8000), "D factor CAC")
    ck(fac[("C", "A", "C")] != Fraction(6859, 216000),
       "D note's displayed CAC factor is not the exact factor")
    note("b-gt-l-lemmaw-506.md §3.1 displays the (C,A,C) channel factor as "
         "6859/216000; the exact factor is (19/20)^3 = 6859/8000 (the displayed "
         "q_g formula itself is correct).")
    prev = None
    for L in range(10, 121):
        h = L + 6
        S, g = S_L(L), g_L(L)
        qS = noisy_marginal(S, (0, L - 1), ("C", "C"))
        qg = noisy_marginal(g, (0, L - 1), ("C", "C"))
        ck(qS == Fraction(L + 118, 3600 * h), f"D pair qS L={L}")
        ck(qg == Fraction(L + 1686, 3600 * h), f"D pair qg L={L}")
        gap = Fraction(98, 225 * h)
        ck(qg - qS == gap, f"D pair gap L={L}")
        ck(qS <= Fraction(1, 450) and qg <= Fraction(53, 1800),
           f"D pair bounds L={L}")
        if prev is not None:
            ck(qS <= prev[0] and qg <= prev[1], f"D pair monotone L={L}")
        prev = (qS, qg)
        tS = noisy_marginal(S, (0, 1, L - 1), ("C", "A", "C"))
        tg = noisy_marginal(g, (0, 1, L - 1), ("C", "A", "C"))
        ck(tS == Fraction(57 * L + 6670, 216000 * h), f"D triple qS L={L}")
        ck(tg == Fraction(57 * L + 96046, 216000 * h), f"D triple qg L={L}")
        ck(tg - tS == Fraction(931, 2250 * h), f"D triple gap L={L}")
        ck(tS <= Fraction(181, 86400) and tg <= Fraction(12077, 432000),
           f"D triple bounds L={L}")
        # limits and variances
        ck(qS * 3600 == Fraction(L + 118, h), f"D pair limit algebra L={L}")
        ck(1 - qS > 0 and 1 - qg > 0, f"D variances positive L={L}")
    # limits
    qS_inf = Fraction(1, 3600)
    ck(qS_inf * (1 - qS_inf) == Fraction(3599, 12960000), "D pair var limit")
    tS_inf = Fraction(19, 72000)
    ck(tS_inf * (1 - tS_inf) == Fraction(19, 72000) * (1 - Fraction(19, 72000)),
       "D triple var limit")
    # clean tables at L = 10 (the note's tables)
    L = 10
    S, g = S_L(L), g_L(L)
    cpS = Counter((S[r], S[(r + L - 1) % (L + 6)]) for r in range(L + 6))
    ck(cpS[("C", "C")] == 0 and cpS[("C", "A")] == 1 and cpS[("A", "C")] == 1
       and cpS[("A", "A")] == L + 4, "D pair table S L=10")
    cpg = Counter((g[r], g[(r + L - 1) % (2 * L + 12)]) for r in range(2 * L + 12))
    ck(cpg[("C", "C")] == 1 and cpg[("C", "A")] == 1 and cpg[("A", "C")] == 1
       and cpg[("A", "A")] == 2 * L + 9, "D pair table g L=10")
    cs = Counter(tuple(S[(r + j) % (L + 6)] for j in (0, 1, L - 1))
                 for r in range(L + 6))
    ck(cs[("A", "A", "A")] == L + 3 and cs[("C", "A", "A")] == 1
       and cs[("A", "C", "A")] == 1 and cs[("A", "A", "C")] == 1
       and sum(cs.values()) == L + 6 and len(cs) == 4, "D triple table S L=10")
    cg = Counter(tuple(g[(r + j) % (2 * L + 12)] for j in (0, 1, L - 1))
                 for r in range(2 * L + 12))
    ck(cg[("A", "A", "A")] == 2 * L + 7 and cg[("C", "A", "A")] == 1
       and cg[("A", "C", "A")] == 2 and cg[("A", "A", "C")] == 1
       and cg[("C", "A", "C")] == 1 and sum(cg.values()) == 2 * L + 12
       and len(cg) == 5, "D triple table g L=10")


# ---------------------------------------------------------------- block E
def bern_req(q, gap):
    s2 = q * (1 - q)
    return Fraction(7, 10) * (2 * s2 + gap / 3) / (gap / 2) ** 2


def block_E():
    CSP = 2 ** 20
    for L in range(10, 2001):
        h = L + 6
        B = 2 * L + 12
        lb = Fraction(B ** 4, 52500 * L)
        lb2 = Fraction(h ** 4, 52500 * L)
        cells = (
            (Fraction(L + 118, 3600 * h), Fraction(98, 225 * h)),
            (Fraction(L + 1686, 3600 * h), Fraction(98, 225 * h)),
            (Fraction(57 * L + 6670, 216000 * h), Fraction(931, 2250 * h)),
            (Fraction(57 * L + 96046, 216000 * h), Fraction(931, 2250 * h)),
        )
        for q, gap in cells:
            req = bern_req(q, gap)
            ck(req <= CSP * lb, f"E Bernstein at B=2L+12 L={L}")
            ck(req <= CSP * lb2, f"E Bernstein at B=L+6 L={L}")
    # analytic extension (all L >= 10)
    hmin = 16
    ck(Fraction(106, 100) * hmin * hmin
       >= Fraction(56, 10) * Fraction(156, 1000) * hmin * hmin
       + Fraction(14, 15) * Fraction(225, 98) * hmin, "E analytic at h=16")
    ck(Fraction(106, 100) - Fraction(56, 10) * Fraction(156, 1000)
       - Fraction(14, 15) * Fraction(225, 98) / hmin > 0, "E analytic slope")
    ck(Fraction(2 ** 20 * 16, 52500) >= 319, "E 2^20*16/52500 >= 319")
    for L in (10, 100, 1000, 10 ** 6):
        ck(319 * L ** 3 >= Fraction(106, 100) * (L + 6) ** 2,
           f"E 319 L^3 dominates L={L}")


# ---------------------------------------------------------------- block F
def block_F():
    for L in range(10, 61):
        S, g = S_L(L), g_L(L)
        h, m = L + 6, 2 * L + 12
        a = Fraction(19, 20) ** L
        b = Fraction(19, 20) ** (L - 1) * Fraction(1, 60)
        c = Fraction(19, 20) ** (L - 2) * Fraction(1, 3600)
        qS_form = (6 * a + L * b) / h
        qg_form = (13 * a + (2 * L - 2) * b + c) / m
        qS_dir = Fraction(0)
        for win in windows(S, L):
            p = Fraction(1)
            for ch in win:
                p *= K(ch, "A")
            qS_dir += p
        qS_dir /= h
        qg_dir = Fraction(0)
        for win in windows(g, L):
            p = Fraction(1)
            for ch in win:
                p *= K(ch, "A")
            qg_dir += p
        qg_dir /= m
        ck(qS_dir == qS_form, f"F qS(A^L) L={L}")
        ck(qg_dir == qg_form, f"F qg(A^L) L={L}")
        gap = qg_form - qS_form
        ck(gap == (a - 2 * b + c) / (2 * h), f"F gap form L={L}")
        ck(gap > 0, f"F gap positive L={L}")
        ck(gap * gap / qS_form <= 100 * a / (h * h), f"F SNR decay L={L}")


# ---------------------------------------------------------------- block G
def block_G():
    C = 2 * 10 ** 15
    # rhs for the 2-sigma necessary condition Var <= n0 gap^2 / 4,
    # n0 = C c_B B^4 t / L, B = m = 2L+12, h = L+6, gap = 1/m.
    def rhs(L):
        return Fraction(C * 3, 52500) * Fraction((L + 6) ** 2, L)

    def var_exact(L):
        h = L + 6
        return (6 * V ** L + L * U0 * V ** (L - 1)) / h - Fraction(36, h * h)

    def var_lb(L):
        h = L + 6
        return 6 * V ** L / h - Fraction(36, h * h)

    # exact-variance condition: holds at 670, fails from 671.
    ck(var_exact(670) <= rhs(670), "G exact var holds at 670")
    for L in range(671, 801):
        ck(var_exact(L) > rhs(L), f"G exact var fails at {L}")
    last = None
    for L in range(10, 671):
        if var_exact(L) <= rhs(L):
            last = L
    ck(last == 670, "G exact var holds for every L in 10..670")
    # extension to all L >= 800: rigorous lower bound and monotone ratio
    L0 = 800
    h0 = L0 + 6
    ck(Fraction(36, h0 * h0) <= Fraction(L0) * U0 * V ** (L0 - 1) / (2 * h0),
       "G 36/h^2 negligible at 800")
    Kc = Fraction(C * 3, 52500)
    lower = Fraction(U0, 2 * Kc) * Fraction(L0 ** 2) * V ** (L0 - 1) / h0 ** 3
    ck(lower > 1, "G lower-bound ratio at 800 > 1")
    ck(V * Fraction(806, 807) ** 3 > 1, "G monotone ratio > 1")
    # width9's simplified condition V^L <= n h/(24 m^2)
    def old_rhs(L):
        return Fraction(C * 3, 52500) * Fraction((L + 6) ** 3, 6 * L)
    old_last = None
    num, den = 1, 1
    for L in range(4, 1000):
        num *= 3307
        den *= 3136
        if Fraction(num, den) <= old_rhs(L):
            old_last = L
        else:
            break
    ck(old_last == 695, f"G width9 threshold is 695 (got {old_last})")
    # width9's condition with the additive 6/h kept
    lb_last = None
    for L in range(4, 1000):
        if var_lb(L) <= rhs(L):
            lb_last = L
        else:
            break
    ck(lb_last == 692, f"G lower-bound threshold is 692 (got {lb_last})")
    note(f"2-sigma threshold conventions: width9's simplified condition "
         f"V^L <= n h/(24m^2) holds iff L <= 695; the exact-variance condition "
         f"Var_S(T_A^L) <= n/(4m^2) holds iff L <= 670 (fails from 671); the "
         f"lower-bound condition 6V^L/h - 36/h^2 <= n/(4m^2) holds iff "
         f"L <= 692. The note's '695 -> 671' compares a last-holding to a "
         f"first-failing index; the correct comparison is 695 -> 670 "
         f"(last holding) or 696 -> 671 (first failing).")


# ---------------------------------------------------------------- block H
def fibre(W, L):
    """Exhaustive own-length L-spectrum fibre of W (complete: D_L forces Parikh)."""
    n = len(W)
    DL = spectrum(W, L)
    par = Counter()
    for win, c in DL.items():
        for ch in win:
            par[ch] += c
    ck(all(v % L == 0 for v in par.values()), "H Parikh divisibility")
    counts = {ch: par.get(ch, 0) // L for ch in ALPHA}
    ck(sum(counts.values()) == n, "H Parikh sum")
    letters = [ch for ch in ALPHA if counts[ch] > 0]
    out = []

    def rec(i, cur):
        if i == len(letters):
            out.append("".join(cur))
            return
        ch = letters[i]
        free = [p for p in range(n) if cur[p] is None]
        for comb_ in combinations(free, counts[ch]):
            for p in comb_:
                cur[p] = ch
            rec(i + 1, cur)
            for p in comb_:
                cur[p] = None

    rec(0, [None] * n)
    return [w for w in out if spectrum(w, L) == DL]


def all_sets(L, rmax):
    out = []
    for r in range(1, rmax + 1):
        out += list(combinations(range(L), r))
    return out


def block_H():
    # order-2 obstruction pair, both in C_506(4), C_506(5)
    S1, g1 = "AACACC", "AACCAC"
    for L in (4, 5):
        for W in (S1, g1):
            ck(primitive(W), f"H primitive {W} L={L}")
            ck(set(fibre(W, L)) == rotations(W), f"H {W} in C_506({L})")
        for J in all_sets(L, 2):
            ck(marginal(S1, J) == marginal(g1, J), f"H order2 equal L={L} {J}")
            for x in [k for k in marginal(S1, J)]:
                ck(noisy_marginal(S1, J, x) == noisy_marginal(g1, J, x),
                   f"H noisy order2 equal L={L}")
        ck(any(marginal(S1, J) != marginal(g1, J)
               for J in combinations(range(L), 3)),
           f"H order3 differs L={L}")
    # order-2 cross-length variants (candidate need not be in class)
    for L, g2 in ((4, "AACAACCACACC"), (5, "AACACCAACCAC")):
        ck(primitive(g2), f"H cross primitive L={L}")
        for J in all_sets(L, 2):
            ck(marginal(S1, J) == marginal(g2, J),
               f"H cross order2 L={L} {J}")
        ck(any(marginal(S1, J) != marginal(g2, J)
               for J in combinations(range(L), 3)),
           f"H cross order3 differs L={L}")
    # order-3 obstruction pair, both in C_506(6), C_506(7)
    S2, g2 = "AAACAACCCACC", "AAACCACCCAAC"
    ck(S2 != g2 and rotations(S2).isdisjoint(rotations(g2)),
       "H order-3 pair distinct classes")
    for L in (6, 7):
        for W in (S2, g2):
            ck(primitive(W), f"H quad primitive {W} L={L}")
            ck(set(fibre(W, L)) == rotations(W), f"H quad {W} in C_506({L})")
        for J in all_sets(L, 3):
            ck(marginal(S2, J) == marginal(g2, J),
               f"H order3 equal L={L} {J}")
        J4 = (0, 1, 2, 4)
        mS, mg = marginal(S2, J4), marginal(g2, J4)
        ck(mS.get(("C", "C", "A", "C"), Fraction(0)) == Fraction(1, 12),
           f"H quad CCAC S L={L}")
        ck(mg.get(("C", "C", "A", "C"), Fraction(0)) == Fraction(1, 6),
           f"H quad CCAC g L={L}")
        ck(mS != mg, f"H order4 differs L={L}")


# ---------------------------------------------------------------- block I
def block_I():
    # the pair S_L, g_L: membership spot checks and span < L marginal equality
    for L in (10, 11, 12):
        S, g = S_L(L), g_L(L)
        ck(primitive(S) and primitive(g), f"I primitive L={L}")
        ck(set(fibre(S, L)) == rotations(S), f"I S_L in C_506({L})")
        ck(set(fibre(g, L)) == rotations(g), f"I g_L in C_506({L})")

        def hmin(W, k):
            n = len(W)
            dens = {Fraction(c, n).denominator for c in spectrum(W, k).values()}
            out = 1
            for d in dens:
                out = out * d // __import__("math").gcd(out, d)
            return out

        ck(hmin(S, L) == L + 6, f"I h_min width L of S L={L}")
        ck(hmin(g, L) == 2 * L + 12, f"I h_min width L of g L={L}")
        ck(hmin(S, 9) == hmin(g, 9), f"I h_min width 9 equal L={L}")
        note(f"h_min at L={L}: width L: S {hmin(S, L)}, g {hmin(g, L)}; "
             f"width 9: S {hmin(S, 9)}, g {hmin(g, 9)}.")
    for L in range(6, 13):
        S, g = S_L(L), g_L(L)
        for J in all_sets(L, 3):
            if max(J) - min(J) + 1 <= L - 1:
                ck(marginal(S, J) == marginal(g, J),
                   f"I span<L marginal L={L} {J}")
        ck(marginal(S, (0, L - 1)) != marginal(g, (0, L - 1)),
           f"I span L separates L={L}")


# ---------------------------------------------------------------- block J
def block_J():
    base = Path(__file__).resolve().parent
    lag = (base / "psound-lag-506.md").read_text()
    tri = (base / "psound-triple-506.md").read_text()
    comp = (base / "composition3-promise-506.md").read_text()
    note_txt = (base / "b-gt-l-lemmaw-506.md").read_text()
    gapmap = (base / "m2-gap-map-506.md").read_text()
    ck("C_1 = 2^43" in lag, "J lag C_1 = 2^43")
    ck("C_0 = 2^60" in lag, "J lag C_0 = 2^60")
    ck("C_1 = 2^15" in tri, "J tri C_1 = 2^15")
    ck("C_0 = 2^60" in tri, "J tri C_0 = 2^60")
    ck("`N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`" in comp,
       "J X5(2) scope B > L")
    ck("c_B = 1/52500" in comp, "J c_B = 1/52500")
    ck("2^43" in note_txt and "2^15" in note_txt and "2^60" in note_txt,
       "J note cites the three constants")
    ck("b-gt-l-lemmaw-506.md" in gapmap, "J O7 progress entry present")
    ck("not audited" in gapmap.split("b-gt-l-lemmaw-506.md")[0][-1500:],
       "J O7 entry labels the note not audited")


def main():
    for name, fn in (("A", block_A), ("B", block_B), ("C", block_C),
                     ("D", block_D), ("E", block_E), ("F", block_F),
                     ("G", block_G), ("H", block_H), ("I", block_I),
                     ("J", block_J)):
        fn()
        print(f"{name} ok ({CHECKS})")
    print(f"ALL {CHECKS} exact checks pass")
    for msg in NOTES:
        print("NOTE:", msg)


if __name__ == "__main__":
    main()
