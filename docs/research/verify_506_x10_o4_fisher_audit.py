#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-fisher-506.md (#506, O4).

Written from the definitions for the audit of
``x10-o4-fisher-506.md``; it shares no code with the author's
``verify_506_x10_o4_fisher.py`` (own exact residue-chain DP with a 4-state
chain marginal, own direct-linearity mean computation, own ``Decimal``
logarithms, own ``numpy`` cycle DP for the ``e = 1`` float curve).

Model (exactly eps = 1/20, B = L slice, h = L): a read is a uniform
rotation of the circular truth S or of its reverse complement (2L equally
likely windows), then iid symmetric substitution (stay 57/60, mutate 1/60
each).  C_e is the lag-e (T,C) pair count over the linear window.

Exact blocks use fractions.Fraction only (weights are integers summing to
2L*60^L) and 80-digit Decimal logarithms.  Float blocks use numpy for the
e = 1 cycle count followed by the audited Lemma I1 mixture
(x10-o4-info-506.md); they are evidence only, not exact.

  [1] Lemma F3: the exact pooled mean by direct linearity on the full
      (L,d,e) grid, its diagonal gap, its scale ~L/124.1, the mean-shift
      baseline ~11.8, and the L = 4 exception (the lemma needs L >= 5).
  [2] Lemmas F1/F2: KL <= log(1+chi2) on the exact diagonal laws (with
      Q > 0 on supp P), and the Poisson chi-square identity.
  [3] Exact finite results at L <= 32: the ten diagonal KL values, the
      ten chi-square values, their ranges, monotonicity of L*KL.
  [4] Float e = 1 curve at L = 256..8192: L*KL, mean, variance, P(C=0),
      chi-square; the peak at L = 4096 and chi2 = 0.51 at L = 8192.
  [5] Per-step KL along d at e = 1: the table, its true range, and the
      crossing step in the direction a telescoping bound needs.
  [6] The k = 0 atom of the per-count decomposition and the Poisson
      comparison.
  [7] Scope and text: conjectures stay conjectures, O4 stays OPEN, the
      quoted (Info-Upper) scope, the imports at their audited scopes, and
      the repaired statements of the note.
"""

import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

import numpy as np

getcontext().prec = 80

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-fisher-506.md"

CHECKS = 0
FAILED = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(msg)


T, C, G, A = 0, 1, 2, 3
COMP = [3, 2, 1, 0]
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)


def H(L, d):
    w = [A] * L
    w[0] = T
    w[d % L] = C
    w[(d + 1) % L] = G
    return w


def rc(w):
    return [COMP[x] for x in reversed(w)]


# --------------------------------------------------------------- exact laws
def window_law(u, e):
    """Exact integer-weight law of C_e for one oriented window u.

    Residue-chain decomposition: positions r, r+e, r+2e, ... are independent
    chains; a 4-state DP over the current noisy letter accumulates the
    number of (T,C) consecutive-chain pairs, and the e chain laws are
    convolved.
    """
    L = len(u)
    law = {0: 1}
    for r in range(e):
        verts = list(range(r, L, e))
        dp = {}
        a0 = u[verts[0]]
        for y in range(4):
            dp[(y, 0)] = dp.get((y, 0), 0) + (57 if y == a0 else 1)
        for j in range(1, len(verts)):
            b = u[verts[j]]
            ndp = {}
            for (yp, k), w0 in dp.items():
                for y in range(4):
                    inc = 1 if (yp == T and y == C) else 0
                    key = (y, k + inc)
                    ndp[key] = ndp.get(key, 0) + (57 if y == b else 1) * w0
            dp = ndp
        chain = {}
        for (y, k), w in dp.items():
            chain[k] = chain.get(k, 0) + w
        new = {}
        for k1, w1 in law.items():
            for k2, w2 in chain.items():
                new[k1 + k2] = new.get(k1 + k2, 0) + w1 * w2
        law = new
    return law, 60 ** L


_LAWS = {}


def pooled_law(L, d, e):
    """Start- and orientation-averaged exact law (denominator 2L*60^L)."""
    key = (L, d, e)
    if key not in _LAWS:
        acc = {}
        W = 0
        for orient in (H(L, d), rc(H(L, d))):
            for t in range(L):
                u = [orient[(t + i) % L] for i in range(L)]
                w, tot = window_law(u, e)
                for k, v in w.items():
                    acc[k] = acc.get(k, 0) + v
                W += tot
        _LAWS[key] = (acc, W)
    return _LAWS[key]


def mean_of(w, W):
    return sum(Fraction(k) * v for k, v in w.items()) / W


def mean_direct(L, d, e):
    """E[C_e | H_d] by linearity over the 2L windows, exact."""
    tot = Fraction(0)
    for orient in (H(L, d), rc(H(L, d))):
        for t in range(L):
            u = [orient[(t + i) % L] for i in range(L)]
            for i in range(L - e):
                pa = ALPHA + BETA * (u[i] == T)
                pc = ALPHA + BETA * (u[i + e] == C)
                tot += pa * pc
    return tot / (2 * L)


def mean_formula(L, d, e):
    return (L - e) * (ALPHA ** 2 + ALPHA * BETA / 2
                      + BETA ** 2 * Fraction((1 if d == e else 0) + 1, 2 * L))


def dec(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def kl_dec(w1, W1, w2, W2):
    s = Decimal(0)
    for k in w1:
        p = Fraction(w1[k], W1)
        q = Fraction(w2[k], W2)
        s += dec(p) * (dec(p) / dec(q)).ln()
    return s


def chi2_exact(w1, W1, w2, W2):
    s = Fraction(0)
    for k in w1:
        p = Fraction(w1[k], W1)
        q = Fraction(w2[k], W2)
        s += (p - q) ** 2 / q
    return s


# --------------------------------------------------------------- float laws
def cycle_law_np(S):
    """Float law of the cycle count M = #{s : Y_s = T, Y_{s+1} = C}, e = 1."""
    L = len(S)
    S = np.asarray(S)
    pT = np.where(S == T, 19 / 20, 1 / 60)
    pC = np.where(S == C, 19 / 20, 1 / 60)
    pO = 1 - pT - pC
    law = np.zeros(L + 1)
    for a0 in range(4):
        p0 = 19 / 20 if S[0] == a0 else 1 / 60
        s1 = np.zeros(L + 1)
        s0 = np.zeros(L + 1)
        if a0 == T:
            s1[0] = p0
        else:
            s0[0] = p0
        for s in range(1, L):
            n1 = np.zeros(L + 1)
            n0 = np.zeros(L + 1)
            n0[1:] += s1[:-1] * pC[s]   # from T, y=C: success, new state 0
            n1 += s1 * pT[s]            # from T, y=T: state T
            n0 += s1 * pO[s]            # from T, y=A/G: state 0
            n1 += s0 * pT[s]            # from 0, y=T: state T
            n0 += s0 * (1 - pT[s])      # from 0, y!=T: state 0
            s1, s0 = n1, n0
        if a0 == C:                    # wrap pair (L-1, 0) is a success
            law[1:] += s1[:-1]
            law += s0
        else:
            law += s0 + s1
    return law


def mixture(pm):
    """Lemma I1: P(C=k) = P(M=k)(1-k/L) + P(M=k+1)(k+1)/L."""
    L = len(pm) - 1
    k = np.arange(L + 1)
    out = pm * (1 - k / L)
    out[:-1] += pm[1:] * (np.arange(1, L + 1) / L)
    return out


def linear_law_np(S):
    return (mixture(cycle_law_np(S)) + mixture(cycle_law_np(rc(S)))) / 2


def kl_np(p, q):
    q = np.maximum(q, 1e-300)
    m = p > 0
    return float(np.sum(p[m] * np.log(p[m] / q[m])))


def chi2_np(p, q):
    m = q > 0
    return float(np.sum((p[m] - q[m]) ** 2 / q[m]))


# ------------------------------------------------------------------- blocks
DIAG_KL = {
    (8, 1): 0.352030682, (8, 2): 0.2340008571,
    (12, 1): 0.424808819, (12, 2): 0.3066832798,
    (16, 1): 0.4742302632, (16, 2): 0.3653006726,
    (24, 1): 0.5413598654, (24, 2): 0.4484139285,
    (32, 1): 0.5884135917, (32, 2): 0.5077887696,
}
DIAG_CHI2 = {
    (8, 1): 0.915403, (8, 2): 0.514132,
    (12, 1): 1.211167, (12, 2): 0.748675,
    (16, 1): 1.436221, (16, 2): 0.958533,
    (24, 1): 1.771731, (24, 2): 1.298606,
    (32, 1): 2.024512, (32, 2): 1.571524,
}


def block_mean():
    for L in (5, 8, 12, 16, 24, 32):
        ok = True
        for e in range(1, L // 4 + 1):
            for d in range(1, L // 2 + 1):
                if mean_direct(L, d, e) != mean_formula(L, d, e):
                    ok = False
        check(ok, "F3 exact mean identity for every d,e at L=%d" % L)
    check(mean_direct(4, 2, 1) != mean_formula(4, 2, 1),
          "F3 needs L>=5: L=4,d=2,e=1 is a genuine exception")
    check(mean_direct(4, 2, 1) == Fraction(29, 1200)
          and mean_formula(4, 2, 1) == Fraction(421, 1200),
          "the L=4 exception is 29/1200 against 421/1200")
    for L, e, d in ((8, 1, 1), (8, 2, 1), (16, 1, 5), (16, 2, 5),
                    (32, 1, 9), (32, 2, 9)):
        w, W = pooled_law(L, d, e)
        check(mean_of(w, W) == mean_formula(L, d, e),
              "F3 against the exact law L=%d d=%d e=%d" % (L, d, e))
    for L in (8, 16, 32):
        for e in range(1, L // 4 + 1):
            gap = mean_direct(L, e, e) - mean_direct(L, L // 4 + 1, e)
            check(gap == Fraction(98 * (L - e), 225 * L),
                  "diagonal gap 98(L-e)/(225L) L=%d e=%d" % (L, e))
    # mean equality off the diagonal does not force law equality
    check(mean_direct(8, 1, 2) == mean_direct(8, 3, 2),
          "mean equality H_1 vs H_3 at L=8 e=2")
    check(pooled_law(8, 1, 2) != pooled_law(8, 3, 2),
          "law difference H_1 vs H_3 at L=8 e=2")
    scale = Fraction(3600, 29)
    check(abs(float(scale) - 124.1) < 0.05, "mean scale ~L/124.1")
    check(abs(float(scale) - 128.6) > 4, "mean scale is not ~L/128.6")
    base = (Fraction(98, 225)) ** 2 * scale / 2
    check(abs(float(base) - 11.8) < 0.05, "mean-shift baseline ~11.8")


def block_chi2():
    L, e = 8, 1
    w0, W0 = pooled_law(L, L // 4 + 1, e)
    wd, Wd = pooled_law(L, e, e)
    check(set(w0) == set(wd), "F1 common support")
    check(all(wd[k] > 0 for k in w0), "F1 Q>0 on supp P")
    c2 = chi2_exact(w0, W0, wd, Wd)
    K = kl_dec(w0, W0, wd, Wd)
    check(K <= (1 + dec(c2)).ln(), "KL <= log(1+chi2)")
    # Poisson identity, checked numerically at 80 digits for exact means
    m1 = mean_of(wd, Wd)
    m2 = mean_of(w0, W0)
    check(m1 > 0 and m2 > 0, "F2 means positive")
    ratio = m1 * m1 / m2
    partial = Decimal(0)
    term = Decimal(1)
    for k in range(300):
        if k:
            term *= dec(ratio) / k
        partial += term
    lhs = dec(m2 - 2 * m1).exp() * partial
    rhs = dec((m1 - m2) ** 2 / m2).exp()
    check(abs(lhs - rhs) < Decimal("1e-40"),
          "F2 Poisson chi-square identity")
    klp = dec(m1) * (dec(m1) / dec(m2)).ln() + dec(m2 - m1)
    check(klp <= dec((m1 - m2) ** 2 / m2) + Decimal("1e-40"),
          "F2 consequence KL(Poisson) <= (m1-m2)^2/m2")


def block_exact():
    prev = {}
    c2s = []
    for (L, e), shown in sorted(DIAG_KL.items()):
        w0, W0 = pooled_law(L, L // 4 + 1, e)
        wd, Wd = pooled_law(L, e, e)
        check(set(w0) == set(wd) and all(wd[k] > 0 for k in w0),
              "F1 support and Q>0 L=%d e=%d" % (L, e))
        K = kl_dec(w0, W0, wd, Wd)
        check(abs(float(K) - shown) <= 1e-9,
              "diagonal KL L=%d e=%d shown %s got %.10f"
              % (L, e, shown, float(K)))
        c2 = chi2_exact(w0, W0, wd, Wd)
        c2s.append(float(c2))
        check(abs(float(c2) - DIAG_CHI2[(L, e)]) <= 1e-6,
              "exact chi2 L=%d e=%d shown %s got %.6f"
              % (L, e, DIAG_CHI2[(L, e)], float(c2)))
        check(K <= (1 + dec(c2)).ln(), "KL <= log(1+chi2) L=%d e=%d" % (L, e))
        if e in prev:
            check(float(K) * L > prev[e], "L*KL increases L=%d e=%d" % (L, e))
        prev[e] = float(K) * L
    check(round(min(c2s), 2) == 0.51, "exact chi2 minimum 0.51")
    check(round(max(c2s), 2) == 2.02, "exact chi2 maximum 2.02")
    check(round(8 * 0.352030682, 2) == 2.82 and round(32 * 0.5884135917, 2) == 18.83,
          "diagonal L*KL from 2.82 to 18.83")


FLOAT_ROWS = {
    # L: (L*KL, mean, variance, chi2)
    256: (225.4, 2.488, 7.669, 3.779),
    512: (418.7, 4.551, 23.108, 3.635),
    1024: (689.3, 8.676, 77.774, 3.151),
    2048: (974.9, 16.925, 282.253, 2.347),
    4096: (1109.8, 33.423, 1071.806, 1.338),
    8192: (996.0, 66.419, 4173.288, 0.508),
}


def block_float():
    for L in (8, 16, 32):
        for d in (1, L // 4 + 1):
            w, W = pooled_law(L, d, 1)
            ex = np.zeros(L + 1)
            for k, v in w.items():
                ex[k] = v / W
            check(np.max(np.abs(ex - linear_law_np(H(L, d)))) < 1e-12,
                  "float law equals exact law L=%d d=%d e=1" % (L, d))
    vals = {}
    for L, (lkl, mean, var, c2) in sorted(FLOAT_ROWS.items()):
        p = linear_law_np(H(L, L // 4 + 1))
        q = linear_law_np(H(L, 1))
        k = np.arange(L + 1)
        K = kl_np(p, q)
        m = float(np.sum(k * p))
        v = float(np.sum(k * k * p) - m * m)
        vals[L] = (K * L, float(chi2_np(p, q)), p[0], q[0])
        check(abs(K * L - lkl) < 0.05, "float L*KL L=%d" % L)
        check(abs(m - mean) < 5e-3, "float mean L=%d" % L)
        check(abs(v - var) < 5e-3, "float variance L=%d" % L)
        check(abs(vals[L][1] - c2) < 5e-3, "float chi2 L=%d" % L)
    check(abs(vals[1024][2] - 0.365) < 1e-3,
          "P(C=0) under H_D' at L=1024 is 0.365")
    check(abs(vals[1024][3] - 0.0368) < 1e-3, "P(C=0) under H_1 at L=1024")
    check(max(FLOAT_ROWS, key=lambda L: FLOAT_ROWS[L][0]) == 4096,
          "the curve peaks at L=4096")
    check(abs(FLOAT_ROWS[4096][0] - 1110) < 1, "peak ~1110")
    check(abs(vals[8192][1] - 0.51) < 0.01 and vals[8192][1] < 1,
          "chi2 = 0.51 at L=8192, below one")
    check(vals[8192][1] > 0.4, "chi2 is not shown to be o(1) at L=8192")
    check(8192 * vals[8192][1] > 4000, "L*chi2 = 4162 at L=8192, no uniform U shown")


STEP_ROWS = {
    # L: (KL12, KL23, KL34, L*KL12, L*KL12/target)
    64: (0.5414, 1.672e-07, 6.071e-14, 34.7, 0.77),
    128: (0.6923, 2.945e-07, 6.891e-14, 88.6, 0.83),
    256: (0.8053, 5.349e-07, 1.672e-13, 206.2, 0.91),
    512: (0.6939, 6.673e-07, 4.454e-13, 355.3, 0.85),
    1024: (0.5001, 2.885e-07, 1.744e-13, 512.1, 0.74),
    2048: (0.3151, 8.214e-08, 3.196e-14, 645.3, 0.66),
}


def block_steps():
    kl12 = []
    for L, (a, b, c, lka, ratio) in sorted(STEP_ROWS.items()):
        l1 = linear_law_np(H(L, 1))
        l2 = linear_law_np(H(L, 2))
        l3 = linear_law_np(H(L, 3))
        l4 = linear_law_np(H(L, 4))
        lD = linear_law_np(H(L, L // 4 + 1))
        got_a = kl_np(l1, l2)
        kl12.append(got_a)
        check(abs(got_a - a) < 1e-4, "per-step KL(1||2) L=%d" % L)
        check(kl_np(l2, l3) < 2e-6, "per-step KL(2||3) small L=%d" % L)
        check(kl_np(l3, l4) < 1e-11, "per-step KL(3||4) tiny L=%d" % L)
        check(abs(got_a * L - lka) < 0.2, "L*KL(1||2) L=%d" % L)
        check(abs(got_a * L / (kl_np(lD, l1) * L) - ratio) < 0.02,
              "crossing-step share of the target L=%d" % L)
        # the direction a triangle-inequality telescoping D' -> 1 needs
        check(kl_np(l2, l1) > 0.99 * kl_np(lD, l1),
              "KL(2||1) is of the target's size L=%d" % L)
    check(min(kl12) < 0.32 and max(kl12) < 0.81,
          "true KL(1||2) range 0.32-0.81 (the note's 0.54-0.81 is too narrow)")


def block_atom():
    for L, shown_kl, shown_k0, shown_p, shown_q in (
            (256, 0.880, 1.018, 0.452, 0.0476),
            (1024, 0.673, 0.836, 0.365, 0.0368),
            (4096, 0.271, 0.357, 0.155, 0.0156)):
        p = linear_law_np(H(L, L // 4 + 1))
        q = linear_law_np(H(L, 1))
        K = kl_np(p, q)
        with np.errstate(divide="ignore", invalid="ignore"):
            terms = np.where(p > 0, p * np.log(p / q), 0.0)
        check(abs(K - shown_kl) < 1e-3, "decomposition KL L=%d" % L)
        check(abs(terms[0] - shown_k0) < 1e-3, "k=0 term L=%d" % L)
        check(abs(p[0] - shown_p) < 1e-3 and abs(q[0] - shown_q) < 1e-3,
              "zero atoms L=%d" % L)
        check(terms[0] > K and np.sum(terms[1:]) < 0,
              "k=0 carries more than the KL L=%d" % L)
        mean = float(np.sum(np.arange(L + 1) * p))
        poisson0 = np.exp(-mean)
        check(p[0] / poisson0 > 5,
              "zero atom above Poisson L=%d (%.3g vs %.3g)"
              % (L, p[0], poisson0))
        if L >= 1024:
            check(p[0] / poisson0 > 1000,
                  "zero atom far above Poisson L=%d (%.3g vs %.3g)"
                  % (L, p[0], poisson0))
        if L == 1024:
            fwd = mixture(cycle_law_np(H(L, L // 4 + 1)))
            rev = mixture(cycle_law_np(rc(H(L, L // 4 + 1))))
            check(abs(fwd[0] - 0.729) < 1e-3 and rev[0] < 1e-6,
                  "the zero atom is forward (%.3f vs %.3g), not reverse"
                  % (fwd[0], rev[0]))


def block_scope():
    text = " ".join(NOTE.read_text(encoding="utf-8").split())
    flat = text.replace("`", "")
    for needle, why in (
            ("(Info-Upper)", "note names Info-Upper"),
            ("conjecture", "note keeps the conjecture label"),
            ("O4 stays **OPEN**", "note keeps O4 open"),
            ("neither proved nor refuted", "Info-Upper neither proved nor refuted"),
            ("L >= 20000", "Info-Upper scope L >= 20000"),
            ("e <= L/4", "Info-Upper scope e <= L/4"),
            ("x10-o4-upper-506.md", "cites the O4 upper note"),
            ("x10-o4-info-506.md", "cites the O4 info note"),
            ("x10-o4-seq-506.md", "cites the SEQ-TC note"),
            ("L/124.1", "mean scale repaired to L/124.1"),
            ("computed float", "float evidence labelled"),
            ("heuristic", "heuristic label present"),
            ("Failed approaches", "failed approaches recorded"),
    ):
        check(needle in text, why)
    check("0.32-0.81" in flat, "per-step range repaired to 0.32-0.81")
    check("L/128.6" not in text, "the wrong mean scale L/128.6 is gone")
    check("not blocked in order" not in text,
          "the chi-square 'not blocked in order' reading is narrowed")
    check("blocked in order" in text, "the chi-square route is still called blocked in order")
    check("no leaf is upgraded" in text, "the note states that no leaf is upgraded")
    check("PROVED-AUDITED" not in text, "no proved-audited label in the note")


def main():
    for name, fn in (("[1] Lemma F3 exact mean", block_mean),
                    ("[2] Lemmas F1/F2", block_chi2),
                    ("[3] exact finite results L<=32", block_exact),
                    ("[4] float e=1 curve L<=8192", block_float),
                    ("[5] per-step chain along d", block_steps),
                    ("[6] k=0 atom and Poisson comparison", block_atom),
                    ("[7] scope and text", block_scope)):
        print(name)
        fn()
    if FAILED:
        print("FAIL: %d/%d checks failed" % (len(FAILED), CHECKS))
        for m in FAILED[:30]:
            print("  - " + m)
        return 1
    print("OK: %d independent audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
