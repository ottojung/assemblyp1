#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o4-seq-506.md (#506, O4).

Written from the definitions for this audit; shares no code with
verify_506_x10_o4_seq.py.  Standard library and fractions.Fraction only;
exact integer/rational arithmetic (the only transcendental values are
enclosed in rigorous Fraction intervals for ln via the atanh series);
no randomness.

  [A] Lemma SD pair counts for 8 <= L <= 60 (position-function form).
  [B] Exact one-read laws at L = 8 by a position-wise DP over read
      letters (state = last e letters), cross-checked against brute
      force over all 4^8 reads for three cases; means against the
      orientation-averaged (I-MEAN) formula; variances in both laws;
      the conditional-mean formula for E[Z|R], the failure of the
      "last term constant" claim, and the repaired variance bound.
  [C] The L = 8 single-lag refutation: exact count-0 probabilities
      quoted in the note, law inequality, rigorous KL intervals and
      both readings of the off-diagonal ratio.
  [D] Constants: the KL coefficient, Le Cam's (u-1) ln 2 step, the
      arithmetic behind the original corollary constants, a numeric
      counterexample to the corollary's inference direction, and the
      repaired constants under (Info-Off) + (Info-Upper).
  [E] Note / gap-map text tokens.
"""

import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-seq-506.md"
GAPMAP = HERE / "m2-gap-map-506.md"

CHECKS = 0
FAILED = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(msg)


# ---------------------------------------------------------- ln intervals
def _two_atanh(t, terms=90):
    """Interval for 2*atanh(t) = ln((1+t)/(1-t)), 0 <= t < 1 (Fraction)."""
    if t == 0:
        return Fraction(0), Fraction(0)
    s = Fraction(0)
    term = t
    t2 = t * t
    for j in range(terms):
        s += term / (2 * j + 1)
        term *= t2
    tail = (term / (2 * terms + 1)) / (1 - t2)
    return 2 * s, 2 * (s + tail)


LN2 = _two_atanh(Fraction(1, 3))


def ln_interval(x):
    """Rigorous Fraction interval for ln(x), x > 0 rational."""
    assert x > 0
    if x == 1:
        return Fraction(0), Fraction(0)
    k = 0
    m = x
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    lm = _two_atanh((m - 1) / (m + 1))
    if k >= 0:
        return k * LN2[0] + lm[0], k * LN2[1] + lm[1]
    return k * LN2[1] + lm[0], k * LN2[0] + lm[1]


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


# ------------------------------------------------------------- utilities
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
A_, C_, G_, T_ = 0, 1, 2, 3
COMP = {A_: T_, C_: G_, G_: C_, T_: A_}


def letter_at(p, L, d):
    p %= L
    if p == 0:
        return T_
    if p == d:
        return C_
    if p == d + 1:
        return G_
    return A_


def word(L, d):
    return tuple(letter_at(p, L, d) for p in range(L))


def rc(w):
    return tuple(COMP[c] for c in reversed(w))


def circ_pair(w, lag, a=T_, c=C_):
    L = len(w)
    return sum(1 for i in range(L) if w[i] == a and w[(i + lag) % L] == c)


def mean_val(dist):
    npos = dist["npos"]
    return sum(Fraction(c) * p for c, p in dist["law"].items()) / npos


def var_val(dist):
    npos = dist["npos"]
    law = dist["law"]
    m = sum(Fraction(c) * p for c, p in law.items())
    m2 = sum(Fraction(c * c) * p for c, p in law.items())
    return (m2 - m * m) / npos ** 2


# ------------------------------------------------------------------- [A]
def block_A():
    for L in range(8, 61):
        Dmax = L // 4
        Dp = L // 4 + 1
        wR = word(L, Dp)
        cntR = tuple(wR.count(x) for x in range(4))
        check(cntR == (L - 3, 1, 1, 1), "multiplicities H_D' L=%d" % L)
        for D in range(1, Dmax + 1):
            check(Dp > D, "D'>D L=%d D=%d" % (L, D))
        for d in range(1, Dmax + 1):
            wd = word(L, d)
            check(tuple(wd.count(x) for x in range(4)) == cntR,
                  "multiplicities agree L=%d d=%d" % (L, d))
            check(wd.count(T_) == 1 and wd.count(C_) == 1,
                  "unique T,C L=%d d=%d" % (L, d))
            for e in range(1, Dmax + 1):
                if e == d:
                    check(circ_pair(wd, e) == 1 and circ_pair(wR, e) == 0,
                          "diagonal pair L=%d d=%d" % (L, d))
                else:
                    check(circ_pair(wd, e) == 0 and circ_pair(wR, e) == 0,
                          "off-diagonal pair L=%d d=%d e=%d" % (L, d, e))


# ------------------------------------------------------------- DP and laws
def bases(S):
    L = len(S)
    out = []
    for W in (S, rc(S)):
        for r in range(L):
            out.append(W[r:] + W[:r])
    return out


def law_dp(S, e):
    """Law of #{i<L-e: Y_i=T, Y_{i+e}=C} by DP over positions."""
    L = len(S)
    total = {}
    for base in bases(S):
        dp = {((), 0): 1}
        for pos in range(L):
            ndp = {}
            bp = base[pos]
            for (hist, cnt), wt in dp.items():
                for x in range(4):
                    w2 = wt * (57 if x == bp else 1)
                    add = 1 if (len(hist) == e and hist[0] == T_
                                and x == C_) else 0
                    nhist = (hist + (x,))[-e:]
                    key = (nhist, cnt + add)
                    ndp[key] = ndp.get(key, 0) + w2
            dp = ndp
        assert sum(dp.values()) == 60 ** L
        for (_h, cnt), wt in dp.items():
            total[cnt] = total.get(cnt, 0) + wt
    den = 2 * L * 60 ** L
    return {c: Fraction(w, den) for c, w in sorted(total.items()) if w}


def law_brute(S, e):
    """Same law by enumerating all 4^L reads (2-bit fields, XOR trick)."""
    L = len(S)
    codes = []
    for base in bases(S):
        code = 0
        for i, dig in enumerate(base):
            code |= dig << (2 * (L - 1 - i))
        codes.append(code)
    mask_even = 0
    for i in range(L):
        mask_even |= 1 << (2 * i)
    paircnt = [0] * (4 ** L)
    for code in range(4 ** L):
        digits = []
        v = code
        for _ in range(L):
            digits.append(v % 4)
            v //= 4
        digits.reverse()
        paircnt[code] = sum(1 for i in range(L - e)
                            if digits[i] == T_ and digits[i + e] == C_)
    total = {}
    for code in range(4 ** L):
        wt = 0
        for bc in codes:
            x = code ^ bc
            t = x | (x >> 1)
            matches = bin((~t) & mask_even).count("1")
            wt += 57 ** matches
        c = paircnt[code]
        total[c] = total.get(c, 0) + wt
    den = 2 * L * 60 ** L
    assert sum(total.values()) == den
    return {c: Fraction(w, den) for c, w in sorted(total.items()) if w}


def law_entry(S, e):
    return {"law": law_dp(S, e), "npos": len(S) - e}


def imean_fixed(W, lag):
    L = len(W)
    mT, mC = W.count(T_), W.count(C_)
    nd = circ_pair(W, lag)
    return (ALPHA * ALPHA * L + ALPHA * BETA * (mT + mC)
            + BETA * BETA * nd) / L


def cond_means(S, e):
    """E[Z|R] over all rotations/orientations, plus the direct formula."""
    L = len(S)
    vals = []
    for base in bases(S):
        sT = sum(1 for i in range(L - e) if base[i] == T_)
        sC = sum(1 for i in range(L - e) if base[i + e] == C_)
        al = sum(1 for i in range(L - e)
                 if base[i] == T_ and base[i + e] == C_)
        formula = (ALPHA * ALPHA
                   + ALPHA * BETA * Fraction(sT + sC, L - e)
                   + BETA * BETA * Fraction(al, L - e))
        direct = Fraction(0)
        for i in range(L - e):
            p1 = (Fraction(19, 20) if base[i] == T_ else Fraction(1, 60))
            p2 = (Fraction(19, 20) if base[i + e] == C_
                  else Fraction(1, 60))
            direct += p1 * p2
        direct /= (L - e)
        check(formula == direct, "cond-mean formula e=%d" % e)
        vals.append((formula, al))
    return vals


# ------------------------------------------------------------------- [B]
def block_B():
    L = 8
    Dp = L // 4 + 1
    wR = word(L, Dp)
    entries = {}
    for e in (1, 2):
        for d in (1, 2, 3):
            S = word(L, d)
            ent = law_entry(S, e)
            entries[(e, d)] = ent
            pred = (imean_fixed(S, e) + imean_fixed(rc(S), e)) / 2
            check(mean_val(ent) == pred,
                  "mean law e=%d d=%d" % (e, d))
            # author's Section-3 proof-bound formula, both truths
            pb = (L * (ALPHA * ALPHA + ALPHA * BETA / 2
                       + BETA * BETA / L) / (L - e) ** 2
                  + (ALPHA * BETA / (L - e)) ** 2)
            check(var_val(ent) <= pb, "var<=author-bound e=%d d=%d" % (e, d))
    for d in (1, 2):
        gap = mean_val(entries[(d, d)]) - mean_val(entries[(d, 3)])
        check(gap == Fraction(98, 225 * L), "mean gap exact d=%d" % d)
    # brute-force cross-checks of the DP laws
    for (d, e) in ((1, 2), (3, 1), (2, 2)):
        S = word(L, d)
        check(law_brute(S, e) == entries[(e, d)]["law"],
              "DP=brute d=%d e=%d" % (d, e))
    # conditional-mean structure: alignment term is NOT constant in R
    for (d, e) in ((1, 2), (3, 1), (2, 1)):
        vals = cond_means(word(L, d), e)
        aligns = {al for (_v, al) in vals}
        check(len(aligns) > 1, "alignment nonconstant d=%d e=%d" % (d, e))
        mu = sum(v for (v, _a) in vals) / len(vals)
        varE = sum((v - mu) ** 2 for (v, _a) in vals) / len(vals)
        check(varE > (ALPHA * BETA / (L - e)) ** 2,
              "Var(E[Z|R]) exceeds alpha-beta bound d=%d e=%d" % (d, e))
    # repaired variance bound, exact arithmetic
    Q = 2 * ALPHA * BETA + BETA * BETA
    check(Q == Fraction(203, 225), "Q = 203/225")
    c1 = Fraction(4, 3) * ALPHA * ALPHA
    c2 = 16 * Q / 9 + 4 * Q * Q / 9
    check(c1 + c2 / 20000 <= Fraction(1, 60),
          "repaired Var<=1/(60L) coefficient at L=20000")
    check(ALPHA * ALPHA + Q / 15000 <= Fraction(1, 123),
          "sup E[Z|R] <= 1/123 at L>=20000, d<=L/4")
    check((Fraction(20000, 123) / 10000 ** 2) > Fraction(1, 69 * 20000),
          "author 1/(69L) step fails at d=L/2")


def kl_interval(p, q):
    lo = Fraction(0)
    hi = Fraction(0)
    for k in set(p) | set(q):
        x, y = p.get(k, Fraction(0)), q.get(k, Fraction(0))
        if x == 0:
            continue
        assert y > 0
        a, b = ln_interval(x / y)
        lo += x * a
        hi += x * b
    return lo, hi


# ------------------------------------------------------------------- [C]
def block_C(entries):
    L = 8

    def law(e, d):
        return entries[(e, d)]["law"]

    check(law(2, 1) != law(2, 3), "L=8 e=2 laws differ H1 vs H3")
    check(law(2, 1)[0] == Fraction(857226191317, 1343692800000),
          "quoted Pr[count=0] under H1")
    check(law(2, 3)[0] == Fraction(107719008843041, 167961600000000),
          "quoted Pr[count=0] under H3")
    kl21 = kl_interval(law(2, 3), law(2, 1))
    kl12 = kl_interval(law(1, 3), law(1, 2))
    check(abs(Fraction(kl21[0] + kl21[1], 2)
              - Fraction("0.0005217200823573564")) < Fraction(1, 10 ** 12),
          "quoted KL(H3||H1) at e=2")
    check(abs(Fraction(kl12[0] + kl12[1], 2)
              - Fraction("0.0000003649648548965")) < Fraction(1, 10 ** 15),
          "quoted KL(H3||H2) at e=1")
    print("INFO KL(H3||H1)@e=2 = %.17g" % float((kl21[0] + kl21[1]) / 2))
    print("INFO KL(H3||H2)@e=1 = %.17g" % float((kl12[0] + kl12[1]) / 2))
    diag = {}
    for e in (1, 2):
        diag[e] = kl_interval(law(e, 3), law(e, e))
        check(diag[e][0] >= Fraction(739, 1200 * L),
              "diag KL lower bound (finite) e=%d" % e)
        print("INFO diag KL e=%d = %.17g (KL*L=%.6g)"
              % (e, float((diag[e][0] + diag[e][1]) / 2),
                 float((diag[e][0] + diag[e][1]) / 2) * L))
    threshold = Fraction(23, 10000)
    for e in (1, 2):
        # reading 1: sum over d<D, d!=e with D=2  (d=1 only)
        num1 = Fraction(0)
        nhi1 = Fraction(0)
        for d in (1,):
            if d == e:
                continue
            iv = kl_interval(law(e, 3), law(e, d))
            nhi1 += iv[1]
        check(nhi1 / diag[e][0] <= threshold,
              "Info-Off ratio (d<D) <=0.0023 e=%d" % e)
        # reading 2: sum over d<=D, d!=e (includes d=2 when e=1)
        nhi2 = Fraction(0)
        for d in (1, 2):
            if d == e:
                continue
            iv = kl_interval(law(e, 3), law(e, d))
            nhi2 += iv[1]
        check(nhi2 / diag[e][0] <= threshold,
              "Info-Off ratio (d<=D) <=0.0023 e=%d" % e)
        print("INFO ratio e=%d (d<D)=%.6g (d<=D)=%.6g"
              % (e, float(nhi1 / diag[e][0]), float(nhi2 / diag[e][0])))
    mx = Fraction(0)
    for e in (1, 2):
        for d in (1, 2):
            iv = kl_interval(law(e, 3), law(e, d))
            mx = max(mx, iv[1] * L)
    check(mx < 100, "finite L=8 max KL*L bounded (evidence only)")
    print("INFO max_{e,d} KL*L at L=8 = %.6g" % float(mx))


# ------------------------------------------------------------------- [D]
def block_D():
    check(Fraction(3, 2) * Fraction(98, 225)
          - Fraction(9, 4) * Fraction(1, 60) == Fraction(739, 1200),
          "KL coefficient 739/1200")
    check(LN2[0] >= Fraction(693, 1000) and LN2[1] <= Fraction(694, 1000),
          "ln2 in [0.693,0.694]")
    # Le Cam step (u-1) ln 2 for u = 3..64, rigorous intervals
    for u in range(3, 65):
        delta = Fraction(1, 2 ** u)
        lo, _hi = ln_interval((1 - delta) / delta)
        check((1 - 2 * delta) * lo >= (u - 1) * LN2[1],
              "Le Cam >= (u-1)ln2, u=%d" % u)
    # analytic step: ln2 >= 2^-u (2u ln2 + 8/7); base u=3 + monotonicity
    base = Fraction(1, 8) * (6 * LN2[1] + Fraction(8, 7))
    check(base <= LN2[0], "Le Cam analytic base case u=3")
    for u in range(3, 2000):
        lhs = 2 * (u + 1) * Fraction(693, 1000) + Fraction(8, 7)
        rhs = 2 * (2 * u * Fraction(693, 1000) + Fraction(8, 7))
        check(lhs < rhs, "Le Cam monotonicity u=%d" % u)
    # original corollary arithmetic GIVEN its (invalid) sum bound
    check(Fraction(693, 1000) * 1200 / 739 >= Fraction(112, 100),
          "1.12 coefficient")
    check(Fraction(15000 * 1250, 7) * 2 <= 5400000,
          "original 5.4e6 arithmetic given premise")
    check(Fraction(112, 100) * 27000 > 30000,
          "original 2.7e4 arithmetic given premise")
    # the inference direction is invalid in general: numeric pattern
    cL = Fraction(739, 1200 * 20000)
    Aval = Fraction(100)
    Sval = Fraction(1)
    KLd = Fraction(10000)
    check(Aval <= Sval * KLd and KLd >= cL, "toy premises hold")
    check(not (Sval >= Aval / cL), "toy conclusion fails (direction)")
    # repaired constants
    check(Fraction(15000 * 200 * 2 * 1000, 693) <= 8700000,
          "repaired 8.7e6 constant")
    check(Fraction(45000 * 693, 1000) > 30000,
          "repaired 45000 threshold")
    for L in (20000, 20001, 10 ** 6, 10 ** 12):
        _lo, hi = ln_interval(Fraction(L))
        u0 = max(3600, ceil_frac(6 * hi))
        check(hi <= u0 - 2, "lnL+2<=u0 for L=%d" % L)
        check((u0 + hi) / (u0 - 1) <= 2, "u0 ratio<=2 for L=%d" % L)


# ------------------------------------------------------------------- [E]
def block_E():
    text = NOTE.read_text()
    gap = GAPMAP.read_text()
    for token in ("Theorem KLB", "SEQ-TC", "Lemma SD", "Lemma INFO",
                  "Lemma BANDIT-KL", "(Info-Off)", "conjecture",
                  "not a general lower bound", "O4 stays **OPEN**",
                  "## Ledger", "(Info-Upper)", "8.7*10^6", "45000"):
        check(token in text, "note token %r" % token)
    check("**Conjecture (Info-Off).**" in text, "Info-Off labelled")
    check("Conjecture (Info-Upper)" in text, "Info-Upper labelled")
    check("conditional on (Info-Off) and (Info-Upper)" in text,
          "corollary conditional on both conjectures")
    for token in ("x10-o4-seq-506.md", "Theorem KLB", "AUDIT-STATUS",
                  "O4 stays **OPEN**"):
        check(token in gap, "gap token %r" % token)


def main():
    block_A()
    # build the L=8 entries once for [B] and [C]
    saved = {}

    def build():
        L = 8
        ent = {}
        for e in (1, 2):
            for d in (1, 2, 3):
                ent[(e, d)] = law_entry(word(L, d), e)
        return ent

    entries = build()
    saved["entries"] = entries
    # [B] reuses the same laws
    block_B_with(entries)
    block_C(entries)
    block_D()
    block_E()
    if FAILED:
        for msg in FAILED[:20]:
            print("FAIL:", msg)
        print("%d/%d checks failed" % (len(FAILED), CHECKS))
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


def block_B_with(entries):
    L = 8
    for e in (1, 2):
        for d in (1, 2, 3):
            S = word(L, d)
            ent = entries[(e, d)]
            pred = (imean_fixed(S, e) + imean_fixed(rc(S), e)) / 2
            check(mean_val(ent) == pred, "mean law e=%d d=%d" % (e, d))
            pb = (L * (ALPHA * ALPHA + ALPHA * BETA / 2
                       + BETA * BETA / L) / (L - e) ** 2
                  + (ALPHA * BETA / (L - e)) ** 2)
            check(var_val(ent) <= pb, "var<=author-bound e=%d d=%d" % (e, d))
    for d in (1, 2):
        gap = mean_val(entries[(d, d)]) - mean_val(entries[(d, 3)])
        check(gap == Fraction(98, 225 * L), "mean gap exact d=%d" % d)
    for (d, e) in ((1, 2), (3, 1), (2, 2)):
        check(law_brute(word(L, d), e) == entries[(e, d)]["law"],
              "DP=brute d=%d e=%d" % (d, e))
    for (d, e) in ((1, 2), (3, 1), (2, 1)):
        vals = cond_means(word(L, d), e)
        aligns = {al for (_v, al) in vals}
        check(len(aligns) > 1, "alignment nonconstant d=%d e=%d" % (d, e))
        mu = sum(v for (v, _a) in vals) / len(vals)
        varE = sum((v - mu) ** 2 for (v, _a) in vals) / len(vals)
        check(varE > (ALPHA * BETA / (L - e)) ** 2,
              "Var(E[Z|R]) exceeds alpha-beta bound d=%d e=%d" % (d, e))
    Q = 2 * ALPHA * BETA + BETA * BETA
    check(Q == Fraction(203, 225), "Q = 203/225")
    c1 = Fraction(4, 3) * ALPHA * ALPHA
    c2 = 16 * Q / 9 + 4 * Q * Q / 9
    check(c1 + c2 / 20000 <= Fraction(1, 60),
          "repaired Var<=1/(60L) coefficient at L=20000")
    check(ALPHA * ALPHA + Q / 15000 <= Fraction(1, 123),
          "sup E[Z|R] <= 1/123 at L>=20000, d<=L/4")
    check((Fraction(20000, 123) / 10000 ** 2) > Fraction(1, 69 * 20000),
          "author 1/(69L) step fails at d=L/2")


if __name__ == "__main__":
    sys.exit(main())
