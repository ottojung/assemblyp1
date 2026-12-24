#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-fastlr-506.md.

Written from the model and the definitions only; it shares no code with
verify_506_x10_fastlr.py.  Standard library only, exact integer/Fraction
arithmetic (Decimal only for the real-valued threshold formulas).

It checks:
  [A] Lemma 1 against the K-channel definition (19/20, 1/60), the cancellation
      of the L * 60^L factor, the strict sign / tie convention.
  [B] Lemma 2 and the cyclic-convolution orientation.  The formula printed in
      the note with tilde_eta(m)=eta(-m) produces M_{-theta}; the repaired
      formula (reversing chi instead, or looking up -theta) produces M_theta.
      Includes an exact big-integer (Kronecker) convolution check.
  [C] Lemma 3: sum identity, dominance decomposition, exact tail bound.
  [D] Lemmas 4-5, Corollaries 1-2.  Includes an explicit counterexample to
      Lemma 5 as printed in the original note (defect sum indexed by j in D
      instead of j+theta in D), and checks the repaired formula.
  [E] The imported SEP claim: an explicit L=9 SEP pair shows that the SEP
      majority-vote test is NOT within a constant factor of the Bayes error
      sum (the form required by tournament-composition §4.4(a)); also checks
      the threshold formulas d_1, tau_0, tau_* and tau_* <= tau_0.
"""
from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import random
import sys

ALPH = "ACGT"
MATCH = Fraction(19, 20)
DIFF = Fraction(1, 60)

CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def rot(w, s):
    n = len(w)
    s %= n
    return w[s:] + w[:s]


def matches(y, g, t):
    n = len(g)
    return sum(1 for j in range(n) if y[j] == g[(j + t) % n])


def profile_bruteforce(y, g):
    n = len(g)
    return [matches(y, g, t) for t in range(n)]


def S_value(prof):
    return sum(57 ** m for m in prof)


def channel_prob(y, g):
    """P_g(y) from the model: (1/L) sum_theta prod_j K(g_{j+theta}, y_j)."""
    n = len(g)
    total = Fraction(0)
    for t in range(n):
        term = Fraction(1)
        for j in range(n):
            term *= MATCH if g[(j + t) % n] == y[j] else DIFF
        total += term
    return total / n


def min_period(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


def cyc_conv(a, b):
    """Schoolbook cyclic convolution out[t] = sum_j a[j] b[(t-j) mod L]."""
    n = len(a)
    out = [0] * n
    for j in range(n):
        if a[j]:
            for k in range(n):
                if b[k]:
                    out[(j + k) % n] += a[j] * b[k]
    return out


def indicator(w, a):
    return [1 if c == a else 0 for c in w]


def reversed_word_array(arr):
    n = len(arr)
    return [arr[(-i) % n] for i in range(n)]


def bigint_cyclic_conv(a, b):
    """Exact cyclic convolution via one big-integer multiplication."""
    n = len(a)
    bits = max(2, n.bit_length() + 1)
    base = 1 << bits

    def pack(v):
        x = 0
        for i, val in enumerate(v):
            x |= val << (bits * i)
        return x

    lin = pack(a) * pack(b)
    mask = base - 1
    coeff = [(lin >> (bits * i)) & mask for i in range(2 * n - 1)]
    out = [0] * n
    for i, val in enumerate(coeff):
        out[i % n] += val
    return out


def convolution_profile(y, g, reverse_chi):
    """Cyclic-convolution profile.  reverse_chi=True is the repaired formula."""
    n = len(g)
    out = [0] * n
    for a in ALPH:
        chi = indicator(y, a)
        eta = indicator(g, a)
        if reverse_chi:
            chi = reversed_word_array(chi)
            conv = cyc_conv(chi, eta)
        else:
            eta = reversed_word_array(eta)
            conv = cyc_conv(chi, eta)
        for t in range(n):
            out[t] += conv[t]
    return out


def check_A():
    rng = random.Random(506101)
    n_checks = 0
    # exhaustive L=2,3 over all g,Y against the exact channel probability
    words = {}
    for L in (2, 3):
        words[L] = ["".join(p) for p in _product(L)]
        for g in words[L]:
            for y in words[L]:
                p = channel_prob(y, g)
                prof = profile_bruteforce(y, g)
                S = S_value(prof)
                ck(S > 0, "S not positive")
                ck(p == Fraction(S, L * 60 ** L),
                   "Lemma 1 formula mismatch at L=%d" % L)
                n_checks += 2
    # sampled L=4,5
    for L in (4, 5):
        for _ in range(40):
            g = "".join(rng.choice(ALPH) for _ in range(L))
            y = "".join(rng.choice(ALPH) for _ in range(L))
            p = channel_prob(y, g)
            S = S_value(profile_bruteforce(y, g))
            ck(p == Fraction(S, L * 60 ** L), "Lemma 1 sampled mismatch")
            n_checks += 1
    # sign reduction and tie convention
    def sign_frac(a, b):
        return (a > b) - (a < b)

    def sign_prod(reads, g, gp):
        pg = 1
        pq = 1
        for y in reads:
            pg *= S_value(profile_bruteforce(y, g))
            pq *= S_value(profile_bruteforce(y, gp))
        return (pg > pq) - (pg < pq)

    for _ in range(30):
        L = rng.randint(2, 4)
        g = "".join(rng.choice(ALPH) for _ in range(L))
        gp = "".join(rng.choice(ALPH) for _ in range(L))
        reads = ["".join(rng.choice(ALPH) for _ in range(L)) for _ in range(rng.randint(1, 4))]
        rg = Fraction(1)
        rq = Fraction(1)
        for y in reads:
            rg *= channel_prob(y, g)
            rq *= channel_prob(y, gp)
        ck(sign_frac(rg, rq) == sign_prod(reads, g, gp), "sign reduction mismatch")
        n_checks += 1
    # explicit tie: non-rotation pair with equal read law on uniform Y
    g, gp, y = "AACC", "ACAC", "AAAA"
    ck(min(rot(g, s) for s in range(len(g))) is not None, "sanity")
    ck(all(rot(g, s) != gp for s in range(len(g))), "tie pair must be non-rotation")
    ck(channel_prob(y, g) == channel_prob(y, gp), "tie pair should tie")
    ck(sign_frac(channel_prob(y, g), channel_prob(y, gp)) == 0, "tie sign must be 0")
    ck(sign_prod([y], g, gp) == 0, "tie product sign must be 0")
    n_checks += 4
    return n_checks


def _product(L):
    import itertools
    return itertools.product(ALPH, repeat=L)


def check_B():
    rng = random.Random(506102)
    n_checks = 0
    for L in (2, 3):
        for g in ("".join(p) for p in _product(L)):
            for y in ("".join(p) for p in _product(L)):
                direct = profile_bruteforce(y, g)
                # original printed formula: (chi * tilde_eta)(theta) = M_{-theta}
                stated = convolution_profile(y, g, reverse_chi=False)
                ck(stated == [direct[(-t) % L] for t in range(L)],
                   "stated convolution must equal reversed profile")
                # repaired formula: (rev chi * eta)(theta) = M_theta
                repaired = convolution_profile(y, g, reverse_chi=True)
                ck(repaired == direct, "repaired convolution mismatch")
                ck(S_value(repaired) == S_value(direct), "S mismatch")
                n_checks += 3
    # explicit counterexample to the printed direction
    y, g = "AACC", "ACCA"
    d = profile_bruteforce(y, g)
    stated = convolution_profile(y, g, reverse_chi=False)
    ck(d[1] == 0 and d[3] == 4, "counterexample profile")
    ck(stated[1] == 4 and stated[3] == 0, "printed formula gives M_{-theta}")
    ck(convolution_profile(y, g, reverse_chi=True)[1] == 0, "repaired gives M_theta")
    n_checks += 3
    # sampled direct vs schoolbook convolution
    for L in (4, 5, 6, 7):
        for _ in range(25):
            y = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            ck(profile_bruteforce(y, g) == convolution_profile(y, g, True),
               "sampled convolution mismatch")
            n_checks += 1
    # exact big-integer convolution for moderate L
    for L in (8, 12, 16, 24, 32, 48):
        for _ in range(4):
            y = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            direct = profile_bruteforce(y, g)
            out = [0] * L
            for a in ALPH:
                chi = reversed_word_array(indicator(y, a))
                eta = indicator(g, a)
                conv = bigint_cyclic_conv(chi, eta)
                for t in range(L):
                    out[t] += conv[t]
            ck(out == direct, "big-integer convolution mismatch")
            n_checks += 1
    # sign of Lambda from convolution profiles
    for _ in range(15):
        L = rng.randint(4, 8)
        g = "".join(rng.choice(ALPH) for _ in range(L))
        gp = "".join(rng.choice(ALPH) for _ in range(L))
        reads = ["".join(rng.choice(ALPH) for _ in range(L)) for _ in range(3)]
        pg = 1
        pq = 1
        for y in reads:
            pg *= S_value(convolution_profile(y, g, True))
            pq *= S_value(convolution_profile(y, gp, True))
        dg = 1
        dq = 1
        for y in reads:
            dg *= S_value(profile_bruteforce(y, g))
            dq *= S_value(profile_bruteforce(y, gp))
        ck((pg > pq) - (pg < pq) == (dg > dq) - (dg < dq), "sign mismatch")
        n_checks += 1
    return n_checks


def check_C():
    rng = random.Random(506103)
    n_checks = 0
    cases = []
    for L in (2, 3):
        for y in ("".join(p) for p in _product(L)):
            for g in ("".join(p) for p in _product(L)):
                cases.append((y, g))
    for _ in range(120):
        L = rng.randint(4, 8)
        y = "".join(rng.choice(ALPH) for _ in range(L))
        g = "".join(rng.choice(ALPH) for _ in range(L))
        cases.append((y, g))
    for y, g in cases:
        prof = profile_bruteforce(y, g)
        L = len(g)
        lhs = sum(prof)
        rhs = sum(y.count(a) * g.count(a) for a in ALPH)
        ck(lhs == rhs, "sum identity")
        Mstar = max(prof)
        S = S_value(prof)
        ck(57 ** Mstar <= S <= L * 57 ** Mstar, "dominance bounds")
        # tail: sum_{m < Mstar - K} 57^m <= L * 57^{Mstar-K-1}
        for K in range(0, L):
            cutoff = Mstar - K - 1
            tail = sum(57 ** m for m in prof if m <= cutoff)
            if cutoff >= 0:
                ck(tail <= L * 57 ** cutoff, "tail bound")
            else:
                ck(tail == 0, "tail must vanish")
            n_checks += 1
    return n_checks


def background_table(y, p, q):
    L = len(y)
    c = [[0] * 4 for _ in range(q)]
    idx = {a: i for i, a in enumerate(ALPH)}
    for j in range(L):
        c[j % q][idx[y[j]]] += 1
    B = []
    for t in range(q):
        B.append(sum(c[r][idx[p[(r + t) % q]]] for r in range(q)))
    return B, c


def delta_corrected(y, g, p, theta):
    L = len(g)
    total = 0
    for i in range(L):
        if g[i] != p[i]:
            j = (i - theta) % L
            total += (1 if y[j] == g[i] else 0) - (1 if y[j] == p[i] else 0)
    return total


def delta_printed_original(y, g, p, theta):
    """The formula printed in the audited note before R-FLR-4."""
    L = len(g)
    total = 0
    for j in range(L):
        if g[j] != p[j]:
            total += (1 if y[j] == g[(j + theta) % L] else 0) - (
                1 if y[j] == p[(j + theta) % L] else 0)
    return total


def check_D():
    rng = random.Random(506104)
    n_checks = 0
    # explicit counterexample to Lemma 5 as originally printed
    p, g, y, theta = "AAAA", "CAAA", "AAAA", 1
    ck(matches(y, g, theta) == 3 and matches(y, p, theta) == 4,
       "counterexample match counts")
    ck(delta_printed_original(y, g, p, theta) == 0,
       "printed Delta is 0 on the counterexample")
    ck(matches(y, g, theta) != matches(y, p, theta) + delta_printed_original(y, g, p, theta),
       "printed Lemma 5 fails on the counterexample")
    ck(delta_corrected(y, g, p, theta) == -1, "corrected Delta is -1")
    ck(matches(y, g, theta) == matches(y, p, theta) + delta_corrected(y, g, p, theta),
       "corrected Lemma 5 holds on the counterexample")
    n_checks += 5
    # residue-index counterexample: q=L, r=L-1, t=1 leaves r+t == L
    L = 4
    p = "ACGT"
    ck(min_period(p) == 4, "p has exact period 4")
    B, _ = background_table("TTTT", p, 4)
    for t in range(1, 4):
        ck(matches("TTTT", p, t) == B[t % 4], "background mod-q indexing")
        n_checks += 1
    # exhaustive small p, sampled g and Y
    for L in (2, 3):
        allw = ["".join(p) for p in _product(L)]
        ys = allw[: min(len(allw), 10)]
        gs = allw[: min(len(allw), 10)]
        for p in allw:
            q = min_period(p)
            ck(len(p) % q == 0, "min period divides L")
            for y in ys:
                B, _ = background_table(y, p, q)
                for theta in range(L):
                    ck(matches(y, p, theta) == B[theta % q],
                       "Lemma 4 background identity")
                    n_checks += 1
                for g in gs:
                    dgp = sum(1 for i in range(L) if g[i] != p[i])
                    for theta in range(L):
                        delta = delta_corrected(y, g, p, theta)
                        ck(abs(delta) <= dgp, "defect bound")
                        ck(matches(y, g, theta) == matches(y, p, theta) + delta,
                           "Lemma 5 corrected identity")
                        n_checks += 2
                    ck(S_value([matches(y, g, t) for t in range(L)]) ==
                       S_value([B[t % q] + delta_corrected(y, g, p, t) for t in range(L)]),
                       "Corollary 1 evaluation")
                    n_checks += 1
    # sampled larger L with q | L, including q=L and g close to p
    for L in (4, 6, 8, 9, 10, 12):
        for q in (1, 2, 3, 4, 6):
            if L % q:
                continue
            block = "".join(rng.choice(ALPH) for _ in range(q))
            p = (block * (L // q))[:L]
            # p has period dividing q; use the actual minimal period
            qp = min_period(p)
            if qp != q and rng.random() < 0.5:
                continue
            q = qp
            g = list(p)
            d = rng.randint(0, min(4, L))
            for pos in rng.sample(range(L), d):
                g[pos] = rng.choice([a for a in ALPH if a != g[pos]])
            g = "".join(g)
            gp = list(p)
            d2 = rng.randint(0, min(4, L))
            for pos in rng.sample(range(L), d2):
                gp[pos] = rng.choice([a for a in ALPH if a != gp[pos]])
            gp = "".join(gp)
            for _ in range(6):
                y = "".join(rng.choice(ALPH) for _ in range(L))
                B, _ = background_table(y, p, q)
                prof_g = [matches(y, g, t) for t in range(L)]
                prof_gp = [matches(y, gp, t) for t in range(L)]
                for theta in range(L):
                    ck(matches(y, p, theta) == B[theta % q], "background sampled")
                    dg = delta_corrected(y, g, p, theta)
                    dp = delta_corrected(y, gp, p, theta)
                    ck(prof_g[theta] == B[theta % q] + dg, "Lemma 5 sampled")
                    ck(prof_g[theta] - prof_gp[theta] == dg - dp,
                       "Corollary 2 cancellation")
                    n_checks += 3
                ck(S_value(prof_g) == S_value([B[t % q] + delta_corrected(y, g, p, t)
                                               for t in range(L)]), "Cor 1 sampled")
                n_checks += 1
    return n_checks


def dec_ln(x):
    getcontext().prec = 60
    return Decimal(x).ln()


def d1_formula(L):
    getcontext().prec = 60
    val = Decimal(L) * dec_ln(4 * L + 4) / Decimal("0.4355")
    # ceil of sqrt(val): integer sqrt with exact rational check
    root = val.sqrt()
    n = int(root)
    while Decimal(n) < root:
        n += 1
    return n


def tau0_formula(L):
    getcontext().prec = 60
    return d1_formula(L) + int((dec_ln(8 * L) / Decimal("1.255")).to_integral_value(rounding="ROUND_CEILING"))


def tau_star_formula(L):
    getcontext().prec = 60
    num = dec_ln(Decimal("2.5") * L) + dec_ln(Decimal("8.7") * L)
    return int((num / Decimal("1.255")).to_integral_value(rounding="ROUND_CEILING"))


def enumerate_pair(y_size_L, g, gp):
    """Exact enumeration over all 4^L reads of sum min(S_g,S_gp) and vote errors."""
    L = y_size_L
    idx = {a: i for i, a in enumerate(ALPH)}
    # match increment tables: tab[t][j][letter] = 1 if target letter == letter
    gt = [[idx[g[(j + t) % L]] for j in range(L)] for t in range(L)]
    gpt = [[idx[gp[(j + t) % L]] for j in range(L)] for t in range(L)]
    pow57 = [57 ** m for m in range(L + 1)]
    y = [0] * L
    mg = [sum(1 for j in range(L) if gt[t][j] == 0) for t in range(L)]
    mgp = [sum(1 for j in range(L) if gpt[t][j] == 0) for t in range(L)]
    total_min = 0
    err_g = 0
    err_gp = 0
    for _ in range(4 ** L):
        Sg = 0
        Sgp = 0
        for t in range(L):
            Sg += pow57[mg[t]]
            Sgp += pow57[mgp[t]]
        total_min += Sg if Sg < Sgp else Sgp
        if max(mg) < max(mgp):
            err_g += Sg
        else:
            err_gp += Sgp
        pos = 0
        while pos < L:
            old = y[pos]
            new = (old + 1) % 4
            y[pos] = new
            for t in range(L):
                row_g = gt[t]
                row_gp = gpt[t]
                mg[t] += (1 if row_g[pos] == new else 0) - (1 if row_g[pos] == old else 0)
                mgp[t] += (1 if row_gp[pos] == new else 0) - (1 if row_gp[pos] == old else 0)
            if new != 0:
                break
            pos += 1
    return total_min, err_g, err_gp


def check_E():
    n_checks = 0
    # threshold formulas on a grid and sample values
    for L in list(range(2, 120)) + [1000, 10 ** 6]:
        d1 = d1_formula(L)
        t0 = tau0_formula(L)
        ts = tau_star_formula(L)
        ck(ts <= t0, "tau_* <= tau_0 failed at L=%d" % L)
        n_checks += 1
    ck(d1_formula(9) == 9 and tau0_formula(9) == 13, "L=9 thresholds")
    ck(tau_star_formula(64) == 10 and tau0_formula(64) == 34, "L=64 values")
    ck(tau_star_formula(10 ** 6) == 25 and tau0_formula(10 ** 6) == 5922,
       "L=10^6 values")
    n_checks += 3
    # explicit SEP pair at L=9
    L = 9
    g = "ACACACACA"
    gp = "GGGGGGGGT"
    ck(all(rot(g, s) != g for s in range(1, L)), "g primitive")
    ck(all(rot(gp, s) != gp for s in range(1, L)), "gp primitive")
    d = min(sum(a != b for a, b in zip(gp, rot(g, s))) for s in range(L))
    ck(d == 9, "d(g,gp)=9")
    ck(d >= d1_formula(L), "pair is SEP in distance branch")
    ck(tau_star_formula(L) <= tau0_formula(L), "tau_* <= tau_0 at L=9")
    n_checks += 5
    total_min, err_g, err_gp = enumerate_pair(L, g, gp)
    den = L * 60 ** L
    rho = Fraction(total_min, den)
    pg = Fraction(err_g, den)
    pgp = Fraction(err_gp, den)
    ck(2 * total_min < den, "rho < 1/2")
    ck(0 < err_g < den and 0 < err_gp < den, "0 < vote errors < 1")
    # 2 sqrt(p(1-p)) > rho, exact integer form 4 p (1-p) > rho^2
    ck(4 * err_g * (den - err_g) > total_min ** 2, "vote decay rate vs rho (g)")
    ck(4 * err_gp * (den - err_gp) > total_min ** 2, "vote decay rate vs rho (gp)")
    n_checks += 4
    # explicit failure of the constant-factor-Bayes bound at m = 200 reads
    import math
    m = 200
    k = m // 2 + 1
    binom = math.comb(m, k)
    # lower bound on majority error under g: binom * pg^k * (1-pg)^(m-k)
    lerr = Fraction(binom) * pg ** k * (1 - pg) ** (m - k)
    ratio = lerr / rho ** m
    ck(ratio > 10 ** 10, "majority error / Bayes error at m=200 is large")
    n_checks += 1
    from decimal import localcontext
    with localcontext() as ctx:
        ctx.prec = 30
        ratio_log10 = float((Decimal(ratio.numerator) / Decimal(ratio.denominator)).log10())
    return n_checks, float(rho), float(pg), float(pgp), ratio_log10


def main():
    nA = check_A()
    nB = check_B()
    nC = check_C()
    nD = check_D()
    nE, rho, pg, pgp, ratio = check_E()
    total = nA + nB + nC + nD + nE
    print("OK: %d independent audit checks passed" % total)
    print("  [A] %d  [B] %d  [C] %d  [D] %d  [E] %d" % (nA, nB, nC, nD, nE))
    print("  SEP L=9 pair: rho=%.6e  p_g=%.6e  p_g'=%.6e  log10(ratio(m=200))=%.2f"
          % (rho, pg, pgp, ratio))
    return 0


if __name__ == "__main__":
    sys.exit(main())
