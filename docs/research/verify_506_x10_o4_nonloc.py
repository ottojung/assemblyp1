#!/usr/bin/env python3
"""Exact verifier for x10-o4-nonloc-506.md (#506 milestone 2, leaf O4).

Standard library and fractions.Fraction only. Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
Blocks:
  [A] channel/constant identities and separations
  [B] variance-bound algebra (cross-multiplied integer inequalities)
  [C] Bernstein coefficients and affine exponent comparisons; gate constants
  [D] exact mean laws by enumeration at L = 2000 (S_U and a rival)
  [E] exact variance toys: Var(Z_d) <= 17/L and both components
  [F] literal S_U geometry at L = 2000; classification logic on true means
  [G] note-text and gap-map status checks
"""
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if cond:
        print("[ok] " + msg)
    else:
        raise AssertionError("FAILED: " + msg)


def K(s, a):
    return Fraction(19, 20) if s == a else Fraction(1, 60)


def counts(S):
    m = {a: 0 for a in "ACGT"}
    for ch in S:
        m[ch] += 1
    return m


def Nd(S, a, c, d):
    L = len(S)
    return sum(1 for p in range(L) if S[p] == a and S[(p + d) % L] == c)


def su_word(L, gpos=300):
    S = ["A"] * L
    S[0] = "T"
    S[100] = "C"
    S[gpos] = "G"
    return S


ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)


def main():
    # ------------------------------------------------------------- [A]
    print("== [A] constants and separations ==")
    check(ALPHA + BETA == Fraction(19, 20), "[A] alpha + beta = 19/20")
    tauL_coeff = Fraction(7, 15)
    tauP_coeff = Fraction(98, 225)
    check(BETA / 2 == tauL_coeff, "[A] tau_L = (beta/2)/L coefficient 7/15")
    check(BETA * BETA / 2 == tauP_coeff, "[A] tau_P = (beta^2/2)/L coefficient 98/225")
    for L in (2000, 2001, 4096):
        mu0 = Fraction(1, 3600) + Fraction(7, 225) / L
        mu1 = mu0 + (BETA * BETA) / L
        check(mu1 - mu0 == 2 * tauP_coeff / L,
              "[A] pair separation = 2*tau_P at L=%d" % L)
        check(mu0 == ALPHA * ALPHA + ALPHA * BETA * 2 / L,
              "[A] mu_0^* formula at L=%d" % L)
        spacing = BETA / L
        check(spacing == 2 * tauL_coeff / L,
              "[A] letter spacing = 2*tau_L at L=%d" % L)
    check(4 + 2 * 300 == 604, "[A] test count 4 + 600 = 604")
    check(604 <= 1024, "[A] 604 <= 1024 (union budget)")
    check(2 ** 10 < 2000, "[A] 2^10 < 2000")
    check(10 * Fraction(2, 3) > 2, "[A] 10*(2/3) > 2 (ln L > 2 chain)")

    # ------------------------------------------------------------- [B]
    print("== [B] variance-bound algebra ==")
    for L in (2000, 2001, 2048, 3000, 10000, 1000000):
        check(L - 300 >= 1700, "[B] L-300 >= 1700 at L=%d" % L)
        check(22500 * L <= 16 * (L - 300) ** 2,
              "[B] 22500*L <= 16*(L-300)^2 at L=%d" % L)
        check(16 * 1700 * (L - 300) >= 22500 * L,
              "[B] chain step 16*1700*(L-300) >= 22500*L at L=%d" % L)
        for d in (1, 150, 300):
            check(4 * d <= L and 3 * L <= 4 * (L - d),
                  "[B] 4d <= L <=> 3L <= 4(L-d) at L=%d d=%d" % (L, d))
    check(4700 * 2000 >= 8160000 and 4700 > 0,
          "[B] linear chain 4700*L >= 8160000 (value at 2000, positive slope)")

    # ------------------------------------------------------------- [C]
    print("== [C] Bernstein coefficients and gate ==")
    cL = Fraction(7, 15)
    coeffL = cL * cL / (2 * (Fraction(1, 4) + cL / 3))
    check(coeffL == Fraction(98, 365), "[C] letter coefficient = 98/365")
    cP = Fraction(98, 225)
    coeffP = cP * cP / (2 * (17 + cP / 3))
    check(coeffP == Fraction(4802, 867975), "[C] pair coefficient = 4802/867975")
    Kgate = 1000
    # need E >= (u+11)*ln2; suffices E >= (7/10)(u+11) since ln2 < 7/10.
    for name, coeff in (("letter", coeffL), ("pair", coeffP)):
        check(Kgate * coeff * 5 >= Fraction(7, 10) * 14,
              "[C] %s exponent at u=3 exceeds (7/10)*14" % name)
        check(Kgate * coeff > Fraction(7, 10),
              "[C] %s exponent slope exceeds 7/10" % name)
    check(10 ** 11 * Fraction(1, 10 ** 8) == 1000,
          "[C] 10^11 * 10^-8 = 1000 (gate comparison)")

    # ------------------------------------------------------------- [D]
    print("== [D] exact mean laws at L = 2000 ==")
    L = 2000
    for name, S in (("S_U", su_word(L, 300)), ("rival G at 500", su_word(L, 500))):
        m = counts(S)
        for a in "ACGT":
            direct = sum(K(S[p], a) for p in range(L)) / L
            formula = ALPHA + BETA * m[a] / L
            check(direct == formula,
                  "[D] %s letter mean %s" % (name, a))
        for (a, c) in (("T", "C"), ("C", "G"), ("T", "G")):
            for d in (100, 200, 300):
                direct = sum(K(S[p], a) * K(S[(p + d) % L], c)
                             for p in range(L)) / L
                formula = (ALPHA * ALPHA * L
                           + ALPHA * BETA * (m[a] + m[c])
                           + BETA * BETA * Nd(S, a, c, d)) / L
                check(direct == formula,
                      "[D] %s pair mean (%s,%s) d=%d" % (name, a, c, d))
    S1, S2 = su_word(L, 300), su_word(L, 500)
    check(Nd(S1, "C", "G", 200) == 1 and Nd(S2, "C", "G", 200) == 0,
          "[D] N_200(C,G): 1 under S_U, 0 under rival")
    sep = (BETA * BETA) / L
    check(sep == 2 * tauP_coeff / L, "[D] rival separation = beta^2/L")

    # ------------------------------------------------------------- [E]
    print("== [E] exact variance toys ==")

    def var_exact(S, a, c, d):
        n = len(S)
        means, evars = [], []
        for x in range(n):
            W = [S[(x + i) % n] for i in range(n)]
            ps = [K(W[i], a) * K(W[i + d], c) for i in range(n - d)]
            means.append(sum(ps) / (n - d))
            varsum = Fraction(0)
            for i in range(n - d):
                varsum += ps[i] * (1 - ps[i])
                for j in range(n - d):
                    if i == j:
                        continue
                    req = {}
                    conflict = False
                    for (pos, letter) in ((i, a), (i + d, c),
                                          (j, a), (j + d, c)):
                        if pos in req and req[pos] != letter:
                            conflict = True
                            break
                        req[pos] = letter
                    if conflict:
                        pij = Fraction(0)
                    elif len(req) == 4:
                        continue  # disjoint: covariance 0
                    else:
                        pij = Fraction(1)
                        for pos, letter in req.items():
                            pij *= K(W[pos], letter)
                    varsum += pij - ps[i] * ps[j]
            evars.append(varsum / (n - d) ** 2)
        mean = sum(means) / n
        evar = sum(evars) / n
        varx = sum(v * v for v in means) / n - mean * mean
        return mean, evar, varx, evar + varx

    def toy_word(Lt, positions):
        S = ["A"] * Lt
        for pos, ch in positions:
            S[pos] = ch
        return S

    toys = [
        ("spread", toy_word(30, [(0, "T"), (3, "C"), (7, "G")])),
        ("clustered", toy_word(30, [(0, "T"), (1, "C"), (2, "G")])),
    ]
    for name, S in toys:
        Lt = len(S)
        m = counts(S)
        for (a, c) in (("T", "C"), ("C", "G")):
            for d in (1, 2, 3, 5):
                mean, evar, varx, total = var_exact(S, a, c, d)
                formula = (ALPHA * ALPHA * Lt
                           + ALPHA * BETA * (m[a] + m[c])
                           + BETA * BETA * Nd(S, a, c, d)) / Lt
                check(mean == formula,
                      "[E] %s (%s,%s) d=%d mean matches Lemma 2.1" % (name, a, c, d))
                check(evar <= Fraction(3, 4 * (Lt - d)),
                      "[E] %s (%s,%s) d=%d E[Var|x] <= 3/(4(L-d))" % (name, a, c, d))
                check(varx <= Fraction(1, 4) * Fraction(d, Lt - d) ** 2,
                      "[E] %s (%s,%s) d=%d Var_x(mean) <= (1/4)(d/(L-d))^2" % (name, a, c, d))
                check(total <= Fraction(17, Lt),
                      "[E] %s (%s,%s) d=%d Var <= 17/L" % (name, a, c, d))

    # ------------------------------------------------------------- [F]
    print("== [F] literal geometry and classification logic ==")
    S = su_word(2000, 300)
    m = counts(S)
    check(m == {"A": 1997, "C": 1, "G": 1, "T": 1}, "[F] S_U counts at L=2000")
    check(Nd(S, "T", "C", 100) == 1, "[F] g(T->C) = 100")
    check(Nd(S, "C", "G", 200) == 1, "[F] g(C->G) = 200")
    check(Nd(S, "G", "T", 1700) == 1, "[F] third gap = 1700")

    # Scaled analogue: Dmax = 6, L = 20. Classification from true means.
    Lt, Dmax = 20, 6
    mu0 = ALPHA * ALPHA + ALPHA * BETA * 2 / Lt
    tau = (BETA * BETA / 2) / Lt
    mid = mu0 + tau

    def mean_pair(m1, m2, nd):
        return (ALPHA * ALPHA * Lt + ALPHA * BETA * (m1 + m2)
                + BETA * BETA * nd) / Lt

    def present_set(word, a, c):
        out = []
        for d in range(1, Dmax + 1):
            mu = mean_pair(1, 1, Nd(word, a, c, d))
            if mu > mid:
                out.append(d)
        return out

    for alpha_g in range(1, Dmax + 1):
        for gamma_g in range(1, Dmax + 1):
            w = ["A"] * Lt
            w[0] = "T"
            w[alpha_g] = "C"
            w[alpha_g + gamma_g] = "G"
            check(present_set(w, "T", "C") == [alpha_g],
                  "[F] classify T->C gap %d" % alpha_g)
            check(present_set(w, "C", "G") == [gamma_g],
                  "[F] classify C->G gap %d (alpha=%d)" % (gamma_g, alpha_g))
    # Gap beyond the scanned bound: no present lag.
    w = ["A"] * Lt
    w[0] = "T"; w[7] = "C"; w[12] = "G"   # T->C gap 7 > 6
    check(present_set(w, "T", "C") == [], "[F] gap 7 > Dmax gives empty present set")
    check(present_set(w, "C", "G") == [5], "[F] C->G gap 5 still classified")

    # ------------------------------------------------------------- [G]
    print("== [G] note-text and gap-map checks ==")
    note = (HERE / "x10-o4-nonloc-506.md").read_text()
    for token in ("PAIR300", "604", "1000 L (u+2)", "10^11", "H_300",
                  "1210 nL", "O4 stays **OPEN**", "## Ledger"):
        check(token in note, "[G] note contains %r" % token)
    gap = (HERE / "m2-gap-map-506.md").read_text()
    check("PAIR300" in gap, "[G] gap map mentions PAIR300")
    check(gap.count("**O4 stays OPEN**") >= 1 or "O4 stays **OPEN**" in gap,
          "[G] gap map keeps O4 OPEN")

    print("all checks passed (%d recorded checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
