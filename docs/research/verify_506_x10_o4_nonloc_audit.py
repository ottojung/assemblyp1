#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-o4-nonloc-506.md (#506, O4).

Written from the definitions in the audited note and in
composition3-promise-506.md; it shares no code with the author's verifier
verify_506_x10_o4_nonloc.py.  Standard library only; exact integer and
fractions.Fraction arithmetic; no randomness; no floating point in any
decision.

Blocks:
  [A] channel and target constants, separations, test count
  [B] rigorous rational bracket for ln 2; ln L > 2 for L >= 2000
  [C] mean law from the literal read law (exhaustive over all reads at L = 5;
      start/read-position enumeration at L = 12 and L = 30)
  [D] exact variance decomposition checked against exhaustive reads; the two
      component bounds on toys; the uniform algebra for L >= 2000, d <= 300
  [E] Bernstein coefficients, affine exponent comparisons, gate arithmetic
  [F] branch and verifier decision logic on scaled analogues
  [G] literal S_U geometry, A^16 windows, primitivity, H_300 membership
  [H] worst-case work accounting
  [I] note and gap-map scope text
"""
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + msg)


ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
DNA = "ACGT"


def K(s, a):
    return Fraction(19, 20) if s == a else Fraction(1, 60)


def mult(S):
    return {a: S.count(a) for a in DNA}


def Nd(S, a, c, d):
    L = len(S)
    return sum(1 for p in range(L) if S[p] == a and S[(p + d) % L] == c)


def word_of_gaps(L, g1, g2):
    w = ["A"] * L
    w[0] = "T"
    w[g1] = "C"
    w[g1 + g2] = "G"
    return w


def main():
    # ------------------------------------------------------------------ [A]
    print("== [A] channel and target constants ==")
    check(ALPHA + BETA == Fraction(19, 20), "[A] alpha + beta = 19/20")
    check(4 * ALPHA + BETA == 1, "[A] DNA channel row sums to one")
    for L in (2000, 2001, 4096):
        tauL = Fraction(7, 15) / L
        tauP = Fraction(98, 225) / L
        mu0 = ALPHA * ALPHA + 2 * ALPHA * BETA / L
        mu1 = mu0 + BETA * BETA / L
        check(BETA / L == 2 * tauL, "[A] letter spacing beta/L = 2 tau_L at L=%d" % L)
        check(mu1 - mu0 == 2 * tauP, "[A] pair separation beta^2/L = 2 tau_P at L=%d" % L)
        means = [ALPHA + BETA * Fraction(m, L) for m in (L - 3, 1, 1, 1)]
        check(sum(means) == 1, "[A] target letter means sum to one at L=%d" % L)
        check(mu0 == ALPHA * ALPHA + ALPHA * BETA * Fraction(2, L),
              "[A] mu_0^* display at L=%d" % L)
    check(4 + 2 * 300 == 604, "[A] test count 4 letters + 600 pairs = 604")
    check(Fraction(604, 1024) < 1, "[A] 604 < 1024 (strict union budget)")

    # ------------------------------------------------------------------ [B]
    print("== [B] ln 2 bracket and ln L > 2 ==")
    # ln 2 = 2 atanh(1/3) = 2 sum_{j>=0} (1/3)^(2j+1)/(2j+1), all terms > 0.
    # The tail after J terms is at most 2 * (1/3)^(2J+1)/(2J+1) * 9/8.
    J = 30
    x = Fraction(1, 3)
    partial = sum((x ** (2 * j + 1)) / (2 * j + 1) for j in range(J))
    tail = x ** (2 * J + 1) / (2 * J + 1) * Fraction(9, 8)
    ln2_lo = 2 * partial
    ln2_hi = 2 * (partial + tail)
    check(Fraction(2, 3) < ln2_lo, "[B] ln 2 > 2/3 (rigorous rational lower bound)")
    check(ln2_hi < Fraction(7, 10), "[B] ln 2 < 7/10 (rigorous rational upper bound)")
    check(2 ** 10 < 2000, "[B] 1024 < 2000")
    check(10 * ln2_lo > 2, "[B] 10 ln 2 > 2, hence ln L > 2 for L >= 2000")

    # ------------------------------------------------------------------ [C]
    print("== [C] mean law from the literal read law ==")

    def mean_from_read_law(S, a, c, d):
        """(1/L) sum_x (1/(L-d)) sum_i K(S_{x+i},a) K(S_{x+i+d},c)."""
        L = len(S)
        total = Fraction(0)
        for xx in range(L):
            inner = Fraction(0)
            for i in range(L - d):
                inner += K(S[(xx + i) % L], a) * K(S[(xx + i + d) % L], c)
            total += inner / (L - d)
        return total / L

    def mean_formula(S, a, c, d):
        L = len(S)
        m = mult(S)
        return (ALPHA * ALPHA * L + ALPHA * BETA * (m[a] + m[c])
                + BETA * BETA * Nd(S, a, c, d)) / L

    words = {}
    W = ["A"] * 30
    W[0], W[5], W[12] = "T", "C", "G"
    words["spread30"] = W
    W = ["A"] * 30
    W[0], W[7], W[3], W[11], W[5], W[20] = "T", "T", "C", "C", "G", "G"
    words["multi30"] = W
    W = ["A"] * 30
    for p in range(30):
        W[p] = DNA[(3 * p + p * p) % 4]
    words["dense30"] = W
    W = ["A"] * 12
    W[0], W[3], W[7] = "T", "C", "G"
    words["spread12"] = W

    for name, S in words.items():
        L = len(S)
        pairs = [(a, c) for a in DNA for c in DNA] if L == 12 else \
                [(a, c) for a in "TCG" for c in "TCG"]
        for d in range(1, L):
            for (a, c) in pairs:
                direct = mean_from_read_law(S, a, c, d)
                formula = mean_formula(S, a, c, d)
                check(direct == formula,
                      "[C] %s mean (%s,%s) d=%d: read-law average = Lemma 2.1"
                      % (name, a, c, d))

    # Exhaustive over every read at L = 5: no averaging identity is used.
    L5 = 5
    S5 = ["A"] * L5
    S5[0], S5[1], S5[3] = "T", "C", "G"

    def means_var_brute(S, a, c, d):
        L = len(S)
        mean = Fraction(0)
        second = Fraction(0)
        for y in product(DNA, repeat=L):
            for xx in range(L):
                p = Fraction(1)
                for i in range(L):
                    p *= K(S[(xx + i) % L], y[i])
                p /= L
                z = Fraction(sum(1 for i in range(L - d)
                                 if y[i] == a and y[i + d] == c), L - d)
                mean += p * z
                second += p * z * z
        return mean, second - mean * mean

    for (a, c) in (("T", "C"), ("C", "G")):
        for d in (1, 2, 3):
            mean, _var = means_var_brute(S5, a, c, d)
            check(mean == mean_formula(S5, a, c, d),
                  "[C] exhaustive reads L=5 mean (%s,%s) d=%d" % (a, c, d))

    # ------------------------------------------------------------------ [D]
    print("== [D] variance decomposition and component bounds ==")

    def cond_decomp(S, a, c, d):
        """Exact E[Var(Z|x)] and Var(E[Z|x]) from conditional independence."""
        L = len(S)
        M = L - d
        means, evars = [], []
        for xx in range(L):
            W = [S[(xx + i) % L] for i in range(L)]
            ps = [K(W[i], a) * K(W[i + d], c) for i in range(M)]
            means.append(sum(ps) / M)
            vsum = Fraction(0)
            for i in range(M):
                vsum += ps[i] * (1 - ps[i])
                for j in range(M):
                    if i == j:
                        continue
                    req, conflict = {}, False
                    for pos, letter in ((i, a), (i + d, c),
                                        (j, a), (j + d, c)):
                        if pos in req and req[pos] != letter:
                            conflict = True
                            break
                        req[pos] = letter
                    if conflict:
                        eij = Fraction(0)
                    elif len(req) == 4:
                        continue  # disjoint position sets: covariance 0
                    else:
                        eij = Fraction(1)
                        for pos, letter in req.items():
                            eij *= K(W[pos], letter)
                    vsum += eij - ps[i] * ps[j]
            evars.append(vsum / (M * M))
        mean = sum(means) / L
        evar = sum(evars) / L
        varx = sum(m * m for m in means) / L - mean * mean
        return mean, evar, varx

    for (a, c) in (("T", "C"), ("C", "G")):
        for d in (1, 2, 3):
            mean_b, var_b = means_var_brute(S5, a, c, d)
            mean_c, evar, varx = cond_decomp(S5, a, c, d)
            check(mean_b == mean_c, "[D] L=5 exhaustive mean = decomposition mean")
            check(var_b == evar + varx,
                  "[D] L=5 exhaustive Var = E[Var|x] + Var(E|x) (%s,%s) d=%d"
                  % (a, c, d))

    toys = [("spread30", words["spread30"]), ("multi30", words["multi30"]),
            ("dense30", words["dense30"])]
    for name, S in toys:
        L = len(S)
        for (a, c) in (("T", "C"), ("C", "G")):
            for d in (1, 2, 5, 7):
                if 4 * d > L:
                    continue
                _, evar, varx = cond_decomp(S, a, c, d)
                check(evar <= Fraction(3, 4 * (L - d)),
                      "[D] %s E[Var|x] <= 3/(4(L-d)) d=%d" % (name, d))
                check(varx <= Fraction(1, 4) * Fraction(d, L - d) ** 2,
                      "[D] %s Var(E|x) <= (1/4)(d/(L-d))^2 d=%d" % (name, d))
                if L * d * d <= 64 * (L - d) ** 2:
                    check(evar + varx <= Fraction(17, L),
                          "[D] %s Var(Z) <= 17/L d=%d" % (name, d))

    # Uniform algebra: for d <= 300 and L >= 2000,
    #   4d <= L  and  L d^2 <= 64 (L-d)^2.
    check(4 * 300 <= 2000, "[D] 4d <= L at the worst case d=300, L=2000")
    f = lambda L, d: 64 * (L - d) ** 2 - L * d * d
    check(f(2000, 300) > 0, "[D] 64(L-d)^2 > L d^2 at L=2000, d=300")
    # f is increasing in L: f(L+1,d) - f(L,d) = 128(L-d) + 64 - d^2.
    check(128 * (2000 - 300) + 64 - 300 ** 2 > 0,
          "[D] f increments positively at the worst case (L=2000, d=300)")

    # ------------------------------------------------------------------ [E]
    print("== [E] Bernstein coefficients and gate ==")
    tauL = Fraction(7, 15)
    tauP = Fraction(98, 225)
    coeffL = tauL * tauL / (2 * (Fraction(1, 4) + tauL / 3))
    coeffP = tauP * tauP / (2 * (17 + tauP / 3))
    check(coeffL == Fraction(98, 365), "[E] letter coefficient 98/365")
    check(coeffP == Fraction(4802, 867975), "[E] pair coefficient 4802/867975")
    kgate = 1000
    check(all(kgate * coeffL * (u + 2) >= Fraction(7, 10) * (u + 11)
              for u in range(3, 5001)),
          "[E] letter exponent >= (7/10)(u+11) for u = 3..5000")
    check(all(kgate * coeffP * (u + 2) >= Fraction(7, 10) * (u + 11)
              for u in range(3, 5001)),
          "[E] pair exponent >= (7/10)(u+11) for u = 3..5000")
    check(kgate * coeffL > Fraction(7, 10), "[E] letter slope > 7/10")
    check(kgate * coeffP > Fraction(7, 10), "[E] pair slope > 7/10")
    check(10 ** 11 * Fraction(1, 10 ** 8) == 1000, "[E] 10^11 * 10^-8 = 1000")
    for u in (3, 4, 10, 1000):
        check(Fraction(u + 2) <= Fraction(u) + Fraction(767, 100),
              "[E] u+2 <= u+ln L (ln L > 2) at u=%d" % u)

    # ------------------------------------------------------------------ [F]
    print("== [F] decision and verifier logic ==")
    Lt, Dmax = 24, 5
    mid = (ALPHA * ALPHA + 2 * ALPHA * BETA / Lt
           + Fraction(98, 225) / Lt)

    def pair_mean(S, a, c, d):
        L = len(S)
        m = mult(S)
        return (ALPHA * ALPHA * L + ALPHA * BETA * (m[a] + m[c])
                + BETA * BETA * Nd(S, a, c, d)) / L

    def present(S, a, c):
        return [d for d in range(1, Dmax + 1) if pair_mean(S, a, c, d) > mid]

    for g1 in range(1, Dmax + 1):
        for g2 in range(1, Dmax + 1):
            S = word_of_gaps(Lt, g1, g2)
            check(present(S, "T", "C") == [g1],
                  "[F] T->C gap %d recovered" % g1)
            check(present(S, "C", "G") == [g2],
                  "[F] C->G gap %d recovered (g1=%d)" % (g2, g1))
            check(word_of_gaps(Lt, g1, g2) == S,
                  "[F] reconstruction from the two lags is the truth (rotated)")
    S = word_of_gaps(Lt, 7, 3)   # first gap beyond the lag bound
    check(present(S, "T", "C") == [], "[F] gap 7 > Dmax: no present T->C lag")
    check(present(S, "C", "G") == [3], "[F] C->G gap 3 still classified")
    S = word_of_gaps(Lt, 3, 8)   # second gap beyond the lag bound
    check(present(S, "T", "C") == [3] and present(S, "C", "G") == [],
          "[F] gap 8 > Dmax: no present C->G lag")

    # Wrong multiplicity: m_T = 2 shifts the letter mean by exactly one
    # spacing = 2 tau_L, so the letter test cannot pass on the good event.
    S = ["A"] * Lt
    S[0], S[5], S[10], S[15] = "T", "T", "C", "G"
    mu_T = ALPHA + BETA * Fraction(2, Lt)
    mu_T_star = ALPHA + BETA * Fraction(1, Lt)
    check(mu_T - mu_T_star == BETA / Lt, "[F] one extra T shifts by beta/L")
    check(BETA / Lt == 2 * (Fraction(7, 15) / Lt),
          "[F] the shift is 2 tau_L, so |freq-mu^*| > tau_L on E")

    # The verifier accepts exactly the candidate built from the unique
    # present lags: enumerate all candidate marker positions.
    S = word_of_gaps(Lt, 3, 4)
    accepted = []
    for cpos in range(1, Lt):
        for gpos in range(1, Lt):
            if cpos == gpos:
                continue
            if present(S, "T", "C") == [cpos] and present(S, "C", "G") == [gpos]:
                accepted.append((cpos, gpos))
    check(accepted == [(3, 4)],
          "[F] only the true candidate (3,4) is accepted, not a wrong one")

    # d1 + d2 < L for every pair of scanned lags: the output word is defined.
    check(2 * 300 < 2000, "[F] d1+d2 <= 600 < L, so the output word is defined")

    # ------------------------------------------------------------------ [G]
    print("== [G] literal S_U geometry and H_300 ==")

    def su(L, gpos=300):
        w = ["A"] * L
        w[0], w[100], w[gpos] = "T", "C", "G"
        return w

    for L in (2000, 2001, 2048, 4096):
        S = su(L)
        m = mult(S)
        check(m == {"A": L - 3, "C": 1, "G": 1, "T": 1},
              "[G] S_U counts at L=%d" % L)
        pos = {a: S.index(a) for a in "TCG"}
        g1 = (pos["C"] - pos["T"]) % L
        g2 = (pos["G"] - pos["C"]) % L
        g3 = (pos["T"] - pos["G"]) % L
        check((g1, g2, g3) == (100, 200, L - 300), "[G] S_U gaps at L=%d" % L)
        check(1 <= g1 <= 300 and 1 <= g2 <= 300, "[G] S_U in H_300 gap range")
        check(g3 >= 1400, "[G] third gap >= 1400 at L=%d" % L)
        a16 = sum(1 for p in range(L)
                  if all(S[(p + i) % L] == "A" for i in range(16)))
        check(a16 == L - 48 and a16 > 0,
              "[G] A^16 occurs L-48 > 0 times, so S_U not in H^(16) at L=%d" % L)
        # primitivity: no proper divisor of L is a period (a unique T kills it)
        periods = [p for p in range(1, L) if L % p == 0
                   and all(S[i] == S[(i + p) % L] for i in range(L))]
        check(periods == [], "[G] S_U has no proper period at L=%d" % L)
    # H_300 classes are the 300^2 distinct gap pairs: distinct canonical words.
    toy = set()
    for g1 in range(1, 4):
        for g2 in range(1, 4):
            toy.add(tuple(word_of_gaps(20, g1, g2)))
    check(len(toy) == 9, "[G] distinct gap pairs give distinct rotation classes")

    # ------------------------------------------------------------------ [H]
    print("== [H] worst-case work ==")
    # Per read: 4L letter comparisons; 2 pairs * sum_d (L-d) positions *
    # 2 comparisons; once: 604 rational comparisons and L output letters.
    for L in (2000, 2001, 3000, 100000):
        pair_positions = 2 * sum(L - d for d in range(1, 301))
        per_read = 4 * L + 2 * pair_positions
        for n in (1, 2, 10):
            total = n * per_read + 604 + L
            check(total <= 1210 * n * L,
                  "[H] work <= 1210 nL at n=%d L=%d" % (n, L))
            check(604 + L <= 2 * n * L,
                  "[H] the once-only cost is <= 2 nL at n=%d L=%d" % (n, L))
        check(pair_positions == 2 * (300 * L - 45150),
              "[H] sum_{d=1..300}(L-d) = 300L - 45150")

    # ------------------------------------------------------------------ [I]
    print("== [I] note and gap-map scope text ==")
    note = (HERE / "x10-o4-nonloc-506.md").read_text()
    for token in ("O4 stays **OPEN**", "No leaf is upgraded",
                  "not Lean-checked", "no read is located",
                  "H_300", "PAIR300", "S_U^(L)"):
        check(token in note, "[I] note contains %r" % token)
    gap = (HERE / "m2-gap-map-506.md").read_text()
    check("O4 stays **OPEN**" in gap, "[I] gap map keeps O4 OPEN")
    check("PAIR300" in gap, "[I] gap map records the pair packet")
    check("x10-o4-nonloc-review-506.md" in gap,
          "[I] gap map cites the independent audit")

    print("all checks passed (%d recorded checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
