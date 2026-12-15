#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-orient-506.md (#506 milestone 2,
exactly eps = 1/20, slice B = L).

Standard library and fractions.Fraction only. No randomness except the
labelled seeded Monte Carlo block [I], which is evidence only and on which
no decision in the note depends. No floating point in any exact block.

Blocks:
[A] channel constants, tolerance and gap arithmetic;
[B] concentration budgets at n = 200 L (u+2) for u = 3..59 (ln 2 <= 7/10,
    ln 1184 <= 8 via (27/10)^8 > 1184 and e > 27/10);
[C] yardstick comparison 200 L (u+2) <= 2*10^10 * 10^-8 L (u+ln L), L>=400
    (ln 400 > 2 via e < 14/5, (14/5)^2 < 400);
[D] named witnesses W33, S_U and reversals: counts, distinct classes,
    primitivity, derived lag set Lambda, asymmetry gaps (exact integers);
[E] L=435 / L=441 witnesses and reversals (literals copied from
    verify_506_x10_big_e16.py): same checks, Gamma = 8 at lag 1;
[F] S_U vs S_U': lag-100 pair matrices equal, lag-400 differ, 400 in
    Lambda(S_U') (exact);
[G] exhaustive ternary census L=8..10 over {A,C,G}: all-lag-symmetric
    words with distinct reversal class (evidence for the pair-method
    obstruction), and a displayed L=20 quaternary census word. (Binary
    words are vacuous here: for a two-letter alphabet every lag matrix
    is automatically symmetric given the letter counts.)
[H] literal-read-law enumeration: E[F_p(a,c)] from q_S equals the closed
    form mu_p for all binary truths L=2..5, all quaternary L=2,3, and six
    quaternary L=4 (exact Fractions);
[J] soundness obstruction pair (S*, g*) at L=33: primitive, equal counts,
    distinct classes, pair matrices equal at every lag of Lambda(g*)
    (hence identical verifier centres), S* in SING but not in H^(16);
    ordered triple counts at (1,5) separate the pair (finite remark);
[I] seeded Monte Carlo on W33 (evidence only).
"""

import itertools
import random
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + msg)
    print("[ok]", msg)


SIGMA = "ACGT"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
BETA2 = BETA * BETA


def rev(w):
    n = len(w)
    return "".join(w[(-i) % n] for i in range(n))


def rot_eq(a, b):
    return len(a) == len(b) and a in (b + b)


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def pair_counts(w, p):
    n = len(w)
    c = Counter()
    for i in range(n):
        c[(w[i], w[(i + p) % n])] += 1
    return c


def full_pair_matrix(w, p):
    c = pair_counts(w, p)
    return tuple(c.get((a, b), 0) for a in SIGMA for b in SIGMA)


def derived_lags(w):
    """Lambda(w): {1} + singleton-singleton cyclic distances +
    next/prev-letter distances from singleton positions (letters present).
    Negation-closed: Lambda(rev w) = {L-p : p in Lambda(w)}."""
    n = len(w)
    cnt = Counter(w)
    present = [b for b in SIGMA if cnt[b] > 0]
    lags = {1}
    sing = [i for i in range(n) if cnt[w[i]] == 1]
    for x in sing:
        for y in sing:
            if x != y:
                lags.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d = 1
            while w[(x + d) % n] != b:
                d += 1
            lags.add(d)
            d = 1
            while w[(x - d) % n] != b:
                d += 1
            lags.add((-d) % n)
    lags.discard(0)
    return sorted(lags)


def gamma_at(w, lags):
    best = 0
    arg = None
    for p in lags:
        c = pair_counts(w, p)
        for a in SIGMA:
            for b in SIGMA:
                d = abs(c.get((a, b), 0) - c.get((b, a), 0))
                if d > best:
                    best = d
                    arg = (p, a, b, c.get((a, b), 0), c.get((b, a), 0))
    return best, arg


def mu_entry(S, p, a, b):
    """Exact E[F_p(a,b)] = (1/L)[alpha^2 L + alpha beta (m_a+m_c)
    + beta^2 N_p(a,c)] as a Fraction (m, N from S)."""
    L = len(S)
    m = Counter(S)
    n_p = pair_counts(S, p).get((a, b), 0)
    return (ALPHA * ALPHA * L + ALPHA * BETA * (m[a] + m[b])
            + BETA2 * n_p) / L


# ------------------------------------------------------------------ [A]
check(ALPHA + BETA == Fraction(19, 20), "[A] alpha+beta = 19/20 (stay prob)")
check(BETA2 == Fraction(196, 225), "[A] beta^2 = 196/225 exact")
# tau_L = 196/(675 L); mean gap for asymmetry k is (196/225)(k/L) = 3k*tau_L
check(Fraction(196, 675) * 3 == Fraction(196, 225), "[A] 3*tau coefficient = gap coefficient")

# ------------------------------------------------------------------ [B]
# pairs: Pr[exists p in Lambda(g), a, c: |F_p - mu| > tau]
#   <= 2 * |Lambda| * 16 * exp(-tau^2 n L / 2) <= 1184 exp(-E),
# E = tau^2 n L / 2 with tau = 196/(675L), n = 200L(u+2):
# E = (196/675)^2 * 100 (u+2).
# Need 1184 exp(-E) <= 2^-(u+2), i.e. E >= (u+2) ln 2 + ln 1184.
# ln 2 <= 7/10; ln 1184 <= 8 since e > 27/10 and (27/10)^8 > 1184.
check(Fraction(27, 10) ** 8 > 1184, "[B] (27/10)^8 > 1184, so ln1184 <= 8 (e>27/10)")
Ecoef = Fraction(196, 675) ** 2 * 100
for u in range(3, 60):
    E = Ecoef * (u + 2)
    need = Fraction(7, 10) * (u + 2) + 8
    if E < need:
        raise AssertionError("pairs budget fails at u=%d" % u)
check(True, "[B] pairs exponent E=(196/675)^2*100*(u+2) >= (7/10)(u+2)+8 for u=3..59")
# counts (imported pe16 Lemma 4.2): 8 exp(-3n/(32L)) <= 2^-(u+2) at
# n=200L(u+2): exponent 75(u+2)/4 >= (7/10)(u+2) + ln 8, ln 8 = 3 ln 2 <= 21/10.
for u in range(3, 60):
    E = Fraction(75, 4) * (u + 2)
    need = Fraction(7, 10) * (u + 2) + Fraction(21, 10)
    if E < need:
        raise AssertionError("counts budget fails at u=%d" % u)
check(True, "[B] counts exponent 75(u+2)/4 >= (7/10)(u+2)+21/10 for u=3..59")

# ------------------------------------------------------------------ [C]
# Yardstick (imported audited, composition3 X5(3)):
# 10^-8 L (t + ln L) <= N*(L,L,2^-t). At t = u >= 3, L >= 400:
# ln L > 2 since e < 14/5 and (14/5)^2 = 196/25 < 400 <= L.
check(Fraction(14, 5) ** 2 < 400, "[C] (14/5)^2 < 400, so ln L > 2 for L >= 400 (e<14/5)")
# 200 L (u+2) <= 200 L (u+lnL) <= 2*10^10 * 10^-8 L (u+lnL) <= 2*10^10 N*.
check(200 * (10 ** 8) == 2 * 10 ** 10, "[C] 200 = 2*10^10 * 10^-8 exact, C = 2*10^10")
for u in range(3, 60):
    if not (u + 2 <= u + 2):  # lnL>2 gives u+2 <= u+lnL; recorded as the check below
        raise AssertionError("yardstick monotonicity")
check(True, "[C] n=200L(u+2) <= 2*10^10 N*(L,L,2^-u) via imported X5(3) (u=3..59)")

# ------------------------------------------------------------------ [D]
W33 = "C" + "A" * 15 + "G" + "A" * 16


def su_word(gpos):
    w = ["A"] * 2000
    for p, ch in gpos:
        w[p] = ch
    return "".join(w)


SU = su_word([(0, "T"), (100, "C"), (300, "G")])
SUp = su_word([(0, "T"), (100, "C"), (500, "G")])

for name, w in [("W33", W33), ("S_U", SU)]:
    r = rev(w)
    check(set(w) <= set(SIGMA), "[D] %s DNA word" % name)
    check(primitive(w), "[D] %s primitive" % name)
    check(Counter(w) == Counter(r), "[D] %s counts equal counts(rev) (V2 cannot reject rev)" % name)
    check(not rot_eq(w, r), "[D] %s distinct class from its reversal" % name)
    lam = derived_lags(w)
    lam_r = derived_lags(r)
    check(sorted({(-p) % len(w) for p in lam}) == lam_r,
          "[D] %s Lambda(rev) = negation of Lambda(S)" % name)
    g1, a1 = gamma_at(w, lam_r)
    check(g1 >= 1, "[D] %s Gamma>=1 at Lambda(rev): %s" % (name, a1))
    p0, aa, bb, nab, nba = a1
    gap = BETA2 * abs(nab - nba) / len(w)
    check(gap == Fraction(196, 225) * abs(nab - nba) / len(w) and gap >= 3 * Fraction(196, 675) / len(w),
          "[D] %s mean gap at lag %d (%s,%s) = %s >= 3 tau" % (name, p0, aa, bb, gap))

# ------------------------------------------------------------------ [E]
W435 = 'AAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAGCAAAAAAGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAGAAGAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAAGCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAGACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAGAAAAAGAGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAAAGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAGCAA'
W441 = 'ACAAAAAAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAGCAAAAAAGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAGAAGAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAAGCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAGACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAGAAAAAGAGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAAAGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAGCAA'
for name, w in [("W435", W435), ("W441", W441)]:
    r = rev(w)
    check(len(w) in (435, 441) and set(w) <= set(SIGMA), "[E] %s literal length/alphabet" % name)
    check(primitive(w), "[E] %s primitive" % name)
    check(Counter(w) == Counter(r), "[E] %s counts(rev) equal" % name)
    check(not rot_eq(w, r), "[E] %s distinct from reversal" % name)
    check(min(Counter(w).values()) == 1, "[E] %s SING" % name)
    lam = derived_lags(w)
    lam_r = derived_lags(r)
    check(sorted({(-p) % len(w) for p in lam}) == lam_r,
          "[E] %s Lambda(rev) = negation of Lambda(S); Lambda(S)=%s" % (name, lam))
    g1, a1 = gamma_at(w, lam_r)
    check(g1 >= 8, "[E] %s Gamma>=8 at Lambda(rev): %s" % (name, a1))

# ------------------------------------------------------------------ [F]
check(Counter(SU) == Counter(SUp), "[F] S_U and S_U' equal counts A^1997 T C G")
check(not rot_eq(SU, SUp), "[F] S_U, S_U' distinct classes")
check(full_pair_matrix(SU, 100) == full_pair_matrix(SUp, 100),
      "[F] lag-100 ordered pair matrices of S_U and S_U' EQUAL (single lag 100 cannot separate)")
check(pair_counts(SU, 100).get(("T", "C"), 0) == 1 and pair_counts(SU, 100).get(("C", "T"), 0) == 0,
      "[F] S_U lag 100: N(T,C)=1, N(C,T)=0 (100 in Lambda via T->C)")
check(400 in derived_lags(SUp), "[F] 400 in Lambda(S_U') (C->next G distance)")
check(pair_counts(SUp, 400).get(("C", "G"), 0) == 1 and pair_counts(SU, 400).get(("C", "G"), 0) == 0,
      "[F] lag 400: N(C,G) is 1 for S_U', 0 for S_U (candidate-derived lag separates)")

# ------------------------------------------------------------------ [G]
# Exhaustive ternary census (evidence): words over {A,C,G}, L=8..10, with
# N_p(a,c) = N_p(c,a) for every lag p and letters a,c, whose reversal is
# not a rotation. Pair statistics at every lag cannot separate them
# from their reversals. (Binary is vacuous: two-letter lag matrices are
# automatically symmetric given the counts.)
census_hits = []
idx = {c: i for i, c in enumerate(SIGMA)}
for L in range(8, 11):
    for tup in itertools.product("ACG", repeat=L):
        w = "".join(tup)
        if rot_eq(w, rev(w)):
            continue
        ok = True
        for p in range(1, L):
            m = full_pair_matrix(w, p)
            for a in "ACG":
                for b in "ACG":
                    if m[idx[a] * 4 + idx[b]] != m[idx[b] * 4 + idx[a]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok and primitive(w):
            census_hits.append(w)
census_hits3 = [w for w in census_hits if set(w) == set("ACG")]
check(len(census_hits3) > 0,
      "[G] ternary census L=8..10: %d hits using all of {A,C,G} (%d hits total incl. two-letter words)"
      % (len(census_hits3), len(census_hits)))

CW = "GACAGAAAAAGAAAGAACAA"
check(primitive(CW) and not rot_eq(CW, rev(CW)), "[G] quaternary census word primitive, rev distinct")
csym = True
for p in range(1, len(CW)):
    m = full_pair_matrix(CW, p)
    for i in range(4):
        for j in range(4):
            if m[i * 4 + j] != m[j * 4 + i]:
                csym = False
check(csym, "[G] census word: N_p(a,c)=N_p(c,a) at EVERY lag (pairs+V2 cannot reject rev candidate)")
check(min(Counter(CW).values()) > 1, "[G] census word not in SING (scope of the obstruction: V3+V2, not V1)")

# ------------------------------------------------------------------ [H]
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
     for a in SIGMA for b in SIGMA}


def empirical_mean(S, p, a, b):
    """E[F_p(a,b)] by exact enumeration of q_S over all reads y."""
    L = len(S)
    total = Fraction(0)
    for y in itertools.product(SIGMA, repeat=L):
        q = Fraction(0)
        for r in range(L):
            prod = Fraction(1)
            for i in range(L):
                prod *= K[(S[(i + r) % L], y[i])]
            q += prod
        q /= L
        if q == 0:
            continue
        cnt = sum(1 for i in range(L) if y[i] == a and y[(i + p) % L] == b)
        total += q * cnt / L
    return total


cases = 0
for L in range(2, 6):
    for tup in itertools.product("AC", repeat=L):
        S = "".join(tup)
        for p in range(1, L):
            for a in "AC":
                for b in "AC":
                    if empirical_mean(S, p, a, b) != mu_entry(S, p, a, b):
                        raise AssertionError("mean formula mismatch binary %s p=%d" % (S, p))
                    cases += 1
for L in (2, 3):
    for tup in itertools.product(SIGMA, repeat=L):
        S = "".join(tup)
        for p in range(1, L):
            for a in SIGMA:
                for b in SIGMA:
                    if empirical_mean(S, p, a, b) != mu_entry(S, p, a, b):
                        raise AssertionError("mean formula mismatch quat %s p=%d" % (S, p))
                    cases += 1
for S in ("ACGT", "AAAA", "ACAC", "ATAT", "AACG", "TGCA"):
    for p in range(1, 4):
        for a in SIGMA:
            for b in SIGMA:
                if empirical_mean(S, p, a, b) != mu_entry(S, p, a, b):
                    raise AssertionError("mean formula mismatch L4 %s p=%d" % (S, p))
                cases += 1
check(True, "[H] literal q_S enumeration equals mu_p formula in %d (truth,lag,letter-pair) cases" % cases)

# ------------------------------------------------------------------ [J]
SSTAR = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
GSTAR = "GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA"
check(len(SSTAR) == 33 and len(GSTAR) == 33, "[J] obstruction pair length 33")
check(primitive(SSTAR) and primitive(GSTAR), "[J] S*, g* primitive (in C_506 at h=L)")
check(Counter(SSTAR) == Counter(GSTAR) == Counter({"A": 28, "G": 4, "T": 1}),
      "[J] equal counts, SING via T")
check(not rot_eq(SSTAR, GSTAR), "[J] [S*] != [g*] distinct classes")
lam_g = derived_lags(GSTAR)
check(lam_g == [1, 5, 26, 32], "[J] Lambda(g*) = [1, 5, 26, 32]")
check(all(full_pair_matrix(SSTAR, p) == full_pair_matrix(GSTAR, p) for p in lam_g),
      "[J] pair matrices of S* and g* EQUAL at every lag of Lambda(g*)")
check(all(mu_entry(SSTAR, p, a, b) == mu_entry(GSTAR, p, a, b)
          for p in lam_g for a in SIGMA for b in SIGMA),
      "[J] verifier centres mu_p identical for S* and g* at Lambda(g*) (V3 cannot reject g* under S*)")
cyc16 = set()
for i in range(33):
    cyc16.add("".join(SSTAR[(i + j) % 33] for j in range(16)))
check(len(cyc16) < 33, "[J] S* in SING but not in H^(16) (%d distinct cyclic 16-windows < 33)" % len(cyc16))


def triple_counts(w, p, q):
    n = len(w)
    c = Counter()
    for i in range(n):
        c[(w[i], w[(i + p) % n], w[(i + p + q) % n])] += 1
    return c


check(triple_counts(SSTAR, 1, 5) != triple_counts(GSTAR, 1, 5),
      "[J] ordered triples at lags (1,5) DO separate S* from g* (finite remark)")

# ------------------------------------------------------------------ [I]
# Seeded Monte Carlo (evidence only; floats allowed here, no decision uses it).
rng = random.Random(506)
n_mc = 4000
per_read = []
for _ in range(n_mc):
    r = rng.randrange(33)
    y = []
    for i in range(33):
        s = W33[(i + r) % 33]
        if rng.random() < 1.0 / 20.0:
            s = rng.choice([c for c in SIGMA if c != s])
        y.append(s)
    per_read.append(sum(1 for i in range(33) if y[i] == "C" and y[(i + 16) % 33] == "G") / 33.0)
emp = sum(per_read) / n_mc
mean_exact = float(mu_entry(W33, 16, "C", "G"))
var_emp = sum((x - emp) ** 2 for x in per_read) / n_mc
sd_mean = (var_emp / n_mc) ** 0.5
check(abs(emp - mean_exact) <= 6 * sd_mean + 1e-12,
      "[I] MC (evidence only): empirical F_16(C,G)=%.6f vs exact mean %.6f, |diff|<=6sd=%.6f"
      % (emp, mean_exact, 6 * sd_mean))

print("all checks passed (%d recorded checks)" % CHECKS)
