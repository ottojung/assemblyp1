#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-anchor-off-506.md (#506 milestone 2,
exactly eps = 1/20, slice B = L).

Standard library and fractions.Fraction only. Exact integer/Fraction
arithmetic in every decision and every printed exact value. No randomness
except the final labelled seeded Monte Carlo block [G], which is evidence
only and on which no decision depends.

Blocks:
[A] channel constants, exact KL lower bounds, the located probability
    p_loc = (19/20) * P(a+b >= 17) (inclusion-exclusion for L = 17..31),
    the tail inequalities at L = 17 and L = 400, and the C_0 arithmetic
    from the audited yardstick;
[B] the literal read law at window size k = L: full enumeration over all
    reads for L = 2, 3, 4 confirms E[count_k(w)]/n = sum over the
    k-windows e of S of K(e, w);
[C] the 16 windows around a unique letter are pairwise distinct
    (exhaustive over binary L = 16..18, plus named quaternary words);
[D] chain rigidity at window sizes k = 2, 3, 4 (exhaustive analogue of
    Theorem 1 over binary words);
[E] exact window means and the spurious-hit mass R on named words:
    S* (SING, not H^(16); R <= 1/4), an explicit L = 40 word
    (SING, not H^(16); R <= 1/4), an explicit L = 400 word with
    R <= 1/4, W33 (H^(16); R > 1/4), the L = 600 witness and S_U (chain
    clash: two words with c at offset 0 both above the threshold with an
    explicit Chernoff exponent);
[F] error-budget arithmetic (the 3/4 * 2^-u sum, the majority margins,
    the Hoeffding exponents);
[G] seeded Monte Carlo runs of ANCHOR (evidence only).
"""

import itertools
import random
from collections import Counter
from fractions import Fraction

SIGMA = "ACGT"
CHECKS = 0
Q16 = Fraction(19, 20) ** 16


def check(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit("FAILED: " + msg)
    CHECKS += 1
    print("[ok]", msg)


def show(x):
    if isinstance(x, Fraction):
        if x.numerator.bit_length() > 100 or x.denominator.bit_length() > 100:
            return "~%.9f" % float(x)
        return str(x)
    return str(x)


# ---------------------------------------------------------------- exact logs
def _atanh_partial(t, terms):
    tot = Fraction(0)
    for i in range(terms):
        tot += t ** (2 * i + 1) / (2 * i + 1)
    return tot


def ln_lower(z, terms=64):
    """Exact rational lower bound for ln z (z > 0)."""
    t = (Fraction(z) - 1) / (Fraction(z) + 1)
    if t >= 0:
        return 2 * _atanh_partial(t, terms)
    return -2 * _atanh_partial(-t, terms)


def kl_lower(p, q, terms=64):
    """Exact rational lower bound for D(p||q), 0<p,q<1."""
    p = Fraction(p)
    q = Fraction(q)
    return p * ln_lower(p / q, terms) + (1 - p) * ln_lower((1 - p) / (1 - q), terms)


# ---------------------------------------------------------------- the law
def windows(w, k=16):
    L = len(w)
    w2 = w + w
    return [w2[t:t + k] for t in range(L)]


def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def window_mean(S, w, k=16):
    """sum over the L cyclic k-windows e of S of K(e, w); the mean read count
    of w is n times this (literal read law at h = L, k <= L)."""
    tot = Fraction(0)
    for e in windows(S, k):
        d = sum(1 for x, y in zip(e, w) if x != y)
        tot += Fraction(19, 20) ** (k - d) * Fraction(1, 60) ** d
    return tot


def q_S(S, y):
    L = len(S)
    tot = Fraction(0)
    for r in range(L):
        pr = Fraction(1)
        for i in range(L):
            pr *= K(S[(i + r) % L], y[i])
        tot += pr
    return tot / L


def primitive(S):
    L = len(S)
    return all(S != (S[:d] * (L // d + 1))[:L] for d in range(1, L) if L % d == 0)


def anchor_windows(S):
    """The 16 windows around the least singleton letter, and that letter."""
    cnt = Counter(S)
    cands = [a for a in SIGMA if cnt[a] == 1]
    if not cands:
        return None, None
    c = min(cands)
    p = S.index(c)
    L = len(S)
    return [(S + S)[(p - j) % L:(p - j) % L + 16] for j in range(16)], c


def r_mass(S):
    """R(S) = expected number of spurious hits in one read."""
    Wj, c = anchor_windows(S)
    if Wj is None:
        return None
    return sum(window_mean(S, w) - Q16 for w in Wj)


# ---------------------------------------------------------------- [A]
print("=== [A] channel, KL bounds, located probability, tails, C_0 ===")
check(K("A", "A") + 3 * K("A", "C") == 1, "[A] channel row sums to 1 (19/20 + 3/60 = 1)")
check(Fraction(1, 60) + Fraction(14, 15) == Fraction(19, 20), "[A] alpha + beta = 19/20")
check(Q16 > Fraction(43, 100), "[A] (19/20)^16 = %s > 43/100" % Q16)
D1 = kl_lower(Fraction(1, 4), Fraction(43, 100))
check(D1 >= Fraction(7, 100), "[A] D(1/4||43/100) >= 7/100")
D2 = kl_lower(Fraction(1, 2), Fraction(3, 4))
check(D2 >= Fraction(1, 7), "[A] D(1/2||3/4) >= 1/7")
D4 = kl_lower(Fraction(1, 4), Fraction(1, 2))
check(D4 >= Fraction(1, 10), "[A] D(1/4||1/2) >= 1/10")

# p_loc: the C itself must be uncorrupted (19/20) and then a+b >= 17.
pge = {d: Fraction(19, 20) ** (d - 1) / 20 for d in range(1, 16)}
pge[16] = Fraction(19, 20) ** 15
check(sum(pge.values()) == 1, "[A] nearest-corruption law normalises")
p_loc = Fraction(19, 20) * sum(pge[a] * pge[b] for a in pge for b in pge if a + b >= 17)


def p_loc_ie(L):
    """P(union of the 16 windows around p is uncorrupted), inclusion-exclusion."""
    tot = Fraction(0)
    for size in range(1, 17):
        for J in itertools.combinations(range(16), size):
            span = J[-1] - J[0]
            tot += (-1) ** (size + 1) * Fraction(19, 20) ** min(L, 16 + span)
    return tot


for L in range(17, 32):
    check(p_loc_ie(L) == p_loc,
          "[A] p_loc at L = %d by inclusion-exclusion equals the sentinel sum" % L)
check(p_loc >= Fraction(3, 4), "[A] p_loc = %s >= 3/4" % p_loc)
check(p_loc == Fraction(2019089894973348173767, 2621440000000000000000),
      "[A] p_loc equals the recorded fraction 2019089894973348173767/2621440000000000000000")

for L0 in (17, 400):
    n0 = 4 * L0 * 5
    check(Fraction(7 * n0, 100) >= Fraction(7, 10) * 10,
          "[A] anchor union: 7n/100 >= (u+7) ln 2 at L = %d, u = 3" % L0)
check(ln_lower(400) > 2, "[A] ln 400 > 2 (exact rational lower bound)")
check(ln_lower(2) > Fraction(1, 3), "[A] ln 2 > 1/3 (exact rational lower bound)")
check(4 * (3 + 2) <= 6 * 3 + 6 * Fraction(1, 3),
      "[A] 4(u+2) <= 6(u+ln L) at the boundary u = 3, L = 2 (ln 2 > 1/3)")
check(6 * 10 ** 8 * Fraction(1, 10 ** 8) == 6,
      "[A] C_0 = 6e8 gives 6e8 * 1e-8 (u+ln L) = 6(u+ln L), and 4(u+2) <= 6(u+ln L)")

# ---------------------------------------------------------------- [B]
print("=== [B] literal read law at window size k = L: full enumeration ===")
for L in (2, 3, 4):
    truths = ["".join(t) for t in itertools.product(SIGMA, repeat=L)][:2]
    ys = ["".join(t) for t in itertools.product(SIGMA, repeat=L)]
    for S in truths:
        qs = {y: q_S(S, y) for y in ys}
        check(sum(qs.values()) == 1, "[B] q_S normalises, L = %d, S = %s" % (L, S))
        for w in ["A" * L, "C" + "A" * (L - 1), S[:L]]:
            emp = sum(qs[y] * len([t for t in range(L) if windows(y, L)[t] == w])
                      for y in ys)
            check(emp == window_mean(S, w, L),
                  "[B] E[count_k(w)]/n = sum_e K(e,w), k = L = %d, S = %s, w = %s"
                  % (L, S, w))

# ---------------------------------------------------------------- [C]
print("=== [C] the 16 windows around a unique letter are distinct ===")
def distinct_violations(words):
    bad = tested = 0
    for S in words:
        L = len(S)
        if L < 16:
            continue
        cnt = Counter(S)
        for p in range(L):
            if cnt[S[p]] == 1:
                tested += 1
                Wj = [(S + S)[(p - j) % L:(p - j) % L + 16] for j in range(16)]
                if len(set(Wj)) != 16:
                    bad += 1
    return bad, tested

bad, tested = distinct_violations(
    "".join(t) for L in (16, 17, 18) for t in itertools.product("AC", repeat=L))
check(bad == 0, "[C] binary L = 16..18: all %d singleton positions have 16 distinct windows" % tested)
bad, tested = distinct_violations(
    ["GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA", "C" + "A" * 15 + "G" + "A" * 16,
     "A" * 300 + "C" + "G" + "A" * 298, "A" * 399 + "C"])
check(bad == 0, "[C] named quaternary words: all %d singleton positions have 16 distinct windows" % tested)

# ---------------------------------------------------------------- [D]
print("=== [D] chain rigidity at window sizes k = 2, 3, 4 ===")
for k in (2, 3, 4):
    tested = bad = 0
    for L in range(k, 2 * k + 1):
        for S in ("".join(t) for t in itertools.product("AC", repeat=L)):
            cnt = Counter(S)
            for p in range(L):
                if cnt[S[p]] != 1:
                    continue
                Wj = {(S + S)[(p - j) % L:(p - j) % L + k] for j in range(k)}
                for Vt in itertools.product("AC", repeat=2 * k - 1):
                    V = "".join(Vt)
                    if V[k - 1] != S[p]:
                        continue
                    Ahat = {V[k - 1 - j:2 * k - 1 - j] for j in range(k)}
                    if not Wj <= Ahat:
                        continue
                    offs = [[qq for qq in range(k) if w[qq] == S[p]] for w in Ahat]
                    bij = all(len(o) == 1 for o in offs) and len({o[0] for o in offs}) == len(Ahat)
                    if bij:
                        tested += 1
                        if Ahat != Wj:
                            bad += 1
    check(bad == 0, "[D] k = %d: %d bijective chains containing all true windows all equal them" % (k, tested))

# ---------------------------------------------------------------- [E]
print("=== [E] exact means, spurious-hit mass R, chain clashes ===")
Sstar = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
W33 = "C" + "A" * 15 + "G" + "A" * 16
L600 = "A" * 300 + "C" + "G" + "A" * 298
S40 = "AAAAAATGAAAAAAAAAAAAAAAAAAAAATATACAAAAAA"
S400T = ("GATGGAAAGAGAAATTATGGAAAGTTATGATAAAAGATTTATAAGGAGATGTATAATGGCTGGAGATAGATTGAATATAAAATATGTAATAGAGGATTTGAGTAAAAAAGTTATATGTAGAGAAAGAGAGGTGGTATAAAGAAAAAAAAGAAAAAAAAAAAAAAAAAAAATAAATAAGGTAAATTGTAAGATAAGAATAAAAATTAAGAAATAAGAAAAATAGTAAGAAGTGGGAGGAAAGAGAAATGAAAATATTAGAGTGATGGAATTAAAGATAGTATTGAAAGTAAATGGAATTAAATGTTAAATTTAAAGAAGATATTAAGGATATAGGAATGTAGGAATTGTTGGAAAAGGTAATATTAAAAATTAAAAAAGAAGGAGGGGTAAAATGTAAGGT")
tmp = ["A"] * 2000
tmp[0], tmp[100], tmp[300] = "T", "C", "G"
S_U = "".join(tmp)

RA16C = r_mass("A" * 16 + "C")
check(RA16C <= Fraction(1, 4), "[E] A^16 C (L=17): R = %s <= 1/4" % show(RA16C))
check(RA16C == Fraction(799006685782884121, 5120000000000000000),
      "[E] A^16 C: R equals the recorded exact fraction")

for name, S in (("S*", Sstar), ("S40", S40), ("S400T", S400T)):
    Wj, c = anchor_windows(S)
    check(len(set(Wj)) == 16, "[E] %s: 16 distinct anchor windows around c = %s" % (name, c))
    check(primitive(S), "[E] %s: primitive (hence in C_506 at the slice)" % name)
    check(len(set(windows(S))) < len(S), "[E] %s: not in H^(16) (a 16-window repeats)" % name)
    R = r_mass(S)
    check(R <= Fraction(1, 4), "[E] %s: R = %s <= 1/4" % (name, show(R)))

R33 = r_mass(W33)
check(len(set(windows(W33))) == 33, "[E] W33 is in H^(16)")
check(R33 > Fraction(1, 4),
      "[E] W33 (H^(16)): R = %s > 1/4 (the condition is sufficient, not necessary)" % show(R33))

check(Counter(windows(S_U))["A" * 16] == 1952, "[E] S_U: A^16 occurs 1952 times")
mC = window_mean(S_U, "C" + "A" * 15)
check(mC == Fraction(1908826972335310165069, 122880000000000000000),
      "[E] S_U: mean count of C A^15 = %s n" % show(mC))
mCG = window_mean(S_U, "CG" + "A" * 14)
check(mCG > Fraction(1, 4), "[E] S_U: mean count of C G A^14 = %s n > n/4" % show(mCG))
check(mCG < mC and "C" + "A" * 15 != "CG" + "A" * 14,
      "[E] S_U: two distinct words with C at offset 0 both above n/4")
Dcg = kl_lower(Fraction(1, 4), mCG)
nSU = 4 * 2000 * 5
check(Dcg * nSU >= Fraction(7, 10) * 5,
      "[E] S_U: n D(1/4||mean(C G A^14)) >= (u+2) ln 2 at n = 4L(u+2) (exact exponent %s)"
      % show(Dcg * nSU))

mF0 = window_mean(L600, "C" + "A" * 15)
mW0 = window_mean(L600, "CG" + "A" * 14)
check(mF0 > Fraction(1, 2) and mW0 > Fraction(1, 2),
      "[E] L = 600: the distinct offset-0 words C A^15 (%s) and C G A^14 (%s) both exceed 1/2"
      % (show(mF0), show(mW0)))
check(Counter(windows(L600))["A" * 16] == 583, "[E] L = 600: A^16 occurs 583 times")
RS_U = r_mass(S_U)
R600 = r_mass(L600)
check(RS_U > 100, "[E] S_U: R = %s > 100" % show(RS_U))
check(R600 > 5, "[E] L = 600: R = %s > 5" % show(R600))

S400 = "A" * 399 + "C"
check(Counter(windows(S400))["A" * 16] == 384, "[E] A^399 C: A^16 occurs 384 times")

# ---------------------------------------------------------------- [F]
print("=== [F] error budget ===")
u = 3
err = Fraction(1, 2 ** (u + 1)) + 2 * Fraction(1, 2 ** (u + 3))
check(err == Fraction(3, 4) * Fraction(1, 2 ** u), "[F] 2^-(u+1) + 2*2^-(u+3) = 3/4 * 2^-u")
check(err < Fraction(1, 2 ** u), "[F] 3/4 * 2^-u < 2^-u")
for R in (Fraction(1, 4), Fraction(1, 8)):
    Eg = (p_loc - R) * Fraction(19, 20)
    Ev = (1 - p_loc) + Fraction(1, 20)
    margin = Eg - Ev
    check(margin > 0, "[F] R = %s: correct-vote mean %s exceeds wrong-vote mean %s (margin %s)"
          % (R, show(Eg), show(Ev), show(margin)))
    n400 = 4 * 400 * 5
    # Hoeffding for X_t = G_t - V_t in [-1,1], mean >= margin:
    # Pr[fail] <= exp(-2 margin^2 n / 4)
    check(2 * margin ** 2 * n400 / 4 >= Fraction(7, 10) * 6,
          "[F] R = %s: Hoeffding exponent margin^2 n / 2 exceeds (u+3) ln 2 at L = 400, u = 3" % R)

# ---------------------------------------------------------------- [G]
print("=== [G] seeded Monte Carlo of ANCHOR (evidence only) ===")
def gen_reads(S, n, rng):
    L = len(S)
    out = []
    for _ in range(n):
        x = rng.randrange(L)
        y = list(S[x:] + S[:x])
        for i in range(L):
            if rng.random() < 1 / 20:
                old = y[i]
                y[i] = rng.choice([ch for ch in SIGMA if ch != old])
        out.append("".join(y))
    return out


def anchor(reads, L):
    n = len(reads)
    Na = Counter()
    for y in reads:
        Na.update(y)
    mhat = {a: round((Na[a] / n - L / 60) / (14 / 15)) for a in SIGMA}
    cands = [a for a in SIGMA if mhat[a] == 1]
    if not cands:
        return ("ABSTAIN", "no-singleton", None, 0)
    c = min(cands)
    cnt = Counter()
    for y in reads:
        cnt.update(windows(y))
    Ahat = {w for w, k in cnt.items() if c in w and k >= n / 4}
    by_off = {}
    for w in Ahat:
        offs = [j for j in range(16) if w[j] == c]
        if len(offs) != 1:
            return ("ABSTAIN", "multi-c", None, len(Ahat))
        j = offs[0]
        if j in by_off:
            return ("ABSTAIN", "clash", None, len(Ahat))
        by_off[j] = w
    if set(by_off) != set(range(16)):
        return ("ABSTAIN", "not-bij", None, len(Ahat))
    for j in range(15):
        if by_off[j][:15] != by_off[j + 1][1:]:
            return ("ABSTAIN", "overlap", None, len(Ahat))
    counters = [Counter() for _ in range(L)]
    located = 0
    for y in reads:
        idx = None
        ok = True
        y2 = y + y
        for t in range(L):
            w = y2[t:t + 16]
            if w in Ahat:
                i = (t + [j for j in range(16) if w[j] == c][0]) % L
                if idx is None:
                    idx = i
                elif idx != i:
                    ok = False
                    break
        if ok and idx is not None:
            located += 1
            for s in range(L):
                counters[s][y2[idx + s]] += 1
    if located < n / 2:
        return ("ABSTAIN", "located<n/2", None, len(Ahat))
    g = "".join(counters[s].most_common(1)[0][0] for s in range(L))
    if g[0] != c or g.count(c) != 1:
        return ("ABSTAIN", "g-bad-c", g, len(Ahat))
    if {w for w in windows(g) if c in w} != Ahat:
        return ("ABSTAIN", "g-windows", g, len(Ahat))
    return ("OUT", "ok", g, len(Ahat))


def rot_class(g, S):
    return len(g) == len(S) and g in (S + S)


rng = random.Random(506)
mc = [("S* L=33", Sstar, 660), ("S40 L=40", S40, 800),
      ("S400T L=400", S400T, 4000), ("A^399 C L=400", S400, 4000),
      ("L=600 witness", L600, 4000)]
for name, S, n in mc:
    reads = gen_reads(S, n, rng)
    tag, why, g, na = anchor(reads, len(S))
    ok = (tag == "ABSTAIN") or (g is not None and rot_class(g, S))
    check(ok, "[G] MC (evidence only): %s, n = %d -> %s (%s), |Ahat| = %d, output correct or abstain"
          % (name, n, tag, why, na))

print("all checks passed (%d recorded checks)" % CHECKS)
