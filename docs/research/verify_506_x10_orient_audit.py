#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-orient-506.md (#506
milestone 2, exactly eps = 1/20, slice B = L).

Written from scratch for the audit; it does not import or copy the audited
verifier verify_506_x10_orient.py.  Standard library and fractions.Fraction
only.  Every decision is exact; the single seeded Monte Carlo block [L] is
labelled evidence and no decision depends on it.

The audit blocks are:

[A] channel constants and the literal read law (normalisation);
[B] exact enumeration of q_S over all reads for small truths: E[F_p(a,c)]
    equals the closed form mu_p, and E[C_b/n] equals the letter mean;
[C] reversal-transpose law N_p(rev S)(a,c) = N_p(S)(c,a) and mu identity;
[D] the derived lag set: the note's literal formula is NOT negation-closed
    (counterexample W435), while the formula implemented by the audited
    verifier (nearest forward and backward distances, written as forward
    lags) is; |Lambda| <= 37, rotation invariance;
[E] McDiarmid / union / counts budget arithmetic, with rational proofs of
    the numerical constants e < 14/5, e > 27/10, ln 2 <= 7/10, ln 1184 <= 8;
[F] the yardstick comparison and the constant C = 2*10^10;
[G] the named witnesses W33, S_U, S_U', W435, W441: primitivity, reversal
    class, Lambda, Gamma at the stated lag and as a maximum;
[H] S_U / S_U': lag-100 equality, lag-400 separation, and the other
    candidate lags that also separate;
[I] the soundness obstruction pair S*, g*;
[J] the ternary census L = 8..10 and the census word CW;
[K] the SING all-lag question: no SING all-lag-symmetric word has a distinct
    reversal class, but the Lambda-restricted version does: the new L = 400
    witness AACACGC A^393 has Gamma = 0 with [S] != [rev S];
[L] seeded Monte Carlo (evidence only).
"""

import ast
import itertools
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
KERNEL = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
          for a in SIGMA for b in SIGMA}
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
BETA2 = BETA * BETA
TAU_COEF = Fraction(196, 675)          # tau_L = TAU_COEF / L


def rev(w):
    n = len(w)
    return "".join(w[(-i) % n] for i in range(n))


def rot_eq(a, b):
    return len(a) == len(b) and a in (b + b)


def primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def pair_counts(w, p):
    n = len(w)
    c = Counter()
    for i in range(n):
        c[(w[i], w[(i + p) % n])] += 1
    return c


def next_prev(w, x, b):
    """Smallest d >= 1 with w[x+d] = b, and smallest e >= 1 with w[x-e] = b."""
    n = len(w)
    d = 1
    while w[(x + d) % n] != b:
        d += 1
    e = 1
    while w[(x - e) % n] != b:
        e += 1
    return d, e


def singletons(w):
    c = Counter(w)
    return [i for i in range(len(w)) if c[w[i]] == 1]


def lam_literal(w):
    """The formula literally printed in x10-orient-506.md Section 0:
    {1} u {d(x,b), -d(x,b)} with d the forward distance."""
    n = len(w)
    c = Counter(w)
    present = [b for b in SIGMA if c[b]]
    out = {1}
    for x in singletons(w):
        for y in singletons(w):
            if x != y:
                out.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d, _ = next_prev(w, x, b)
            out.add(d)
            out.add((-d) % n)
    out.discard(0)
    return out


def lam_verifier(w):
    """The nearest forward and backward distances from singleton positions,
    written as forward lags: {1} u {d(x,b), -e(x,b)}.  This is what the
    audited verifier's derived_lags computes."""
    n = len(w)
    c = Counter(w)
    present = [b for b in SIGMA if c[b]]
    out = {1}
    for x in singletons(w):
        for y in singletons(w):
            if x != y:
                out.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d, e = next_prev(w, x, b)
            out.add(d)
            out.add((-e) % n)
    out.discard(0)
    return out


def lam_symmetric(w):
    """Both directions and their negations: {1} u {d,-d,e,-e}."""
    n = len(w)
    c = Counter(w)
    present = [b for b in SIGMA if c[b]]
    out = {1}
    for x in singletons(w):
        for y in singletons(w):
            if x != y:
                out.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d, e = next_prev(w, x, b)
            for z in (d, e):
                out.add(z)
                out.add((-z) % n)
    out.discard(0)
    return out


def gamma(w, lags):
    best = 0
    arg = None
    for p in lags:
        c = pair_counts(w, p)
        for a in SIGMA:
            for b in SIGMA:
                d = abs(c.get((a, b), 0) - c.get((b, a), 0))
                if d > best:
                    best, arg = d, (p, a, b, c.get((a, b), 0), c.get((b, a), 0))
    return best, arg


def mu(S, p, a, c):
    L = len(S)
    m = Counter(S)
    return (ALPHA * ALPHA * L + ALPHA * BETA * (m[a] + m[c])
            + BETA2 * pair_counts(S, p).get((a, c), 0)) / L


def read_law(S):
    """q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i), as an exact dict."""
    L = len(S)
    out = {}
    for y in itertools.product(SIGMA, repeat=L):
        total = Fraction(0)
        for r in range(L):
            prod = Fraction(1)
            for i in range(L):
                prod *= KERNEL[(S[(i + r) % L], y[i])]
            total += prod
        out[y] = total / L
    return out


def exact_moments(S):
    """E[F_p(a,c)] and E[C_b/n] by exact enumeration of the literal law."""
    L = len(S)
    law = read_law(S)
    pair = {}
    letter = Counter()
    for y, q in law.items():
        if q == 0:
            continue
        for p in range(1, L):
            cnt = Counter()
            for i in range(L):
                cnt[(y[i], y[(i + p) % L])] += 1
            for key, v in cnt.items():
                pair[(p,) + key] = pair.get((p,) + key, Fraction(0)) + q * v / L
        for b in y:
            letter[b] += q
    # fill zeros
    for p in range(1, L):
        for a in SIGMA:
            for c in SIGMA:
                pair.setdefault((p, a, c), Fraction(0))
    return pair, letter


# ------------------------------------------------------------------ [A]
check(all(sum(KERNEL[(a, b)] for b in SIGMA) == 1 for a in SIGMA),
      "[A] channel rows sum to 1 (literal read law is a probability law)")
check(KERNEL[("A", "A")] == Fraction(19, 20) and KERNEL[("A", "C")] == Fraction(1, 60),
      "[A] K(a,a)=19/20, K(a,b)=1/60 at eps=1/20")
check(ALPHA + BETA == Fraction(19, 20), "[A] alpha+beta = 19/20")
check(BETA2 == Fraction(196, 225), "[A] beta^2 = 196/225")
check(3 * TAU_COEF == BETA2, "[A] 3*tau coefficient = beta^2 (gap = 3k tau_L)")

# literal law: normalisation and the two elementary identities used later
for L in (2, 3, 4):
    for tup in itertools.product("AC", repeat=L) if L <= 3 else [("A", "C", "G", "T")]:
        S = "".join(tup)
        law = read_law(S)
        check(sum(law.values()) == 1, "[A] q_S normalised, S=%s, L=%d" % (S, L))

# ------------------------------------------------------------------ [B]
# exact enumeration of q_S versus the closed form mu_p
cases = 0
for L in range(2, 4):
    for tup in itertools.product(SIGMA, repeat=L):
        S = "".join(tup)
        pair, letter = exact_moments(S)
        for p in range(1, L):
            for a in SIGMA:
                for c in SIGMA:
                    if pair[(p, a, c)] != mu(S, p, a, c):
                        raise AssertionError("mu mismatch %s p=%d %s%s" % (S, p, a, c))
                    cases += 1
        for b in SIGMA:
            if letter[b] != (BETA * Counter(S)[b] + Fraction(L, 60)):
                raise AssertionError("letter mean mismatch %s %s" % (S, b))
check(True, "[B] literal-q_S enumeration equals mu_p and the letter mean, all DNA L=2,3 (%d cases)" % cases)

cases = 0
for L in range(2, 6):
    for tup in itertools.product("AC", repeat=L):
        S = "".join(tup)
        pair, letter = exact_moments(S)
        for p in range(1, L):
            for a in "AC":
                for c in "AC":
                    if pair[(p, a, c)] != mu(S, p, a, c):
                        raise AssertionError("mu mismatch binary %s p=%d %s%s" % (S, p, a, c))
                    cases += 1
check(True, "[B] same for all binary truths L=2..5 (%d cases)" % cases)

cases = 0
for S in ("ACGT", "AAAA", "ACAC", "AACG", "TGCA", "AGCT"):
    L = len(S)
    pair, _ = exact_moments(S)
    for p in range(1, L):
        for a in SIGMA:
            for c in SIGMA:
                if pair[(p, a, c)] != mu(S, p, a, c):
                    raise AssertionError("mu mismatch L4 %s p=%d %s%s" % (S, p, a, c))
                cases += 1
check(True, "[B] same for six quaternary L=4 truths (%d cases)" % cases)

# ------------------------------------------------------------------ [C]
for L in range(2, 6):
    for tup in itertools.product(SIGMA, repeat=L):
        S = "".join(tup)
        r = rev(S)
        for p in range(1, L):
            ns = pair_counts(S, p)
            nr = pair_counts(r, p)
            for a in SIGMA:
                for c in SIGMA:
                    if nr.get((a, c), 0) != ns.get((c, a), 0):
                        raise AssertionError("reversal transpose fails %s p=%d" % (S, p))
                    if mu(r, p, a, c) != (ALPHA * ALPHA * L + ALPHA * BETA
                                          * (Counter(S)[a] + Counter(S)[c])
                                          + BETA2 * ns.get((c, a), 0)) / L:
                        raise AssertionError("mu reversal identity fails %s p=%d" % (S, p))
check(True, "[C] N_p(rev S)(a,c)=N_p(S)(c,a) and the mu identity, all DNA L=2..5")

# ------------------------------------------------------------------ [D]
# the note's literal formula versus the verifier's implementation
W435_LIT = None
SRC = open(__file__.replace("verify_506_x10_orient_audit.py",
                           "verify_506_x10_big_e16.py")).read()
_TREE = ast.parse(SRC)
_BIG = {}
for _node in _TREE.body:
    if (isinstance(_node, ast.Assign) and isinstance(_node.targets[0], ast.Name)
            and _node.targets[0].id in ("W", "W2")):
        _BIG[_node.targets[0].id] = ast.literal_eval(_node.value)
W435_LIT, W441_LIT = _BIG["W"], _BIG["W2"]

lit = sorted(lam_literal(W435_LIT))
ver = sorted(lam_verifier(W435_LIT))
check(sorted(lam_literal(W435_LIT)) == [1, 6, 9, 426, 429, 434],
      "[D] note's literal Lambda formula on W435 is [1,6,9,426,429,434] (recorded note value is [1,6,9,429,432,434])")
check(sorted({(-p) % 435 for p in lam_literal(W435_LIT)}) == sorted(lam_literal(W435_LIT)),
      "[D] the literal formula is itself symmetric (it adds d and -d), so its negation is itself")
check(sorted(lam_literal(rev(W435_LIT))) == [1, 3, 6, 429, 432, 434],
      "[D] but Lambda(rev W435) under the literal formula is [1,3,6,429,432,434] != Lambda(W435): Lemma 2.3 fails for it")
check(ver == [1, 6, 9, 429, 432, 434],
      "[D] the verifier's Lambda on W435 is [1,6,9,429,432,434], matching the note's recorded [E] value")
check(sorted({(-p) % 435 for p in ver}) == sorted(lam_verifier(rev(W435_LIT))),
      "[D] Lambda(rev W435) IS the negation of Lambda(W435) for the verifier's set (Lemma 2.3 holds for it)")

maxsize = 0
for L in range(2, 8):
    for tup in itertools.product(SIGMA, repeat=L):
        w = "".join(tup)
        maxsize = max(maxsize, len(lam_verifier(w)))
        rot = w[1:] + w[0]
        if lam_verifier(rot) != lam_verifier(w):
            raise AssertionError("Lambda not rotation-invariant %s" % w)
        if min(Counter(w).values()) == 1:
            if sorted({(-p) % L for p in lam_verifier(w)}) != sorted(lam_verifier(rev(w))):
                raise AssertionError("Lambda(rev) != negation of Lambda %s" % w)
            g, _ = gamma(w, lam_verifier(w))
            gr, _ = gamma(rev(w), lam_verifier(rev(w)))
            if g != gr:
                raise AssertionError("Gamma not reversal-invariant %s" % w)
check(maxsize <= 37, "[D] |Lambda| <= 37 on every DNA word L=2..7 (max seen %d); Lambda rotation-invariant" % maxsize)
check(sorted(lam_verifier("AAA")) == [1] and sorted({(-p) % 3 for p in lam_verifier("AAA")}) == [2],
      "[D] for non-SING AAA (L=3): Lambda={1} but -Lambda={2}, so Lemma 2.3 needs SING "
      "(with a singleton x, the predecessor of x is a different letter, so L-1 in Lambda)")
for w in (W435_LIT, W441_LIT, "C" + "A" * 15 + "G" + "A" * 16):
    check(len(lam_verifier(w)) <= 37, "[D] |Lambda| <= 37 on a named witness (L=%d)" % len(w))

# ------------------------------------------------------------------ [E]
# rational bounds on e and ln
def exp_partial(x, N):
    return sum(Fraction(x) ** k / _fact(k) for k in range(N + 1))


def _fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


E_LOWER = exp_partial(1, 20)
E_UPPER = E_LOWER + Fraction(1, _fact(21)) * Fraction(11, 10)   # tail < 1.1/(21!)
check(E_LOWER > Fraction(27, 10), "[E] e > 27/10 (rational partial sum)")
check(E_UPPER < Fraction(14, 5), "[E] e < 14/5 (rational partial sum with geometric tail)")
E7 = exp_partial(7, 40)
check(E7 > 1024, "[E] e^7 > 1024, hence ln 2 <= 7/10")
check(Fraction(27, 10) ** 8 > 1184, "[E] (27/10)^8 > 1184 and e > 27/10, hence ln 1184 < 8")

UNION = 2 * 37 * 16
check(UNION == 1184, "[E] pair union factor 2*37*16 = 1184")
check(UNION < Fraction(27, 10) ** 8, "[E] 1184 < (27/10)^8 < e^8, so ln 1184 <= 8")
ECOEF = TAU_COEF ** 2 * 100
for u in range(3, 60):
    if ECOEF * (u + 2) < Fraction(7, 10) * (u + 2) + 8:
        raise AssertionError("pair budget fails at u=%d" % u)
check(ECOEF > Fraction(7, 10),
      "[E] pairs: E=(196/675)^2*100*(u+2) >= (7/10)(u+2)+8 for u=3..59; slope %s > 7/10"
      % ECOEF)
for u in range(3, 60):
    if Fraction(75, 4) * (u + 2) < Fraction(7, 10) * (u + 2) + Fraction(21, 10):
        raise AssertionError("counts budget fails at u=%d" % u)
check(Fraction(75, 4) > Fraction(7, 10),
      "[E] counts: 75(u+2)/4 >= (7/10)(u+2)+21/10 for u=3..59")
check(Fraction(75, 4) * 5 >= Fraction(7, 10) * 5 + Fraction(21, 10),
      "[E] counts at u=3 survives; the difference is increasing in u")

# ------------------------------------------------------------------ [F]
check(Fraction(14, 5) ** 2 < 400, "[F] (14/5)^2 < 400 and e < 14/5, so ln L > 2 for L >= 400")
check(200 == 2 * 10 ** 10 * 10 ** -8, "[F] 200 = 2*10^10 * 10^-8, i.e. C = 2*10^10")
# With ln L > 2 the only content of 200L(u+2) <= 200L(u+ln L) is 2 <= ln L,
# already checked above; the factor 200 is the exact C*10^-8 comparison.

# ------------------------------------------------------------------ [G]
W33 = "C" + "A" * 15 + "G" + "A" * 16


def su_word(gpos):
    w = ["A"] * 2000
    for p, ch in gpos:
        w[p] = ch
    return "".join(w)


SU = su_word([(0, "T"), (100, "C"), (300, "G")])
SUp = su_word([(0, "T"), (100, "C"), (500, "G")])
for name, w in [("W33", W33), ("S_U", SU), ("S_U'", SUp)]:
    check(primitive(w) and not rot_eq(w, rev(w)),
          "[G] %s primitive and [S] != [rev S]" % name)
    check(Counter(w) == Counter(rev(w)), "[G] %s counts equal counts(rev)" % name)
    lam = lam_verifier(w)
    g, arg = gamma(w, lam)
    gr, argr = gamma(rev(w), lam_verifier(rev(w)))
    check(g == gr, "[G] %s Gamma(S)=Gamma(rev S)=%d (arg %s)" % (name, g, arg))
    check(sorted({(-p) % len(w) for p in lam}) == sorted(lam_verifier(rev(w))),
          "[G] %s Lambda(rev) = negation of Lambda(S)" % name)
for name, w, lag, val in [("W33", W33, 16, 1), ("S_U", SU, 100, 1)]:
    c = pair_counts(w, lag)
    diff = max(abs(c.get((a, b), 0) - c.get((b, a), 0)) for a in SIGMA for b in SIGMA)
    check(diff == val and lag in lam_verifier(w),
          "[G] %s: at lag %d the asymmetry is %d (witness lag in Lambda)" % (name, lag, diff))
    check(Fraction(BETA2 * diff, len(w)) == 3 * TAU_COEF / len(w),
          "[G] %s: mean gap beta^2*%d/L = 3 tau_L" % (name, diff))
for name, w in [("W435", W435_LIT), ("W441", W441_LIT)]:
    check(min(Counter(w).values()) == 1, "[G] %s SING (a letter occurs once)" % name)
    lam = lam_verifier(w)
    g, arg = gamma(w, lam)
    check(g == 8 and arg[0] == 1 and arg[1] == "A" and arg[2] == "C",
          "[G] %s Gamma = %d at %s" % (name, g, arg))
    check(sorted({(-p) % len(w) for p in lam}) == sorted(lam_verifier(rev(w))),
          "[G] %s Lambda(rev) = negation of Lambda(S)" % name)

# ------------------------------------------------------------------ [H]
check(full := all(pair_counts(SU, 100).get(key, 0) == pair_counts(SUp, 100).get(key, 0)
                  for key in set(pair_counts(SU, 100)) | set(pair_counts(SUp, 100))),
      "[H] S_U and S_U' have EQUAL full lag-100 pair matrices")
check(pair_counts(SUp, 400).get(("C", "G"), 0) == 1 and pair_counts(SU, 400).get(("C", "G"), 0) == 0,
      "[H] at lag 400, N(C,G) is 1 for S_U' and 0 for S_U")
check(400 in lam_verifier(SUp), "[H] 400 in Lambda(S_U') (candidate-derived)")
sep = [p for p in lam_verifier(SUp)
       if pair_counts(SU, p) != pair_counts(SUp, p)]
check(len(sep) > 1,
      "[H] the candidate lag set separates S_U/S_U' at several lags, not only 400: %s" % sep)

# ------------------------------------------------------------------ [I]
SSTAR = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
GSTAR = "GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA"
check(len(SSTAR) == len(GSTAR) == 33, "[I] obstruction pair length 33")
check(primitive(SSTAR) and primitive(GSTAR), "[I] both primitive")
check(Counter(SSTAR) == Counter(GSTAR) == Counter({"A": 28, "G": 4, "T": 1}),
      "[I] equal counts and SING via T")
check(not rot_eq(SSTAR, GSTAR), "[I] distinct classes")
LAMG = sorted(lam_verifier(GSTAR))
check(LAMG == [1, 5, 26, 32], "[I] Lambda(g*) = [1,5,26,32], got %s" % LAMG)
check(all(pair_counts(SSTAR, p) == pair_counts(GSTAR, p) for p in LAMG),
      "[I] pair matrices equal at every lag of Lambda(g*)")
check(all(mu(SSTAR, p, a, c) == mu(GSTAR, p, a, c)
          for p in LAMG for a in SIGMA for c in SIGMA),
      "[I] verifier centres mu_p identical for S* and g* at Lambda(g*)")
win16 = {"".join(SSTAR[(i + j) % 33] for j in range(16)) for i in range(33)}
check(len(win16) < 33 and min(Counter(SSTAR).values()) == 1,
      "[I] S* in SING but not H^(16) (%d distinct 16-windows)" % len(win16))


def triple_counts(w, p, q):
    n = len(w)
    c = Counter()
    for i in range(n):
        c[(w[i], w[(i + p) % n], w[(i + p + q) % n])] += 1
    return c


check(triple_counts(SSTAR, 1, 5) != triple_counts(GSTAR, 1, 5),
      "[I] ordered triples at (1,5) separate S* from g*")

# ------------------------------------------------------------------ [J]
hits_total = 0
hits3 = 0
for L in range(8, 11):
    for tup in itertools.product("ACG", repeat=L):
        w = "".join(tup)
        if rot_eq(w, rev(w)) or not primitive(w):
            continue
        ok = True
        for p in range(1, L):
            c = pair_counts(w, p)
            for a in "ACG":
                for b in "ACG":
                    if c.get((a, b), 0) != c.get((b, a), 0):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            hits_total += 1
            if set(w) == set("ACG"):
                hits3 += 1
check(hits3 == 288 and hits_total == 3132,
      "[J] ternary census L=8..10: %d three-letter hits, %d hits total" % (hits3, hits_total))
CW = "GACAGAAAAAGAAAGAACAA"
check(primitive(CW) and not rot_eq(CW, rev(CW)), "[J] CW primitive, reversal class distinct")
check(all(pair_counts(CW, p).get((a, b), 0) == pair_counts(CW, p).get((b, a), 0)
          for p in range(1, len(CW)) for a in SIGMA for b in SIGMA),
      "[J] CW: N_p(a,c) = N_p(c,a) at EVERY lag")
check(min(Counter(CW).values()) > 1, "[J] CW not SING (step 2 does reject it)")

# ------------------------------------------------------------------ [K]
# (1) all-lag-symmetric SING words are rotations of their reversals
bad = 0
for L in range(2, 8):
    for tup in itertools.product(SIGMA, repeat=L):
        w = "".join(tup)
        if min(Counter(w).values()) != 1:
            continue
        if all(pair_counts(w, p).get((a, b), 0) == pair_counts(w, p).get((b, a), 0)
               for p in range(1, L) for a in SIGMA for b in SIGMA):
            if not rot_eq(w, rev(w)):
                bad += 1
check(bad == 0, "[K] every SING all-lag-symmetric word L=2..7 is a rotation of its reversal")
# (2) the Lambda-restricted version does occur, at L = 400
S400 = "AACACGC" + "A" * 393
check(len(S400) == 400 and primitive(S400) and min(Counter(S400).values()) == 1,
      "[K] S=AACACGC A^393 is a primitive SING truth at L=400")
check(not rot_eq(S400, rev(S400)), "[K] [S] != [rev S] for S=AACACGC A^393")
LAM400 = lam_verifier(S400)
g400, arg400 = gamma(S400, LAM400)
check(len(LAM400) == 4 and g400 == 0,
      "[K] Gamma(S)=0 on Lambda(S)=%s: the pair test cannot reject the reversal rival" % LAM400)
check(all(pair_counts(S400, p) == pair_counts(rev(S400), p)
          for p in lam_verifier(rev(S400))),
      "[K] pair matrices at Lambda(rev S) coincide for S and rev S, so their centres are equal")

# ------------------------------------------------------------------ [L]
# Seeded Monte Carlo, EVIDENCE ONLY; no decision above uses it.
import random
rng = random.Random(506)
n_mc = 2000
vals = []
for _ in range(n_mc):
    r = rng.randrange(33)
    y = []
    for i in range(33):
        s = W33[(i + r) % 33]
        if rng.random() < 1.0 / 20.0:
            s = rng.choice([c for c in SIGMA if c != s])
        y.append(s)
    vals.append(sum(1 for i in range(33) if y[i] == "C" and y[(i + 16) % 33] == "G") / 33.0)
emp = sum(vals) / n_mc
mean_exact = float(mu(W33, 16, "C", "G"))
var = sum((v - emp) ** 2 for v in vals) / n_mc
sd = (var / n_mc) ** 0.5
check(abs(emp - mean_exact) <= 6 * sd + 1e-12,
      "[L] MC evidence only: empirical F_16(C,G)=%.6f vs exact mean %.6f (6sd=%.6f)"
      % (emp, mean_exact, 6 * sd))

print("all checks passed (%d recorded checks)" % CHECKS)
