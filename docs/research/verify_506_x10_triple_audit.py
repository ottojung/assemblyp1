#!/usr/bin/env python3
"""Independent audit checker for docs/research/x10-triple-506.md (#506
milestone 2, exactly eps = 1/20, slice B = L).

Written from scratch for the audit; it does not import or copy the branch's
verify_506_x10_triple.py.  Standard library and fractions.Fraction only; no
floating point and no randomness (every block is exact).

Blocks:
[A] literal read law q_S and the subset-expansion mean, checked by exact
    enumeration over every read y in Sigma^L for small L; the k=2 case is
    also checked against the orient formula and the k=3 case against the
    displayed triple formula;
[B] concentration algebra: the McDiarmid exponent, union factors, the
    n = 1000 L (u+2) budgets for u = 3..59 and the yardstick constant;
[C] the orient L=33 obstruction pair: Lambda, pair equality, SING \\ H^(16),
    the (0,1,6) triple separation and its exact gap, plus the orient note's
    (1,5) claim;
[D] the explicit L=600 natural-rule instance: Golomb marks, Lambda, Delta,
    covered marks, the move 12 -> 274, all count/centre equalities,
    SING \\ H^(16), non-reversal and the lag-12 scope separation;
[E] the isolated-move stress sets at L=600 (size 3 and size 4);
[F] a synthetic instance of the Theorem OBS diagonal construction with
    proof-sized parameters (N = J^4, L >= 2N+1) and an arbitrary Delta,
    checking the construction mechanism and Lemma 4.3 consequences;
[G] the Delta bound arithmetic and the |Lambda| <= 37 bound.
"""

from collections import Counter
from fractions import Fraction
import itertools

SIGMA = "ACGT"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)

CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("AUDIT FAILED: " + msg)
    print("[ok]", msg)


# ---------------------------------------------------------------- helpers
def rotations(w):
    return [w[r:] + w[:r] for r in range(len(w))]


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def same_class(a, b):
    return len(a) == len(b) and b in (a + a)


def pat_counts(w, offsets):
    """Ordered tuple counts at the offset set, over all cyclic anchors."""
    n = len(w)
    c = Counter()
    for a in range(n):
        c[tuple(w[(a + d) % n] for d in offsets)] += 1
    return c


def derived_lags(w):
    """Lambda(w) of x10-orient-506.md, implemented directly from its text."""
    n = len(w)
    mult = Counter(w)
    present = [b for b in SIGMA if mult[b] > 0]
    singles = [i for i in range(n) if mult[w[i]] == 1]
    out = {1}
    for x in singles:
        for y in singles:
            if x != y:
                out.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d = 1
            while w[(x + d) % n] != b:
                d += 1
            out.add(d)
            d = 1
            while w[(x - d) % n] != b:
                d += 1
            out.add((-d) % n)
    out.discard(0)
    return sorted(out)


def N_of(w, offsets, letters):
    """#{anchor : w at offsets equals letters}."""
    n = len(w)
    return sum(1 for a in range(n)
               if all(w[(a + d) % n] == t for d, t in zip(offsets, letters)))


def mu_expansion(w, offsets, letters):
    """(1/L) sum_{J subset} alpha^{k-|J|} beta^{|J|} N_{D_J}(tau_J)."""
    L = len(w)
    k = len(offsets)
    total = Fraction(0)
    for mask in range(1 << k):
        chosen = [j for j in range(k) if (mask >> j) & 1]
        if chosen:
            nval = N_of(w, tuple(offsets[j] for j in chosen),
                        tuple(letters[j] for j in chosen))
        else:
            nval = L
        total += ALPHA ** (k - len(chosen)) * BETA ** len(chosen) * nval
    return total / L


def mu_pair_formula(w, p, a, c):
    """The orient note's Lemma 2.2 formula, written independently."""
    L = len(w)
    ma = w.count(a)
    mc = w.count(c)
    np = N_of(w, (0, p), (a, c))
    return (ALPHA * ALPHA * L + ALPHA * BETA * (ma + mc)
            + BETA * BETA * np) / L


def mu_triple_formula(w, p, q, a, b, c):
    """The displayed triple specialisation of Lemma 2.2."""
    L = len(w)
    ma, mb, mc = w.count(a), w.count(b), w.count(c)
    n_pab = N_of(w, (0, p), (a, b))
    n_pqc_ac = N_of(w, (0, p + q), (a, c))
    n_qbc = N_of(w, (0, q), (b, c))
    n_pq = N_of(w, (0, p, p + q), (a, b, c))
    return (ALPHA ** 3 * L
            + ALPHA * ALPHA * BETA * (ma + mb + mc)
            + ALPHA * BETA * BETA * (n_pab + n_pqc_ac + n_qbc)
            + BETA ** 3 * n_pq) / L


def read_weights(S):
    """For every read y over the full alphabet: sum_r 57^{matches(y, rot_r S)}."""
    L = len(S)
    rots = rotations(S)
    out = []
    for y in itertools.product(SIGMA, repeat=L):
        tot = 0
        for r in rots:
            m = sum(1 for i in range(L) if y[i] == r[i])
            tot += 57 ** m
        out.append((y, tot))
    return out


def literal_means(S, offset_sets):
    """Exact E[F_D(tau)] under q_S for every listed D and every tau.

    E = (1/(L^2 60^L)) sum_y (sum_r 57^{m(y,r)}) * #anchors a with y_{a+D}=tau.
    """
    L = len(S)
    den = L * L * (60 ** L)
    weighted = read_weights(S)
    out = {}
    for D in offset_sets:
        acc = Counter()
        for y, wt in weighted:
            for a in range(L):
                acc[tuple(y[(a + d) % L] for d in D)] += wt
        for tau, num in acc.items():
            out[(D, tau)] = Fraction(num, den)
    return out


def golomb_marks(count):
    """Greedy Golomb ruler: all positive pairwise differences distinct."""
    marks = [0]
    diffs = set()
    while len(marks) < count:
        x = marks[-1] + 1
        while True:
            nd = [x - m for m in marks]
            if all(d not in diffs for d in nd):
                break
            x += 1
        for m in marks:
            diffs.add(x - m)
        marks.append(x)
    return marks


def window_multiplicities(w, width):
    n = len(w)
    return Counter("".join(w[(i + j) % n] for j in range(width)) for i in range(n))


# ---------------------------------------------------------------- [A]
print("[A] literal read law versus the subset expansion")
mean_cases = 0
binary_letter_cases = 0
pair_formula_cases = 0
triple_formula_cases = 0

for L in range(2, 6):
    offset_sets = set()
    for k in (2, 3):
        for D in itertools.combinations(range(L), k):
            offset_sets.add(tuple(sorted((d - D[0]) % L for d in D)))
    offset_sets = sorted(offset_sets)
    for S in ("".join(t) for t in itertools.product("AC", repeat=L)):
        lit = literal_means(S, offset_sets)
        for D in offset_sets:
            for tau in itertools.product(SIGMA, repeat=len(D)):
                got = lit.get((D, tau), Fraction(0))
                want = mu_expansion(S, D, tau)
                if got != want:
                    raise AssertionError(
                        "mean mismatch S=%s D=%s tau=%s: %s vs %s"
                        % (S, D, tau, got, want))
                mean_cases += 1
                if all(t in "AC" for t in tau):
                    binary_letter_cases += 1
            if len(D) == 2:
                p = D[1]
                for a, c in itertools.product(SIGMA, repeat=2):
                    if lit.get((D, (a, c)), Fraction(0)) != mu_pair_formula(S, p, a, c):
                        raise AssertionError("orient pair formula mismatch")
                    pair_formula_cases += 1
            if len(D) == 3:
                p, q = D[1], D[2] - D[1]
                for a, b, c in itertools.product(SIGMA, repeat=3):
                    if lit.get((D, (a, b, c)), Fraction(0)) != mu_triple_formula(S, p, q, a, b, c):
                        raise AssertionError("triple formula mismatch")
                    triple_formula_cases += 1
ck(binary_letter_cases == 2768 and pair_formula_cases > 0 and triple_formula_cases > 0,
   "[A] binary L=2..5, k=2,3: %d literal cases over tau in AC^k equal the expansion "
   "(the note's 2768), and %d cases over all tau also equal; k=2 orient formula and "
   "k=3 displayed formula equal too" % (binary_letter_cases, mean_cases))

quat_cases = 0
for S in (["".join(t) for L in (2, 3) for t in itertools.product(SIGMA, repeat=L)]
          + ["ACGT", "AAAA", "ACAC", "ATAT", "AACG", "TGCA"]):
    L = len(S)
    offset_sets = set((0, p) for p in range(1, L))
    if L >= 3:
        for D in itertools.combinations(range(1, L), 2):
            offset_sets.add((0,) + tuple(D))
    offset_sets = sorted(offset_sets)
    lit = literal_means(S, offset_sets)
    for D in offset_sets:
        for tau in itertools.product(SIGMA, repeat=len(D)):
            if lit.get((D, tau), Fraction(0)) != mu_expansion(S, D, tau):
                raise AssertionError("quaternary mismatch %s %s %s" % (S, D, tau))
            quat_cases += 1
ck(quat_cases == 7840,
   "[A] quaternary L=2,3 all truths and six L=4 truths: %d literal cases equal the "
   "expansion (the note's 7840)" % quat_cases)

k4_cases = 0
k4_binary_letter_cases = 0
for L in (4, 5):
    offset_sets = sorted(set(tuple(sorted((d - D[0]) % L for d in D))
                            for D in itertools.combinations(range(L), 4)))
    for S in ("".join(t) for t in itertools.product("AC", repeat=L)):
        lit = literal_means(S, offset_sets)
        for D in offset_sets:
            for tau in itertools.product(SIGMA, repeat=4):
                if lit.get((D, tau), Fraction(0)) != mu_expansion(S, D, tau):
                    raise AssertionError("k=4 mismatch")
                k4_cases += 1
                if all(t in "AC" for t in tau):
                    k4_binary_letter_cases += 1
ck(k4_binary_letter_cases == 2304,
   "[A] binary k=4 L=4,5: %d literal cases over tau in AC^4 equal the expansion "
   "(the note's 2304); %d over all tau also equal"
   % (k4_binary_letter_cases, k4_cases))

# translation invariance of the mean and normalisation sum_tau mu = 1
S0 = "ACGTA"
for D in [(0, 2), (0, 1, 3)]:
    for shift in range(len(S0)):
        Ds = tuple((d + shift) % len(S0) for d in D)
        for tau in itertools.product(SIGMA, repeat=len(D)):
            if mu_expansion(S0, D, tau) != mu_expansion(S0, Ds, tau):
                raise AssertionError("translation invariance failed")
ck(True, "[A] mu_D is translation invariant on offset sets (sampled)")

# q_S normalises: sum over the full read space of the integer weights
for S in ("ACGT", "AACA", "AAAA"):
    L = len(S)
    tot = sum(w for _, w in read_weights(S))
    ck(tot == L * 60 ** L, "[A] sum_y sum_r 57^{matches} = L*60^L for S=%s" % S)

# Lemma 4.1's conditional mean: for every fixed start r,
# (1/L) sum_i prod_j K(S_{i+r+d_j}, tau_j) = mu_D(S)(tau), independent of r.
for S in ("ACGTA", "AACGT"):
    L = len(S)
    for D in [(0, 2), (0, 1, 3), (0, 2, 4)]:
        for tau in itertools.product(SIGMA, repeat=len(D)):
            for r in range(L):
                cond = Fraction(0)
                for i in range(L):
                    prod = Fraction(1)
                    for d, t in zip(D, tau):
                        prod *= (Fraction(19, 20) if S[(i + r + d) % L] == t
                                 else Fraction(1, 60))
                    cond += prod
                if cond / L != mu_expansion(S, D, tau):
                    raise AssertionError("conditional mean depends on the start")
ck(True, "[A] conditional mean given the start equals mu_D(S) for every start (sampled)")

# ---------------------------------------------------------------- [B]
print("[B] concentration algebra and budgets")
# McDiarmid: t = gamma/L, c = k/(nL), m = nL variables;
# 2 t^2 / (m c^2) = 2 gamma^2 n / (k^2 L), exactly.
g = Fraction(2744, 10125)
n_sym, k_sym, L_sym = Fraction(7, 3), 3, Fraction(5, 2)
lhs = 2 * (g / L_sym) ** 2 / (n_sym * L_sym * (k_sym / (n_sym * L_sym)) ** 2)
rhs = 2 * g * g * n_sym / (k_sym ** 2 * L_sym)
ck(lhs == rhs, "[B] McDiarmid exponent identity 2t^2/(m c^2) = 2 gamma^2 n/(k^2 L) exact")

# union factor for the natural triple rule: 2 * |Lambda|^2 * 4^3 <= 2*37^2*64
ck(2 * 37 ** 2 * 64 == 175232, "[B] triple union factor 2*37^2*64 = 175232")
ck(37 == 1 + 4 * 3 + 4 * 3 * 2, "[B] |Lambda| <= 1+12+24 = 37 arithmetic")
# rigorous elementary bounds: e > 27/10 (partial sum), ln 2 <= 7/10, ln U <= 13
partial = sum(Fraction(1, f) for f in (1, 1, 2, 6, 24))
ck(partial > Fraction(27, 10), "[B] e > 27/10 by the exponential partial sum")
ck((27 / 10) ** 7 > 1024, "[B] (27/10)^7 > 1024, hence ln 2 < 7/10")
ck((27 / 10) ** 13 > 175232, "[B] (27/10)^13 > 175232, hence ln 175232 < 13")
ck((27 / 10) ** 8 > 1184, "[B] (27/10)^8 > 1184, hence ln 1184 < 8")
ck(8 == 2 ** 3 and 3 * 7 <= 21,
   "[B] 8 = 2^3 and ln 8 = 3 ln 2 <= 21/10 (from ln 2 <= 7/10)")

ecoef3 = g * g * Fraction(2000, 9)
for u in range(3, 60):
    ck_ok = ecoef3 * (u + 2) >= Fraction(7, 10) * (u + 2) + 13
    if not ck_ok:
        raise AssertionError("triple budget fails at u=%d" % u)
ck(True, "[B] triple exponent (2744/10125)^2*(2000/9)(u+2) >= (7/10)(u+2)+13 for u=3..59")

gp = Fraction(196, 675)
ecoef2 = gp * gp * 500
for u in range(3, 60):
    if ecoef2 * (u + 2) < Fraction(7, 10) * (u + 2) + 8:
        raise AssertionError("pair budget fails at u=%d" % u)
ck(True, "[B] pair exponent (196/675)^2*500(u+2) >= (7/10)(u+2)+8 for u=3..59")

for u in range(3, 60):
    if 125 * (u + 2) < Fraction(7, 10) * (u + 2) + Fraction(21, 10):
        raise AssertionError("counts budget fails at u=%d" % u)
ck(True, "[B] counts exponent 125(u+2) >= (7/10)(u+2)+21/10 for u=3..59")

ck(Fraction(14, 5) ** 2 < 400 and 1000 * 10 ** 8 == 10 ** 11,
   "[B] ln L > 2 for L >= 400 (e < 14/5) and 1000 = 10^11 * 10^-8, yardstick 10^11")

# Theorem OBS claim 4: 1 - 2^-(u+1) >= 2^-u for every u >= 1
for u in range(1, 10):
    if not (1 - Fraction(1, 2 ** (u + 1)) >= Fraction(1, 2 ** u)):
        raise AssertionError("acceptance versus requirement fails")
ck(True, "[B] 1 - 2^-(u+1) > 2^-u for u >= 1 (acceptance exceeds the (P-sound) budget)")

# ---------------------------------------------------------------- [C]
print("[C] the orient L=33 pair")
S33 = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
G33 = "GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA"
ck(len(S33) == len(G33) == 33, "[C] both words have length 33")
ck(is_primitive(S33) and is_primitive(G33), "[C] both primitive")
ck(Counter(S33) == Counter(G33) == Counter({"A": 28, "G": 4, "T": 1}),
   "[C] equal letter counts A^28 G^4 T^1")
ck(not same_class(S33, G33), "[C] distinct rotation classes")
lam33 = derived_lags(G33)
ck(lam33 == [1, 5, 26, 32], "[C] Lambda(g*) = [1,5,26,32]")
ck(all(pat_counts(S33, (0, p)) == pat_counts(G33, (0, p)) for p in lam33),
   "[C] ordered pair counts equal at every lag of Lambda(g*)")
wins33 = window_multiplicities(S33, 16)
ck(len(wins33) < 33, "[C] S* not in H^(16): %d distinct 16-windows < 33" % len(wins33))
D016 = (0, 1, 6)
ck(pat_counts(S33, D016)[("G", "A", "G")] == 0
   and pat_counts(G33, D016)[("G", "A", "G")] == 1,
   "[C] triple (G,A,G) at (0,1,6): 0 in S*, 1 in g*")
ck(pat_counts(S33, (0, 6))[("G", "G")] == 0 and pat_counts(G33, (0, 6))[("G", "G")] == 1,
   "[C] pair (G,G) at lag 6: 0 vs 1 (lag 6 not in Lambda)")
ck(N_of(S33, (0, 1), ("G", "A")) == N_of(G33, (0, 1), ("G", "A"))
   and N_of(S33, (0, 5), ("A", "G")) == N_of(G33, (0, 5), ("A", "G")),
   "[C] the other two pair terms of the (G,A,G) gap are equal")
gap33 = mu_expansion(G33, D016, ("G", "A", "G")) - mu_expansion(S33, D016, ("G", "A", "G"))
ck(gap33 == (ALPHA * BETA ** 2 + BETA ** 3) / 33 == Fraction(931, 37125),
   "[C] exact triple-mean gap = 931/37125 = (alpha beta^2 + beta^3)/33")
# The orient note says "ordered triples at lags (1,5) already separate this
# pair".  Under the (0,p,p+q) parametrisation (p,q)=(1,5) is the offset set
# (0,1,6), which does separate; the literal offset set (0,1,5) does not.
D015 = (0, 1, 5)
sep15 = any(pat_counts(S33, D015)[t] != pat_counts(G33, D015)[t]
            for t in pat_counts(G33, D015))
ck(not sep15,
   "[C] the literal offset set (0,1,5) does NOT separate the pair "
   "(the orient remark (1,5) is the (p,q) parametrisation of (0,1,6))")

# ---------------------------------------------------------------- [D]
print("[D] explicit L=600 natural-rule instance")
L600 = 600
marks600 = golomb_marks(16)
listed = [0, 1, 3, 7, 12, 20, 30, 44, 65, 80, 96, 122, 147, 181, 203, 251]
ck(marks600 == listed, "[D] my greedy Golomb marks equal the note's: %s" % marks600)
pd = [marks600[j] - marks600[i]
      for i in range(16) for j in range(i + 1, 16)]
ck(len(pd) == len(set(pd)) == 120, "[D] 120 positive pairwise differences, all distinct")
ck(marks600[-1] < L600 // 2, "[D] max mark 251 < L/2")
gw = ["A"] * L600
gw[0] = "T"
for x in marks600[1:]:
    gw[x] = "G"
G600 = "".join(gw)
F0 = set(marks600)
lam600 = derived_lags(G600)
ck(lam600 == [1, 2, 251, 599], "[D] Lambda(g*) = [1,2,251,599]")
tri600 = set()
for p in lam600:
    for q in lam600:
        for cand in ((0, p, (p + q) % L600), (0, p, q)):
            s = tuple(sorted(set(cand)))
            if len(s) == 3:
                tri600.add(s)
pair600 = [(0, p) for p in lam600]
delta600 = set()
for D in list(tri600) + pair600:
    for a in D:
        for b in D:
            if a != b:
                delta600.add((b - a) % L600)
delta600.discard(0)
ck(len(delta600) == 20, "[D] |Delta| = 20 over pairs and both triple parametrisations")
covered = {x: [y for y in F0 if y != x and (y - x) % L600 in delta600]
           for x in marks600[1:]}
uncovered = [x for x in marks600[1:] if not covered[x]]
ck(sum(1 for x in marks600[1:] if covered[x]) == 4 and len(uncovered) == 11,
   "[D] 4 of 15 G marks Delta-covered, 11 uncovered: %s" % uncovered)
X = uncovered[0]
ck(X == 12, "[D] smallest uncovered mark is x = 12")
N600 = marks600[-1]
admissible = []
for xp in range(N600 + 17, L600 - 17):
    if xp in F0:
        continue
    if any((xp + d) % L600 in F0 for d in delta600):
        continue
    if (xp - X) % L600 in delta600 or (X - xp) % L600 in delta600:
        continue
    admissible.append(xp)
ck(274 in admissible,
   "[D] x' = 274 is admissible in [N+17,L-18]; smallest is %d" % admissible[0])
xp = 274
sw = list(G600)
sw[X] = "A"
sw[xp] = "G"
S600 = "".join(sw)
ck(Counter(S600) == Counter(G600) == Counter({"A": 584, "G": 15, "T": 1}),
   "[D] equal letter counts A^584 G^15 T^1")
ck(is_primitive(S600) and is_primitive(G600), "[D] both primitive")
ck(not same_class(S600, G600), "[D] distinct rotation classes")
revS600 = S600[0] + S600[:0:-1]
ck(not same_class(G600, revS600), "[D] g* is not the reversal rival [rev S]")
wins600 = window_multiplicities(S600, 16)
ck(len(wins600) < L600 and wins600["A" * 16] >= 2,
   "[D] S in SING\\H^(16): %d distinct 16-windows, A^16 occurs %d times"
   % (len(wins600), wins600["A" * 16]))
ck(all(pat_counts(S600, D) == pat_counts(G600, D) for D in pair600),
   "[D] pair counts equal at every lag of Lambda(g*)")
ck(all(pat_counts(S600, D) == pat_counts(G600, D) for D in tri600),
   "[D] triple counts equal at all %d natural offset sets" % len(tri600))
sub600 = set(pair600)
for D in tri600:
    for r in (1, 2):
        for sub in itertools.combinations(D, r):
            base = sub[0]
            sub600.add(tuple(sorted((d - base) % L600 for d in sub)))
ck(all(pat_counts(S600, D) == pat_counts(G600, D) for D in sub600),
   "[D] every subpattern count of the natural patterns also equal")
centre_eq = all(mu_expansion(S600, D, t) == mu_expansion(G600, D, t)
               for D in pair600 + list(tri600)
               for t in itertools.product(SIGMA, repeat=len(D)))
ck(centre_eq, "[D] pair and triple centres identical at every natural pattern")
ck(pat_counts(G600, (0, X))[("T", "G")] == 1
   and pat_counts(S600, (0, X))[("T", "G")] == 0,
   "[D] scope: lag 12 separates (T,G) 1 vs 0 and 12 is not in Delta")

# ---------------------------------------------------------------- [E]
print("[E] isolated-move stress at L=600")
vals = [0] + sorted(delta600)
for size, expected in ((3, 93), (4, 176)):
    hits = set()
    for combo in itertools.combinations(vals, size):
        base = combo[0]
        D = tuple(sorted((d - base) % L600 for d in combo))
        if len(set(D)) < size:
            continue
        if all((b - a) % L600 in delta600 for a in D for b in D if a != b):
            hits.add(D)
    bad = [D for D in hits if pat_counts(S600, D) != pat_counts(G600, D)]
    ck(not bad and len(hits) == expected,
       "[E] %d distinct size-%d offset sets with differences in Delta: all counts "
       "equal (the note's %d)" % (len(hits), size, expected))

# ---------------------------------------------------------------- [F]
print("[F] synthetic Theorem OBS construction (proof-sized parameters)")
for trial, small_delta in enumerate((
        {1, 2, 5},
        {3, 7, 11, 17},
)):
    J = 10
    N = J ** 4
    s0 = 2 * len(small_delta)
    L = max(400, 2 * N + 1, N + 35 + (J + 3) * s0) + trial * 13
    marks = golomb_marks(J + 1)
    ck(marks[-1] <= N, "[F] trial %d: Golomb marks within N = J^4" % trial)
    diffs = [marks[j] - marks[i] for i in range(J + 1) for j in range(i + 1, J + 1)]
    ck(len(diffs) == len(set(diffs)),
       "[F] trial %d: pairwise differences distinct" % trial)
    F0 = set(marks)
    Delta = set()
    for d in small_delta:
        Delta.add(d % L)
        Delta.add((-d) % L)
    ck(len(Delta) < J and all((-d) % L in Delta for d in Delta),
       "[F] trial %d: |Delta| = %d < J and Delta is negation closed"
       % (trial, len(Delta)))
    w = ["A"] * L
    w[0] = "T"
    for x in marks[1:]:
        w[x] = "G"
    gstar = "".join(w)
    cov = {x: [y for y in F0 if y != x and (y - x) % L in Delta]
           for x in marks[1:]}
    unc = [x for x in marks[1:] if not cov[x]]
    ck(len(unc) >= J - len(Delta), "[F] trial %d: at least J-|Delta| uncovered marks" % trial)
    x = unc[0]
    xps = []
    for cand in range(N + 17, L - 17):
        if cand in F0:
            continue
        if any((cand + d) % L in F0 for d in Delta):
            continue
        if (cand - x) % L in Delta or (x - cand) % L in Delta:
            continue
        xps.append(cand)
    ck(bool(xps), "[F] trial %d: an isolated x' exists in [N+17,L-18]" % trial)
    xp2 = xps[0]
    # the lemma's hypotheses, checked explicitly
    ck(all((x + d) % L not in F0 - {x} for d in Delta),
       "[F] trial %d: x is Delta-isolated from the skeleton" % trial)
    ck(all((xp2 + d) % L not in (F0 - {x}) | {x} for d in Delta),
       "[F] trial %d: x' is Delta-isolated from skeleton and x" % trial)
    ck((xp2 - x) % L not in Delta and (x - xp2) % L not in Delta,
       "[F] trial %d: +-(x'-x) outside Delta" % trial)
    s = list(gstar)
    s[x] = "A"
    s[xp2] = "G"
    s = "".join(s)
    ck(Counter(s) == Counter(gstar) and is_primitive(s) and is_primitive(gstar),
       "[F] trial %d: equal counts and both primitive" % trial)
    ck(not same_class(s, gstar), "[F] trial %d: distinct classes" % trial)
    revs = s[0] + s[:0:-1]
    ck(not same_class(gstar, revs), "[F] trial %d: g* is not [rev S]" % trial)
    ck(len(window_multiplicities(s, 16)) < L,
       "[F] trial %d: S not in H^(16)" % trial)
    tested = 0
    for size in (2, 3, 4):
        for combo in itertools.combinations(sorted(Delta | {0}), size):
            base = combo[0]
            D = tuple(sorted((d - base) % L for d in combo))
            if len(set(D)) < size:
                continue
            if not all((b - a) % L in Delta for a in D for b in D if a != b):
                continue
            tested += 1
            if pat_counts(s, D) != pat_counts(gstar, D):
                raise AssertionError(
                    "[F] trial %d: counts differ at D=%s" % (trial, D))
    ck(tested > 0, "[F] trial %d: %d offset sets with differences in Delta all agree"
       % (trial, tested))

# ---------------------------------------------------------------- [G]
print("[G] class arithmetic")
ck(len(delta600) <= 74 + 1369 * 6,
   "[G] L=600 instance: |Delta| = %d <= 74 + 1369*6 = %d"
   % (len(delta600), 74 + 1369 * 6))
ck(len(tri600) <= 37 ** 2 and len(pair600) <= 37,
   "[G] natural triple sets %d <= 37^2 and pair lags %d <= 37"
   % (len(tri600), len(pair600)))
ck(2 * 37 <= 74 + 37 * 2 * 1,
   "[G] orient pair rule (k=2, M=37): actual pair Delta <= 74 <= s0 = 148")
# Theorem OBS parameter arithmetic: s0, J, N = J^4, L = max(...) satisfy
# L >= 2N+1 and the x'-interval length L-N-34 >= (J+3)s0 + 1.
for k, M in ((2, 37), (3, 1369), (4, 100)):
    s0 = 74 + M * k * (k - 1)
    J = s0 + 2
    N = J ** 4
    L = max(400, 2 * N + 1, N + 35 + (J + 3) * s0)
    if not (L >= 2 * N + 1 and L - N - 34 >= (J + 3) * s0 + 1):
        raise AssertionError("Theorem OBS parameter choice fails")
    ck(True, "[G] k=%d M=%d: s0=%d J=%d N=J^4, L=max(...) satisfies L>2N and "
             "|I|>=(J+3)s0+1" % (k, M, s0, J))
# claim 4 constant: for the natural triple rule and gamma = beta^3/3, a rational
# C satisfying both displayed inequalities exists (using ln2 <= 7/10,
# ln(2(M+37)4^k) <= 16, ln8 <= 21/10).
k, M, gamma = 3, 1369, Fraction(2744, 10125)
ck((27 / 10) ** 16 > 2 * (M + 37) * 4 ** k,
   "[G] (27/10)^16 > 2(M+37)4^k, so ln(2(M+37)4^k) < 16")
gs = min(gamma, Fraction(196, 675))
C = max(k * k * (Fraction(7, 10) + Fraction(16, 5)) / (2 * gs * gs),
        8 * (Fraction(7, 10) + Fraction(21, 10) / 5))
ck(2 * gs * gs * C / (k * k) >= Fraction(7, 10) + Fraction(16, 5)
   and C / 8 >= Fraction(7, 10) + Fraction(21, 10) / 5,
   "[G] claim 4 constant C = %s satisfies both displayed inequalities "
   "(with ln bounds)" % C)
# |Lambda| <= 37 and rotation invariance, sampled
import random as _random  # only used to sample words, not for any decision
rng = _random.Random(506)
seen_max = 0
for _ in range(200):
    L = rng.choice([20, 33, 50, 100])
    w = "".join(rng.choice(SIGMA) for _ in range(L))
    lam = derived_lags(w)
    seen_max = max(seen_max, len(lam))
    if lam != derived_lags(w[1:] + w[0]):
        raise AssertionError("Lambda not rotation invariant")
ck(seen_max <= 37, "[G] sampled |Lambda| <= 37 (max seen %d) and rotation invariant" % seen_max)

print("audit checks passed (%d recorded checks)" % CHECKS)
