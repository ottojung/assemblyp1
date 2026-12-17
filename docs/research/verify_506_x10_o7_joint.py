#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o7-joint-506.md (#506, milestone 2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Every claimed number is recomputed here.

The two-run pair is S_L = A^(L+5) C (length L+6) and
g_L = A^(L+12) C A^(L-2) C (length 2L+12); w = A^L and T(g) is the set of
length-L windows of g_L.  For a read Y the mismatch count is
k(Y,w) = #{i : Y_i != w_i}.

Blocks:
  [A] the window set T(g): |T(g)| = L+2 and its explicit shape;
  [B] the exact support theorem: the ternary parametrisation of
      (k(Y,w))_{w in T(g)} is injective with image of size 3^L;
  [C] the exact per-read joint law at L = 4, 5 by two independent methods
      (position convolution and brute force over all 4^L reads);
  [D] the product-of-marginals comparison: exact TV and product mass on
      the joint support, L = 4..8;
  [E] exact Hellinger lower brackets, L = 4..6;
  [F] the corrected Hellinger product identity and the two-atom witness;
  [G] the two-coordinate band |k(Y,C A^(L-2) C) - k(Y,A^L)| <= 2;
  [H] the arithmetic of the general theorem (constants at L = 10^5);
  [I] exact pairwise correlations (mixed signs), L = 4..8;
  [J] the exact n = 1 box-gap table at L = 4 (joint vs product law).
"""

import math
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product

ALPHA = "ACGT"
CHECKS = 0


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        print("FAIL: " + message)
        sys.exit(1)


def windows(word, L):
    h = len(word)
    return ["".join(word[(t + i) % h] for i in range(L)) for t in range(h)]


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def T_order(L):
    """Canonical order: A^L, then A^a C A^(L-1-a) for a = 0..L-1, then C A^(L-2) C."""
    out = ["A" * L]
    out += ["A" * a + "C" + "A" * (L - 1 - a) for a in range(L)]
    out += ["C" + "A" * (L - 2) + "C"]
    return out


def per_read_joint(x, T, L):
    """Exact law of (k(Y,w))_{w in T} for one read from the circular truth x."""
    h = len(x)
    counts = defaultdict(int)
    for v in windows(x, L):
        counts[v] += 1
    K = len(T)
    joint = defaultdict(Fraction)
    for v, c in counts.items():
        pv = Fraction(c, h)
        dist = {tuple([0] * K): Fraction(1)}
        for i in range(L):
            probs = {v[i]: Fraction(19, 20)}
            for a in ALPHA:
                if a != v[i]:
                    probs[a] = probs.get(a, Fraction(0)) + Fraction(1, 60)
            per = defaultdict(Fraction)
            for y, py in probs.items():
                vec = tuple(1 if y != w[i] else 0 for w in T)
                per[vec] += py
            nxt = defaultdict(Fraction)
            for a, pa in dist.items():
                for b, pb in per.items():
                    nxt[tuple(a[j] + b[j] for j in range(K))] += pa * pb
            dist = nxt
        for vec, p in dist.items():
            joint[vec] += pv * p
    return dict(joint)


def per_read_joint_bruteforce(x, T, L):
    """Same law by enumerating every read word and every start window."""
    h = len(x)
    starts = windows(x, L)
    joint = defaultdict(Fraction)
    for Y in product(ALPHA, repeat=L):
        pr = Fraction(0)
        for v in starts:
            p = Fraction(1, h)
            for i in range(L):
                p *= Fraction(19, 20) if v[i] == Y[i] else Fraction(1, 60)
            pr += p
        if pr:
            vec = tuple(hamming(Y, w) for w in T)
            joint[vec] += pr
    return dict(joint)


def fval(k):
    """F_w / eta_L at K_L = 0 (all L <= 24 used here): 0 or (-1)^k 59^(1-k)."""
    return Fraction(0) if k == 0 else Fraction((-1) ** k * 59 ** (1 - k))


def sqrt_lower(f, digits=40):
    """A rigorous rational lower bound of sqrt(f) for f >= 0."""
    num = f.numerator * 10 ** (2 * digits)
    den = f.denominator
    return Fraction(math.isqrt(num // den), 10 ** digits)


def sqrt_upper(f, digits=40):
    """A rigorous rational upper bound of sqrt(f) for f >= 0 (repair R-J1)."""
    num = f.numerator * 10 ** (2 * digits)
    den = f.denominator
    return Fraction(math.isqrt(num // den) + 1, 10 ** digits)


def tv_product(joint, K):
    """Exact TV(joint, product of marginals) and product mass on the support."""
    marg = [defaultdict(Fraction) for _ in range(K)]
    for vec, p in joint.items():
        for i in range(K):
            marg[i][vec[i]] += p
    tv = Fraction(1)
    q_in = Fraction(0)
    dominated = True
    for vec, p in joint.items():
        q = Fraction(1)
        for i in range(K):
            q *= marg[i][vec[i]]
        q_in += q
        tv -= min(p, q)
        if p < q:
            dominated = False
    return tv, q_in, dominated


def hellinger2_lower(joint, K):
    """A rigorous rational LOWER bound of H^2 = 2 - 2 sum sqrt(p q).

    sqrt_upper gives aff_upper >= aff, hence 2 - 2 aff_upper <= H^2.
    (Repair R-J1, 2026-12-17: the earlier sqrt_lower gave 2 - 2 aff_lower
    >= H^2, an upper bracket.)
    """
    marg = [defaultdict(Fraction) for _ in range(K)]
    for vec, p in joint.items():
        for i in range(K):
            marg[i][vec[i]] += p
    aff = Fraction(0)
    for vec, p in joint.items():
        q = Fraction(1)
        for i in range(K):
            q *= marg[i][vec[i]]
        aff += sqrt_upper(p * q)
    return 2 - 2 * aff


def covariance_matrix(joint, K):
    mean = [Fraction(0)] * K
    sec = [[Fraction(0)] * K for _ in range(K)]
    for vec, p in joint.items():
        fv = [fval(k) for k in vec]
        for i in range(K):
            mean[i] += p * fv[i]
            for j in range(K):
                sec[i][j] += p * fv[i] * fv[j]
    return [[sec[i][j] - mean[i] * mean[j] for j in range(K)] for i in range(K)]


# ---------------------------------------------------------------- [A]
print("[A] window set T(g)")
for L in range(4, 9):
    S, g = two_run(L)
    T = set(windows(g, L))
    check(len(T) == L + 2, "|T(g)| = L+2 at L=%d" % L)
    check(T == set(T_order(L)), "T(g) has the expected shape at L=%d" % L)
    check("A" * L in T and "C" + "A" * (L - 2) + "C" in T, "named windows at L=%d" % L)

# ---------------------------------------------------------------- [B]
print("[B] exact support parametrisation")
support_sets = {}
for L in range(4, 7):
    S, g = two_run(L)
    T = T_order(L)
    seen = set()
    for t in product((1, 0, -1), repeat=L):
        Y = "".join("A" if ti == 1 else ("C" if ti == -1 else "G") for ti in t)
        D = sum(1 for ti in t if ti != 1)
        direct = tuple(hamming(Y, w) for w in T)
        predicted = tuple([D] + [D + t[a] for a in range(L)] + [D + t[0] + t[L - 1]])
        check(direct == predicted, "ternary formula at L=%d, t=%s" % (L, t))
        seen.add(direct)
    check(len(seen) == 3 ** L, "3^L distinct vectors at L=%d" % L)
    support_sets[L] = seen

# ---------------------------------------------------------------- [C]
print("[C] exact per-read joint law, two independent methods")
joints = {}
for L in (4, 5):
    S, g = two_run(L)
    T = T_order(L)
    for name, x in (("g", g), ("S", S)):
        j1 = per_read_joint(x, T, L)
        j2 = per_read_joint_bruteforce(x, T, L)
        check(j1 == j2, "position convolution equals brute force, L=%d truth=%s" % (L, name))
        check(sum(j1.values()) == 1, "joint law normalised, L=%d truth=%s" % (L, name))
        joints[(L, name)] = j1
check(set(joints[(4, "g")]) == support_sets[4], "exact support equals the ternary image at L=4 (g)")
check(set(joints[(4, "S")]) == support_sets[4], "exact support equals the ternary image at L=4 (S)")

# ---------------------------------------------------------------- [D]
print("[D] product-of-marginals comparison")
tv_table = {}
for L in range(4, 9):
    S, g = two_run(L)
    T = T_order(L)
    if (L, "g") not in joints:
        joints[(L, "g")] = per_read_joint(g, T, L)
    j = joints[(L, "g")]
    tv, q_in, dominated = tv_product(j, len(T))
    tv_table[L] = (tv, q_in)
    check(tv >= Fraction(19, 20), "TV >= 19/20 at L=%d" % L)
    check(q_in <= Fraction(1, 20), "product mass on support <= 1/20 at L=%d" % L)
    if dominated:
        check(tv == 1 - q_in, "TV = 1 - q_in at L=%d (product dominated on support)" % L)

# ---------------------------------------------------------------- [E]
print("[E] exact Hellinger lower brackets")
h2_table = {}
for L in range(4, 9):
    S, g = two_run(L)
    T = T_order(L)
    j = joints[(L, "g")]
    h2 = hellinger2_lower(j, len(T))
    h2_table[L] = h2
    check(h2 >= Fraction(8, 5), "H^2 >= 8/5 at L=%d" % L)

# ---------------------------------------------------------------- [F]
print("[F] corrected Hellinger product identity")
P = {0: Fraction(1, 2), 1: Fraction(1, 2)}
Q = {0: Fraction(1), 1: Fraction(0)}
aff1 = sum(sqrt_lower(P[a] * Q[a]) for a in P)
h2_wit = 2 - 2 * aff1
check(h2_wit >= Fraction(1, 2), "witness H^2 >= 1/2")
check(h2_wit <= Fraction(3, 5), "witness H^2 <= 3/5")
# exact two-fold witness: P^2 has four atoms 1/4, Q^2 is a point mass
aff2 = sqrt_lower(Fraction(1, 4) * 1) + 3 * sqrt_lower(Fraction(1, 4) * 0)
h2_n2 = 2 - 2 * aff2
check(h2_n2 == 1, "two-fold witness H_2^2 = 1 exactly")
llt_formula = 1 - (1 - h2_wit) ** 2
check(abs(1 - llt_formula) >= Fraction(1, 10),
      "the 1-(1-H^2)^n identity differs from the exact value by >= 1/10")
check(1 - (1 - h2_table[4] / 2) ** 2 >= Fraction(24, 25),
      "correct product formula with the L=4 lower bracket")

# ---------------------------------------------------------------- [G]
print("[G] two-coordinate band")
for L in range(4, 9):
    S, g = two_run(L)
    T = T_order(L)
    w = "A" * L
    wp = "C" + "A" * (L - 2) + "C"
    check(w in T and wp in T, "band pair in T(g) at L=%d" % L)
    for t in product((1, 0, -1), repeat=L):
        Y = "".join("A" if ti == 1 else ("C" if ti == -1 else "G") for ti in t)
        check(abs(hamming(Y, wp) - hamming(Y, w)) <= 2, "band at L=%d, t=%s" % (L, t))

# ---------------------------------------------------------------- [H]
print("[H] arithmetic of the general theorem")
check(2300 * 2300 <= 81 * 10 ** 5, "23/sqrt(L) <= 9/100 at L = 10^5")
check(3 ** 200 <= 10 ** 100, "3^200 <= 10^100, so (3/10)^n <= 10^-100 for n >= 200")
for L in range(4, 9):
    n_L = 4 * (2 * L + 12) ** 4 * (2 * L + 15)  # C0 = 1, an integer
    check(n_L >= 128 * L ** 5, "n_L >= 128 L^5 at L=%d" % L)
    check(n_L >= 200, "n_L >= 200 at L=%d" % L)

# ---------------------------------------------------------------- [I]
print("[I] exact pairwise correlations")
for L in range(4, 9):
    S, g = two_run(L)
    T = T_order(L)
    j = joints[(L, "g")] if (L, "g") in joints else per_read_joint(g, T, L)
    K = len(T)
    cov = covariance_matrix(j, K)
    best_pos = Fraction(-1)
    best_neg = Fraction(-1)
    for i in range(K):
        for k in range(i + 1, K):
            if cov[i][i] <= 0 or cov[k][k] <= 0:
                continue
            ratio = cov[i][k] ** 2 / (cov[i][i] * cov[k][k])
            if cov[i][k] > 0:
                best_pos = max(best_pos, ratio)
            elif cov[i][k] < 0:
                best_neg = max(best_neg, ratio)
    check(best_pos >= Fraction(16, 25), "a pair has correlation >= 4/5 at L=%d" % L)
    check(best_neg >= Fraction(4, 9), "a pair has correlation <= -2/3 at L=%d" % L)

# ---------------------------------------------------------------- [J]
print("[J] exact n = 1 box-gap table at L = 4")
L = 4
S, g = two_run(L)
T = T_order(L)
jg = joints[(4, "g")]
js = joints[(4, "S")]
K = len(T)


def atom_values(joint):
    out = {}
    for vec, p in joint.items():
        vals = tuple((-1) ** k * 59 ** (L - k) if k else 0 for k in vec)
        out[vals] = out.get(vals, Fraction(0)) + p
    return out


ag = atom_values(jg)
as_ = atom_values(js)
coord_vals = [sorted({a[i] for a in list(ag) + list(as_)}) for i in range(K)]
best_joint = Fraction(-2)
best_product = Fraction(-2)
best_single = Fraction(-2)
arg_joint = None
for ell in product(*coord_vals):
    pg = sum((p for a, p in ag.items() if all(a[i] >= ell[i] for i in range(K))), Fraction(0))
    ps = sum((p for a, p in as_.items() if all(a[i] >= ell[i] for i in range(K))), Fraction(0))
    gap = pg - ps
    if gap > best_joint:
        best_joint, arg_joint = gap, ell
    prod_g = Fraction(1)
    prod_s = Fraction(1)
    for i in range(K):
        mg = sum((p for a, p in ag.items() if a[i] >= ell[i]), Fraction(0))
        ms = sum((p for a, p in as_.items() if a[i] >= ell[i]), Fraction(0))
        prod_g *= mg
        prod_s *= ms
    if prod_g - prod_s > best_product:
        best_product = prod_g - prod_s
for i in range(K):
    for t in coord_vals[i]:
        mg = sum((p for a, p in ag.items() if a[i] >= t), Fraction(0))
        ms = sum((p for a, p in as_.items() if a[i] >= t), Fraction(0))
        best_single = max(best_single, mg - ms)
check(best_joint == Fraction(931, 12500), "joint box sup = 931/12500 at L=4")
check(best_product == Fraction(3635989777, 33750000000), "product box sup = 3635989777/33750000000 at L=4")
check(best_product > best_joint + Fraction(1, 50), "product sup exceeds joint sup by > 1/50")
check(best_joint == best_single, "no box beats the best single coordinate at n=1, L=4")
prod_g_at_joint = Fraction(1)
prod_s_at_joint = Fraction(1)
for i in range(K):
    mg = sum((p for a, p in ag.items() if a[i] >= arg_joint[i]), Fraction(0))
    ms = sum((p for a, p in as_.items() if a[i] >= arg_joint[i]), Fraction(0))
    prod_g_at_joint *= mg
    prod_s_at_joint *= ms
check(prod_g_at_joint - prod_s_at_joint == best_joint,
      "at the joint optimum the product gap equals the joint gap")

print("OK (%d exact checks)" % CHECKS)
