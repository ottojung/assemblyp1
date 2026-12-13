#!/usr/bin/env python3
"""Exact finite checks for psound-wide-506.md (#506, milestone 2, leaf O7).

Standard library only; integers and Fraction only; no randomness; no
floating point in any decision.

Blocks:
  [A] constant arithmetic: ln 2 bounds by the atanh(1/3) series, the
      variance/range bases of the width-L studentised checks, the
      polynomial N* upper-bound coefficient (Lemma Upoly), binomial
      domination constants of the obstruction asymptotics
  [B] the obstruction family S_L = A^(L+5) C, g_L = A^(L+12) C A^(L-2) C
      (grid L = 4..24): lengths, primitivity, both in C_506(L) by
      Parikh-fibre enumeration, edge multiplicities of g_L's spectrum
      graph, the A^L gap 6/(L+6) vs 13/(2L+12) = 1/(2L+12),
      identical normalised 9-spectra for L >= 10, non-spread of S_L
  [C] the audited L = 10 pair (= the family at L = 10): exact
      deconvolved and noisy variances at A^10, exact noisy gap,
      explicit rejection thresholds n0 for Psi_W and Psi_N under the
      proved Theorem W(b)/N(b) bounds, X5(2) lower bound N* > 5
  [D] obstruction sample thresholds: for C = 1 and C = 10^6, an L in
      the searched range with n_L = ceil(C * 4 B^4 (B+3)) satisfying
      the header and acceptance inequalities of Theorem Obstruction
      (existence at the exhibited L only; the all-large-L step is the
      analytic binomial argument of the note)
  [E] Phi_L census (binary, h <= 12, L = 2..5): Lemma-A local
      branching conditions vs exhaustive Eulerian singleton test;
      necessity instances (Phi and not LA) and sufficiency failures
      (LA and not Phi) counted exactly
  [F] regression: the audited L = 10 pair's identical normalised
      9-spectra and different normalised 10-spectra (recomputed)
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


# ----------------------------------------------------------------------------
# exact helpers
# ----------------------------------------------------------------------------

def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w[:d] * (n // d) == w:
            return False
    return True


def cyclic_kmers(w, k):
    n = len(w)
    ww = w + w[:k - 1] if k > 1 else w
    return [ww[i:i + k] for i in range(n)]


def spectrum(w, k):
    return Counter(cyclic_kmers(w, k))


def parikh_fibre_classes(w, L):
    """Rotation classes of binary (A/C) words with w's Parikh vector and
    the same cyclic L-spectrum.  (Any DNA word in the width-L fibre has
    the same Parikh vector: summing letter counts over all L-windows
    gives L times the word letter counts.)"""
    assert set(w) <= set("AC")
    n = len(w)
    target = spectrum(w, L)
    classes = set()
    for cpos in combinations(range(n), w.count("C")):
        x = ["A"] * n
        for p in cpos:
            x[p] = "C"
        x = "".join(x)
        if spectrum(x, L) == target:
            classes.add(canon(x))
    return classes


def euler_singleton(w, L, cap=2):
    """True iff the width-L spectrum graph of w has exactly one Eulerian
    circuit rotation class (exhaustive backtracking, capped at `cap`
    classes; the first edge type is fixed to break rotation)."""
    n = len(w)
    edges = cyclic_kmers(w, L)
    cnt = Counter(edges)
    adj = {}
    for e in cnt:
        adj.setdefault(e[:-1], []).append(e)
    start = w[: L - 1]
    first = edges[0]
    rem = dict(cnt)
    classes = set()

    def dfs(cur, path):
        if len(classes) >= cap:
            return
        if len(path) == n:
            if cur == start:
                word = (start + "".join(e[-1] for e in path))[:n]
                classes.add(canon(word))
            return
        for e in adj.get(cur, []):
            if rem.get(e, 0) > 0:
                rem[e] -= 1
                path.append(e)
                dfs(e[1:], path)
                path.pop()
                rem[e] += 1
                if len(classes) >= cap:
                    return

    rem[first] -= 1
    dfs(first[1:], [first])
    rem[first] += 1
    return len(classes) == 1


def la_conditions(w, L):
    """Lemma-A local branching conditions at level L: every vertex of the
    order-(L-1) de Bruijn multigraph has outdegree_simple 1, or exactly
    two outgoing types with multiplicities (1, outdeg-1); likewise for
    indegree.  (Necessary for a primitive singleton fibre, nstar8
    Lemma A; here tested as a candidate decision procedure.)"""
    cnt = Counter(cyclic_kmers(w, L))
    outm, inm = {}, {}
    for e, m in cnt.items():
        outm.setdefault(e[:-1], []).append(m)
        inm.setdefault(e[1:], []).append(m)

    def ok(d):
        for ms in d.values():
            if len(ms) == 1:
                continue
            if len(ms) == 2 and min(ms) == 1:
                continue
            return False
        return True

    return ok(outm) and ok(inm)


def ln2_bounds():
    """69/100 < ln 2 < 7/10 via atanh(1/3) = (1/2) ln 2, exact series
    with geometric tail bound."""
    x = Fraction(1, 3)
    J = 40
    partial = sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(J + 1))
    # tail <= x^(2J+3) / ((2J+3)(1-x^2))
    tail = x ** (2 * J + 3) / ((2 * J + 3) * (1 - x * x))
    lo = 2 * partial
    hi = 2 * (partial + tail)
    return lo, hi


def family(L):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    return S, g


# ----------------------------------------------------------------------------
# [A] constants
# ----------------------------------------------------------------------------

lo, hi = ln2_bounds()
check(lo > Fraction(69, 100), f"[A1] ln2 > 69/100 (lo={float(lo):.6f})")
check(hi < Fraction(7, 10), f"[A2] ln2 < 7/10 (hi={float(hi):.6f})")
check(Fraction(4, 1) < 6 * lo, "[A3] z_L = ln(32 m_L) >= ln 64 > 4 since 6 ln2 > 4")

# sigma^2 base: (59/56)^2 + 3*(1/56)^2 = 871/784; times 19/20
# (K^{-1} = (15/14) I - (1/56) J has diagonal 15/14 - 1/56 = 59/56)
check(Fraction(59, 56) ** 2 + 3 * Fraction(1, 56) ** 2 == Fraction(871, 784),
      "[A4] sum_v Kinv(A,v)^2 = 871/784")
check(Fraction(871, 784) * Fraction(19, 20) == Fraction(16549, 15680),
      "[A5] 871/784 * 19/20 = 16549/15680")
check(Fraction(16549, 15680) < Fraction(441, 400),
      "[A6] 16549/15680 < (21/20)^2 = 441/400, so sigma^2 <= (21/20)^(2L)")
check(Fraction(21, 20) / Fraction(31, 28) == Fraction(147, 155),
      "[A7] (21/20)/(31/28) = 147/155")
check(Fraction(19, 20) < Fraction(39, 40) ** 2,
      "[A8] 19/20 < (39/40)^2, so sqrt(19/20) < 39/40 (noisy variant)")

# range bound: (15/14)^L * 61/60 <= (31/28)^L for all L>=1,
# since the ratio is (31/30)^L * 60/61 >= (31/30)*(60/61) > 1.
check(Fraction(62, 59) * Fraction(59, 60) > 1, "[A9] (62/59)*(59/60) > 1: range base (31/28)^L dominates (59/56)^L*60/59")

# Lemma Upoly coefficient C1 = 4: need (B+1) ln4 + u ln2 <= (392/225)(B+u)
# for B>=2, u>=3, using ln2 < 7/10.  LHS <= (7/5)(B+1) + (7/10) u.
# Difference = (77/225) B + (469/450) u - 7/5 >= value at (2,3) > 0.
diff_at_23 = Fraction(77, 225) * 2 + Fraction(469, 450) * 3 - Fraction(7, 5)
check(diff_at_23 > 0, f"[A10] Upoly slack at B=2,u=3 is {diff_at_23} > 0")
check(Fraction(98, 225) * 4 == Fraction(392, 225), "[A11] (98/225)*4 = 392/225")
cnt_ok = all(
    Fraction(7, 5) * (B + 1) + Fraction(7, 10) * u <= Fraction(392, 225) * (B + u)
    for B in range(2, 60) for u in range(3, 60)
)
check(cnt_ok, "[A12] Upoly log inequality on grid B,u < 60 (linear, so grid + coefficients suffice)")

# binomial domination constants used in the note
check(comb(10, 3) >= 10 ** 3 // 48, "[A13] C(L,3) >= L^3/48 at L=10 (factors >= L/2 for L>=6 argument)")
check(Fraction(8, 147) ** 3 * Fraction(1, 48) == Fraction(512, 152473104),
      "[A14] (8/147)^3 / 48 = 512/152473104")
check(Fraction(3, 28) ** 6 * Fraction(1, 46080) == Fraction(729, 46080 * 481890304),
      "[A15] (3/28)^6 / 46080 constant")
check(28 ** 6 == 481890304, "[A16] 28^6 = 481890304")
check(2 * 2 * 48 <= 14 * 14 and 192 <= 196, "[A17] 2 sqrt(48) <= 14 since (2 sqrt48)^2 = 192 <= 196 = 14^2")
check(384 <= 400, "[A18] 2 sqrt(96) + 6 <= 26 since (2 sqrt96)^2 = 384 <= 400 = 20^2")
check(Fraction(19, 20) ** 9 > Fraction(63, 100), "[A19] (19/20)^9 > 63/100 (non-spread of S_L)")
check(39 ** 3 == 59319 and 19 ** 6 == 47045881, "[A20] 39^3 = 59319, 19^6 = 47045881 (noisy binomial constants)")
check(all(Fraction(L - 3, L + 6) >= Fraction(2, 5) for L in range(9, 500)),
      "[A21] (L-3)/(L+6) >= 2/5 for grid L>=9 (3L>=27)")

# ----------------------------------------------------------------------------
# [B] the obstruction family
# ----------------------------------------------------------------------------

for L in list(range(4, 17)) + [18, 20, 24]:
    S, g = family(L)
    h, m = len(S), len(g)
    assert h == L + 6 and m == 2 * L + 12 == 2 * h
    assert primitive(S) and primitive(g), L
    dS, dg = spectrum(S, L), spectrum(g, L)
    aL = "A" * L
    check(dS[aL] == 6 and dg[aL] == 13, f"[B] L={L}: A^L counts 6 (S) and 13 (g)")
    gap = Fraction(dg[aL], m) - Fraction(dS[aL], h)
    check(gap == Fraction(1, m), f"[B] L={L}: normalised A^L gap = 1/m = 1/{m}")
    both = "C" + "A" * (L - 2) + "C"
    check(dg[both] == 1 and dS[both] == 0, f"[B] L={L}: both-C window count 1 (g) vs 0 (S)")
    e0 = "A" * (L - 1) + "C"
    eL = "C" + "A" * (L - 1)
    check(dg[e0] == 1 and dg[eL] == 1, f"[B] L={L}: end one-C windows count 1 each in g")
    mid_ok = all(dg["A" * (L - 1 - j) + "C" + "A" * j] == 2 for j in range(1, L - 1))
    check(mid_ok, f"[B] L={L}: middle one-C windows count 2 each in g")
    tot = 13 + 1 + 1 + 1 + 2 * (L - 2)
    check(tot == m, f"[B] L={L}: g spectrum total {tot} = m")
    # normalised 9-spectra identical for L >= 10 (short run L-2 >= 8)
    if L >= 10:
        check(spectrum(g, 9) == Counter({w: 2 * c for w, c in spectrum(S, 9).items()}),
              f"[B] L={L}: D_9(g) = 2 D_9(S)")
    # non-spread: Q_S(A^9) >= p_S(A^9) (19/20)^9 > 1/L for L >= 9 grid
    if L >= 9:
        pA9 = Fraction(spectrum(S, 9)["A" * 9], h)
        check(pA9 == Fraction(L - 3, L + 6) and pA9 * Fraction(19, 20) ** 9 > Fraction(1, L),
              f"[B] L={L}: S non-spread, Q_S(A^9) >= {float(pA9 * Fraction(19,20)**9):.4f} > 1/{L}")
    # class memberships by Parikh enumeration (binary words; Parikh fixes G=T=0)
    check(parikh_fibre_classes(S, L) == {canon(S)}, f"[B] L={L}: S in C_506(L) (Parikh fibre singleton)")
    check(parikh_fibre_classes(g, L) == {canon(g)}, f"[B] L={L}: g in C_506(L) (Parikh fibre singleton)")

# ----------------------------------------------------------------------------
# [C] the audited pair at L = 10: exact variances, gaps, thresholds
# ----------------------------------------------------------------------------

L = 10
S, g = family(L)
h, m = len(S), len(g)
check((S, g) == ("A" * 15 + "C", "A" * 22 + "C" + "A" * 8 + "C"), "[C1] family at L=10 is the audited pair")
check(spectrum(g, 9) == Counter({w: 2 * c for w, c in spectrum(S, 9).items()}),
      "[C2] D_9(g) = 2 D_9(S)")
check(Fraction(spectrum(S, 10)["A" * 10], h) == Fraction(6, 16)
      and Fraction(spectrum(g, 10)["A" * 10], m) == Fraction(13, 32),
      "[C3] normalised 10-spectra differ at A^10: 6/16 != 13/32")

# Exact deconvolved second moment at x = A^10 under S, by per-coordinate
# factorisation: E[X^2] = sum_w p_S(w) prod_j f(w_j), with
# f(a) = sum_v Kinv(x_j,v)^2 K(a,v), Kinv diag = 59/56:
fA = Fraction(59, 56) ** 2 * Fraction(19, 20) + 3 * Fraction(1, 56) ** 2 * Fraction(1, 60)
fC = (Fraction(59, 56) ** 2 * Fraction(1, 60) + Fraction(1, 56) ** 2 * Fraction(19, 20)
      + 2 * Fraction(1, 56) ** 2 * Fraction(1, 60))
EX2 = Fraction(6, 16) * fA ** 10 + Fraction(10, 16) * fA ** 9 * fC
sig2_exact = EX2 - Fraction(6, 16) ** 2
sig2_bound = Fraction(68457, 62720) ** 10
check(sig2_exact <= sig2_bound, f"[C4] exact sigma_W^2(A^10) = {float(sig2_exact):.6f} <= bound {float(sig2_bound):.6f}")
check(sig2_exact > 0, "[C5] sigma_W^2(A^10) > 0")

# Exact noisy probabilities at A^10.
qS10 = Fraction(6, 16) * Fraction(19, 20) ** 10 + Fraction(10, 16) * Fraction(19, 20) ** 9 * Fraction(1, 60)
# g windows: A^10 x13, one-C x18 (normalised counts from spectrum), both-C x1
d10g = spectrum(g, 10)
qg10 = Fraction(0)
for w, c in d10g.items():
    agree = sum(1 for a, b in zip(w, "A" * 10) if a == b)
    qg10 += Fraction(c, m) * Fraction(57, 60) ** agree * Fraction(1, 60) ** (10 - agree)
gapN = qg10 - qS10
check(gapN > 0, f"[C6] noisy gap at A^10 = {gapN} > 0")
check(qS10 == Fraction(6, 16) * Fraction(19, 20) ** 10 + Fraction(10, 16) * Fraction(19, 20) ** 9 * Fraction(1, 60),
      "[C7] q_S(A^10) exact form")

b10 = Fraction(31, 28) ** 10
check(b10 < 3, f"[C8] b_10 = (31/28)^10 = {float(b10):.4f} < 3")
zW = 7  # z = ln(4*32*8) = ln 1024 = 10 ln2 <= 7
check(10 * hi <= 7, "[C9] ln 1024 = 10 ln2 <= 7")

# Psi_W rejection threshold: 14 sqrt(sig2_bound * z / n) + 26 b z / n < 1/32.
# Sufficient: first term < 1/64 and second <= 1/64.
n_a = 196 * 7 * 4096 * sig2_bound  # n > 196*7*sig2*4096  (square 14^2 * 7 sig2 / n < (1/64)^2)
n_b = 26 * b10 * 7 * 64            # n >= 26*b*7*64
n0W = int(n_a) + 2
if Fraction(n0W) <= n_b:
    n0W = int(n_b) + 2
# verify the sufficient pair directly at n0W
t1_ok = 196 * 7 * sig2_bound / n0W < Fraction(1, 64) ** 2
t2_ok = 26 * b10 * 7 / n0W <= Fraction(1, 64)
check(t1_ok and t2_ok, f"[C10] Psi_W threshold n0 = {n0W}: 14 sqrt(sig2 z/n) < 1/64 and 26 b z/n <= 1/64 at z<=7")

# Psi_N rejection threshold: 14 sqrt(qS10 * z / n) + 26 z / n < gapN (q(1-q) <= q).
n_aN = Fraction(196 * 7, 1) * qS10 / (gapN / 2) ** 2
n_bN = Fraction(26 * 7, 1) / (gapN / 2)
n0N = int(n_aN) + 2
if Fraction(n0N) <= n_bN:
    n0N = int(n_bN) + 2
t1N_ok = 196 * 7 * qS10 / n0N < (gapN / 2) ** 2
t2N_ok = Fraction(26 * 7, n0N) <= gapN / 2
check(t1N_ok and t2N_ok, f"[C11] Psi_N threshold n0 = {n0N} for noisy gap {float(gapN):.6f}")

# X5(2) at B=32, L=10, u=3: N* >= 32^4 * 3 / (52500 * 10) = 131072/21875.
# N* is an infimum, so this is > 5 but does NOT give N* >= 6.
x52 = Fraction(32 ** 4 * 3, 52500 * 10)
check(x52 > 5 and x52 < 6, f"[C12] X5(2) bound = {x52} > 5 (not >= 6: N* is an infimum)")
print(f"[info] C needed for audited pair: Psi_W C>={-(-n0W * 21875 // 131072)}, Psi_N C>={-(-n0N * 21875 // 131072)} (from N*>={x52})")

# ----------------------------------------------------------------------------
# [D] obstruction sample thresholds (existence at exhibited L only)
# ----------------------------------------------------------------------------

def wide_ok(Cfrac, L):
    B = 2 * L + 12
    val = Cfrac * 4 * B ** 4 * (B + 3)
    nL = -(-val.numerator // val.denominator)
    if nL < 1:
        return None
    # term1 <= 7/6: 2 * (147/155)^(2L) * (nL/4) <= (7/6)^2   [z >= 4]
    t1 = 2 * Fraction(147, 155) ** (2 * L) * Fraction(nL, 4) <= Fraction(7, 6) ** 2
    # term2 <= 7/6: nL / ((31/28)^L * 4) <= 7/6
    t2 = Fraction(nL, 4) * Fraction(28, 31) ** L <= Fraction(7, 6)
    # noisy: sqrt2 (39/40)^L sqrt(nL/4) <= 7/6 and 2 (19/20)^L nL/4 <= 7/6
    t1N = 2 * Fraction(39, 40) ** (2 * L) * Fraction(nL, 4) <= Fraction(7, 6) ** 2
    t2N = 2 * Fraction(19, 20) ** L * Fraction(nL, 4) <= Fraction(7, 6)
    hdr = (2 ** 23) * B ** 4 * 3 <= nL * L and B <= nL + L + 1
    return (nL, t1 and t2 and hdr, t1N and t2N and hdr)


for Cfrac, label in [(Fraction(1), "1"), (Fraction(10) ** 6, "10^6")]:
    foundW = foundN = None
    L = 10
    while L <= 200000 and (foundW is None or foundN is None):
        r = wide_ok(Cfrac, L)
        if r is not None:
            nL, okW, okN = r
            if foundW is None and okW:
                foundW = (L, nL)
            if foundN is None and okN:
                foundN = (L, nL)
        L += 1
    check(foundW is not None, f"[D] C={label}: Psi_W obstruction inequalities hold at L={foundW[0]}, n={foundW[1]}")
    check(foundN is not None, f"[D] C={label}: Psi_N obstruction inequalities hold at L={foundN[0]}, n={foundN[1]}")

# ----------------------------------------------------------------------------
# [E] Phi_L census: Lemma-A local conditions vs singleton fibre
# ----------------------------------------------------------------------------

neck = []
for h in range(2, 13):
    seen = set()
    for bits in product("AC", repeat=h):
        w = "".join(bits)
        if not primitive(w):
            continue
        c = canon(w)
        if c in seen:
            continue
        seen.add(c)
        neck.append(c)
check(len(neck) == 745, f"[E0] 745 binary primitive necklaces h<=12 (necklace count formula)")

EXPECTED = {  # L: (Phi&LA, Phi&~LA, ~Phi&LA, ~Phi&~LA)
    2: (74, 0, 14, 657),
    3: (135, 0, 279, 330),
    4: (349, 0, 335, 58),
    5: (610, 0, 127, 2),
}
for L in range(2, 6):
    tt = tf = ft = ff = 0
    ft_ex = None
    for w in neck:
        if len(w) < L:
            continue
        phi = euler_singleton(w, L)
        la = la_conditions(w, L)
        if phi and la:
            tt += 1
        elif phi and not la:
            tf += 1
        elif la and not phi:
            ft += 1
            if ft_ex is None:
                ft_ex = w
        else:
            ff += 1
    got = (tt, tf, ft, ff)
    check(got == EXPECTED[L], f"[E] L={L}: census {got} (Phi&LA, Phi&~LA, ~Phi&LA, ~Phi&~LA), first sufficiency failure: {ft_ex}")
    # each sufficiency failure exhibited is an exact finite counterexample
    # to "local conditions decide Phi_L"; recheck the first one directly.
    if ft_ex is not None:
        check(la_conditions(ft_ex, L) and not euler_singleton(ft_ex, L),
              f"[E] L={L}: {ft_ex} passes local conditions but fibre is not singleton")

# ----------------------------------------------------------------------------
# [F] regression on the audited pair
# ----------------------------------------------------------------------------

check(spectrum("A" * 15 + "C", 10)["A" * 10] == 6 and spectrum("A" * 22 + "C" + "A" * 8 + "C", 10)["A" * 10] == 13,
      "[F1] audited pair 10-counts 6 vs 13")

print(f"OK: all {CHECKS} psound-wide checks passed")
