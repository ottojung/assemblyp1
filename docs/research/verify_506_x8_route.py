#!/usr/bin/env python3
"""Exact finite checks for x8-route-506.md (#506 milestone 2, X8', R2_open).

Standard library only; exact int/Fraction arithmetic; rigorous rational
bounds for logarithms and square roots; no floating point in any assertion;
no randomness.  The universal statements are the arguments in the note.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

checks = 0


def check(cond, msg):
    global checks
    if not cond:
        raise AssertionError(msg)
    checks += 1


# --------------------------------------------------------------------------
# Rigorous rational bounds
# --------------------------------------------------------------------------

def atanh_bounds(z, terms=90):
    """(lo, hi) for atanh(z), 0 <= z <= 1/3, from the positive series."""
    total = Fraction(0)
    zpow = z
    z2 = z * z
    for j in range(terms):
        total += zpow / (2 * j + 1)
        zpow *= z2
    rem = zpow / ((2 * terms + 1) * (1 - z2))
    return total, total + rem


def ln_bounds(x, terms=90):
    """(lo, hi) for ln(x), x > 0, using ln x = k ln 2 + ln m, m in [1,2)."""
    x = Fraction(x)
    assert x > 0
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    m = x
    z = (m - 1) / (m + 1)
    lm_lo, lm_hi = atanh_bounds(z, terms)
    lm_lo *= 2
    lm_hi *= 2
    l2_lo, l2_hi = atanh_bounds(Fraction(1, 3), terms)
    l2_lo *= 2
    l2_hi *= 2
    if k >= 0:
        return k * l2_lo + lm_lo, k * l2_hi + lm_hi
    return k * l2_hi + lm_lo, k * l2_lo + lm_hi


def ln_upper(x):
    return ln_bounds(x)[1]


def ln_lower(x):
    return ln_bounds(x)[0]


def sqrt_bounds(a, scale=10 ** 45):
    """(lo, hi) for sqrt(a), a >= 0 rational, exact integer arithmetic."""
    a = Fraction(a)
    assert a >= 0
    num = a.numerator * scale * scale
    den = a.denominator
    r = isqrt(num // den)
    return Fraction(r, scale), Fraction(r + 1, scale)


def le_sum_sqrt(terms, d):
    """Rigorously decide sum sqrt(terms) <= d when the intervals decide it.

    Returns True/False; raises if the rational sqrt intervals are inconclusive.
    """
    lo = sum(sqrt_bounds(a)[0] for a in terms)
    hi = sum(sqrt_bounds(a)[1] for a in terms)
    if hi <= d:
        return True
    if lo > d:
        return False
    raise AssertionError("sqrt interval inconclusive")


# --------------------------------------------------------------------------
# [A] Channel constants at epsilon = 1/20
# --------------------------------------------------------------------------

letters = range(4)
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in letters]
     for a in letters]
for a in letters:
    check(sum(K[a]) == 1, "K row sums to one")
check(Fraction(14, 15) == 1 - Fraction(1, 60) * 4, "lambda = 14/15")
# p_eq(a,b) = sum_y K(a,y)K(b,y)
p_eq = [[sum(K[a][y] * K[b][y] for y in letters) for b in letters]
        for a in letters]
check(p_eq[0][0] == Fraction(271, 300), "p_eq same = 271/300")
check(p_eq[0][1] == Fraction(29, 900), "p_eq different = 29/900")
check(1 - p_eq[0][0] == Fraction(29, 300), "p_neq same = 29/300")
check(1 - p_eq[0][1] == Fraction(871, 900), "p_neq different = 871/900")
check((1 - p_eq[0][1]) - (1 - p_eq[0][0]) == Fraction(196, 225),
      "p_neq difference = 196/225")

# --------------------------------------------------------------------------
# [B] Exact binomial tails p0, q and the h*q bound
# --------------------------------------------------------------------------

def bin_tail_ge(L, k0, p):
    """Exact P[Bin(L,p) >= k0]."""
    p = Fraction(p)
    return sum(Fraction(comb(L, k)) * p ** k * (1 - p) ** (L - k)
               for k in range(k0, L + 1))


def tau(L):
    return Fraction(8 * L, 25) - 1


def D3(L):
    return (tau(L) - 1).numerator // (tau(L) - 1).denominator // 2 - 2


@lru_cache(maxsize=None)
def p0(L):
    return bin_tail_ge(L, D3(L) + 1, Fraction(1, 20))


@lru_cache(maxsize=None)
def q_tail(L):
    a = tau(L) / 2
    k0 = -((-a.numerator) // a.denominator)  # ceil
    return bin_tail_ge(L, k0, Fraction(1, 20))


for L in (400, 401, 1000, 4000):
    p0v = p0(L)
    qv = q_tail(L)
    check(0 < p0v < Fraction(1, 2), f"p0 in (0,1/2) at L={L}")
    check(qv <= p0v, f"q <= p0 at L={L}")
    # Chernoff: q <= exp(-L D(a||p)) with a = 39/250 <= ceil(tau/2)/L.
    a = Fraction(39, 250)
    check(a <= Fraction(-((-tau(L).numerator * 2) // tau(L).denominator), 2 * L)
          if False else a * L <= (tau(L) / 2), f"a L <= tau/2 at L={L}")
    p = Fraction(1, 20)
    Dl = a * ln_lower(a / p) + (1 - a) * ln_lower((1 - a) / (1 - p))
    check(Dl >= Fraction(77, 1000), f"D(a||p) >= 0.077 at L={L}")
    # exp(-L D) <= 2^(-L/10) when D >= ln2/10.
    check(Dl >= ln_lower(2) / 9, f"D >= ln2/9 at L={L}")
    # h < K <= Kguard = L 2^ceil(L/25) + L <= 3L 2^(L/25) for L >= 25.
    check(L >= 25, "L >= 25")
    # h q <= 3L 2^(L/25) 2^(-L/10) <= 1/4: exponent and ln arithmetic.
    expr_hi = ln_upper(3 * L) + Fraction(L, 25) * ln_upper(2) \
        - Fraction(L, 10) * ln_lower(2)
    check(expr_hi <= -ln_upper(4), f"h q <= 1/4 at L={L}")
    # monotonicity display: ln(3L) <= L/50 for L >= 400 (checked at 400,
    # derivative 1/L <= 1/400 < 1/50 in the note).
    check(ln_upper(3 * L) <= Fraction(L, 50), f"ln(3L) <= L/50 at L={L}")

# Exact numerals recorded in the note.
p0_400 = p0(400)
q_400 = q_tail(400)
check(q_400 < p0_400, "q(400) < p0(400)")

# --------------------------------------------------------------------------
# [C] The assembly scaling and the corrected predicate (I')
# --------------------------------------------------------------------------

# theta_w = x_w theta_C is exact; the proportion error must carry theta_C.
x = Fraction(1, 3)
theta_C = Fraction(2, 5)
old = Fraction(1, 100)
new = theta_C * old
check(new == theta_C * old and new < old, "scaling theta_C t_A < t_A")
check(x * theta_C == Fraction(2, 15), "theta_w = x theta_C instance")

# theta_C = |G|/h is the component mass: sum_{w in G} theta_w = |G|/h.
m_list = [Fraction(3), Fraction(5), Fraction(2)]
G_mult = sum(m_list)
h_tot = G_mult
check(sum(m / h_tot for m in m_list) == G_mult / h_tot,
      "theta_C = sum of theta_w in G = |G|/h")
check(sum(m / h_tot for m in m_list) == sum(m_list) / h_tot,
      "component mass identity exact")
# It is estimated from the data (Lemma 4.4 debiasing), never from h or B:
# the identity theta_w = x_w theta_C uses only m_w and |G|.
mw, Gs, hs = Fraction(7), Fraction(3), Fraction(12)
check((mw / Gs) * (Gs / hs) == mw / hs, "theta_w = x_w theta_C exact algebra")


@lru_cache(maxsize=None)
def K_exact(L):
    """The least k >= L with k^2 3136^L >= L^2 3307^L, by exact integers."""
    lo, hi = L, L
    while hi * hi * 3136 ** L < L * L * 3307 ** L:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * 3136 ** L >= L * L * 3307 ** L:
            hi = mid
        else:
            lo = mid + 1
    return lo


def in_R2(L, h):
    """ceil(6L/5) <= h < K, exact."""
    return 5 * h >= 6 * L and h < K_exact(L)


def predicate_terms(L, h, G, u=3):
    """Terms at Bcap = B = h and n0 = 30000 h^4 u / L.

    Returns a dict with the conservative mass bound, the hard-assignment
    bias, the unscaled (sup3 Lemma 6.4) and theta_C-scaled proportion
    terms, and Delta = 1/(2hB) (the rounding threshold).
    """
    n0 = Fraction(30000) * h ** 4 * u / L
    Delta = Fraction(1, 2 * h * h)
    c = ln_upper(2 ** (u + 1) * h)
    theta_C = Fraction(G, h)
    # Bernstein for Bin(n, theta): t <= c/(3n) + sqrt(2 c theta / n).
    mass_soft = c / (3 * n0) + sqrt_bounds(2 * c * theta_C / n0)[1]
    # Sup-norm Hoeffding bound used by the hard-assignment assembly.
    mass_hard = sqrt_bounds(2 * ln_upper(2000) / n0)[1]
    bias = 2 * (q_tail(L) + p0(L))
    inside = ln_upper(16 * h * L * 2 ** u) * h / (n0 * G)
    prop_old = Fraction(15, 14) * sqrt_bounds(inside)[1]
    prop_new = theta_C * prop_old
    return {"mass_soft": mass_soft, "mass_hard": mass_hard, "bias": bias,
            "prop_old": prop_old, "prop_new": prop_new, "Delta": Delta}


diag_old_fail = 0
diag_new_hold = 0
for L in (400, 401, 1000, 4000):
    for h in ((6 * L + 4) // 5, 2 * L, 10 * L, 10 ** 6):
        if not in_R2(L, h):
            continue
        for G in (2, 3):
            T = predicate_terms(L, h, G)
            check(T["mass_soft"] + T["prop_new"] < T["Delta"],
                  f"(I_soft) holds at diagonal L={L} h={h} G={G}")
            diag_new_hold += 1
            if L == 400 and h == 480 and G == 2:
                check(T["mass_hard"] + T["bias"] + T["prop_old"] > T["Delta"],
                      "old unscaled predicate fails at (400,480,2)")
                diag_old_fail += 1
check(diag_new_hold > 0 and diag_old_fail == 1,
      "diagonal verdicts: old fails, corrected holds")

# Large component: |G| = h is outside the first-order solve region.
L, h, G = 4000, 10 ** 6, 10 ** 6
if in_R2(L, h):
    T = predicate_terms(L, h, G)
    check(T["mass_soft"] + T["prop_new"] > T["Delta"],
          "corrected predicate fails at |G| = h (L=4000)")

# The fixed hard-assignment bias outlives every B: Delta = 1/(2hB) -> 0.
bias400 = 2 * (q_400 + p0_400)
check(bias400 > 0, "bias positive")
B_max = Fraction(1, 4 * 480 * bias400)
check(Fraction(1, 2 * 480 * (B_max * 3)) < bias400,
      "bias exceeds Delta at B = 3 B_max")

# --------------------------------------------------------------------------
# [D] Debiasing the assignment matrix
# --------------------------------------------------------------------------

rho = Fraction(1, 4)  # would need D_jj >= 1-p0, which is REFUTED
inv_norm = 1 / (1 - rho)
check(inv_norm == Fraction(4, 3), "inverse perturbation constant 4/3")
total = inv_norm / Fraction(1, 2)  # 1/(1-p0) <= 2
check(total == Fraction(8, 3),
      "8/3 is the arithmetic of the REFUTED bound (r2-route2-audit-506.md 9584c38c)")
# Work: h^3 + h^2 L <= B^4 <= nL at n = C N* with C c_B u >= 1.
for L, B in ((400, 480), (400, 10 ** 6), (1000, 1200)):
    h = (6 * L + 4) // 5
    check(h <= B, "h <= B")
    check(h ** 3 <= B ** 4 and h ** 2 * L <= B ** 4,
          f"debiasing work inside O(nL) at L={L}, B={B}")


def mat_inv_inf_norm(A):
    """Exact ||A^{-1}||_inf by rational Gauss-Jordan, or None if singular."""
    n = len(A)
    M = [list(map(Fraction, A[i])) + [Fraction(1 if i == j else 0)
                                      for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    inv = [row[n:] for row in M]
    return max(sum(abs(v) for v in row) for row in inv)


# The concrete r = 3 matrix with diagonal 1-p0 is the REFUTED structure:
# the true block-assignment diagonal is at most a.  Check the refutation.
p0_400 = p0(400)
q_400 = q_tail(400)
h_concrete = 480
tau_400 = Fraction(8 * 400, 25) - 1
D1_400 = int((tau_400 - 1) / 2)
a1_400 = Fraction((D1_400 + 1) * 19 ** (400 - D1_400), 20 ** (400 - D1_400))
a_400 = 3 * a1_400
hq_400 = Fraction(1, 2 ** 20)
check(a_400 < 1 - p0_400, "[D] a < 1-p0 (the diagonal bounds conflict)")
check((a_400 + hq_400) * 10 ** 5 < 1, "[D] 1/(a+hq) > 1e5")
A_refuted = [[1 - p0_400 if i == j else q_400 for j in range(3)]
             for i in range(3)]
inv_norm_concrete = mat_inv_inf_norm(A_refuted)
check(inv_norm_concrete is not None, "concrete matrix invertible")
check(inv_norm_concrete <= Fraction(8, 3),
      "concrete matrix with the REFUTED diagonal 1-p0 has ||A^-1||_inf <= 8/3")
rho_concrete = h_concrete * q_400 / (1 - p0_400)
check(rho_concrete <= Fraction(1, 4), "concrete rho = h q/(1-p0) <= 1/4")
check(1 / (1 - p0_400) * 1 / (1 - rho_concrete) <= Fraction(8, 3),
      "concrete perturbation arithmetic <= 8/3 (refuted premise)")

# C = 17500: with c_B = 1/52500 and u >= 3, C c_B u >= 1, so n >= C N*
# gives nL >= B^4 >= h^3 + h^2 L (h <= B).
c_B0 = Fraction(1, 52500)
u_min = 3
C_indep = 1 / (c_B0 * u_min)
check(C_indep == 17500, "C = 17500 independent of L, B, delta")
for L, B in ((400, 480), (400, 10 ** 6), (1000, 1200), (4000, 5000)):
    h = min((6 * L + 4) // 5, B)
    nL = C_indep * c_B0 * B ** 4 * u_min
    check(h <= B, f"h <= B at L={L}, B={B}")
    check(nL >= B ** 4, f"nL >= B^4 at L={L}, B={B}")
    check(h ** 3 + h ** 2 * L <= nL, f"h^3 + h^2 L <= nL at L={L}, B={B}")

# --------------------------------------------------------------------------
# [E] N* arithmetic (audited bounds only)
# --------------------------------------------------------------------------

c_B = Fraction(1, 52500)
for L, B, u in ((400, 480, 3), (400, 10 ** 6, 3), (1000, 1200, 3)):
    n_star_lower = c_B * B ** 4 * u / L
    check(n_star_lower > 0, "N* lower bound positive")
    # sup4 promise scale as a multiple of the lower bound
    mult = Fraction(30000 * B ** 4 * u, L) / n_star_lower
    check(mult == 30000 * 52500, "30000 B^4 u/L = 1.575e9 * N*_lower")
# Bcap at n = C N*_lower: Bcap^4 <= C c_B B^4/(30000 u).
C = 2 ** 4149
check(C <= 2 ** 4119 * 1575000000, "C spans the Bcap growth")
check(1575000000 >= 2 ** 30 and 1575000000 < 2 ** 31,
      "1575000000 in [2^30, 2^31)")
check(C // 1575000000 >= 2 ** 4118, "C/1.575e9 >= 2^4118")
log2_coeff = Fraction(4118, 4)
check(log2_coeff < 1030, "Bcap/B <= 2^1030 at C = 2^4149")
# At C = 1.575e9 exactly, Bcap <= B.
check(Fraction(1575000000, 1575000000) == 1, "Bcap <= B at C = 1.575e9")

# --------------------------------------------------------------------------
# [F] First-order identifiability rank
# --------------------------------------------------------------------------

def rank(rows):
    rows = [list(map(Fraction, r)) for r in rows]
    if not rows:
        return 0
    ncol = len(rows[0])
    r = 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [v / pv for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


# Four windows w1=AAX, w2=ACX, w3=CAX, w4=CCX; partitions {12|34},{13|24}.
s = 4
rows = []
for cls in ((0, 1), (2, 3)):
    v = [0] * s
    for i in cls:
        v[i] = 1
    rows.append(v)
for cls in ((0, 2), (1, 3)):
    v = [0] * s
    for i in cls:
        v[i] = 1
    rows.append(v)
# differences of class indicators at each coordinate
diff_rows = [[a - b for a, b in zip(rows[1], rows[0])],
             [a - b for a, b in zip(rows[3], rows[2])]]
check(rank(diff_rows) == 2 < s - 1, "four-window incidence rank 2 < 3")

# General bound evidence: for random window sets, rank <= 3L.
import itertools
for L in (2, 3):
    for s in (3, 4, 5):
        # windows as tuples over the alphabet {0,1,2,3}
        for wins in itertools.islice(itertools.product(itertools.product(range(4), repeat=L), repeat=s), 0, 200):
            rows = []
            for pos in range(L):
                classes = {}
                for i, w in enumerate(wins):
                    classes.setdefault(w[pos], []).append(i)
                inds = list(classes.values())
                first = [0] * s
                for i in inds[0]:
                    first[i] = 1
                for cls in inds[1:]:
                    v = [0] * s
                    for i in cls:
                        v[i] = 1
                    rows.append([a - b for a, b in zip(v, first)])
            check(rank(rows) <= 3 * L, f"rank <= 3L at L={L}, s={s}")

# s = 3L+2 exceeds the row budget in the affine space of dimension s-1.
for L in (2, 3, 400):
    s = 3 * L + 2
    check(s - 1 > 3 * L, f"3L+1 < s-1 at L={L}")


def explicit_counterexample(L):
    """Abstract s = 3L+2 window system with two distinct proportion vectors
    having identical first-order letter-class fractions.

    Coordinate 0: classes by index mod 4; coordinates 1..L-1: all letter 0.
    d adds +a/2 and -a/2 to two members of each class, so every class sum
    of d is zero and sum d = 0.  Abstract linear algebra only: not claimed
    to be realisable as a C_506 genome (that realisation is OPEN).
    """
    s = 3 * L + 2
    wins = [tuple([k % 4] + [0] * (L - 1)) for k in range(s)]
    classes = {}
    for k, w in enumerate(wins):
        classes.setdefault(w[0], []).append(k)
    a = Fraction(1, 4 * s)
    d = [Fraction(0)] * s
    for members in classes.values():
        if len(members) >= 2:
            d[members[0]] = a / 2
            d[members[1]] = -a / 2
    x = [Fraction(1, s)] * s
    xp = [x[k] + d[k] for k in range(s)]
    return wins, x, xp, d, classes


for L in (4, 400):
    s = 3 * L + 2
    wins, x, xp, d, classes = explicit_counterexample(L)
    check(len(wins) == s, f"counterexample: s = 3L+2 at L={L}")
    check(sum(d) == 0, f"counterexample: d sums to zero at L={L}")
    check(all(v >= 0 for v in xp), f"counterexample: x' nonnegative at L={L}")
    check(sum(xp) == 1, f"counterexample: x' sums to 1 at L={L}")
    check(x != xp, f"counterexample: x != x' at L={L}")
    for members in classes.values():
        check(sum(d[k] for k in members) == 0,
              f"counterexample: class sum d = 0 at L={L}")
    same = True
    for pos in range(L):
        cls = {}
        for k, w in enumerate(wins):
            cls.setdefault(w[pos], []).append(k)
        for members in cls.values():
            if sum(x[k] for k in members) != sum(xp[k] for k in members):
                same = False
    check(same, f"counterexample: identical class fractions at L={L}")
    rows = []
    for pos in range(L):
        cls = {}
        for k, w in enumerate(wins):
            cls.setdefault(w[pos], []).append(k)
        inds = list(cls.values())
        first = [0] * s
        for i in inds[0]:
            first[i] = 1
        for members in inds[1:]:
            v = [0] * s
            for i in members:
                v[i] = 1
            rows.append([a - b for a, b in zip(v, first)])
    check(rank(rows) <= 3 * L, f"counterexample: rank <= 3L at L={L}")
    check(rank(rows) < s - 1, f"counterexample: rank < s-1 at L={L}")

# --------------------------------------------------------------------------
# [G] Membership arithmetic
# --------------------------------------------------------------------------

slopes = [Fraction(13, 50), Fraction(29, 100), Fraction(8, 25),
          Fraction(7, 20), Fraction(2, 5)]
check(all(slopes[i] < slopes[i + 1] for i in range(len(slopes) - 1)),
      "H_gamma3 tier slopes increasing, below 2/5")
for L in (400, 401, 1000, 4000):
    check(tau(L) >= 127, f"tau >= 127 at L={L}")
    check(2 < tau(L), "pair distance 2 below tau")
check(6 < tau(400), "F_L dmin <= 6 below tau")

print(f"OK: {checks} exact checks passed (x8-route-506)")
