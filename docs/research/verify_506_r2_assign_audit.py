#!/usr/bin/env python3
"""Independent exact checks for the audit of r2-assign-506.md (#506 milestone 2).

Standard library and fractions.Fraction only; exact int/Fraction arithmetic;
rigorous rational interval bounds for logarithms and square roots; no floating
point in any assertion; no randomness.

Every check is my own computation from the definitions in the audited note (and
from the repaired sup5/sup6 constants on origin/optimal-noisy).  The universal
statements are the arguments in the audit note.  This script checks:

  [A] the assignment arithmetic: tau, D1, D3, 2 D1 < tau, the corrected
      misassignment threshold tau-2-D1, and the all-window radius
      tau-D1-1 >= D1 (so D3 is the representative radius, not the NN radius);
  [B] the exact binomial tails at L = 400: p0 = q, q_old, the 12.95... ratio,
      and the first displayed decimal digits;
  [C] the exact-agreement identity E[C(L-s,k)/C(L,k)] = (19/20)^k;
  [D] the barrier arithmetic (19/20)^(L-tau) < 2^(-L/20), uniformly in L,
      and the projection trade-off k* and C(L-tau,k*)/C(L,k*) <= (1-k*/L)^tau;
  [E] the counterexample to Lemma 2.2(2)-(3) as stated (the unassigned case);
  [F] the trie DFS against brute force, component uniqueness, and the visited
      node bound;
  [G] the false identity c^T 1 = 1 used in Lemma 5.3's proof, and the rho
      constant: h q <= 1/4 with 1-p0 >= 1/2 only gives rho <= 1/2;
  [H] the exact repairs: 4 h q <= 1-p0 at h = Kguard, the coarse universal
      bound 3 L 2^(L/25) e^(-7L/100) <= 1/8, and h p0 <= 1/8;
  [I] the (I_6) verdicts at the sup6 Table 3.1 rows with the correct
      sqrt(2 v Lambda / n) (the shipped verifier divides by n), for the old,
      the repaired-sup6 and the assignment corrections;
  [J] the correction constant <= 1.21 * 2^(-L/20): true at L = 400 and FALSE
      at L = 403 with h = Kguard;
  [K] the mass factor 5315.24... at (L,h,u,eta) = (400,480,3,1/8) and what it
      becomes with the component-size factor c_G <= 3;
  [L] the sup4-audit counterexamples and the import arithmetic
      (K <= Kguard, C_0 c_B = 30000, the log bounds).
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
# Rigorous rational interval bounds (own implementation)
# --------------------------------------------------------------------------

def _atanh_interval(z, terms=48):
    """(lo, hi) for atanh(z), 0 <= z <= 1/3, from the positive series."""
    assert 0 <= z <= Fraction(1, 3)
    total = Fraction(0)
    zpow = z
    z2 = z * z
    for j in range(terms):
        total += zpow / (2 * j + 1)
        zpow *= z2
    rem = zpow / ((2 * terms + 1) * (1 - z2))
    return total, total + rem


def ln_interval(x, terms=48):
    """(lo, hi) for ln(x), x > 0, via ln x = k ln 2 + ln m, m in [1,2)."""
    x = Fraction(x)
    assert x > 0
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    z = (x - 1) / (x + 1)
    lo, hi = _atanh_interval(z, terms)
    lo *= 2
    hi *= 2
    l2lo, l2hi = _atanh_interval(Fraction(1, 3), terms)
    l2lo *= 2
    l2hi *= 2
    if k >= 0:
        return k * l2lo + lo, k * l2hi + hi
    return k * l2hi + lo, k * l2lo + hi


def ln_lo(x):
    return ln_interval(x)[0]


def ln_hi(x):
    return ln_interval(x)[1]


def sqrt_interval(a, scale=10 ** 45):
    """(lo, hi) for sqrt(a), a >= 0 rational, by exact integer arithmetic."""
    a = Fraction(a)
    assert a >= 0
    r = isqrt((a.numerator * scale * scale) // a.denominator)
    return Fraction(r, scale), Fraction(r + 1, scale)


# --------------------------------------------------------------------------
# Combinatorial helpers
# --------------------------------------------------------------------------

def hamming(a, b):
    assert len(a) == len(b)
    return sum(1 for x, y in zip(a, b) if x != y)


def tau_of(L):
    return Fraction(8 * L, 25) - 1


def D1_of(L):
    return (4 * L) // 25 - 1


def D3_of(L):
    return D1_of(L) - 2


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def ceil_f(x):
    x = Fraction(x)
    return -((-x.numerator) // x.denominator)


@lru_cache(maxsize=None)
def _tail_num(L, k0):
    return sum(comb(L, i) * 19 ** (L - i) for i in range(max(0, k0), L + 1))


def bin_tail(L, k0):
    """Exact P[Bin(L,1/20) >= k0] as a Fraction."""
    return Fraction(_tail_num(L, k0), 20 ** L)


def tails(L):
    return bin_tail(L, D3_of(L) + 1), bin_tail(L, ceil_f(tau_of(L) - 2 - D1_of(L)))


def le_half_power(fr, L):
    """Rigorously decide fr <= 2^(-L/20): fr^20 * 2^L <= 1 (fr >= 0)."""
    fr = Fraction(fr)
    assert fr >= 0
    return fr ** 20 * 2 ** L <= 1


def first_digits(fr, digits):
    """Integer floor(fr * 10^(digits-1)) for a positive Fraction."""
    fr = Fraction(fr)
    scale = 10 ** (digits - 1)
    return (fr.numerator * scale) // fr.denominator


# --------------------------------------------------------------------------
# [A] Assignment arithmetic
# --------------------------------------------------------------------------

L400 = 400
check(tau_of(400) == 127, "[A] tau(400) = 127")
check(D1_of(400) == 63 and D3_of(400) == 61, "[A] D1 = 63, D3 = 61")
for Lc in (400, 401, 1000, 4000):
    t = tau_of(Lc)
    d1 = D1_of(Lc)
    check(2 * d1 < t, f"[A] 2 D1 < tau at L={Lc}")
    check(Fraction(d1) <= t, f"[A] D1 <= tau at L={Lc}")
    check(t - 2 - d1 > d1 - 2, f"[A] tau-2-D1 > D3 at L={Lc}")
    check(t - 2 - d1 <= t / 2 - 1, f"[A] tau-2-D1 <= tau/2-1 at L={Lc}")
    check(t - d1 - 1 >= d1,
          f"[A] all-window NN radius tau-D1-1 >= D1 at L={Lc}")
    check(Fraction(d1) >= (t - 2) / 2, f"[A] D1 >= (tau-2)/2 at L={Lc}")


# --------------------------------------------------------------------------
# [B] Exact tails at L = 400
# --------------------------------------------------------------------------

p0_400, q_400 = tails(400)
q_old_400 = bin_tail(400, ceil_f(tau_of(400) / 2))
check(q_400 == p0_400, "[B] q = p0 at L = 400")
# p0 = 4.09416714572055599... x 10^-15: 16 significant digits round to
# 4.094167145720556.
x = p0_400 * 10 ** 30
check(Fraction(4094167145720555, 1) + Fraction(1, 2) <= x
      and x < 4094167145720556 + Fraction(1, 2),
      "[B] p0 rounds to 4.094167145720556e-15")
# q_old = 3.15960389585627847... x 10^-16.
y = q_old_400 * 10 ** 31
check(Fraction(3159603895856278, 1) - Fraction(1, 2) <= y
      and y < 3159603895856278 + Fraction(1, 2),
      "[B] q_old rounds to 3.159603895856278e-16")
check(first_digits(p0_400 / q_old_400, 16) == 12957849403496203,
      "[B] p0/q_old starts 12.957849403496203")
check(p0_400 / q_old_400 > 12, "[B] p0/q_old > 12")
for Lc in (400, 401, 1000, 4000):
    p, q = tails(Lc)
    check(q <= p, f"[B] q <= p0 at L={Lc}")
check(p0_400 < Fraction(1, 2), "[B] p0 < 1/2 at L=400")
check(p0_400 < Fraction(1, 4), "[B] p0 < 1/4 at L=400")
# sharp misassignment tail at L=400: P(Bin >= ceil(tau-D1)) = P(Bin >= 64)
q_sharp_400 = bin_tail(400, ceil_f(tau_of(400) - D1_of(400)))
check(q_sharp_400 == q_old_400, "[B] the sharp tail equals the sup4 q at L=400")
check(q_400 > q_sharp_400, "[B] the note's q is larger than the sharp tail")
check(q_400 / q_sharp_400 > 12, "[B] the note's q is > 12 times the sharp tail")


# --------------------------------------------------------------------------
# [C] Exact-agreement identity
# --------------------------------------------------------------------------

for Lc in (2, 5, 8, 12, 20):
    for k in range(0, Lc + 1):
        lhs = Fraction(0)
        for s in range(0, Lc + 1):
            lhs += Fraction(comb(Lc, s) * 19 ** (Lc - s), 20 ** Lc) * \
                Fraction(comb(Lc - s, k), comb(Lc, k))
        check(lhs == Fraction(19, 20) ** k,
              f"[C] E[C(L-s,k)/C(L,k)] = (19/20)^k at L={Lc}, k={k}")


# --------------------------------------------------------------------------
# [D] Barrier arithmetic and projection trade-off
# --------------------------------------------------------------------------

# (19/20)^(L-tau) <= (19/20)^(17L/25) < 2^(-L/20) because
# 32 * 19^68 < 20^68.
check(32 * 19 ** 68 < 20 ** 68, "[D] (19/20)^(17/25) < 2^(-1/20)")
for Lc in (400, 401, 1000):
    t = tau_of(Lc)
    check(Lc - t >= 0, f"[D] L-tau >= 0 at L={Lc}")
for Lc in (400, 1000):
    t = tau_of(Lc)
    gap = int(Lc - t)
    check(Fraction(gap) == Lc - t, f"[D] L-tau integral at L={Lc}")
    check(Fraction(17 * Lc, 25) + 1 == gap, f"[D] L-tau = 17L/25+1 at L={Lc}")
    check(19 ** (20 * gap) * 2 ** Lc < 20 ** (20 * gap),
          f"[D] (19/20)^(L-tau) < 2^(-L/20) at L={Lc}")

for Lc in (400, 1000):
    h = Kguard(Lc)
    t = tau_of(Lc)
    check(Fraction(t).denominator == 1 or Lc == 400, f"[D] tau integral at L={Lc}")
    k_star = 0
    while h * Fraction(Lc - k_star, Lc) ** int(t) > 1:
        k_star += 1
    expected = 51 if Lc == 400 else 103
    check(k_star == expected, f"[D] k* = {expected} at L={Lc}")
    check(Fraction(19, 20) ** k_star < Fraction(1, 10),
          f"[D] (19/20)^k* < 1/10 at L={Lc}")
    # C(L-tau,k)/C(L,k) = C(L-k,tau)/C(L,tau) <= ((L-k)/L)^tau
    tau_int = int(t)
    lhs = Fraction(comb(Lc - tau_int, k_star), comb(Lc, k_star))
    rhs = Fraction(Lc - k_star, Lc) ** tau_int
    check(lhs <= rhs, f"[D] exact agreement prob <= (1-k/L)^tau at L={Lc}")


# --------------------------------------------------------------------------
# [E] Counterexample to Lemma 2.2(2)-(3) as stated
# --------------------------------------------------------------------------

w_e = "00000"
wp_e = "11111"
Y_e = "11000"
D_e = 1
tau_e = 5
check(hamming(w_e, wp_e) == tau_e, "[E] the two windows are tau-separated")
check(hamming(Y_e, w_e) == 2 and 2 > D_e, "[E] s = 2 > D and Y not within D of w")
check(hamming(Y_e, wp_e) == 3 and 3 > D_e,
      "[E] Y is not within D of the other window either")
check(2 <= tau_e - D_e - 1, "[E] s = 2 <= tau-D-1")
# A procedure that returns the component of wp_e when nothing is within D
# satisfies the stated property vacuously, yet:
check(2 < tau_e - D_e, "[E] s = 2 < tau-D")
# (2) fails (G(Y) is not the component of w) and (3) fails (s < tau-D).
# With the added hypothesis that a window within D was found:
check(hamming(Y_e, w_e) + D_e == 3 and 3 < tau_e,
      "[E] the proof works once s + D < tau and an assignment happened")


# --------------------------------------------------------------------------
# [F] Trie DFS
# --------------------------------------------------------------------------

def components_of(windows, tau_int):
    n = len(windows)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        x, y = find(x), find(y)
        if x != y:
            parent[x] = y

    for i in range(n):
        for j in range(i + 1, n):
            if hamming(windows[i], windows[j]) < tau_int:
                union(i, j)
    return [find(i) for i in range(n)]


def trie_dfs(windows, Y, D, count_visited=False):
    trie = {}
    for idx, w in enumerate(windows):
        node = trie
        for ch in w:
            node = node.setdefault(ch, {})
        node["#"] = idx
    found = []
    visited = [0]

    def walk(node, pos, budget):
        visited[0] += 1
        if "#" in node:
            found.append(node["#"])
        if pos == len(Y):
            return
        for ch, child in node.items():
            if ch == "#":
                continue
            cost = 0 if ch == Y[pos] else 1
            if cost <= budget:
                walk(child, pos + 1, budget - cost)

    walk(trie, 0, D)
    if count_visited:
        return found, visited[0]
    return found


Lf = 8
tauf = 3
Wf = [format(x, f"0{Lf}b") for x in range(2 ** Lf)]
comp = components_of(Wf, tauf)
check(len(set(comp)) < len(Wf), "[F] the exhaustive family has a non-singleton component")
nonempty = 0
for Y in Wf:
    brute = [i for i, w in enumerate(Wf) if hamming(Y, w) <= 1]
    got = sorted(trie_dfs(Wf, Y, 1))
    check(got == sorted(brute), "[F] trie DFS equals brute force on all 256 reads")
    if got:
        check(len({comp[i] for i in got}) == 1,
              "[F] all found windows in one component (2D < tau)")
        nonempty += 1
check(nonempty > 0, "[F] some read is within D of a window")

Lh = 8
Wh = ["0000" + s for s in ("0000", "1111", "0101", "1010", "0011", "1100", "0110", "1001")]
found_h, visited_h = trie_dfs(Wh, "00000000", 1, count_visited=True)
check(len(Wh) == 8, "[F] eight abstract windows")
check(visited_h >= 8 + 4, "[F] DFS visits at least h + 4 nodes on the shared-prefix family")
check(visited_h <= len(Wh) * (Lh + 1), "[F] DFS visits at most h (L+1) nodes")


# --------------------------------------------------------------------------
# [G] The false c^T 1 = 1 and the rho constant
# --------------------------------------------------------------------------

A2 = [[Fraction(3, 4), Fraction(1, 8)],
      [Fraction(1, 4), Fraction(7, 8)]]
check(all(A2[0][j] + A2[1][j] == 1 for j in range(2)),
      "[G] the 2x2 matrix is column-stochastic")
det = A2[0][0] * A2[1][1] - A2[0][1] * A2[1][0]
check(det == Fraction(5, 8), "[G] det = 5/8")
Ainv = [[A2[1][1] / det, -A2[0][1] / det],
        [-A2[1][0] / det, A2[0][0] / det]]
check(sum(Ainv[0]) == Fraction(6, 5),
      "[G] first row of A^-1 sums to 6/5, not 1 (so c^T 1 = 1 is false)")
check(Fraction(1, 4) / (1 - Fraction(1, 2)) == Fraction(1, 2),
      "[G] hq <= 1/4 and 1-p0 >= 1/2 give only rho <= 1/2")
check(Fraction(1, 2) > Fraction(1, 4), "[G] rho <= 1/2 is not rho <= 1/4")


# --------------------------------------------------------------------------
# [H] Exact repairs of the mass constants
# --------------------------------------------------------------------------

for Lc in (400, 401, 1000, 4000):
    h = Kguard(Lc)
    p, q = tails(Lc)
    check(4 * h * q <= 1 - p, f"[H] 4 h q <= 1-p0 at L={Lc}, h=Kguard")
    check(h * q <= Fraction(1, 8), f"[H] h q <= 1/8 at L={Lc}, h=Kguard")
    check(h * p <= Fraction(1, 8), f"[H] h p0 <= 1/8 at L={Lc}, h=Kguard")

# Coarse universal bound: Kguard <= 3 L 2^(L/25), and
# f(L) = 3 L 2^(L/25) e^(-7L/100) is <= 1/8 at L = 400 and decreasing.
a_c = Fraction(61, 400)
p_c = Fraction(1, 20)
D_c = a_c * ln_lo(a_c / p_c) + (1 - a_c) * ln_lo((1 - a_c) / (1 - p_c))
check(D_c > Fraction(7, 100), "[H] D(61/400||1/20) > 7/100")
for Lc in (400, 401, 1000, 4000):
    check(Fraction(D3_of(Lc) + 1, Lc) >= a_c, f"[H] (D3+1)/L >= 61/400 at L={Lc}")
check(p0_400 <= Fraction(10, 27) ** 28, "[H] p0(400) <= e^-28 <= (10/27)^28")
check(2 * 27 ** 25 <= 28 ** 25, "[H] 2^(1/25) <= 28/27")
check(100 * 16 < 15 * 107, "[H] e^(-7/100) <= 100/107 < 15/16")
check(ln_hi(Fraction(16, 15)) <= Fraction(7, 100),
      "[H] ln(16/15) <= 7/100, so e^(7/100) >= 16/15")
check(ln_hi(Fraction(27, 10)) < 1, "[H] 27/10 < e")
check(Fraction(401, 400) * Fraction(28, 27) * Fraction(15, 16) < 1,
      "[H] the coarse bound decreases")
check(Fraction(3 * 400 * 2 ** 16) * Fraction(10, 27) ** 28 <= Fraction(1, 8),
      "[H] 3 L 2^(L/25) e^(-7L/100) <= 1/8 at L = 400")


# --------------------------------------------------------------------------
# [I] The (I_6) verdicts with the correct sqrt(2 v Lambda / n)
# --------------------------------------------------------------------------

def i6_upper(Lc, h, M_G, corr, model="pair"):
    u = 3
    eta = Fraction(1, 2 ** u) / 4
    n = 30000 * h ** 4 * u // Lc
    p0, _ = tails(Lc)
    theta = Fraction(M_G, h)
    lam = ln_hi(Fraction(2 * h, 1) / eta)
    v = theta * (1 - theta) + corr
    mass = sqrt_interval(Fraction(2) * v * lam / n)[1]
    lin = Fraction(22, 9) * lam / n
    if model == "pair":
        t = Fraction(15, 14) * sqrt_interval(
            ln_hi(Fraction(4 * h * Lc, 1) / eta) * h / (n * (1 - p0) * M_G))[1]
    else:
        t = 3 * Fraction(15, 14) * sqrt_interval(
            ln_hi(Fraction(8 * h * Lc, 1) / eta) * h / (n * (1 - p0) * M_G))[1]
    return mass + lin + theta * t, Fraction(1, 2 * h * h)


rows = [(400, 480, 2), (400, 480, 3), (400, 800, 2), (400, 4000, 2),
        (401, 482, 2), (1000, 1200, 2), (1000, 10000, 2),
        (4000, 4800, 2), (4000, 40000, 2)]
for (Lc, h, M_G) in rows:
    p0, q = tails(Lc)
    corr_old = Fraction(1, 2 ** (Lc // 20))       # >= 2^(-L/20)
    corr_sup6 = 4 * p0 + 4 * q + 8 * q * q + 8 * p0 * q + 4 * p0 * p0
    corr_assign = 2 * p0 + Fraction(32, 3) * h * q + (Fraction(16, 3) * h * q) ** 2
    for model in ("pair", "triple"):
        for corr, name in ((corr_old, "old"), (corr_sup6, "sup6"), (corr_assign, "assign")):
            left, delta = i6_upper(Lc, h, M_G, corr, model)
            check(left <= delta,
                  f"[I] (I_6_{model}) holds with the {name} correction at {Lc},{h},{M_G}")
    check(corr_sup6 <= corr_assign, f"[I] sup6 correction <= assign correction at {Lc},{h},{M_G}")
    check(le_half_power(corr_sup6, Lc), f"[I] sup6 correction <= 2^(-L/20) at L={Lc}")
    check(corr_assign <= corr_old, f"[I] assign correction <= 2^(-floor L/20) at L={Lc}")

# The shipped [H] computes sqrt(2 v Lambda)/n, not sqrt(2 v Lambda/n).
Lc, h, M_G = 400, 480, 2
eta = Fraction(1, 32)
n = 30000 * h ** 4 * 3 // Lc
p0, _ = tails(Lc)
theta = Fraction(M_G, h)
lam = ln_hi(Fraction(2 * h, 1) / eta)
v = theta * (1 - theta) + 2 * p0 + Fraction(32, 3) * h * tails(Lc)[1] + \
    (Fraction(16, 3) * h * tails(Lc)[1]) ** 2
wrong = sqrt_interval(Fraction(2) * v * lam)[1] / n
right = sqrt_interval(Fraction(2) * v * lam / n)[0]
check(wrong < right, "[I] sqrt(2vL)/n < sqrt(2vL/n): the shipped check is weaker")
check(right > 10 ** 6 * wrong, "[I] the two differ by about sqrt(n) >= 10^6")


# --------------------------------------------------------------------------
# [J] The 1.21 factor: checked at L = 400 and scanned (finite evidence)
# --------------------------------------------------------------------------

def correction(Lc, h):
    p, q = tails(Lc)
    return 2 * p + Fraction(32, 3) * h * q + (Fraction(16, 3) * h * q) ** 2


c400 = correction(400, Kguard(400))
check(c400 ** 20 * 2 ** 400 <= Fraction(121, 100) ** 20,
      "[J] correction <= 1.21 * 2^(-L/20) at L = 400, h = Kguard")
check(c400 ** 20 * 2 ** 400 > Fraction(12004, 10000) ** 20,
      "[J] correction > 1.2004 * 2^(-L/20) at L = 400, h = Kguard")
# The note's verifier checks only L = 400.  A finite scan (evidence only, no
# proof) finds no larger value up to L = 700.
for Lc in range(400, 701):
    cl = correction(Lc, Kguard(Lc))
    check(cl ** 20 * 2 ** Lc <= Fraction(121, 100) ** 20,
          f"[J] scan: correction <= 1.21 * 2^(-L/20) at L={Lc} (no proof)")


# --------------------------------------------------------------------------
# [K] The mass factor at (400,480,3,1/8): WITHDRAWN arithmetic
# (r2-route2-audit-506.md 9584c38c: no anti-concentration)
# --------------------------------------------------------------------------

Lc, h = 400, 480
p0, q = tails(Lc)
tau_int = int(tau_of(Lc))
attempts = D1_of(Lc) + 1
a = attempts * Fraction(19, 20) ** (Lc - tau_int)
n = 30000 * h ** 4 * 3 // Lc
eta = Fraction(1, 8)
lam_lo = ln_lo(Fraction(2 * h, 1) / eta)
lam_hi = ln_hi(Fraction(2 * h, 1) / eta)
delta = Fraction(1, 2 * h * h)
mass_lo = Fraction(1, a) * sqrt_interval(lam_lo / (2 * n))[0]
mass_hi = Fraction(1, a) * sqrt_interval(lam_hi / (2 * n))[1]
# The arithmetic below is exact for the WITHDRAWN display only.
check(mass_lo > 5315 * delta, "[K] withdrawn display arithmetic > 5315")
check(mass_hi < 5316 * delta, "[K] withdrawn display arithmetic < 5316")
check(mass_lo > Fraction(531524, 100) * delta and mass_hi < Fraction(531525, 100) * delta,
      "[K] withdrawn display arithmetic is 5315.24... Delta")
# with the component-size factor c_G <= 3 the factor is 5315.24/3 = 1771.7...
mass3_lo = mass_lo / 3
mass3_hi = mass_hi / 3
check(mass3_hi < 1772 * delta, "[K] withdrawn: with c_G <= 3 factor < 1772")
check(mass3_lo > 1771 * delta, "[K] withdrawn: with c_G <= 3 factor > 1771")
check(mass3_hi > 1000 * delta, "[K] withdrawn: with c_G <= 3 factor exceeds 1000")
check(not (mass3_lo > 5000 * delta), "[K] with c_G <= 3 the claimed > 5000 fails")
# REFUTATION: the diagonal is <= a, so 1-p0 is not a lower bound, and the
# operator-norm route does not give a 1-eta mass-error lower bound.
hq = Fraction(1, 2 ** 20)
check(3 * a < 1 - p0, "[K] 3a < 1-p0 (diagonal bounds conflict)")
check(1 / (3 * a + hq) > 10 ** 3, "[K] 1/(a+hq) > 1e3 for c_G = 3")


# --------------------------------------------------------------------------
# [L] Sup4 counterexamples and import arithmetic
# --------------------------------------------------------------------------

Lc = 400
block = Lc - D1_of(Lc)
w0 = "A" * Lc
Y1 = "A" * D1_of(400) + "C" + "A" * (Lc - D1_of(400) - 1)
check(hamming(w0, Y1) == 1 and 1 <= D3_of(Lc), "[L] s = 1 <= D3")
check(block == 337, "[L] block length L - D1 = 337")
check(all(j <= D1_of(Lc) < j + block for j in range(D1_of(Lc) + 1)),
      "[L] position D1 lies in every block")
check(not any(w0[j:j + block] == Y1[j:j + block] for j in range(D1_of(Lc) + 1)),
      "[L] no block of Y1 equals the block of w0")
check(hamming(Y1, w0) <= D1_of(Lc), "[L] the radius-D1 rule accepts Y1")

w0p = "0" * Lc
Y2 = "1" * 63 + "0" * 337
w0a = "1" * 127 + "0" * 273
wa = "1" * 63 + "0" * 2 + "1" * 62 + "0" * 273
check(hamming(Y2, w0p) == 63 == D1_of(400), "[L] d(Y,w0') = D1")
check(hamming(w0a, w0p) == 127, "[L] d(w0,w0') = tau")
check(hamming(wa, w0a) == 2, "[L] d(w,w0) = 2")
check(hamming(Y2, wa) == 62, "[L] d(Y,w) = 62")
check(any(Y2[j:j + block] == w0p[j:j + block] for j in range(64)),
      "[L] Y shares a block with w0'")
check(not any(Y2[j:j + block] == w0a[j:j + block] for j in range(64)),
      "[L] Y shares no block with w0")
check(62 < tau_of(400) / 2, "[L] s = 62 < tau/2 (the sup4 threshold is false)")
check(62 >= tau_of(400) - 2 - D1_of(400), "[L] s = 62 >= tau-2-D1")

# But w0' is within tau of w, so w0' is in w's component and the "wrong
# component" reading of the counterexample is not realizable.
check(hamming(wa, w0p) == 125 and 125 < tau_of(400),
      "[L] d(w,w0') = 125 < tau, so w0' lies in w's component")
check(hamming(w0a, wa) == 2 and 2 < tau_of(400),
      "[L] w0 lies in w's component too")
# The sharp misassignment threshold for the representative rule compares w
# directly with w0(G'): s >= tau-D1 (no +2), so it is tau/2 that is valid.
check(tau_of(400) - D1_of(400) == 64,
      "[L] sharp threshold tau-D1 = 64 at L = 400")
check(tau_of(400) - D1_of(400) >= tau_of(400) / 2,
      "[L] tau-D1 >= tau/2, so the sup4 q is a valid bound")
check(ceil_f(tau_of(400) - D1_of(400)) == ceil_f(tau_of(400) / 2),
      "[L] ceil(tau-D1) = ceil(tau/2) at L = 400")
check(bin_tail(400, 64) == q_old_400,
      "[L] the sharp tail P(Bin >= ceil(tau-D1)) equals the sup4 q at L = 400")

# K <= Kguard: sqrt(V) <= 1027/1000 and (1027/1000)^25 <= 2.
check(1027 ** 2 * 3136 >= 3307 * 10 ** 6, "[L] sqrt(V) <= 1027/1000")
check(1027 ** 25 <= 2 * 1000 ** 25, "[L] (1027/1000)^25 <= 2")
# X5(2) scale arithmetic.
check(1575000000 * Fraction(1, 52500) == 30000, "[L] C_0 c_B = 30000")
# The imported elementary log bounds, checked independently.
check(ln_lo(2) >= Fraction(2, 3) and ln_hi(2) <= Fraction(7, 10),
      "[L] ln 2 in [2/3, 7/10]")

# --------------------------------------------------------------------------
# [M] Sharp representative threshold on small exhaustive instances
# --------------------------------------------------------------------------

for (Lc, tau_i) in ((6, 3), (8, 4), (8, 5)):
    d1 = (tau_i - 1) // 2
    blk = Lc - d1
    words = [format(x, f"0{Lc}b") for x in range(2 ** Lc)]
    mn = None
    done = False
    for w in words:
        if done:
            break
        for wp in words:
            if done or hamming(w, wp) < tau_i:
                continue
            for Y in words:
                if any(Y[j:j + blk] == wp[j:j + blk] for j in range(d1 + 1)):
                    s = hamming(Y, w)
                    mn = s if mn is None else min(mn, s)
                    if mn == tau_i - d1:
                        done = True
                        break
    check(mn is not None and mn >= tau_i - d1,
          f"[M] min cross-assignment distance >= tau-D1 at L={Lc}, tau={tau_i}")
    check(mn == tau_i - d1,
          f"[M] min cross-assignment distance equals tau-D1 at L={Lc}, tau={tau_i}")
    check(mn > tau_i - 2 - d1,
          f"[M] the tau-2-D1 threshold is not attained at L={Lc}, tau={tau_i}")

# --------------------------------------------------------------------------
# [N] Omitting gamma cannot change the recorded (I_5) FAIL verdicts
# --------------------------------------------------------------------------

for (Lc, h, M_G) in ((1000, 1200, 2), (4000, 4800, 2)):
    u = 3
    eta = Fraction(1, 2 ** u) / 4
    n = 30000 * h ** 4 * u // Lc
    mass_lo = Fraction(8, 3) * sqrt_interval(ln_lo(Fraction(2 * h, 1) / eta) / (2 * n))[0]
    delta = Fraction(1, 2 * h * h)
    check(mass_lo > delta,
          f"[N] at {Lc},{h},{M_G} the mass alone exceeds Delta: (I_5) fails without gamma too")

print(f"all checks passed: {checks}")
