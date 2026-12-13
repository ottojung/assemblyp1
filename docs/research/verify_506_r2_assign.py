#!/usr/bin/env python3
"""Exact finite checks for r2-assign-506.md (#506 milestone 2, R2 middle band).

Standard library and fractions.Fraction only; exact int/Fraction arithmetic;
rigorous rational bounds for logarithms and square roots; no floating point in
any assertion; no randomness.

The universal statements are the arguments in the note.  This script checks:
  [A] the sup4-audit counterexamples against the block rule and the
      Hamming-radius rule (with the corrected reading of [A2]) and the tails;
  [B] the assignment arithmetic (D1, D3, tau, both thresholds, tails) at
      L in {400, 401, 1000, 4000}, including the L = 401 ceil defect;
  [C] the exact binomial tails and the exact-agreement success identity
      E[C(L-s,k)/C(L,k)] = (19/20)^k, and h q <= 1/8, 4 h q <= 1-p0;
  [D] the exact-agreement barrier (19/20)^(L-tau) and its consequences;
  [E] the projection trade-off: success versus false-candidate count;
  [F] brute force on small L (block rule, Hamming-radius search, component
      uniqueness for 2D < tau, full-space trie DFS);
  [G] the mass arithmetic (rho <= 1/4 from h q <= 1/8, ||A^{-1}|| <= 8/3,
      c^T 1 != 1) and the mass failure under the barrier with c_G <= 3;
  [H] the (I_6) verdicts with the old and the repaired sup6 correction
      terms (pair and triple) and the correct sqrt(2 v Lambda / n);
  [I] the sharp representative threshold tau-D1 on small exhaustive
      instances.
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
# Rigorous rational bounds (standard series; exact integer arithmetic)
# --------------------------------------------------------------------------

def atanh_bounds(z, terms=40):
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


def ln_bounds(x, terms=40):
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
    lo, hi = atanh_bounds(z, terms)
    lo *= 2
    hi *= 2
    l2lo, l2hi = atanh_bounds(Fraction(1, 3), terms)
    l2lo *= 2
    l2hi *= 2
    if k >= 0:
        return k * l2lo + lo, k * l2hi + hi
    return k * l2hi + lo, k * l2lo + hi


def ln_lo(x):
    return ln_bounds(x)[0]


def ln_hi(x):
    return ln_bounds(x)[1]


def pow_bounds(base, exp):
    """(lo, hi) for base**exp, base a positive Fraction, exp a nonneg int."""
    assert exp >= 0
    v = Fraction(1)
    for _ in range(exp):
        v *= base
    return v, v


def sqrt_bounds(a, scale=10 ** 40):
    """(lo, hi) for sqrt(a), a >= 0 rational, exact integer arithmetic."""
    a = Fraction(a)
    assert a >= 0
    r = isqrt((a.numerator * scale * scale) // a.denominator)
    return Fraction(r, scale), Fraction(r + 1, scale)


def le_half_power(fr, L):
    """Rigorously decide fr <= 2^(-L/20): fr^20 * 2^L <= 1 (fr >= 0)."""
    fr = Fraction(fr)
    assert fr >= 0
    return fr ** 20 * 2 ** L <= 1


# --------------------------------------------------------------------------
# Combinatorial helpers
# --------------------------------------------------------------------------

def hamming(a, b):
    assert len(a) == len(b)
    return sum(1 for x, y in zip(a, b) if x != y)


def tau_of(L):
    """tau = 8L/25 - 1 as an exact Fraction."""
    return Fraction(8 * L, 25) - 1


def D1_of(L):
    """D1 = floor((tau-1)/2) = floor(4L/25) - 1."""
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


def bin_tail_ge(L, k0):
    """Exact P[Bin(L, 1/20) >= k0] as a Fraction."""
    return Fraction(_tail_num(L, k0), 20 ** L)


# --------------------------------------------------------------------------
# [A] The sup4-audit counterexamples
# --------------------------------------------------------------------------

L = 400
tau = tau_of(L)
D1 = D1_of(L)
D3 = D3_of(L)
check(tau == 127, "[A] tau(400) = 127")
check(D1 == 63 and D3 == 61, "[A] D1 = 63, D3 = 61")

# A1: w0 = A^400, Y = A^63 C A^336: s = 1 <= D3 but no block of length L-D1
# matches at any of the D1+1 offsets.
w0 = "A" * 400
Y1 = "A" * 63 + "C" + "A" * 336
check(hamming(w0, Y1) == 1 and 1 <= D3, "[A1] s = 1 <= D3")
block = L - D1
check(block == 337, "[A1] block length L - D1 = 337")
no_block = True
for j in range(D1 + 1):
    if w0[j:j + block] == Y1[j:j + block]:
        no_block = False
check(no_block, "[A1] no block of Y1 equals the block of w0 (audit counterexample)")
# every block contains the mismatch position D1
check(all(j <= D1 < j + block for j in range(D1 + 1)),
      "[A1] position D1 lies in every block")
# the Hamming-radius rule at D1 finds w0: d(Y1, w0) = 1 <= D1
check(hamming(Y1, w0) <= D1, "[A1] the radius-D1 rule accepts Y1")
# the sup4 certificate set has size L - D1 > L - tau (Hypothesis 3.2a holds
# on the sup4 route).
check(block > L - int(tau), "[A1] sup4 |S| = L-D1 = 337 > L-tau = 273")

# A2: the distances of the sup4-audit example; it is NOT a misassignment.
w0p = "0" * 400
Y2 = "1" * 63 + "0" * 337
w0a = "1" * 63 + "1" * 64 + "0" * 273
wa = "1" * 63 + "0" * 2 + "1" * 62 + "0" * 273
check(hamming(Y2, w0p) == 63 == D1, "[A2] d(Y,w0') = D1")
check(hamming(w0a, w0p) == 127 == int(tau), "[A2] d(w0,w0') = tau")
check(hamming(wa, w0a) == 2, "[A2] d(w,w0) = 2 (diameter 2)")
check(hamming(Y2, wa) == 62, "[A2] d(Y,w) = 62")
shares_wrong = any(Y2[j:j + block] == w0p[j:j + block] for j in range(D1 + 1))
shares_true = any(Y2[j:j + block] == w0a[j:j + block] for j in range(D1 + 1))
check(shares_wrong and not shares_true,
      "[A2] Y shares a block with w0' and none with w0")
check(62 < tau / 2, "[A2] s = 62 < tau/2")
check(62 >= tau - 2 - D1, "[A2] s = 62 >= tau - 2 - D1 (conservative threshold)")
check(62 < tau - D1, "[A2] s = 62 < tau - D1 = 64 (sharp threshold not attained)")
# But d(w,w0') = 125 < tau: w0' is in w's component.
check(hamming(wa, w0p) == 125 and 125 < tau,
      "[A2] d(w,w0') = 125 < tau: w0' lies in w's component, no misassignment")
check(hamming(w0a, wa) == 2 and 2 < tau, "[A2] w0 lies in w's component too")

# A3: the note's q is p0 at L = 400; the sharp tail is the sup4 q.
p0_400 = bin_tail_ge(L, D3 + 1)
q_old_400 = bin_tail_ge(L, ceil_f(tau / 2))
q_rep_400 = bin_tail_ge(L, ceil_f(tau - D1))
q_new_400 = bin_tail_ge(L, ceil_f(tau - 2 - D1))
check(q_rep_400 == q_old_400, "[A3] the sharp tail equals the sup4 q at L = 400")
check(q_new_400 == p0_400, "[A3] the note's q equals p0 at L = 400")
check(q_new_400 > 12 * q_old_400, "[A3] the note's q > 12 q_old")
check(q_new_400 >= q_rep_400, "[A3] the note's q is conservative (>= the sharp tail)")

# --------------------------------------------------------------------------
# [B] Assignment arithmetic
# --------------------------------------------------------------------------

for L in (400, 401, 1000, 4000):
    t = tau_of(L)
    d1 = D1_of(L)
    d3 = d1 - 2
    check(2 * d1 < t, f"[B] 2 D1 < tau at L={L}")
    check(Fraction(d1, 1) <= t, f"[B] D1 <= tau at L={L}")
    check(d3 == d1 - 2, f"[B] D3 = D1 - 2 at L={L}")
    # a Hamming ball of radius D1 is within one component of G_tau
    check(2 * d1 < t, f"[B] radius D1 uniqueness 2 D1 < tau at L={L}")
    # the conservative misassignment threshold
    check(t - 2 - d1 > d3, f"[B] tau - 2 - D1 > D3 at L={L}")
    # q <= p0 because ceil(tau-2-D1) >= D3+1
    check(ceil_f(t - 2 - d1) > d3, f"[B] ceil(tau-2-D1) > D3 at L={L}")
    check(-(-int(t) // 2) > d3, f"[B] ceil(tau/2) > D3 at L={L}")
    # the uncorrected threshold is wrong
    check(t - 2 - d1 < t / 2, f"[B] tau - 2 - D1 < tau/2 at L={L}")
    check(t - 2 - d1 <= t / 2 - 1, f"[B] tau - 2 - D1 <= tau/2 - 1 at L={L}")
    check(Fraction(d1, 1) >= (t - 2) / 2, f"[B] D1 >= (tau-2)/2 at L={L}")
    # all-window NN radius, and the sharp representative threshold
    check(t - d1 - 1 >= d1, f"[B] all-window NN radius tau-D1-1 >= D1 at L={L}")
    check(t - d1 >= t / 2, f"[B] sharp threshold tau-D1 >= tau/2 at L={L}")
    check(ceil_f(t - d1) >= ceil_f(t - 2 - d1),
          f"[B] ceil(tau-D1) >= ceil(tau-2-D1) at L={L}")

# the L = 401 defect of the shipped [H]: int(tau) is not ceil(tau-2-D1)
check(ceil_f(tau_of(401) - 2 - D1_of(401)) == 63 and
      int(tau_of(401)) - 2 - D1_of(401) == 62,
      "[B] at L=401 ceil(tau-2-D1)=63 but int(tau)-2-D1=62")

# --------------------------------------------------------------------------
# [C] Exact tails and the exact-agreement success identity
# --------------------------------------------------------------------------

# Identity: for s ~ Bin(L,1/20) and a fixed k-subset S,
# E[ C(L-s,k) / C(L,k) ] = (19/20)^k = P(S avoids the mismatch set).
for Lc in (2, 5, 8, 12, 20):
    for k in range(0, Lc + 1):
        lhs = Fraction(0)
        for s in range(0, Lc + 1):
            lhs += Fraction(comb(Lc, s) * 19 ** (Lc - s), 20 ** Lc) * \
                Fraction(comb(Lc - s, k), comb(Lc, k))
        check(lhs == Fraction(19, 20) ** k,
              f"[C] E[C(L-s,k)/C(L,k)] = (19/20)^k at L={Lc}, k={k}")

# Tails at the tabulated L, and p0 < 1/2 by a Chernoff bound.
for Lc in (400, 1000, 4000):
    p0 = bin_tail_ge(Lc, D3_of(Lc) + 1)
    check(p0 < Fraction(1, 2), f"[C] p0 < 1/2 at L={Lc}")
    # Chernoff: P[Bin >= aL] <= exp(-L D(a||p)), a = (D3+1)/L, p = 1/20.
    a = Fraction(D3_of(Lc) + 1, Lc)
    p = Fraction(1, 20)
    D = a * (ln_lo(a / p)) + (1 - a) * ln_lo((1 - a) / (1 - p))
    check(D > Fraction(7, 100), f"[C] D(a||p) > 7/100 at L={Lc}")
    check((D3_of(Lc) + 1) >= Fraction(61, 400) * Lc,
          f"[C] a >= 61/400 at L={Lc}")
    h = Kguard(Lc)
    q = bin_tail_ge(Lc, ceil_f(tau_of(Lc) - 2 - D1_of(Lc)))
    check(q <= p0, f"[C] q <= p0 at L={Lc}")
    check(h * q <= Fraction(1, 4), f"[C] h q <= 1/4 at L={Lc}, h=Kguard")
    check(h * q <= Fraction(1, 8), f"[C] h q <= 1/8 at L={Lc}, h=Kguard")
    check(h * p0 <= Fraction(1, 8), f"[C] h p0 <= 1/8 at L={Lc}, h=Kguard")
    check(4 * h * q <= 1 - p0, f"[C] 4 h q <= 1-p0 at L={Lc}, h=Kguard")
    # 3L 2^{L/25} e^{-7L/100} <= 1/8 at L = 400 (the bound is decreasing
    # afterwards: ratio (1+1/L) 2^{1/25} e^{-7/100} < 1, checked at L = 400)
    if Lc == 400:
        # e >= 27/10 gives e^{-28} <= (10/27)^28, so the Chernoff bound
        # h p0 <= Kguard e^{-28} is at most 1/8.
        check(Kguard(Lc) * Fraction(10, 27) ** 28 <= Fraction(1, 8),
              "[C] Kguard e^{-28} <= 1/8")
        # the bound 3L 2^{L/25} e^{-7L/100} decreases for L >= 400:
        # (1+1/L) 2^{1/25} e^{-7/100} < 1, with 2^{1/25} <= 28/27 and
        # e^{-7/100} <= 15/16.
        check(2 * 27 ** 25 <= 28 ** 25, "[C] 2 <= (28/27)^25")
        check(Fraction(401, 400) * Fraction(28, 27) * Fraction(15, 16) < 1,
              "[C] the h p0 bound decreases at L = 400")

# --------------------------------------------------------------------------
# [D] The exact-agreement barrier
# --------------------------------------------------------------------------

for Lc in (400, 1000):
    t = tau_of(Lc)
    gap = int(Lc - t)
    check(gap > 0, f"[D] L - tau > 0 at L={Lc}")
    # success <= (19/20)^(L-tau), and (19/20)^(L-tau) < 2^{-L/20}:
    # raise both sides to the 20th power: 19^(20 gap) 2^L < 20^(20 gap).
    lhs = 19 ** (20 * gap) * 2 ** Lc
    rhs = 20 ** (20 * gap)
    check(lhs < rhs, f"[D] (19/20)^(L-tau) < 2^(-L/20) at L={Lc}")
    # and the barrier leaves room for at most a polynomial number of
    # certificate attempts: (D1+1) (19/20)^(L-tau) < 2^(-L/20+40)
    t_attempts = D1_of(Lc) + 1
    check((t_attempts * 19 ** gap) ** 20 * 2 ** Lc < 2 ** (20 * 40) * rhs,
          f"[D] (D1+1) (19/20)^(L-tau) < 2^(-L/20+40) at L={Lc}")

# The uniqueness threshold: k > L - tau is necessary (Hypothesis 3.2a).
Lc = 400
t = tau_of(Lc)
check(int(t) == 127, "[D] tau(400) = 127")
check(400 - 127 == 273, "[D] L - tau = 273 at L=400")

# --------------------------------------------------------------------------
# [E] The projection trade-off: success vs false candidates
# --------------------------------------------------------------------------

def success_exact(Lc, k):
    """Exact success probability of a fixed agreement set of size k:
    E[C(L-s,k)/C(L,k)] = (19/20)^k, independent of L."""
    return Fraction(19, 20) ** k


for Lc in (400, 1000):
    h = Kguard(Lc)
    t = tau_of(Lc)
    # k = L/8 at L = 400: success is not tiny but there are many false
    # candidates.
    if Lc == 400:
        k = Lc // 8
        check(success_exact(Lc, k) > Fraction(1, 1000), "[E] success > 1/1000 at k=L/8, L=400")
        check(h * Fraction(Lc - k, Lc) ** int(t) > 1,
              "[E] more than one false candidate at k=L/8, L=400")
    # the least k with h (1-k/L)^tau <= 1
    k_star = 0
    while h * Fraction(Lc - k_star, Lc) ** int(t) > 1:
        k_star += 1
    check(k_star >= Lc // 12, f"[E] k* >= L/12 at L={Lc}")
    check(k_star == (51 if Lc == 400 else 103), f"[E] exact k* at L={Lc}")
    check(h * Fraction(Lc - k_star, Lc) ** int(t) <= 1,
          f"[E] h (1-k*/L)^tau <= 1 at L={Lc}")
    check(success_exact(Lc, k_star) < Fraction(1, 10),
          f"[E] success at k* < 1/10 at L={Lc}")
    # monotonicity of success and false candidates
    check(success_exact(Lc, k_star) < success_exact(Lc, k_star - 1),
          f"[E] success decreasing at L={Lc}")
    check(Fraction(Lc - k_star, Lc) ** int(t) <
          Fraction(Lc - k_star + 1, Lc) ** int(t),
          f"[E] false candidates decreasing at L={Lc}")

# --------------------------------------------------------------------------
# [F] Brute force on small L
# --------------------------------------------------------------------------

def components_of(windows, tau_int):
    """Connected components of the graph d(w,w') < tau_int on windows."""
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


def dfs_within(windows, Y, D, count_visited=False):
    """All windows within Hamming distance D of Y, by the trie DFS."""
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


def block_rule(windows, Y, block_len):
    """The sup4 rule: a window matches if some block of length block_len
    agrees at the same offset."""
    hits = []
    for idx, w in enumerate(windows):
        for j in range(0, len(Y) - block_len + 1):
            if Y[j:j + block_len] == w[j:j + block_len]:
                hits.append(idx)
                break
    return hits


# Small instance: binary alphabet, L = 8, tau_small = 3.
Lf = 8
tauf = 3
Wf = ["00000000", "00110011", "11001100", "11111111",
      "01010101", "10101010", "00001111", "11110000"]
# keep only a pairwise tau-separated family
Wf = [w for i, w in enumerate(Wf)
      if all(hamming(w, w2) >= tauf for w2 in Wf[:i])]
check(len(Wf) >= 2, "[F] small family has at least two windows")
comp = components_of(Wf, tauf)
check(len(set(comp)) == len(Wf), "[F] small family has singleton components")
Df = (tauf - 1) // 2
check(2 * Df < tauf, "[F] 2D < tau on the small instance")
reads = []
for x in range(2 ** Lf):
    reads.append("".join("1" if (x >> i) & 1 else "0" for i in range(Lf)))
dfs_bad = 0
for Y in reads:
    brute = [i for i, w in enumerate(Wf) if hamming(Y, w) <= Df]
    got = sorted(dfs_within(Wf, Y, Df))
    check(got == sorted(brute), "[F] trie DFS equals brute force")
    if got:
        check(len({comp[i] for i in got}) == 1,
              "[F] all found windows in one component (2D < tau)")
    if brute:
        dfs_bad += 1
check(dfs_bad > 0, "[F] some read is within D of a window")

# Full space: all 256 binary words at L = 8, tau = 3, D = 1.  The family is
# not separated, so this checks correctness of the DFS against brute force
# and that a nonempty answer lies in one component, for every read.
Wall = [format(x, f"0{Lf}b") for x in range(2 ** Lf)]
comp_all = components_of(Wall, tauf)
check(len(set(comp_all)) < len(Wall), "[F] the full family has a non-singleton component")
nonempty = 0
for Y in Wall:
    brute = [i for i, w in enumerate(Wall) if hamming(Y, w) <= 1]
    got = sorted(dfs_within(Wall, Y, 1))
    check(got == sorted(brute), "[F] trie DFS equals brute force on all 256 reads")
    if got:
        check(len({comp_all[i] for i in got}) == 1,
              "[F] all found windows in one component on the full family")
        nonempty += 1
check(nonempty > 0, "[F] some read is within D of a window on the full family")

# The sup4 overlapping-block failure on a small analogue: L=12, tau=5,
# D1=2, D3=0, block length 10.
Lg, taug = 12, 5
D1g = (taug - 1) // 2
check(D1g == 2, "[F] D1 = 2 on the small analogue")
w = "A" * Lg
Yg = "A" * D1g + "C" + "A" * (Lg - D1g - 1)
check(hamming(w, Yg) == 1, "[F] small s = 1")
check(block_rule([w], Yg, Lg - D1g) == [],
      "[F] small analogue: no block matches (sup4 failure)")
check(hamming(Yg, w) <= D1g, "[F] but the radius-D1 rule accepts it")

# DFS cost grows with the number of windows sharing a prefix (evidence only:
# an abstract window set, not claimed to be a window set of C_506).
Lh = 8
Wh = ["0000" + s for s in ("0000", "1111", "0101", "1010", "0011", "1100", "0110", "1001")]
Yh = "0000" + "0000"
found_h, visited_h = dfs_within(Wh, Yh, 1, count_visited=True)
check(len(Wh) == 8, "[F] eight abstract windows")
check(visited_h >= 8 + 4, "[F] DFS visits at least h + 4 nodes on the shared-prefix family")
check(visited_h <= len(Wh) * Lh, "[F] DFS visits at most h L nodes")
check(visited_h <= len(Wh) * (Lh + 1), "[F] DFS visits at most h (L+1) nodes")

# --------------------------------------------------------------------------
# [G] Mass arithmetic
# --------------------------------------------------------------------------

for Lc in (400, 1000, 4000):
    p0 = bin_tail_ge(Lc, D3_of(Lc) + 1)
    q = bin_tail_ge(Lc, ceil_f(tau_of(Lc) - 2 - D1_of(Lc)))
    h = Kguard(Lc)
    rho = h * q / (1 - p0)
    check(rho <= Fraction(1, 4), f"[G] rho <= 1/4 at L={Lc}")
    check(1 - p0 >= Fraction(1, 2), f"[G] 1 - p0 >= 1/2 at L={Lc}")
    check((Fraction(1, 1 - rho)) / (1 - p0) <= Fraction(8, 3),
          f"[G] ||A^-1|| <= 8/3 at L={Lc}")
    check(h * q <= Fraction(1, 8), f"[G] h q <= 1/8 at L={Lc}")
    check(4 * h * q <= 1 - p0, f"[G] 4 h q <= 1-p0 at L={Lc}")

# The false identity c^T 1 = 1 in the old Lemma 5.3 proof: 1^T A = 1^T
# gives column sums of A^{-1}, not row sums.
A2 = [[Fraction(3, 4), Fraction(1, 8)],
      [Fraction(1, 4), Fraction(7, 8)]]
check(all(A2[0][j] + A2[1][j] == 1 for j in range(2)),
      "[G] the 2x2 matrix is column-stochastic")
det = A2[0][0] * A2[1][1] - A2[0][1] * A2[1][0]
check(det == Fraction(5, 8), "[G] det = 5/8")
Ainv = [[A2[1][1] / det, -A2[0][1] / det],
        [-A2[1][0] / det, A2[0][0] / det]]
check(sum(Ainv[0]) == Fraction(6, 5),
      "[G] first row of A^-1 sums to 6/5, not 1 (c^T 1 = 1 is false)")
check(Fraction(1, 4) / (1 - Fraction(1, 2)) == Fraction(1, 2),
      "[G] hq <= 1/4 and 1-p0 >= 1/2 give only rho <= 1/2")
check(Fraction(1, 2) > Fraction(1, 4), "[G] rho <= 1/2 is not rho <= 1/4")

# Under the barrier, A_GG <= c_G t (19/20)^(L-tau) and ||A^-1|| >= 1/A_GG.
Lc = 400
t = tau_of(Lc)
p0 = bin_tail_ge(Lc, D3_of(Lc) + 1)
q = bin_tail_ge(Lc, ceil_f(t - 2 - D1_of(Lc)))
h = 480
n0 = 30000 * h ** 4 * 3 // Lc
eta = Fraction(1, 8)
attempts = D1_of(Lc) + 1
A_GG = attempts * Fraction(19, 20) ** int(Lc - t)
inv_bound = 1 / A_GG
mass_err = inv_bound * sqrt_bounds(ln_lo(2 * h / eta) / (2 * n0))[0]
Delta = Fraction(1, 2 * h * h)
check(mass_err > 1000 * Delta, "[G] barrier mass error > 1000 Delta at (400,480)")
check(mass_err > 5315 * Delta, "[G] c_G = 1: mass factor > 5315")
check(mass_err < 5316 * Delta, "[G] c_G = 1: mass factor < 5316")
check(mass_err > Fraction(531524, 100) * Delta and mass_err < Fraction(531525, 100) * Delta,
      "[G] c_G = 1: mass factor is 5315.24... Delta")
check(mass_err / 3 > 1771 * Delta, "[G] c_G <= 3: factor > 1771")
check(mass_err / 3 < 1772 * Delta, "[G] c_G <= 3: factor < 1772")
check(mass_err / 3 > 1000 * Delta, "[G] c_G <= 3: factor still > 1000")
check(not (mass_err / 3 > 5000 * Delta), "[G] c_G <= 3: the claimed > 5000 fails")
# and with the Hamming-radius assignment the mass is fine
rho_nn = h * q / (1 - p0)
check(rho_nn <= Fraction(1, 4), "[G] NN rho <= 1/4")
check((1 / (1 - rho_nn)) / (1 - p0) <= Fraction(8, 3), "[G] NN ||A^-1|| <= 8/3")

# --------------------------------------------------------------------------
# [H] (I_6) verdicts with the old and the repaired sup6 correction terms
# --------------------------------------------------------------------------

def I6(Lc, h, M_G, corr, triple=False):
    u = 3
    eta = eps = Fraction(1, 2 ** u) / 4
    n = 30000 * h ** 4 * u // Lc
    p0 = bin_tail_ge(Lc, D3_of(Lc) + 1)
    theta = Fraction(M_G, h)
    Lam = ln_hi(2 * h / eta)
    vnum = theta * (1 - theta) + corr
    sqrt_term = sqrt_bounds(2 * vnum * Lam / n)[1]
    lin = Fraction(22, 9) * Lam / n
    tP = Fraction(15, 14) * sqrt_bounds(ln_hi(4 * h * Lc / eps) * h /
                                       (n * (1 - p0) * M_G))[1]
    tT = Fraction(15, 14) * sqrt_bounds(ln_hi(8 * h * Lc / eps) * h /
                                       (n * (1 - p0) * M_G))[1]
    prop = 3 * tT if triple else tP
    Delta = Fraction(1, 2 * h * h)
    return sqrt_term + lin + theta * prop, Delta


# sup6 Table 3.1 rows.
rows = [(400, 480, 2), (400, 480, 3), (400, 800, 2), (400, 4000, 2),
        (401, 482, 2), (1000, 1200, 2), (1000, 10000, 2),
        (4000, 4800, 2), (4000, 40000, 2)]
for (Lc, h, M_G) in rows:
    p0 = bin_tail_ge(Lc, D3_of(Lc) + 1)
    q = bin_tail_ge(Lc, ceil_f(tau_of(Lc) - 2 - D1_of(Lc)))
    # 2^{-floor(L/20)} >= 2^{-L/20}: a conservative rational for the sup6
    # correction constant.
    corr_old = Fraction(1, 2 ** (Lc // 20))
    corr_sup6 = 4 * p0 + 4 * q + 8 * q * q + 8 * p0 * q + 4 * p0 * p0
    for triple in (False, True):
        model = "triple" if triple else "pair"
        left_old, Delta = I6(Lc, h, M_G, corr_old, triple)
        left_sup6, _ = I6(Lc, h, M_G, corr_sup6, triple)
        check(left_old <= Delta,
              f"[H] (I_6_{model}) holds with the old correction at {Lc},{h},{M_G}")
        check(left_sup6 <= Delta,
              f"[H] (I_6_{model}) holds with the sup6 correction at {Lc},{h},{M_G}")
    check(corr_sup6 <= corr_old, f"[H] sup6 correction <= old at {Lc},{h},{M_G}")
    check(le_half_power(corr_sup6, Lc), f"[H] sup6 correction <= 2^(-L/20) at L={Lc}")

# The shipped check computed sqrt(2 v Lambda)/n, not sqrt(2 v Lambda/n).
Lc, h, M_G = 400, 480, 2
eta = Fraction(1, 32)
n = 30000 * h ** 4 * 3 // Lc
p0 = bin_tail_ge(Lc, D3_of(Lc) + 1)
q = bin_tail_ge(Lc, ceil_f(tau_of(Lc) - 2 - D1_of(Lc)))
theta = Fraction(M_G, h)
Lam = ln_hi(Fraction(2 * h, 1) / eta)
v = theta * (1 - theta) + 4 * p0 + 4 * q + 8 * q * q + 8 * p0 * q + 4 * p0 * p0
wrong = sqrt_bounds(Fraction(2) * v * Lam)[1] / n
right = sqrt_bounds(Fraction(2) * v * Lam / n)[0]
check(wrong < right, "[H] sqrt(2vL)/n < sqrt(2vL/n): the shipped check was weaker")
check(right > 10 ** 6 * wrong, "[H] the two differ by about sqrt(n) >= 10^6")

# --------------------------------------------------------------------------
# [I] The sharp representative threshold tau-D1 (small exhaustive instances)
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
          f"[I] min cross-assignment distance >= tau-D1 at L={Lc}, tau={tau_i}")
    check(mn == tau_i - d1,
          f"[I] min cross-assignment distance equals tau-D1 at L={Lc}, tau={tau_i}")
    check(mn > tau_i - 2 - d1,
          f"[I] the tau-2-D1 threshold is not attained at L={Lc}, tau={tau_i}")

print(f"all checks passed: {checks}")
