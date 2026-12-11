#!/usr/bin/env python3
"""Finite exact checks for the packed/sampled aggregation note (#506).

Every identity check below uses fractions.Fraction or exact Python integers.
The final crossover print is explicitly floating-point evidence, not a proof.
Standard library only.
"""

from fractions import Fraction
from itertools import product
from math import ceil, comb
from math import log2 as flog2

DNA = "ACGT"
ALPH = tuple(DNA)

# ---------------------------------------------------------------- channel
EPS = Fraction(1, 20)
K = {(a, b): (1 - EPS if a == b else EPS / 3) for a in DNA for b in DNA}
KA = {y: K[("A", y)] for y in DNA}
KC = {y: K[("C", y)] for y in DNA}
R = {y: KC[y] / KA[y] for y in DNA}
Z = {y: R[y] - 1 for y in DNA}
W = {y: 57 * R[y] - 1 for y in DNA}

assert R["C"] == 57 and R["G"] == 1 and R["T"] == 1 and R["A"] == Fraction(1, 57)
assert W["C"] == 3248 and W["G"] == 56 and W["T"] == 56 and W["A"] == 0
V_CHI = sum(KA[y] * Z[y] ** 2 for y in DNA)
assert V_CHI == Fraction(45472, 855), V_CHI
print("channel constants exact: R values, w values, v =", V_CHI)


def read_prob(truth, L, y):
    """Probability of noisy word y from circular truth (tuple) with uniform start."""
    total = Fraction(0)
    for x in range(L):
        p = Fraction(1)
        for j in range(L):
            p *= K[truth[(j + x) % L], y[j]]
        total += p
    return total / L


# ------------------------------------------- Proposition 2.1 (reduction)
count = 0
for L in (3, 4, 5):
    for y in product(ALPH, repeat=L):
        F = [sum(Z[y[j]] * Z[y[(j + e) % L]] for j in range(L)) for e in range(L)]
        Wl = [sum(W[y[j]] * W[y[(j + e) % L]] for j in range(L)) for e in range(L)]
        sumw = sum(W[t] for t in y)
        for e in range(L):
            assert Wl[e] == 57**2 * F[e] + 112 * sumw - 3136 * L
            assert Wl[e] - Wl[0] == 57**2 * (F[e] - F[0])
        count += 1
print(f"reduction exact on {count} reads (L=3,4,5), all lags")

# ------------------------------------------- support law (Proposition 2.2)
assert sum(K[("A", y)] for y in DNA if y != "A") == Fraction(1, 20)
for a in "CGT":
    assert sum(K[(a, y)] for y in DNA if y != "A") == Fraction(59, 60)
for L in (3, 4):
    truth = tuple("C" + "A" * (L - 2) + "C")
    dist = {}
    for y in product(ALPH, repeat=L):
        p = read_prob(truth, L, y)
        if p:
            s = sum(1 for c in y if c != "A")
            dist[s] = dist.get(s, Fraction(0)) + p
    # independent indicators: two at 59/60, L-2 at 1/20
    expected = {}
    for k in range(L - 1):  # number of non-A among the L-2 A positions
        for c in range(3):  # number of non-A among the two C positions
            s = k + c
            p = (
                Fraction(comb(L - 2, k))
                * Fraction(1, 20) ** k
                * Fraction(19, 20) ** (L - 2 - k)
                * Fraction(comb(2, c))
                * Fraction(59, 60) ** c
                * Fraction(1, 60) ** (2 - c)
            )
            expected[s] = expected.get(s, Fraction(0)) + p
    for s in range(L + 1):
        assert dist.get(s, Fraction(0)) == expected.get(s, Fraction(0)), (L, s)
print("support size law exact at L=3,4 (two positions with p=59/60, rest p=1/20)")

# ------------------------------------------- Proposition 3.1 (carry witness)
L = 8
w_all_c = [3248] * L
cmax = L * 3248**2
b_min = cmax.bit_length()
assert 2 ** b_min > cmax >= 2 ** (b_min - 1)
b = b_min - 1
mask = (1 << b) - 1
P = sum(c * (1 << (b * j)) for j, c in enumerate(w_all_c))
Pt = sum(c * (1 << (b * (L - 1 - j))) for j, c in enumerate(w_all_c))
Q = P * Pt
lin = {
    k: sum(w_all_c[j] * w_all_c[j - k] for j in range(L) if 0 <= j - k < L)
    for k in range(-(L - 1), L)
}
dec = [(Q >> (b * e)) & mask for e in range(2 * L - 1)]
carry = 0
corrupted = []
for idx in range(2 * L - 1):
    full = lin[idx - (L - 1)] + carry
    assert dec[idx] == full & mask
    if dec[idx] != lin[idx - (L - 1)] & mask:
        corrupted.append(idx)
    carry = full >> b
assert carry == 0
assert corrupted, "expected a carry corruption"
assert lin[0] == L * 3248**2 >= 2 ** b
print(
    f"carry witness: L=8 all-C, b_min={b_min}, b={b} corrupts lanes {corrupted[:6]}"
)

# ------------------------------------------- Section 3.3 multi-read packing
L = 3
reads = ("CCG", "ACT")
cmax = L * 3248**2
b = cmax.bit_length()
assert 2 ** b > cmax
P = 0
Pt = 0
n = len(reads)
for r, rd in enumerate(reads):
    for j, c in enumerate(rd):
        P += int(W[c]) * (1 << (b * (2 * L * r + j)))
        Pt += int(W[c]) * (1 << (b * (2 * L * (n - 1 - r) + (L - 1 - j))))
Q = P * Pt
mask = (1 << b) - 1
center = 2 * L * (n - 1) + L - 1
for e in range(L):
    got = (Q >> (b * (center + e))) & mask
    want = sum(
        int(W[rd[j]]) * int(W[rd[j - e]]) for rd in reads for j in range(e, L)
    )
    assert got == want, (e, got, want)
# off-diagonal terms are present, shifted by at least L from the diagonal band
cross = sum(((Q >> (b * e)) & mask) for e in range(0, center))
assert cross > 0
print("multi-read packing: a diagonal band of L lanes equals the summed linear autocorrelations")


# ------------------------------------------- Proposition 4.1 (moments)
def dist_circ(j, k, L):
    d = (k - j) % L
    return min(d, L - d)


checked = 0
for L in (3, 4, 5):
    M = (L - 1) // 2
    for y in product(ALPH, repeat=L):
        S = [j for j in range(L) if W[y[j]] != 0]
        s = len(S)
        if s == 0:
            continue
        wv = [W[y[j]] for j in range(L)]
        for e in range(1, M + 1):
            vals = []
            for J in S:
                val = sum(wv[J] * wv[K] for K in S if dist_circ(J, K, L) == e)
                vals.append(val)
            mean = Fraction(sum(vals), s)
            var = Fraction(sum(v * v for v in vals), s) - mean * mean
            D = Fraction(0)
            for a in range(L):
                for b in range(a + 1, L):
                    if dist_circ(a, b, L) == e:
                        D += wv[a] * wv[b]
            assert mean == 2 * D / s, (L, y, e)
            formula = Fraction(sum(wv[J] ** 2 * (wv[(J + e) % L] + wv[(J - e) % L]) ** 2 for J in S), s) - mean * mean
            assert var == formula, (L, y, e, var, formula)
            # m=2 by exact enumeration of ordered pairs
            val_of = dict(zip(S, vals))
            pairs = [(J1, J2) for J1 in S for J2 in S]
            v2 = [Fraction(val_of[J1] + val_of[J2], 2) for J1, J2 in pairs]
            mean2 = sum(v2) / len(v2)
            var2 = sum(z * z for z in v2) / len(v2) - mean2 * mean2
            assert mean2 == mean
            assert var2 == var / 2
            checked += 1
print(f"sampled-pair moments exact on {checked} read/lag cases (L=3,4,5, m=1,2)")

# ------------------------------------------- Proposition 5.1 (summed reads)
L = 3
d = 1
truth = tuple("C" + "A" * (L - 2) + "C")
reads = [(y, read_prob(truth, L, y)) for y in product(ALPH, repeat=L)]
reads = [(y, p) for y, p in reads if p]
# E[Z at one position], averaged over the uniform rotation
mu = Fraction(0)
for j in range(L):
    for y, p in reads:
        mu += p * Z[y[j]] / L
Means, Vars = [], []
for e in range(L):
    mean = Fraction(0)
    second = Fraction(0)
    for y1, p1 in reads:
        for y2, p2 in reads:
            p = p1 * p2
            c = sum(Z[y1[j]] * Z[y2[(j + e) % L]] for j in range(L))
            mean += p * c
            second += p * c * c
    Means.append(mean)
    Vars.append(second - mean * mean)
assert all(m == L * mu * mu for m in Means), (Means, L * mu * mu)
assert all(v > 0 for v in Vars)
assert all(v <= L * 3248**4 for v in Vars)
print("summed-read cross mean flat:", Means[0], "variance/L:",
      [round(float(v) / L, 3) for v in Vars])

# ------------------------------------------- floating crossover (evidence)
# Typical-regime leading constants for the sampled-pair design, m = 20.
# E[w|A], E[w|C], E[w^2] at a clean A position.
EwA = sum(KA[y] * W[y] for y in DNA)
EwC = sum(KC[y] * W[y] for y in DNA)
Ew2A = sum(KA[y] * W[y] ** 2 for y in DNA)
Ew2C = sum(KC[y] * W[y] ** 2 for y in DNA)
delta_D = Ew2C - 2 * EwC * EwA + Ew2A  # E[D_d] - E[D_e]
print("exact Delta_D =", delta_D, "=", float(delta_D))
print("exact E_A[w^2] =", Ew2A, "E[w|A] =", EwA, "E[w|C] =", EwC)
m = 20


def sampled_snr(L):
    s = L / 20.0
    sig = (2.0 / s) * float(delta_D)
    var = (4.0 * float(Ew2A) ** 2 * L) / (m * s)
    return sig / var ** 0.5


def exact_snr(L):
    return float(V_CHI) / L ** 0.5


cross = None
prev = None
L = 10.0
while L < 1e14:
    ok = 64 * L * (3 + flog2(L)) * sampled_snr(L) ** 2 >= 2 * (3 + flog2(L))
    if not ok:
        cross = L
        break
    prev = L
    L *= 1.05
print("floating crossover for m=20 (evidence only): L ~", None if cross is None else round(cross))
print("sampled vs exact per-read SNR at L=10^6:",
      round(sampled_snr(10**6) / exact_snr(10**6), 4))
