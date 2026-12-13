#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-mass-506.md (#506 milestone 2).

Standard library only; exact int/Fraction arithmetic in every assertion;
rigorous rational logarithm bounds; no floating point in any decision; no
randomness.  The universal statements are the proofs in the note; this script
checks the finite and exact-arithmetic claims (Blocks A-G).

Run: python3 docs/research/verify_506_r2_mass.py
"""
import itertools
import sys
from fractions import Fraction as Fr

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

checks = 0


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# --------------------------------------------------------------------------
# Rigorous rational log bounds (audited coarse bounds: ln 2 in [2/3,7/10],
# ln(1+x) <= x, 2(y-1)/(y+1) <= ln y <= y-1).
# --------------------------------------------------------------------------

def floor_log2(x):
    x = Fr(x)
    p, q = x.numerator, x.denominator
    k = p.bit_length() - q.bit_length()
    if k >= 0:
        if p < (q << k):
            k -= 1
    else:
        if (p << (-k)) < q:
            k -= 1
    return k


def ln_bounds(x):
    """Rational (lo, hi) for ln(x), x > 0."""
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


# --------------------------------------------------------------------------
# Combinatorics on circular words.
# --------------------------------------------------------------------------

AL = "ACGT"


def kmers(w, k):
    """Cyclic k-mers of w, as a list of h strings (k <= h)."""
    h = len(w)
    return [w[i:] + w[: i + k - h] if i + k > h else w[i : i + k] for i in range(h)]


def profile(w, k):
    return tuple(sorted(kmers(w, k)))


def spectrum(w, L):
    return tuple(sorted(kmers(w, L)))


def multiset(w, L):
    d = {}
    for x in kmers(w, L):
        d[x] = d.get(x, 0) + 1
    return d


def primitive(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and w == w[:p] * (h // p):
            return False
    return True


def all_distinct(w, k):
    ks = kmers(w, k)
    return len(set(ks)) == len(ks)


def pattern_multiset(w, P):
    h = len(w)
    return tuple(sorted(tuple(w[(i + p) % h] for p in P) for i in range(h)))


def fibre_contains_only_rotations(w, L):
    """Brute force over all words on the letters of w: same L-spectrum => rotation."""
    h = len(w)
    target = spectrum(w, L)
    rots = {w[i:] + w[:i] for i in range(h)}
    for tup in itertools.product(sorted(set(w)), repeat=h):
        v = "".join(tup)
        if spectrum(v, L) == target and v not in rots:
            return False
    return True


# --------------------------------------------------------------------------
# The explicit R2 pair (L = 400, h = 1200 = 3L), literal.
# v is a 398-mer; S = v AC v GT v CA, T = v GT v AC v CA.
# --------------------------------------------------------------------------

L_EX = 400
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
Q1, Q2, Q3 = "AC", "GT", "CA"
S_PAIR = V_BLOCK + Q1 + V_BLOCK + Q2 + V_BLOCK + Q3
T_PAIR = V_BLOCK + Q2 + V_BLOCK + Q1 + V_BLOCK + Q3

# --------------------------------------------------------------------------
# Block A: the exact 1/20 channel algebra.
# --------------------------------------------------------------------------

K = [[Fr(19, 20) if a == b else Fr(1, 60) for b in range(4)] for a in range(4)]
J = [[Fr(1) for _ in range(4)] for _ in range(4)]
I4 = [[Fr(int(a == b)) for b in range(4)] for a in range(4)]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def matadd(A, B, c=1):
    return [[A[i][j] + c * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def matvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


check(matvec(K, [Fr(1)] * 4) == [Fr(1)] * 4, "K 1 = 1")
for a in range(1, 4):
    v = [Fr(1) if i == 0 else (Fr(-1) if i == a else Fr(0)) for i in range(4)]
    check(matvec(K, v) == [Fr(14, 15) * x for x in v], "K v = 14/15 v on the complement")
Kinv = matadd([[Fr(15, 14) if a == b else Fr(0) for b in range(4)] for a in range(4)],
              J, -Fr(1, 56))
check(matmul(Kinv, K) == I4, "K^{-1} K = I")
check(matmul(K, Kinv) == I4, "K K^{-1} = I")
row_abs = [sum(abs(Kinv[a][b]) for b in range(4)) for a in range(4)]
check(row_abs == [Fr(31, 28)] * 4, "||K^{-1}||_inf = 31/28")
K2 = [[K[i][j] * K[a][b] for j in range(4) for b in range(4)] for i in range(4) for a in range(4)]
Kinv2 = [[Kinv[i][j] * Kinv[a][b] for j in range(4) for b in range(4)]
         for i in range(4) for a in range(4)]
check(matmul(Kinv2, K2) == [[Fr(int(i == j)) for j in range(16)] for i in range(16)],
      "(K^{-1})^{tensor 2} (K^{tensor 2}) = I_16")
row2 = max(sum(abs(Kinv2[i][j]) for j in range(16)) for i in range(16))
check(row2 == Fr(31, 28) ** 2, "||(K^{-1})^{tensor 2}||_inf = (31/28)^2")
check(Fr(1) / Fr(14, 15) == Fr(15, 14), "(15/14) spectral condition per coordinate")

# --------------------------------------------------------------------------
# Block B: position invariance and the marginal tower.
# --------------------------------------------------------------------------

def channel_vec(w, k):
    """(1/h) sum_i K^{tensor k} delta_{w[i..i+k)} as a dict kmer -> Fraction."""
    h = len(w)
    d = {}
    for i in range(h):
        x = w[i : i + k] if i + k <= h else w[i:] + w[: i + k - h]
        for y in itertools.product(AL, repeat=k):
            p = Fr(1)
            for a, b in zip(x, y):
                p *= K[AL.index(a)][AL.index(b)]
            d[y] = d.get(y, Fr(0)) + p / h
    return d


w_small = "AACGA"
h_small = len(w_small)
for k in range(1, h_small):
    base = channel_vec(w_small, k)
    w_shift = w_small[1:] + w_small[:1]
    check(channel_vec(w_shift, k) == base, "position invariance of the k-mer law")
def nk(w, k):
    d = {}
    for x in kmers(w, k):
        d[x] = d.get(x, 0) + 1
    return d


for k in range(1, h_small):
    for k0 in range(k, h_small + 1):
        Nk = nk(w_small, k)
        Nk0 = nk(w_small, k0)
        for x in Nk:
            tot = sum(c * sum(1 for i in range(len(y) - len(x) + 1) if y[i:i + len(x)] == x)
                      for y, c in Nk0.items())
            check(tot == (k0 - k + 1) * Nk[x], "marginal tower with all offsets counted")

# wording repair (audit 1c): at ONE fixed offset the sum is N_k(x), not
# (k0-k+1) N_k(x).
_k, _k0, _x, _off = 1, 3, "A", 0
Nk, Nk0 = nk(w_small, _k), nk(w_small, _k0)
tot_fixed = sum(c for y, c in Nk0.items() if y[_off:_off + len(_x)] == _x)
check(tot_fixed == Nk[_x], "fixed offset gives N_k(x)")
check((_k0 - _k + 1) * Nk[_x] != Nk[_x], "and not (k0-k+1) N_k(x) when k0 > k")


# Lemma 2.4 repair (audit 1d): E[Nhat_k] = N_k/h, not N_k, and the
# covariance subtracts N_k N_k^T/h^2, not N_k N_k^T.
def whitening_instance(w, k):
    h = len(w)
    P = {"".join(y): p for y, p in channel_vec(w, k).items()}  # law of Y[j..j+k), j = 0
    N = nk(w, k)
    keys = sorted(set(P) | set(N))
    A = {}
    for x in keys:
        row = {}
        for y in keys:
            pr = Fr(1)
            for a, b in zip(x, y):
                pr *= Kinv[AL.index(a)][AL.index(b)]
            if pr:
                row[y] = pr
        A[x] = row
    mean = {x: sum(A[x].get(y, Fr(0)) * P.get(y, Fr(0)) for y in keys) for x in keys}
    cov = {}
    for x in keys:
        for x2 in keys:
            v = sum(A[x].get(y, Fr(0)) * P.get(y, Fr(0)) * A[x2].get(y, Fr(0)) for y in keys)
            cov[(x, x2)] = v - mean[x] * mean[x2]
    return h, N, P, mean, cov, A


h_w, N_w, P_w, mean_w, cov_w, A_w = whitening_instance(w_small, 2)
check(all(mean_w[x] == Fr(N_w.get(x, 0), h_w) for x in mean_w), "E[Nhat_k] = N_k / h")
check(any(mean_w[x] != N_w.get(x, 0) for x in mean_w), "and the two differ when h > 1")
for x in mean_w:
    for x2 in mean_w:
        v = sum(A_w[x].get(y, Fr(0)) * P_w.get(y, Fr(0)) * A_w[x2].get(y, Fr(0)) for y in P_w)
        correct = v - Fr(N_w.get(x, 0) * N_w.get(x2, 0), h_w * h_w)
        claimed = v - N_w.get(x, 0) * N_w.get(x2, 0)
        check(cov_w[(x, x2)] == correct, "covariance subtracts N_k N_k^T / h^2")
        if N_w.get(x, 0) and N_w.get(x2, 0):
            check(claimed != correct, "the old -N_k N_k^T is not the covariance")
# the h-scaled statistic is unbiased for N_k
check(all(h_w * mean_w[x] == N_w.get(x, 0) for x in mean_w), "h Nhat_k is unbiased for N_k")

# --------------------------------------------------------------------------
# Block C: the explicit R2 pair.
# --------------------------------------------------------------------------

h_pair = len(S_PAIR)
check(len(V_BLOCK) == L_EX - 2, "v is an (L-2)-mer")
check(h_pair == 3 * L_EX and len(T_PAIR) == h_pair, "h = 3L")
check(S_PAIR != T_PAIR, "pair words differ")
# the three v occurrences, and the profile identity
check(S_PAIR.count(V_BLOCK) == 3 and T_PAIR.count(V_BLOCK) == 3, "v occurs three times")
check(profile(S_PAIR, L_EX - 1) == profile(T_PAIR, L_EX - 1), "(L-1)-mer profiles equal")
for k in (1, 2, 3, 5, 7, 9, 50, 100, 200, 399):
    check(profile(S_PAIR, k) == profile(T_PAIR, k), "pair profiles equal for k <= L-1")
check(spectrum(S_PAIR, L_EX) != spectrum(T_PAIR, L_EX), "L-spectra differ")
mS, mT = multiset(S_PAIR, L_EX), multiset(T_PAIR, L_EX)
gap = max(abs(mS.get(w, 0) - mT.get(w, 0)) for w in set(mS) | set(mT))
check(gap == 1, "sup multiplicity gap is exactly 1")
check(Fr(gap, 2 * h_pair) > Fr(1, 8 * h_pair * h_pair), "1/(2h) > 1/(8 h Bcap) at Bcap = h")
# C_506 certificate: all (L-1)-mers distinct => de Bruijn graph is one cycle
check(all_distinct(S_PAIR, L_EX - 1) and all_distinct(T_PAIR, L_EX - 1),
      "all (L-1)-mers distinct in both")
check(primitive(S_PAIR) and primitive(T_PAIR), "both primitive")
# R2 membership: h >= ceil(6L/5) and h < K = ceil(L sqrt(V^L))
check(5 * h_pair >= 6 * L_EX, "h >= 6L/5")
check(h_pair ** 2 * 3136 ** L_EX < L_EX ** 2 * 3307 ** L_EX,
      "h < K  <=>  h^2 3136^L < L^2 3307^L")
# the old (h-1)^2 certificate is only equivalent to h <= K: at L = 2, h = 3
K_L2 = -(-(2 * 3307) // 3136)          # ceil(2 * 3307/3136)
check(K_L2 == 3, "K = ceil(2 * 3307/3136) = 3")
check((3 - 1) ** 2 * 3136 ** 2 < 2 ** 2 * 3307 ** 2,
      "the (h-1)^2 certificate holds at L = 2, h = 3")
check(not (3 < K_L2), "but h = 3 is not < K; (h-1)^2 is strictly weaker")
# Corollary 4.3: the index set of the sup matters, and the supports differ
check(set(mS) != set(mT), "A_S != A_T")
check(len(set(mS) ^ set(mT)) == 6, "the symmetric difference has 6 windows")
gap_witness = [w for w in set(mS) | set(mT) if mS.get(w, 0) != mT.get(w, 0)]
check(gap_witness and all({mS.get(w, 0), mT.get(w, 0)} == {0, 1} for w in gap_witness),
      "every multiplicity gap is a (1,0) window")

# --------------------------------------------------------------------------
# Block D: the P-pattern multiset for seeds of span <= L-2.
# --------------------------------------------------------------------------

for P in ([0], [0, 1], [0, 5], [0, 5, 17, 40], [0, 100, 200, 398],
          [3, 199, 300, 398], list(range(0, 60, 7))):
    check(max(P) - min(P) <= L_EX - 2, "seed span <= L-2")
    check(pattern_multiset(S_PAIR, P) == pattern_multiset(T_PAIR, P),
          "P-pattern multiset equal for span <= L-2")
# exhaustive over all P at L = 8 (the pair has equal (L-1)-profiles for L-1 <= 399)
L_small = 8
for mask in range(1 << L_small):
    P = [p for p in range(L_small) if (mask >> p) & 1]
    if not P or max(P) - min(P) > L_small - 2:
        continue
    check(pattern_multiset(S_PAIR, P) == pattern_multiset(T_PAIR, P),
          "P-pattern multiset equal (exhaustive small L)")
# a full-span seed distinguishes (span exactly L-1)
distinguished = [P for P in ([0, L_EX - 1], [0, 1, L_EX - 1], [0, 200, L_EX - 1],
                             [0, 7, 200, L_EX - 1])
                 if pattern_multiset(S_PAIR, P) != pattern_multiset(T_PAIR, P)]
check(len(distinguished) >= 1, "some full-span seed distinguishes the pair")

# --------------------------------------------------------------------------
# Block E: conditioning arithmetic (repairs of 2b, 2c, 2f, 2g).
# --------------------------------------------------------------------------

# E[(1/57)^{d_P}] for a uniform P of size k is (1 - (k/L)(56/57))^d, exact for
# small parameters by enumerating subsets.
L_t, k_t = 6, 2
for d in range(0, 5):
    tot = Fr(0)
    cnt = 0
    for P in itertools.combinations(range(L_t), k_t):
        dp = len([p for p in P if p < d])  # first d positions are "differing"
        tot += Fr(1, 57) ** dp
        cnt += 1
    # without-replacement sampling is dominated by the binomial in convex
    # order (Hoeffding), so the hypergeometric mean is at most the binomial one
    check(tot / cnt <= (1 - Fr(k_t, L_t) * Fr(56, 57)) ** d, "mean of (1/57)^{d_P} bounded")
    if d <= 1:
        check(tot / cnt == (1 - Fr(k_t, L_t) * Fr(56, 57)) ** d, "tight for d <= 1")

# concrete parameters: L = 400, h = 1200, tau = 127, rho target 1/4.
L_c, h_c = 400, 1200
tau_c = 8 * L_c // 25 - 1            # 8L/25 - 1 is an integer at L = 400
target = Fr(1, 4)


def least_k(coeff, exponent):
    k = 0
    while coeff * (1 - Fr(k, L_c) * Fr(56, 57)) ** exponent > target:
        k += 1
    return k, coeff * (1 - Fr(k, L_c) * Fr(56, 57)) ** exponent


# repair of 2b: the -2 of the diameter costs another 57^2, so the coefficient
# of the bound is 57^4 h, not 57^2 h.
k_52, _ = least_k(57 ** 2 * h_c, tau_c - 4)
k_74, v_74 = least_k(57 ** 4 * h_c, tau_c - 4)
k_73, v_73 = least_k(57 ** 4 * h_c, tau_c - 2)
check(k_52 == 52, "the old arithmetic (57^2, tau-4) really gives k = 52")
check(k_74 == 74 and v_74 <= target, "k = 74 gives rho <= 1/4 (tau-4)")
check(k_73 == 73 and v_73 <= target, "k = 73 gives rho <= 1/4 (tau-2)")
check(57 ** 4 * h_c * (1 - Fr(52, L_c) * Fr(56, 57)) ** (tau_c - 4) > 100,
      "at k = 52 the repaired bound is far above 1/4")
check(k_74 <= 12 * ln_bounds(Fr(h_c))[1], "seed size is O(log h)")

# repair of 2c: only the D-scaled condition number is at most 5/3
rho = Fr(1, 4)
check((1 + rho) / (1 - rho) <= Fr(5, 3), "kappa(D^{-1}M) <= 5/3")
check(57 ** 2 * h_c * (1 + rho) / (1 - rho) > Fr(5, 3),
      "the plain kappa(M) bound is much larger than 5/3")

# repair of 2f: at the old threshold E_seed = Delta; a factor 4 is missing.
# The identity is exact in Lambda, so any positive Lambda may be used.
Lam = Fr(10)
Bcap = h_c
Delta = Fr(1, 2 * h_c * Bcap)


def E_seed_sq(n, k):
    return 57 ** 4 * h_c ** 2 * Fr(20, 19) ** (2 * k) * Lam / (2 * n * (1 - rho) ** 2)


n_old = 2 * 57 ** 4 * h_c ** 4 * Bcap ** 2 * Lam * Fr(20, 19) ** (2 * k_74) / (1 - rho) ** 2
check(E_seed_sq(n_old, k_74) == Delta ** 2, "at the old n, E_seed = Delta exactly")
n_new = 8 * 57 ** 4 * h_c ** 4 * Bcap ** 2 * Lam * Fr(20, 19) ** (2 * k_74) / (1 - rho) ** 2
check(E_seed_sq(n_new, k_74) == Delta ** 2 / 4, "at the repaired n, E_seed = Delta/2")
eps = Fr(1, 32)
ln8 = ln_bounds(Fr(8 * h_c * L_c) / eps)[1]
n_prop = Fr(16200, 49) * ln8 * h_c ** 2 * Bcap ** 2
check(n_new >= n_prop, "the triple proportion term is at most Delta/2 at the repaired n")

# The concrete n with u = 3 (eps = 2^-3/4), k = 74.
Lambda_hi = ln_bounds(Fr(2 * h_c) / eps)[1]
n_req = 8 * 57 ** 4 * h_c ** 6 * Lambda_hi * Fr(20, 19) ** (2 * k_74) / (1 - rho) ** 2
check(n_req >= n_prop, "proportion term at the concrete n")
check(n_req > h_c ** 6 * 2 ** 40, "n_req exceeds h^6 2^40 (the exponent is not 6+o(1))")

# repair of 2g: Bcap(n) is not h at the claimed n
def iroot4(x):
    r = 0
    while (r + 1) ** 4 <= x:
        r += 1
    return r


h_s, L_s, u_s = 1200, 400, 3
n_s = h_s ** 6
Bcap_at = iroot4(n_s * L_s // (30000 * u_s))
check(n_s * L_s % (30000 * u_s) == 0, "the fourth power is exact")
check(Bcap_at > h_s, "Bcap(h^6) > h")
check((Bcap_at + 1) ** 4 > n_s * L_s // (30000 * u_s), "Bcap is the exact floor fourth root")
lam_lo = ln_bounds(Fr(2 * h_s) / eps)[0]
rhs = (8 * 57 ** 4 * h_s ** 4 * Bcap_at ** 2 * lam_lo * Fr(20, 19) ** (2 * k_74)
       / (1 - rho) ** 2)
check(rhs > n_s, "the repaired threshold at n = h^6 already exceeds n")

# the exponent k/ln h is Theta(1) and (20/19)^{2k} is a positive power of h
slopes = []
for hh in (10 ** 6, 10 ** 9, 10 ** 12):
    kk, _ = least_k(57 ** 4 * hh, tau_c - 4)
    lo, hi = ln_bounds(Fr(hh))
    ratio = Fr(kk) / hi
    slopes.append(ratio)
    check(Fr(3) < ratio < Fr(7), "k / ln h is Theta(1)")
    check(20 ** (8 * kk) > 19 ** (8 * kk) * hh, "(20/19)^{2k} > h^{1/4}")
check(slopes[0] > slopes[1] > slopes[2], "k / ln h decreases towards its positive limit")

# the self-consistent scale in the uncapped regime is h^8 or larger
A = 8 * 57 ** 4 * Lambda_hi * Fr(20, 19) ** (2 * k_74) / (1 - rho) ** 2
n_self = A ** 2 * h_c ** 8 * L_c / (30000 * u_s)
check(n_self > h_c ** 8, "the self-consistent uncapped scale exceeds h^8")

# comparison with X5(2) and with exact-read counting at this point
c_B = Fr(1, 52500)
n_exact = 144 * h_c ** 3 * Fr(20, 19) ** L_c
check(n_req > c_B * h_c ** 4 * 3 / L_c, "n_req exceeds the audited X5(2) scale")
check(n_req > n_exact, "the seed route is dominated by exact-read counting here")
h2 = 2 * h_c
k2, _ = least_k(57 ** 4 * h2, tau_c - 4)
n_req2 = 8 * 57 ** 4 * h2 ** 6 * ln_bounds(Fr(2 * h2) / eps)[1] * Fr(20, 19) ** (2 * k2) / (1 - rho) ** 2
check(n_req2 / (c_B * h2 ** 4 * 3 / L_c) > n_req / (c_B * h_c ** 4 * 3 / L_c),
      "the n_req/X5 ratio grows with h")

# R-extra (not in the audit): the corrected matrix identity
# E[T_G]/n = (19/20)^k (M mu)_G, and the failure of the old
# unnormalised (M theta)_G.
S_toy, L_toy = "AACGA", 3
ms_t = multiset(S_toy, L_toy)
theta_t = {w: Fr(c, len(S_toy)) for w, c in ms_t.items()}
groups_t = [[w] for w in sorted(ms_t)]
mu_t = {g[0]: sum(theta_t[w] for w in g) for g in groups_t}
P_t = [0, 2]
for g in groups_t:
    rep = g[0]
    Rtheta = sum(theta_t[w] * Fr(1, 57) ** sum(1 for p in P_t if rep[p] != w[p])
                 for w in ms_t)
    Mmu = sum((1 / mu_t[g2[0]])
              * sum(theta_t[w] * Fr(1, 57) ** sum(1 for p in P_t if rep[p] != w[p])
                    for w in g2) * mu_t[g2[0]]
              for g2 in groups_t)
    old = sum(mu_t[g2[0]]
              * sum(theta_t[w] * Fr(1, 57) ** sum(1 for p in P_t if rep[p] != w[p])
                    for w in g2)
              for g2 in groups_t)
    check(Mmu == Rtheta, "the corrected (M mu)_G equals (R theta)_G")
    check(old != Rtheta, "the old unnormalised (M theta)_G is not (R theta)_G")

# --------------------------------------------------------------------------
# Block F: the k = L endpoint amplification is exponential.
# --------------------------------------------------------------------------

check(Fr(31, 28) > 1, "||K^{-1}||_inf > 1")
check(Fr(31, 28) ** 400 > 2 ** 30, "(31/28)^L is exponential at L = 400")
check(Fr(15, 14) ** 400 > 2 ** 10, "(15/14)^L spectral amplification is exponential")

# --------------------------------------------------------------------------
# Block G: the C_506 certificate cross-check at small parameters.
# --------------------------------------------------------------------------

count_ok = 0
for tup in itertools.product("AC", repeat=6):
    w = "".join(tup)
    if all_distinct(w, 3) and primitive(w):
        check(fibre_contains_only_rotations(w, 4), "certificate at (L=4,h=6)")
        count_ok += 1
check(count_ok >= 2, "certificate cross-check is non-vacuous")
# witness: 001011 and 010011 share their 3-spectrum and are not rotations
b1, b2 = "AACACC", "ACAACC"
check(spectrum(b1, 3) == spectrum(b2, 3), "equal 3-spectra witness")
check(b2 not in {b1[i:] + b1[:i] for i in range(6)}, "witness is not a rotation")
check(not all_distinct(b1, 2), "witness has a repeated 2-mer")

print(f"all {checks} exact checks passed")
