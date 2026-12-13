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
for k in range(1, h_small):
    for k0 in range(k, h_small + 1):
        Nk = {}
        for x in kmers(w_small, k):
            Nk[x] = Nk.get(x, 0) + 1
        Nk0 = {}
        for y in kmers(w_small, k0):
            Nk0[y] = Nk0.get(y, 0) + 1
        for x in Nk:
            tot = 0
            for y, c in Nk0.items():
                tot += c * sum(1 for i in range(len(y) - len(x) + 1) if y[i:i + len(x)] == x)
            check(tot == (k0 - k + 1) * Nk[x], "marginal tower N_k = margin_k N_k0")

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
check((h_pair - 1) ** 2 * 3136 ** L_EX < L_EX ** 2 * 3307 ** L_EX,
      "h < K  <=>  (h-1)^2 3136^L < L^2 3307^L")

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
# Block E: conditioning arithmetic for the full-span spaced seed.
# --------------------------------------------------------------------------

# E[(1/57)^{d_P}] for a uniform P of size k is (1 - (k/L)(56/57))^d, exact for
# small parameters by enumerating subsets.
L_t, k_t = 6, 2
for d in range(0, 4):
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
exp_c = tau_c - 4                    # ceil(tau - 4)
target = Fr(1, 4)
k_c = 0
while 57 ** 2 * h_c * (1 - Fr(k_c, L_c) * Fr(56, 57)) ** exp_c > target:
    k_c += 1
check(k_c < L_c, "chosen seed size below L")
check(57 ** 2 * h_c * (1 - Fr(k_c, L_c) * Fr(56, 57)) ** exp_c <= target,
      "rho <= 1/4 for the chosen k")
# k is O(log h): compare with 4 ln h
check(k_c <= 4 * ln_bounds(Fr(h_c))[1] + 30, "seed size is O(log h)")
# the accuracy scale: n >= 2 * 57^4 h^4 B^2 Lambda (20/19)^{2k}/(1-rho)^2,
# rho = 1/4, at B = h
Lambda_hi = ln_bounds(Fr(2 * h_c) / Fr(1, 8))[1]
n_req = 2 * 57 ** 4 * h_c ** 6 * Lambda_hi * Fr(20, 19) ** (2 * k_c) / Fr(3, 4) ** 2
p2 = 0
while Fr(20, 19) ** (2 * k_c) > 2 ** p2:
    p2 += 1
check(n_req < h_c ** 6 * 2 ** 40, "n-scale is h^6 times a log-polynomial factor")
# comparison with the X5(2) scale c_B B^4 u/L at B = h, u = 3: n_req exceeds it
c_B = Fr(1, 52500)
check(n_req > c_B * h_c ** 4 * 3 / L_c, "n_req exceeds the audited X5(2) scale")
# dominated by the exact-read route 144 h^3 (20/19)^L at this point
n_exact = 144 * h_c ** 3 * Fr(20, 19) ** L_c
check(n_req > n_exact, "the seed route is dominated by exact-read counting here")
# the ratio n_req/(c_B h^4 u/L) grows with h at fixed L
h2 = 2 * h_c
k2 = 0
while 57 ** 2 * h2 * (1 - Fr(k2, L_c) * Fr(56, 57)) ** exp_c > target:
    k2 += 1
n_req2 = 2 * 57 ** 4 * h2 ** 6 * ln_bounds(Fr(2 * h2) / Fr(1, 8))[1] * Fr(20, 19) ** (2 * k2) / Fr(3, 4) ** 2
check(n_req2 / (c_B * h2 ** 4 * 3 / L_c) > n_req / (c_B * h_c ** 4 * 3 / L_c),
      "the n_req/X5 ratio grows with h")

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
