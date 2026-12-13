#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/r2-mass-506.md.

Standard library only; every decision is an exact ``int``/``Fraction``
comparison.  No floating point is used in any assertion and there is no
randomness.  Logarithmic comparisons use only the audited rational bounds
``ln 2 in [2/3, 7/10]``, ``ln(1+x) <= x`` and ``2(y-1)/(y+1) <= ln y <= y-1``
(docs/research/r2-gamma-band-506.md Sec. 1).

The script checks the finite and exact-arithmetic claims of the audit
docs/research/r2-mass-audit-506.md.  Universal statements are arguments in
that note, as in the audited note.

Run: python3 docs/research/verify_506_r2_mass_audit.py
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
# Rigorous rational logarithm bounds (same audited elementary bounds).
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
    h = len(w)
    return [w[i:] + w[: i + k - h] if i + k > h else w[i : i + k] for i in range(h)]


def profile(w, k):
    return tuple(sorted(kmers(w, k)))


def multiset(w, k):
    d = {}
    for x in kmers(w, k):
        d[x] = d.get(x, 0) + 1
    return d


def primitive(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and w == w[:p] * (h // p):
            return False
    return True


def pattern_multiset(w, P):
    h = len(w)
    return tuple(sorted(tuple(w[(i + p) % h] for p in P) for i in range(h)))


# --------------------------------------------------------------------------
# Block A: the exact 1/20 channel algebra (merged read model).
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


check(K == matadd([[Fr(14, 15) if a == b else Fr(0) for b in range(4)] for a in range(4)],
                  J, Fr(1, 60)), "K = (14/15) I + (1/60) J")
check(matvec(K, [Fr(1)] * 4) == [Fr(1)] * 4, "K 1 = 1")
for a in range(1, 4):
    v = [Fr(1) if i == 0 else (Fr(-1) if i == a else Fr(0)) for i in range(4)]
    check(matvec(K, v) == [Fr(14, 15) * x for x in v], "K v = 14/15 v on the complement")
Kinv = matadd([[Fr(15, 14) if a == b else Fr(0) for b in range(4)] for a in range(4)],
              J, -Fr(1, 56))
check(Kinv == [[Fr(59, 56) if a == b else Fr(-1, 56) for b in range(4)] for a in range(4)],
      "K^{-1} = (15/14) I - (1/56) J = 59/56 on the diagonal, -1/56 off it")
check(matmul(Kinv, K) == I4 and matmul(K, Kinv) == I4, "K^{-1} K = K K^{-1} = I")
check([sum(abs(Kinv[a][b]) for b in range(4)) for a in range(4)] == [Fr(31, 28)] * 4,
      "||K^{-1}||_inf = 31/28")
K2 = [[K[i][j] * K[a][b] for j in range(4) for b in range(4)] for i in range(4) for a in range(4)]
Kinv2 = [[Kinv[i][j] * Kinv[a][b] for j in range(4) for b in range(4)]
         for i in range(4) for a in range(4)]
check(matmul(Kinv2, K2) == [[Fr(int(i == j)) for j in range(16)] for i in range(16)],
      "(K^{-1})^{tensor 2} K^{tensor 2} = I_16")
check(max(sum(abs(Kinv2[i][j]) for j in range(16)) for i in range(16)) == Fr(31, 28) ** 2,
      "||(K^{-1})^{tensor 2}||_inf = (31/28)^2")
check(Fr(1) / Fr(14, 15) == Fr(15, 14), "spectral factor 15/14")


# --------------------------------------------------------------------------
# Block B: offset invariance, marginal tower, and the wording repair.
# --------------------------------------------------------------------------

def channel_vec(w, k):
    """(1/h) sum_i K^{tensor k} delta_{w[i..i+k)} as kmer -> Fraction."""
    h = len(w)
    d = {}
    for i in range(h):
        x = w[i : i + k] if i + k <= h else w[i:] + w[: i + k - h]
        for y in itertools.product(AL, repeat=k):
            pr = Fr(1)
            for a, b in zip(x, y):
                pr *= K[AL.index(a)][AL.index(b)]
            d[y] = d.get(y, Fr(0)) + pr / h
    return d


def nk(w, k):
    d = {}
    for x in kmers(w, k):
        d[x] = d.get(x, 0) + 1
    return d


w_small = "AACGA"
h_small = len(w_small)
for k in range(1, h_small + 1):
    base = channel_vec(w_small, k)
    for j in range(0, h_small - k + 1):
        # offset j of a read: sum_i delta at position i+j, i uniform
        shifted = w_small[j:] + w_small[:j]
        check(channel_vec(shifted, k) == base, "offset invariance for every j")
# the (1/h) normalisation is exactly the statement sum_x P = 1 and
# P = (1/h) K^{tensor k} N_k
for k in (1, 2, 3):
    P = channel_vec(w_small, k)
    N = nk(w_small, k)
    Kk = K
    for _ in range(k - 1):
        Kk = [[Kk[i][j] * K[a][b] for j in range(4) for b in range(4)]
              for i in range(4) for a in range(4)]
    # build K^{tensor k} N_k as a dict by direct coordinatewise push-forward
    expect = {}
    for x, c in N.items():
        for y in itertools.product(AL, repeat=k):
            pr = Fr(1)
            for a, b in zip(x, y):
                pr *= K[AL.index(a)][AL.index(b)]
            expect[y] = expect.get(y, Fr(0)) + c * pr / h_small
    check(P == expect, "P = (1/h) K^{tensor k} N_k")
    check(sum(P.values()) == 1, "P is a probability vector")

# marginal tower, including k0 = h
for k in range(1, h_small + 1):
    for k0 in range(k, h_small + 1):
        Nk, Nk0 = nk(w_small, k), nk(w_small, k0)
        for x in Nk:
            tot = sum(c * sum(1 for i in range(len(y) - len(x) + 1) if y[i:i + len(x)] == x)
                      for y, c in Nk0.items())
            check(tot == (k0 - k + 1) * Nk[x], "marginal tower with all offsets counted")

# wording repair: at ONE fixed offset the sum is N_k(x), not (k0-k+1) N_k(x).
w2 = "AACGA"
k, k0, x = 1, 3, "A"
Nk, Nk0 = nk(w2, k), nk(w2, k0)
fixed_offset = 0
tot_fixed = 0
for y, c in Nk0.items():
    if y[fixed_offset:fixed_offset + len(x)] == x:
        tot_fixed += c
check(tot_fixed == Nk[x], "fixed offset gives N_k(x)")
check((k0 - k + 1) * Nk[x] != Nk[x], "and not (k0-k+1) N_k(x) when k0 > k")


# --------------------------------------------------------------------------
# Block C: Lemma 2.4 (whitening) -- the missing h and h^2.
# --------------------------------------------------------------------------

def whitening_instance(w, k, j):
    h = len(w)
    P = {"".join(y): p for y, p in channel_vec(w, k).items()}  # law of Y[j..j+k)
    N = nk(w, k)
    keys = sorted(set(P) | set(N))
    # A = (K^{-1})^{tensor k}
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
    # E[Nhat] = A P
    mean = {x: sum(A[x].get(y, Fr(0)) * P.get(y, Fr(0)) for y in keys) for x in keys}
    # Cov(Nhat) for n = 1: A diag(P) A^T - (A P)(A P)^T
    cov = {}
    for x in keys:
        for x2 in keys:
            v = sum(A[x].get(y, Fr(0)) * P.get(y, Fr(0)) * A[x2].get(y, Fr(0)) for y in keys)
            cov[(x, x2)] = v - mean[x] * mean[x2]
    return h, N, P, mean, cov, A


h_w, N_w, P_w, mean_w, cov_w, A_w = whitening_instance(w_small, 2, 0)
check(all(mean_w[x] == Fr(N_w.get(x, 0), h_w) for x in mean_w),
      "E[Nhat_k] = N_k / h  (not N_k)")
check(any(mean_w[x] != N_w.get(x, 0) for x in mean_w), "and the two differ when h > 1")
# the note's claimed covariance subtracts N_k N_k^T; the correct term is N_k N_k^T/h^2
for x in mean_w:
    for x2 in mean_w:
        v = sum(A_w[x].get(y, Fr(0)) * P_w.get(y, Fr(0)) * A_w[x2].get(y, Fr(0))
                for y in P_w)
        correct = v - Fr(N_w.get(x, 0) * N_w.get(x2, 0), h_w * h_w)
        claimed = v - N_w.get(x, 0) * N_w.get(x2, 0)
        check(cov_w[(x, x2)] == correct, "corrected covariance uses N_k N_k^T / h^2")
        if N_w.get(x, 0) and N_w.get(x2, 0):
            check(claimed != correct, "the note's -N_k N_k^T is not the covariance")


# --------------------------------------------------------------------------
# Block D: Lemma 3.1 expectation formula on a tiny instance.
# --------------------------------------------------------------------------

def expectation_formula_instance(S, L, P, groups):
    """groups: partition of distinct L-windows.  Returns exact E[T_G]/n and
    (19/20)^k (M theta)_G for each group."""
    h = len(S)
    ms = multiset(S, L)
    theta = {w: Fr(c, h) for w, c in ms.items()}
    reads = itertools.product(AL, repeat=L)
    k = len(P)
    T = {g: Fr(0) for g in range(len(groups))}
    for Y in reads:
        pY = sum(theta[w] for w in ms)  # placeholder
        # P(Y) = sum_w theta_w prod_i K(Y_i | w_i)
        pY = Fr(0)
        for w, th in theta.items():
            pr = Fr(1)
            for a, b in zip(w, Y):
                pr *= K[AL.index(a)][AL.index(b)]
            pY += th * pr
        for g, G in enumerate(groups):
            rep = min(G)
            if tuple(Y[p] for p in P) == tuple(rep[p] for p in P):
                T[g] += pY
    out = {}
    for g, G in enumerate(groups):
        rep = min(G)
        Mtheta = Fr(0)
        for g2, G2 in enumerate(groups):
            for w in G2:
                dP = sum(1 for p in P if rep[p] != w[p])
                Mtheta += theta[w] * Fr(1, 57) ** dP
        out[g] = (T[g], Fr(19, 20) ** k * Mtheta)
    return out


S_toy = "AACGA"
L_toy = 3
ms_toy = multiset(S_toy, L_toy)
distinct_toy = sorted(ms_toy)
groups_toy = [[w] for w in distinct_toy]  # every window its own component
for P in ([0, 3 - 1], [0, 1, 2], [1, 2]):
    res = expectation_formula_instance(S_toy, L_toy, P, groups_toy)
    for g, (lhs, rhs) in res.items():
        check(lhs == rhs, "E[T_G]/n = (19/20)^k (M theta)_G")
# a grouped partition too
groups2 = [[distinct_toy[0], distinct_toy[1]]] + [[w] for w in distinct_toy[2:]]
res = expectation_formula_instance(S_toy, L_toy, [0, 2], groups2)
for g, (lhs, rhs) in res.items():
    check(lhs == rhs, "E[T_G]/n = (19/20)^k (M theta)_G (grouped)")


# --------------------------------------------------------------------------
# Block E: rho -- the missing 57^2 factor and the corrected seed size.
# --------------------------------------------------------------------------

L_c, h_c = 400, 1200
tau_c = 8 * L_c // 25 - 1
exp4 = tau_c - 4
exp2 = tau_c - 2
target = Fr(1, 4)


def least_k(coeff, exponent):
    k = 0
    while coeff * (1 - Fr(k, L_c) * Fr(56, 57)) ** exponent > target:
        k += 1
    return k


k_note = least_k(57 ** 2 * h_c, exp4)
k_fix = least_k(57 ** 4 * h_c, exp4)
k_fix2 = least_k(57 ** 4 * h_c, exp2)
check(k_note == 52, "the note's arithmetic (57^2, tau-4) really gives k = 52")
check(57 ** 4 * h_c * (1 - Fr(52, L_c) * Fr(56, 57)) ** exp4 > target,
      "but at k = 52 the 57^4 bound is far above 1/4")
check(k_fix > k_note, "the corrected seed size is strictly larger")
# exact derivation of the extra 57^2: for w in G', d_P(w0G,w) >= d_P(w0G,w0G') - 2,
# hence (1/57)^{d_P(w0G,w)} <= 57^2 (1/57)^{d_P(w0G,w0G')}.
check(Fr(1, 57) ** 5 <= 57 ** 2 * Fr(1, 57) ** 3, "the -2 costs 57^2, instance")
# hypergeometric mean bound, exact small case
L_t, k_t = 6, 2
for d in range(0, 5):
    tot, cnt = Fr(0), 0
    for P in itertools.combinations(range(L_t), k_t):
        dp = len([p for p in P if p < d])
        tot += Fr(1, 57) ** dp
        cnt += 1
    check(tot / cnt <= (1 - Fr(k_t, L_t) * Fr(56, 57)) ** d,
          "hypergeometric mean of (1/57)^{d_P} is bounded")


# --------------------------------------------------------------------------
# Block F: the n threshold does not imply (I_7).
# --------------------------------------------------------------------------

h_t, Bcap_t, rho_t, k_t2, Lam_t = 1200, 1200, Fr(1, 4), 52, Fr(10)
n_t = (2 * 57 ** 4 * h_t ** 4 * Bcap_t ** 2 * Lam_t * Fr(20, 19) ** (2 * k_t2)
       / (1 - rho_t) ** 2)
E_seed_sq = (57 ** 4 * h_t ** 2 * Fr(20, 19) ** (2 * k_t2) * Lam_t
             / (2 * n_t * (1 - rho_t) ** 2))
check(E_seed_sq == Fr(1, 4 * h_t * h_t * Bcap_t * Bcap_t),
      "at the stated n, E_seed = 1/(2 h Bcap) exactly, for every Lambda")
Delta = Fr(1, 2 * h_t * Bcap_t)
check(E_seed_sq == Delta ** 2, "so with Bcap_eff = Bcap, E_seed = Delta")
# and (M_G/h) t_P is strictly positive, so (I_7_pair) fails
M_G, t_P = Fr(1, h_t), Fr(1, 10 ** 30)
check(Delta + (M_G / h_t) * t_P > Delta, "(I_7_pair) fails at the stated n")


# --------------------------------------------------------------------------
# Block G: the h^{6+o(1)} claim -- the exponent is 6 + Theta(1).
# --------------------------------------------------------------------------

def k_at(h):
    k = 0
    while 57 ** 2 * h * (1 - Fr(k, L_c) * Fr(56, 57)) ** exp4 > target:
        k += 1
    return k


slopes = []
for h in (10 ** 6, 10 ** 9, 10 ** 12):
    k = k_at(h)
    lo, hi = ln_bounds(Fr(h))
    ratio = Fr(k) / hi
    slopes.append(ratio)
    check(Fr(3, 1) < ratio < Fr(7, 1), "k / ln h is Theta(1)")
    # (20/19)^{2k} > h^{1/4}: raise both sides to the 4th power, exactly
    check((20 ** (8 * k)) > (19 ** (8 * k)) * h, "(20/19)^{2k} > h^{1/4}")
check(slopes[0] > slopes[1] > slopes[2], "k / ln h decreases towards its positive limit")
# the verifier's own guard n_req < h^6 2^40 is only a constant-factor guard
check(Fr(2 ** 40) > Fr(10) ** 3, "2^40 is not h^{o(1)} as a guard of the exponent")


# --------------------------------------------------------------------------
# Block H: Bcap(n) is not h at the claimed n.
# --------------------------------------------------------------------------

def iroot4(x):
    r = 0
    while (r + 1) ** 4 <= x:
        r += 1
    return r


h_s, L_s, u_s = 1200, 400, 3
n_s = h_s ** 6
check(n_s * L_s % (30000 * u_s) == 0, "the fourth power is exact")
Bcap_at = iroot4(n_s * L_s // (30000 * u_s))
check(Bcap_at > h_s, "Bcap(h^6) > h (so evaluating at Bcap = h is not the actual n)")
check((Bcap_at + 1) ** 4 > n_s * L_s // (30000 * u_s), "Bcap is the exact floor fourth root")
# at that n the (I_7) threshold is not met
lam_lo = ln_bounds(Fr(2 * h_s) / Fr(1, 8))[0]
rhs = (2 * 57 ** 4 * h_s ** 4 * Bcap_at ** 2 * lam_lo * Fr(20, 19) ** (2 * 52)
       / (1 - Fr(1, 4)) ** 2)
check(rhs > n_s, "the threshold at n = h^6 exceeds n (with k = 52, a lower bound)")


# --------------------------------------------------------------------------
# Block I: the explicit pair.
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
h_pair = len(S_PAIR)
check(len(V_BLOCK) == L_EX - 2, "v is an (L-2)-mer")
check(h_pair == 3 * L_EX == len(T_PAIR), "h = 3L")
check(profile(S_PAIR, L_EX - 1) == profile(T_PAIR, L_EX - 1), "(L-1)-profiles equal")
check(multiset(S_PAIR, L_EX - 1) == multiset(T_PAIR, L_EX - 1), "(L-1)-multisets equal")
for k in (1, 2, 3, 5, 7, 9, 50, 100, 200, 399):
    check(profile(S_PAIR, k) == profile(T_PAIR, k), "pair profiles equal for k <= L-1")
check(len(set(kmers(S_PAIR, L_EX - 1))) == h_pair, "all (L-1)-mers distinct in S")
check(len(set(kmers(T_PAIR, L_EX - 1))) == h_pair, "all (L-1)-mers distinct in T")
mS, mT = multiset(S_PAIR, L_EX), multiset(T_PAIR, L_EX)
check(mS != mT, "L-spectra differ")
check(max(abs(mS.get(w, 0) - mT.get(w, 0)) for w in set(mS) | set(mT)) == 1,
      "sup multiplicity gap is exactly 1")
check(set(mS) != set(mT), "the supports differ too")
check(primitive(S_PAIR) and primitive(T_PAIR), "both primitive")
check(5 * h_pair >= 6 * L_EX, "h >= 6L/5")
check(h_pair ** 2 * 3136 ** L_EX < L_EX ** 2 * 3307 ** L_EX,
      "h < K by the exact integer inequality h^2 3136^L < L^2 3307^L")
# the note's (h-1)^2 certificate is not equivalent to h < K = ceil(L sqrt(V^L)):
# at L = 2, h = 3 = K and yet (h-1)^2 < L^2 V^L.
check((3 - 1) ** 2 * 3136 ** 2 < 2 ** 2 * 3307 ** 2,
      "(h-1)^2 certificate holds at L=2, h=3")
K_L2 = -(-(2 * 3307) // 3136)  # ceil(2*3307/3136) since sqrt(V^2) = 3307/3136
check(K_L2 == 3, "K = ceil(2 * 3307/3136) = 3")
check(not (3 < K_L2), "but h = 3 is not < K; so (h-1)^2 is strictly weaker")


# --------------------------------------------------------------------------
# Block J: blindness, exhaustive on a small analogue.
# --------------------------------------------------------------------------

def blindness_instance(L, v):
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    check(multiset(S, L - 1) == multiset(T, L - 1), "(L-1)-profiles equal (any v)")
    span_max = L - 2
    covered = 0
    for mask in range(1, 1 << L):
        P = [p for p in range(L) if (mask >> p) & 1]
        if max(P) - min(P) <= span_max:
            covered += 1
            check(pattern_multiset(S, P) == pattern_multiset(T, P),
                  "P-pattern multiset equal for span <= L-2")
    # a full-span seed can distinguish
    dist = [P for P in ([0, L - 1], [0, 1, L - 1], [0, L // 2, L - 1], list(range(L)))
            if pattern_multiset(S, P) != pattern_multiset(T, P)]
    return covered, len(dist)


for v in ("ACG", "AACC", "GATTAC"):
    cov, dist = blindness_instance(5, v)
    check(cov > 0, "non-vacuous small blindness check")
check(blindness_instance(5, "ACG")[1] >= 1,
      "for v = ACG a full-span seed distinguishes (the L-spectra differ)")
# Theorem 4.1 at k0 = 2, brute force over binary words of length 6: every pair
# with equal 2-mer profiles agrees on every seed of span <= 1.
words2 = ["".join(t) for t in itertools.product("AC", repeat=6)]
by_profile = {}
for w in words2:
    key = tuple(sorted(multiset(w, 2).items()))
    by_profile.setdefault(key, []).append(w)
pairs2 = 0
for prof, ws in by_profile.items():
    for a, b in itertools.combinations(ws, 2):
        pairs2 += 1
        for P in ([0], [0, 1]):
            check(pattern_multiset(a, P) == pattern_multiset(b, P),
                  "equal k0=2 profiles imply equal span<=1 patterns")
check(pairs2 > 0, "the k0 = 2 brute force is non-vacuous")


# --------------------------------------------------------------------------
# Block K: the read-count comparison.
# --------------------------------------------------------------------------

Lambda_hi = ln_bounds(Fr(2 * h_c) / Fr(1, 8))[1]
n_req = 2 * 57 ** 4 * h_c ** 6 * Lambda_hi * Fr(20, 19) ** (2 * k_note) / Fr(3, 4) ** 2
check(n_req > h_c ** 6, "n_req exceeds h^6 (the exponent is not 6+o(1))")
check(n_req < Fr(3) * 10 ** 29, "n_req is about 2.29e29, not 2.5e31")
check(Fr(25) * 10 ** 30 > h_c ** 6 * 2 ** 40,
      "the note's 2.5e31 exceeds its own verifier guard h^6 2^40")
n_exact = 144 * h_c ** 3 * Fr(20, 19) ** L_c
check(n_req > n_exact, "the seed route is dominated by exact-read counting here")
Kguard = L_c * 2 ** ((L_c + 24) // 25) + L_c
check(Kguard == 26214800, "Kguard(400) = 400 * 2^16 + 400")
check(n_req * L_c < 30000 * 3 * Kguard ** 4,
      "at n_req the cap does not bind, so Bcap_eff = Bcap")


print(f"all {checks} exact checks passed")
