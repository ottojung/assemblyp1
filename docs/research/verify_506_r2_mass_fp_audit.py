#!/usr/bin/env python3
"""Independent exact checks for the audit of r2-mass-fp-506.md.

This script re-derives, with its own code and with ``int``/``Fraction``
decisions only (no floating point in any assertion, no randomness), the
finite claims of the audited note:

  1  Lemma 2.1 (M depends only on pi), the idempotence of Phi, and the
     dimension of the fixed set (|A|-r, not h-r);
  2  the L = 9, h = 11 witness ``CAAAAACAAAA``: C_506/R2 membership,
     singleton fibre, the exact fixed points and the 1/100 mass gap;
  3  the read-count arithmetic, including the exact value of Bcap(h^6)
     and the constant needed by the Bcap(n_seed) >= h argument;
  4  the N* comparison: at B = h = K//2 the recorded dense-split upper
     bound is dominated by 4^L, not by B^4 V^L;
  5  Theorem 4.1 (blindness) with the correct extent condition E <= k0,
     and Proposition 4.2 (the extent-L statistic separates the pair).

Run: ``python3 docs/research/verify_506_r2_mass_fp_audit.py``.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product
from math import isqrt

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact helpers (independent implementation).
# ---------------------------------------------------------------------------

def cyclic_windows(w, k):
    h = len(w)
    ww = w + w
    return [ww[i:i + k] for i in range(h)]


def is_primitive(w):
    n = len(w)
    ww = w + w
    for d in range(1, n):
        if n % d == 0 and ww[:n] == ww[d:d + n]:
            return False
    return True


def rotation_class(w):
    n = len(w)
    ww = w + w
    return min(ww[i:i + n] for i in range(n))


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def tau_of(L):
    return Fr(8 * L, 25) - 1


def support_components(word, L):
    """(support, multiplicities, components) of the cyclic L-window support."""
    mult = Counter(cyclic_windows(word, L))
    A = sorted(mult)
    tau = tau_of(L)
    unseen = set(A)
    comps = []
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        stack = [root]
        comp = []
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in list(unseen):
                if hamming(x, y) < tau:
                    unseen.remove(y)
                    stack.append(y)
        comps.append(sorted(comp))
    comps.sort()
    return A, mult, comps


def inverse(M):
    n = len(M)
    aug = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [x - fac * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def ceil_sqrt_ratio(num, den):
    q = isqrt(num // den)
    while q * q * den < num:
        q += 1
    while q > 0 and (q - 1) * (q - 1) * den >= num:
        q -= 1
    return q


def K_of(L):
    return ceil_sqrt_ratio(L * L * 3307 ** L, 3136 ** L)


def fourth_root(n):
    r = isqrt(isqrt(n))
    while (r + 1) ** 4 <= n:
        r += 1
    while r ** 4 > n:
        r -= 1
    return r


def Bcap(n, L, u):
    return max(L, fourth_root(n * L // (30000 * u)))


class SeedSystem:
    """M(pi), R and the fixed-point map for one word and one seed P."""

    def __init__(self, word, L, P):
        self.word, self.L, self.P = word, L, set(P)
        self.h = len(word)
        self.A, self.mult, self.comps = support_components(word, L)
        self.r = len(self.comps)
        self.compid = {w: g for g, c in enumerate(self.comps) for w in c}
        self.theta = {w: Fr(self.mult[w], self.h) for w in self.A}
        self.mu = [sum(self.theta[w] for w in c) for c in self.comps]
        self.pi = {}
        for c in self.comps:
            tot = sum(self.theta[w] for w in c)
            for w in c:
                self.pi[w] = self.theta[w] / tot
        self.w0 = [min(c) for c in self.comps]
        self.R = [[Fr(1, 57) ** sum(1 for p in self.P if self.w0[g][p] != w[p])
                   for w in self.A] for g in range(self.r)]

    def M(self, pi):
        M = [[Fr(0)] * self.r for _ in range(self.r)]
        for g in range(self.r):
            for i, w in enumerate(self.A):
                M[g][self.compid[w]] += pi[w] * self.R[g][i]
        return M

    def mu_of(self, pi):
        v = matvec(inverse(self.M(pi)), self.T_exp())
        s = sum(v)
        return [x / s for x in v]

    def theta_of(self, pi):
        mu = self.mu_of(pi)
        return {w: pi[w] * mu[self.compid[w]] for w in self.A}

    def pi_of_theta(self, theta):
        pi = {}
        for c in self.comps:
            tot = sum(theta[w] for w in c)
            for w in c:
                pi[w] = theta[w] / tot
        return pi

    def mass(self, theta):
        return [sum(theta[w] for w in c) for c in self.comps]

    def T_exp(self):
        return [sum(self.R[g][i] * self.theta[w] for i, w in enumerate(self.A))
                for g in range(self.r)]


# ---------------------------------------------------------------------------
# 1. Lemma 2.1, idempotence, fixed-set dimension.
# ---------------------------------------------------------------------------

def block_lemma_and_fixed_set():
    for word, L, P in [("CAAAAACAAAA", 9, range(9)), ("CCAACA", 4, (0, 3))]:
        sy = SeedSystem(word, L, P)
        h, A, r = sy.h, sy.A, sy.r
        pi = sy.pi
        theta = [sy.theta[w] for w in A]

        # Lemma 2.1: M(theta)_{G,G'} = sum_{w in G'} pi_w R_{G,w}.
        M = sy.M(pi)
        for g in range(r):
            for gp in range(r):
                lhs = sum(pi[w] * sy.R[g][i] for i, w in enumerate(A)
                          if sy.compid[w] == gp)
                check(M[g][gp] == lhs, "M(theta) = sum pi_w R_{G,w}")

        # Moreover M(theta) mu = R theta.
        Rtheta = matvec(sy.R, theta)
        check(matvec(M, sy.mu) == Rtheta, "M(theta) mu = R theta")

        # M depends only on pi, not on mu.
        mu2 = [x * Fr(5, 3) for x in sy.mu]
        theta2 = {w: pi[w] * mu2[sy.compid[w]] for w in A}
        pi2 = sy.pi_of_theta(theta2)
        check(pi2 == pi, "scaling mu leaves pi unchanged")
        check(sy.M(pi2) == M, "M is unchanged at fixed pi with another mu")

        # Phi is idempotent and preserves pi; the fixed set has the
        # parameter dimension |A|-r of prod_G Simplex(G).
        dim_fixed = sum(len(c) - 1 for c in sy.comps)
        check(dim_fixed == len(A) - r, "fixed-set dimension is |A|-r")
        if h != len(A):
            check(dim_fixed != h - r, "h-r is not the fixed-set dimension")
        pairs = [c for c in sy.comps if len(c) >= 2]
        if not pairs:
            continue
        c0 = pairs[0]
        far = dict(pi)
        for w in c0:
            far[w] = Fr(0)
        far[c0[0]] = Fr(1)
        for p in (pi, far):
            th = sy.theta_of(p)
            check(sy.pi_of_theta(th) == p, "pi(Phi(theta)) = pi")
            check(sy.mass(th) == sy.mu_of(p), "mass(Phi(theta)) = mu(pi)")
            check(sy.theta_of(sy.pi_of_theta(th)) == th, "Phi idempotent")

        # Two distinct fixed points: distance is preserved (Lipschitz >= 1).
        t1, t2 = sy.theta_of(pi), sy.theta_of(far)
        check(t1 != t2, "two distinct fixed points")
        d12 = max(abs(t1[w] - t2[w]) for w in A)
        check(d12 > 0, "positive distance between fixed points")


# ---------------------------------------------------------------------------
# 2. The L=9, h=11 witness.
# ---------------------------------------------------------------------------

def block_witness():
    L, h, word = 9, 11, "CAAAAACAAAA"
    check(len(word) == h and h >= L, "witness length h >= L")
    check(is_primitive(word), "witness primitive")

    # Singleton own-length L-spectrum fibre: exhaustive over the union
    # alphabet (a word with the same L-window multiset cannot use another
    # letter, since every letter lies in some L-window).
    alphabet = sorted(set(word))
    target = tuple(sorted(cyclic_windows(word, L)))
    classes = set()
    for tup in product(alphabet, repeat=h):
        cand = "".join(tup)
        if tuple(sorted(cyclic_windows(cand, L))) == target:
            classes.add(rotation_class(cand))
    check(len(classes) == 1, "own-length L-spectrum fibre is singleton")

    K = K_of(L)
    check(-(-6 * L // 5) <= h < K, "witness lies in R2 = [ceil(6L/5), K)")

    P = set(range(L))
    sy = SeedSystem(word, L, P)
    A, comps, compid = sy.A, sy.comps, sy.compid
    h_, r = sy.h, sy.r
    check(h_ == 11 and len(A) == 10, "support has 10 distinct windows")
    check(r == 8 and sorted(len(c) for c in comps) == [1] * 6 + [2, 2],
          "8 components: six singletons and two pairs")
    check(sy.mult[next(w for w in A if sy.mult[w] == 2)] == 2,
          "the duplicated window has multiplicity 2")

    # pi* versus theta*: the duplicated window has pi = 1, not 2/11.
    dup = next(w for w in A if sy.mult[w] == 2)
    check(sy.pi[dup] == Fr(1), "pi* = 1 at the duplicated window")
    check(sy.theta[dup] == Fr(2, 11), "theta* = 2/11 at the duplicated window")
    check(all(sy.pi[w] == Fr(1, 2) for c in comps if len(c) == 2 for w in c),
          "pi* = 1/2 inside every two-window component")

    # The merged seed expectation, checked by direct noisy enumeration.
    Texp = sy.T_exp()
    direct = [Fr(0)] * r
    k = len(P)
    for i in range(h):
        win = (word + word)[i:i + L]
        for g in range(r):
            d = sum(1 for p in P if win[p] != sy.w0[g][p])
            direct[g] += Fr(1, h) * Fr(19, 20) ** (k - d) * Fr(1, 60) ** d
    check(direct == [Fr(19, 20) ** k * x for x in matvec(sy.M(sy.pi), sy.mu)],
          "E[T_G]/n = (19/20)^k (M(pi) mu)_G on the witness")

    check(inverse(sy.M(sy.pi)) is not None, "M(pi*) is invertible")
    check(sy.mu_of(sy.pi) == sy.mu, "mu(pi*) = mu*")
    check(sy.theta_of(sy.pi) == sy.theta, "theta(pi*) = theta*")

    # The perturbed fixed point at t = 1/4.
    c0 = next(c for c in comps if len(c) >= 2)
    w1 = c0[0]
    t = Fr(1, 4)
    pi_t = dict(sy.pi)
    for w in c0:
        pi_t[w] = (1 - t) * pi_t[w]
    pi_t[w1] += t
    check(sum(pi_t[w] for w in c0) == 1, "pi_t is a probability vector on c0")
    theta_t = sy.theta_of(pi_t)
    mu_t = sy.mu_of(pi_t)
    check(all(theta_t[w] > 0 for w in A) and sum(theta_t.values()) == 1,
          "the competing fixed point is an admissible weight vector")
    dist = max(abs(theta_t[w] - sy.theta[w]) for w in A)
    gap = max(abs(mu_t[g] - sy.mu[g]) for g in range(r))
    check(dist <= Fr(1, 2 * h), "competing fixed point within 1/(2h) of truth")
    check(gap >= Fr(1, 100), "component masses differ by at least 1/100")
    check(pi_t != sy.pi, "the competing pi differs from pi*")


# ---------------------------------------------------------------------------
# 3. Read-count arithmetic.
# ---------------------------------------------------------------------------

def block_read_count():
    L, h, u = 400, 1200, 3
    tau = 8 * L // 25 - 1
    check(Fr(8 * L, 25) - 1 == tau == 127, "tau = 127 at L = 400")
    rho0 = Fr(1, 4)

    def rho(k, hval, expo):
        return 57 ** 4 * hval * Fr(L * 57 - 56 * k, L * 57) ** expo

    check(rho(74, h, tau - 4) <= rho0, "k = 74 meets rho <= 1/4 (tau-4)")
    check(rho(73, h, tau - 4) > rho0, "k = 73 fails rho <= 1/4 (tau-4)")
    check(rho(73, h, tau - 2) <= rho0, "k = 73 meets rho <= 1/4 (tau-2)")
    check(rho(52, h, tau - 4) > rho0, "k = 52 fails the proved bound")

    # Bcap(h^6) at h = 1200, L = 400, u = 3: the exact value is 10733.
    n0 = h ** 6
    b = Bcap(n0, L, u)
    check(30000 * b ** 4 * u <= n0 * L, "Bcap(h^6) admissible")
    check(30000 * (b + 1) ** 4 * u > n0 * L, "Bcap(h^6) maximal")
    check(b == 10733, "Bcap(h^6) = 10733")
    check(30000 * 10724 ** 4 * u <= n0 * L, "10723 is not the maximal b")
    check(b != 10723, "the note's value 10723 is wrong")

    Kguard = L * 2 ** ((L + 24) // 25) + L
    check(Kguard == 26214800, "Kguard = 26214800 at L = 400")
    K = K_of(L)
    hh = K // 2
    check(K == 16356417 and hh == 8178208, "K = 16356417, h = K//2 = 8178208")
    check(-(-6 * L // 5) <= hh < K and hh >= 2 * L,
          "h = K//2 lies in R2 and B = h is in the dense-split regime B >= 2L")
    check(Kguard >= hh, "Kguard >= h on R2")

    def least_k(hval):
        k = 1
        while rho(k, hval, tau - 4) > rho0:
            k += 1
        return k

    check(least_k(hh) == 98, "k(h) = 98 at h = K//2")
    check(20 ** (8 * least_k(hh)) > hh * 19 ** (8 * least_k(hh)),
          "(20/19)^(2k(h)) > h^(1/4) at h = K//2")
    # The exact exponent is in (1/2,1), not in the quoted (1/4,1/2).
    check(20 ** (4 * least_k(hh)) > hh * 19 ** (4 * least_k(hh)),
          "(20/19)^(2k(h)) > h^(1/2) at h = K//2")
    check(20 ** (2 * least_k(hh)) < hh * 19 ** (2 * least_k(hh)),
          "(20/19)^(2k(h)) < h at h = K//2")
    check(hh ** 2 * 9 * 3136 ** L >= L * L * 3307 ** L,
          "h^2 >= L^2 V^L/9 at h = K//2")

    # The inequality the Bcap(n_seed) >= h argument really needs is at
    # L^3 (the support is b >= L), not at h^2 L; A >= 8*57^4*11.
    A_floor = 8 * 57 ** 4 * 11
    check(A_floor * hh ** 2 * L >= 30000 * u, "the note's A h^2 L >= 30000u")
    check(A_floor * L ** 3 >= 480000 * u, "the needed A L^3 >= 480000u")
    # Lambda = ln(2h/eta) >= ln(64h) > 11: eta = 2^-u/4 <= 1/32, and with
    # the merged audited bound ln 2 >= 2/3, ln(64h) >= 17 ln 2 > 11
    # once 64h >= 2^17.
    check(64 * hh >= 2 ** 17, "64 h >= 2^17")


# ---------------------------------------------------------------------------
# 4. The N* comparison.
# ---------------------------------------------------------------------------

def block_nstar_comparison():
    L, u = 400, 3
    K = K_of(L)
    hh = K // 2
    Kguard = L * 2 ** ((L + 24) // 25) + L
    A_floor = 8 * 57 ** 4 * 11

    # The recorded dense-split upper bound is C[4^L + t h^4 V^L(c+1/h)]
    # (dense-split-certificate-506.md Eq. (1)).  At B = h = K//2 the 4^L
    # term dominates: 4^L > h^4 V^L.
    check(4 ** L * 3136 ** L > hh ** 4 * 3307 ** L,
          "4^L > h^4 V^L at h = K//2")
    check(12544 ** L > 10 ** 200 * hh ** 4 * 3307 ** L,
          "4^L / (h^4 V^L) > 10^200 at h = K//2")
    # ... and it dominates even after the t >= 3 factor and a margin.
    check(3 * hh ** 4 * 3307 ** L < 4 ** L * 3136 ** L,
          "t h^4 V^L < 4^L for t = 3 at h = K//2")
    # Even the lower bound n_seed >= A h^6 is far below 4^L.
    check(A_floor * hh ** 6 < 4 ** L, "A_floor h^6 < 4^L at h = K//2")
    check(A_floor * hh ** 6 * 10 ** 180 < 4 ** L,
          "A_floor h^6 / 4^L < 10^-180 at h = K//2")

    # Sanity: n_seed >= A h^6 is what the audited note uses, and the
    # ratio n_seed / 4^L is at most 1 (it is not -> infinity).
    check(A_floor * hh ** 6 * 3136 ** L < 4 ** L * 3136 ** L,
          "h^6 V^L < 4^L (the same inequality in V^L form)")


# ---------------------------------------------------------------------------
# 5. Two-block statistics.
# ---------------------------------------------------------------------------

def two_block(w, L, a, d, b):
    h = len(w)
    ww = w + w
    counts = Counter()
    for i in range(h):
        read = ww[i:i + L]
        counts[(read[:a], read[d:d + b])] += 1
    return counts


def block_two_block():
    # Small pair with equal (L-1)-profiles.
    L = 4
    S, T = "AACACC", "AACCAC"
    check(is_primitive(S) and is_primitive(T), "small pair primitive")
    check(Counter(cyclic_windows(S, L - 1)) == Counter(cyclic_windows(T, L - 1)),
          "small pair has equal (L-1)-profiles")
    check(Counter(cyclic_windows(S, L)) != Counter(cyclic_windows(T, L)),
          "small pair has different L-spectra")
    k0 = L - 1
    for a in range(1, L):
        for d in range(0, L):
            for b in range(1, L - d + 1):
                E = d + b          # extent p_s - p_1 + 1
                if E <= k0:
                    check(two_block(S, L, a, d, b) == two_block(T, L, a, d, b),
                          "extent <= k0 two-block statistic is blind")
    # Extent exactly k0 is blind: the correct condition is E <= k0, not
    # E <= k0-1 as the audited note states it.
    check(two_block(S, L, 1, 2, 1) == two_block(T, L, 1, 2, 1),
          "extent exactly k0 = L-1 is blind")

    # The explicit pair of the merged Theorem 4.2.
    L = 400
    v = ("GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
         "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
         "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
         "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
         "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
         "GATGGGGCTCCGAAATAGCTCAAAGTTAC")
    check(len(v) == L - 2, "v is a (L-2)-mer")
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    check(len(S) == len(T) == 3 * L, "pair length 3L")
    check(Counter(cyclic_windows(S, L - 1)) == Counter(cyclic_windows(T, L - 1)),
          "explicit pair has equal (L-1)-profiles")
    check(Counter(cyclic_windows(S, L)) != Counter(cyclic_windows(T, L)),
          "explicit pair has different L-spectra")
    # Extent L: first letter and last letter separate the pair.
    pS = two_block(S, L, 1, L - 1, 1)
    pT = two_block(T, L, 1, L - 1, 1)
    check(pS != pT, "extent-L (first,last) statistic separates the pair")


# ---------------------------------------------------------------------------

def main():
    block_lemma_and_fixed_set()
    block_witness()
    block_read_count()
    block_nstar_comparison()
    block_two_block()
    print(f"{CHECKS} exact checks passed")


if __name__ == "__main__":
    main()
