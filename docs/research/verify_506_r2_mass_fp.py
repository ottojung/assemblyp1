#!/usr/bin/env python3
"""Exact finite checks for r2-mass-fp-506.md (#506 milestone 2, epsilon = 1/20).

Standard library only.  Every decision is an ``int`` or ``Fraction``
comparison; there is no floating point and no randomness.  The checks are
finite instances of the statements proved in the note:

  A  the seed system depends on theta only through pi = theta/mu, and the
     fixed-point map Phi is idempotent with a continuum of fixed points of
     parameter dimension |A|-r; exact read enumeration of
     E[T_G]/n = (19/20)^k (M(pi) mu)_G;
  B  the L = 9, h = 11 witness ``CAAAAACAAAA`` is primitive, has a
     singleton own-length L-spectrum fibre and lies in R2; pi* versus
     theta*; two fixed points of Phi, one inside the radius 1/(2h) ball
     around the truth (in theta and in mu), have different component
     masses;
  C  the read-count arithmetic with Bcap = Bcap(n): tau, the seed size
     k = 74 (and k = 73, 52), Bcap(h^6) = 10733, the exact
     k(h) = 98 and h^(1/2) < (20/19)^(2k) < h at h = K//2,
     A L^3 >= 480000u, the self-consistent scales, and the 4^L domination
     of the recorded N* bound at h = K//2 (the X5(5) comparison is
     conditional);
  D  two-block blindness: extent at most k0 = L-1 is blind, including
     exactly k0 (small exhaustive pair and the explicit R2 pair), extent
     exactly L separates the pair.

Run: ``python3 docs/research/verify_506_r2_mass_fp.py``.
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


# --------------------------------------------------------------------------
# Small exact helpers.
# --------------------------------------------------------------------------

def windows(w, L):
    """The h cyclic length-L windows of w, in start order."""
    h = len(w)
    ww = w + w
    return [ww[i:i + L] for i in range(h)]


def primitive(w):
    n = len(w)
    ww = w + w
    for d in range(1, n):
        if n % d == 0 and ww[:n] == ww[d:d + n]:
            return False
    return True


def minrot(w):
    n = len(w)
    ww = w + w
    return min(ww[i:i + n] for i in range(n))


def spectrum_singleton(word, L):
    """True iff every word with the same L-spectrum is a rotation of word.

    Enumerated over all words of the same length on the union alphabet;
    used only for the tiny witnesses in Blocks B and D.
    """
    h = len(word)
    alphabet = sorted(set(word))
    target = tuple(sorted(windows(word, L)))
    cls = {minrot(word)}
    for tup in product(alphabet, repeat=h):
        w = ''.join(tup)
        if tuple(sorted(windows(w, L))) == target:
            cls.add(minrot(w))
    return len(cls) == 1


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def components(A, L):
    """The G_tau components of the support A, tau = 8L/25 - 1."""
    tau = Fr(8 * L, 25) - 1
    par = {w: w for w in A}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    Al = sorted(A)
    for i in range(len(Al)):
        for j in range(i + 1, len(Al)):
            if hamming(Al[i], Al[j]) < tau:
                a, b = find(Al[i]), find(Al[j])
                if a != b:
                    par[a] = b
    groups = defaultdict(list)
    for w in Al:
        groups[find(w)].append(w)
    return sorted(sorted(g) for g in groups.values())


def mat_inv(M):
    """Exact inverse over the rationals, or None if singular."""
    n = len(M)
    Aug = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if Aug[r][col] != 0), None)
        if piv is None:
            return None
        Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        Aug[col] = [x / pv for x in Aug[col]]
        for r in range(n):
            if r != col and Aug[r][col] != 0:
                fac = Aug[r][col]
                Aug[r] = [x - fac * y for x, y in zip(Aug[r], Aug[col])]
    return [row[n:] for row in Aug]


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def ceil_sqrt_ratio(num, den):
    """ceil(sqrt(num/den)) for positive integers, exactly."""
    x = num
    q = isqrt(x // den)
    while q * q * den < x:
        q += 1
    while q > 0 and (q - 1) * (q - 1) * den >= x:
        q -= 1
    return q


def K_of(L):
    """K = ceil(L sqrt(V^L)), V = 3307/3136, exactly."""
    return ceil_sqrt_ratio(L * L * 3307 ** L, 3136 ** L)


def iroot4(n):
    r = isqrt(isqrt(n))
    while (r + 1) ** 4 <= n:
        r += 1
    while r ** 4 > n:
        r -= 1
    return r


# --------------------------------------------------------------------------
# Block A: M depends only on pi; Phi is idempotent.
# --------------------------------------------------------------------------

def build_toy(L, word, P):
    h = len(word)
    m = Counter(windows(word, L))
    A = sorted(m)
    comps = components(set(A), L)
    r = len(comps)
    compid = {}
    for gi, c in enumerate(comps):
        for w in c:
            compid[w] = gi
    theta = {w: Fr(m[w], h) for w in A}
    mu = [sum(theta[w] for w in c) for c in comps]
    pi = {}
    for c in comps:
        tot = sum(theta[w] for w in c)
        for w in c:
            pi[w] = theta[w] / tot
    w0 = [min(c) for c in comps]

    def dP(a, b):
        return sum(1 for p in P if a[p] != b[p])

    R = [[Fr(1, 57) ** dP(w0[g], w) for w in A] for g in range(r)]

    def M_of(pi_vec):
        M = [[Fr(0) for _ in range(r)] for _ in range(r)]
        for g in range(r):
            for gp in range(r):
                M[g][gp] = sum(pi_vec[A[i]] * R[g][i]
                               for i in range(len(A)) if compid[A[i]] == gp)
        return M

    return dict(h=h, m=m, A=A, comps=comps, r=r, compid=compid, theta=theta,
                mu=mu, pi=pi, R=R, M_of=M_of, P=P)


def block_A():
    L, word = 9, 'CAAAAACAAAA'
    P = set(range(L))            # full-span seed, k = L
    toy = build_toy(L, word, P)
    h = toy['h']
    A, comps, compid = toy['A'], toy['comps'], toy['compid']
    theta, pi, R, M_of = toy['theta'], toy['pi'], toy['R'], toy['M_of']
    r = toy['r']
    th = [theta[w] for w in A]

    # The fixed set is parameterised by pi in prod_G Simplex(G): its
    # dimension is sum_G (|G|-1) = |A|-r, not h-r.
    dim_fixed = sum(len(c) - 1 for c in comps)
    check(dim_fixed == len(A) - r, "fixed-set dimension is |A|-r")
    check(dim_fixed != h - r, "h-r is not the fixed-set dimension")

    # Exact noisy-read enumeration: for each uniform start, the seed
    # projection matches w0(G)_P with probability (19/20)^(k-d) (1/60)^d,
    # d = d_P(w0(G), window).
    Texp = [Fr(0) for _ in range(r)]
    for i in range(h):
        win = (word + word)[i:i + L]
        for g in range(r):
            d = sum(1 for p in P if win[p] != min(comps[g])[p])
            Texp[g] += Fr(1, h) * Fr(19, 20) ** (len(P) - d) * Fr(1, 60) ** d
    # (19/20)^k (M(pi) mu)_G with k = |P|.
    Mpi = M_of(pi)
    rhs = [Fr(19, 20) ** len(P) * x for x in matvec(Mpi, toy['mu'])]
    check(Texp == rhs, "read enumeration equals (19/20)^k (M(pi) mu)")

    # M depends only on pi: scale mu, keep pi, M unchanged.
    mu2 = [x * Fr(3, 2) for x in toy['mu']]
    theta2 = {w: pi[w] * mu2[compid[w]] for w in A}
    pi2 = {w: theta2[w] / sum(theta2[x] for x in comps[compid[w]]) for w in A}
    check(pi2 == pi, "scaling mu keeps pi")
    check(M_of(pi2) == Mpi, "M depends only on pi, not on mu")

    # Phi idempotent on several pi, including a far perturbation.
    c0 = [c for c in comps if len(c) >= 2][0]
    w1 = c0[0]
    far = dict(pi)
    for x in c0:
        far[x] = Fr(0)
    far[w1] = Fr(1)
    for pi_vec in (pi, far):
        Minv = mat_inv(M_of(pi_vec))
        check(Minv is not None, "M(pi) invertible")
        mu_p = matvec(Minv, Texp)
        theta_p = {w: pi_vec[w] * mu_p[compid[w]] for w in A}
        pi_pp = {}
        for c in comps:
            tot = sum(theta_p[w] for w in c)
            for w in c:
                pi_pp[w] = theta_p[w] / tot
        check(pi_pp == pi_vec, "pi(Phi(theta)) = pi(theta)")
        mass_p = [sum(theta_p[w] for w in c) for c in comps]
        check(mass_p == mu_p, "mu(Phi(theta)) = mu(theta)")
        # Phi(Phi(theta)) = Phi(theta)
        Minv2 = mat_inv(M_of(pi_pp))
        mu_pp = matvec(Minv2, Texp)
        check(mu_pp == mu_p, "Phi is idempotent in mu")

    # Lipschitz constant at least one: Phi fixes the two distinct points.
    # theta(pi) and theta(far) are both fixed, distance preserved.
    def fixed_theta(pi_vec):
        mu_p = matvec(mat_inv(M_of(pi_vec)), Texp)
        return [pi_vec[w] * mu_p[compid[w]] for w in A]

    t1, t2 = fixed_theta(pi), fixed_theta(far)
    check(t1 != t2, "two distinct fixed points")
    l1 = max(abs(a - b) for a, b in zip(t1, t2))
    check(l1 > 0, "positive distance between fixed points")


# --------------------------------------------------------------------------
# Block B: the witness is in C_506 cap R2; a near fixed point changes mu.
# --------------------------------------------------------------------------

def block_B():
    L, h, word = 9, 11, 'CAAAAACAAAA'
    check(len(word) == h, "witness length")
    check(primitive(word), "witness primitive")
    check(spectrum_singleton(word, L), "witness own-length spectrum fibre singleton")
    K = K_of(L)
    check((6 * L + 4) // 5 <= h < K, "witness in R2")

    P = set(range(L))
    toy = build_toy(L, word, P)
    A, comps, compid = toy['A'], toy['comps'], toy['compid']
    theta, pi, M_of = toy['theta'], toy['pi'], toy['M_of']
    th = [theta[w] for w in A]
    Texp = [sum(toy['R'][g][i] * th[i] for i in range(len(A)))
            for g in range(len(comps))]

    def munorm(pi_vec):
        v = matvec(mat_inv(M_of(pi_vec)), Texp)
        s = sum(v)
        return [x / s for x in v]

    base = munorm(pi)
    check(base == toy['mu'], "normalised fixed point at pi* is the truth mass")

    # pi* is not theta*: 1 at the duplicated window, 1/2 in the two-window
    # components, 1 on the singletons.
    dup = next(w for w in A if toy['m'][w] == 2)
    check(pi[dup] == Fr(1), "pi* = 1 at the duplicated window")
    check(theta[dup] == Fr(2, 11), "theta* = 2/11 at the duplicated window")
    check(all(pi[w] == Fr(1, 2) for c in comps if len(c) == 2 for w in c),
          "pi* = 1/2 inside every two-window component")

    c0 = [c for c in comps if len(c) >= 2][0]
    w1 = c0[0]
    t = Fr(1, 4)
    pi_t = dict(pi)
    for x in c0:
        pi_t[x] = (1 - t) * pi[x]
    pi_t[w1] += t
    mu_t = munorm(pi_t)
    theta_t = [pi_t[w] * mu_t[compid[w]] for w in A]
    dist = max(abs(a - b) for a, b in zip(theta_t, th))
    check(dist <= Fr(1, 2 * h), "perturbed fixed point inside radius 1/(2h)")
    check(max(abs(a - b) for a, b in zip(mu_t, base)) <= Fr(1, 2 * h),
          "perturbed fixed point is within 1/(2h) in the mass variable")
    check(mu_t != base, "perturbed fixed point has different component masses")
    check(max(abs(a - b) for a, b in zip(mu_t, base)) >= Fr(1, 100),
          "the mass difference is not zero")


# --------------------------------------------------------------------------
# Block C: read-count arithmetic with Bcap = Bcap(n).
# --------------------------------------------------------------------------

def block_C():
    L, h, u = 400, 1200, 3
    tau = 8 * L // 25 - 1          # 127, and 8L/25 is an integer here
    check(Fr(8 * L, 25) - 1 == tau, "tau = 8L/25 - 1 = 127")
    rho0 = Fr(1, 4)

    def rho_bound(k, hval, expo):
        # 57^4 h (1 - (k/L)(56/57))^expo <= rho0, exact.
        base = Fr(L * 57 - 56 * k, L * 57)
        val = 57 ** 4 * hval * base ** expo
        return val <= rho0, val

    ok74, v74 = rho_bound(74, h, tau - 4)
    bad73, v73 = rho_bound(73, h, tau - 4)
    ok73b, v73b = rho_bound(73, h, tau - 2)
    ok52, v52 = rho_bound(52, h, tau - 4)
    check(ok74, "k = 74 meets rho <= 1/4 with exponent tau-4")
    check(not bad73, "k = 73 fails with exponent tau-4")
    check(ok73b, "k = 73 meets rho <= 1/4 with exponent tau-2")
    check(not ok52, "k = 52 fails (the proved bound)")

    # Bcap at n = h^6: max b with 30000 b^4 u <= n L.  The exact value is
    # 10733; 10724 is admissible, so 10723 is not the maximum.
    n0 = h ** 6
    b = iroot4(n0 * L // (30000 * u))
    check(30000 * b ** 4 * u <= n0 * L, "Bcap(h^6) admissible")
    check(30000 * (b + 1) ** 4 * u > n0 * L, "Bcap(h^6) maximal")
    check(b == 10733, "Bcap(h^6) = 10733")
    check(30000 * 10724 ** 4 * u <= n0 * L, "10723 is not the maximal b")
    check(b != 10723, "the old value 10723 is wrong")

    # Self-consistent uncapped scale: n >= A^2 h^8 L/(30000 u), A = 8*57^4*
    # Lambda*(20/19)^(2k)/(1-rho)^2 with Lambda >= ln(76800) > 11.
    A_floor = 8 * 57 ** 4 * 11          # (20/19)^(2k) >= 1, 1/(1-rho)^2 >= 1
    n_seed_floor = A_floor ** 2 * h ** 8 * L // (30000 * u)
    check(n_seed_floor > h ** 8, "uncapped self-consistent scale exceeds h^8")
    # Capped scale: A h^4 Kguard^2, Kguard = L 2^ceil(L/25) + L >= h.
    Kguard = L * 2 ** ((L + 24) // 25) + L
    check(Kguard == 26214800, "Kguard = 26214800 at L = 400")
    check(Kguard >= h, "Kguard >= h on R2")
    check(A_floor * h ** 4 * Kguard ** 2 >= A_floor * h ** 6,
          "capped scale at least A h^6")

    # The Bcap(n_seed) >= h step needs A L^3 >= 480000u (the support is
    # b >= L), not A h^2 L >= 30000u.
    check(A_floor * L ** 3 >= 480000 * u, "A L^3 >= 480000u")

    # At h = K//2: k(h) = 98 and h^(1/2) < (20/19)^(2k) < h, so the exact
    # exponent lies in (1/2,1), not at the linearised 0.3395.
    K = K_of(L)
    hh = K // 2
    check(K == 16356417 and hh == 8178208, "K = 16356417, h = K//2 = 8178208")
    check((6 * L + 4) // 5 <= hh < K, "h = K//2 is in R2")
    # Lambda = ln(2h/eta) > 11 at h = K//2: eta <= 1/32, ln 2 >= 2/3 and
    # 64 h >= 2^17 give ln(64h) >= 17 ln 2 > 11.
    check(64 * hh >= 2 ** 17, "64 h >= 2^17 at h = K//2")

    def least_k(hval):
        k = 1
        while True:
            base = Fr(L * 57 - 56 * k, L * 57)
            if 57 ** 4 * hval * base ** (tau - 4) <= rho0:
                return k
            k += 1

    khh = least_k(hh)
    check(khh == 98, "k(h) = 98 at h = K//2")
    check(20 ** (4 * khh) > hh * 19 ** (4 * khh),
          "(20/19)^(2k) > h^(1/2) at h = K//2")
    check(20 ** (2 * khh) < hh * 19 ** (2 * khh),
          "(20/19)^(2k) < h at h = K//2")

    # Conditional arithmetic for the X5(5) comparison (not a proof
    # without X5(5)): hh = K//2 >= L V^(L/2)/3, hence hh^2 >= L^2 V^L/9.
    check(hh ** 2 * 9 * 3136 ** L >= L * L * 3307 ** L,
          "h^2 >= L^2 V^L/9 at h = K//2")

    # The recorded dense-split bound at B = h is 4^L-dominated, so the
    # claimed divergence does NOT follow from it.
    check(4 ** L * 3136 ** L > hh ** 4 * 3307 ** L,
          "4^L > h^4 V^L at h = K//2")
    check(12544 ** L > 10 ** 200 * hh ** 4 * 3307 ** L,
          "4^L / (h^4 V^L) > 10^200 at h = K//2")
    check(3 * hh ** 4 * 3307 ** L < 4 ** L * 3136 ** L,
          "t h^4 V^L < 4^L for t = 3 at h = K//2")
    check(A_floor * hh ** 6 * 10 ** 180 < 4 ** L,
          "A_floor h^6 / 4^L < 10^-180 at h = K//2")


# --------------------------------------------------------------------------
# Block D: two-block blindness and sharpness.
# --------------------------------------------------------------------------

def two_block_profile(w, L, a, d, b):
    """Counts of (Y[0:a), Y[d:d+b)) over the h starts; extent d+b."""
    h = len(w)
    ww = w + w
    c = Counter()
    for i in range(h):
        read = ww[i:i + L]
        c[(read[:a], read[d:d + b])] += 1
    return c


def block_D_small():
    # A small pair with equal (L-1)-profiles but different L-spectra.
    L, h = 4, 6
    words = [''.join(t) for t in product('AC', repeat=h) if primitive(''.join(t))]
    byprof = defaultdict(list)
    for w in words:
        k0 = L - 1
        byprof[tuple(sorted(windows(w, k0)))].append(w)
    pair = None
    for prof, ws in byprof.items():
        specs = {tuple(sorted(windows(w, L))) for w in ws}
        if len(specs) >= 2:
            # pick one representative of each spectrum
            seen = {}
            for w in ws:
                s = tuple(sorted(windows(w, L)))
                seen.setdefault(s, w)
            if len(seen) >= 2:
                vals = list(seen.values())
                pair = (vals[0], vals[1])
                break
    check(pair is not None, "small equal-(L-1) pair exists")
    S, T = pair
    # every two-block statistic of extent E = d+b <= k0 = L-1 is blind
    for a in range(1, L):
        for d in range(0, L):
            for b in range(1, L - d + 1):
                if d + b > L - 1:
                    continue
                check(two_block_profile(S, L, a, d, b) == two_block_profile(T, L, a, d, b),
                      "extent <= L-1 two-block statistic is blind")
    # The condition is E <= k0, so extent exactly k0 is included.
    check(two_block_profile(S, L, 1, 2, 1) == two_block_profile(T, L, 1, 2, 1),
          "extent exactly k0 = L-1 is blind")


def block_D_pair():
    L = 400
    V = ("GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
         "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
         "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
         "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
         "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
         "GATGGGGCTCCGAAATAGCTCAAAGTTAC")
    S = V + "AC" + V + "GT" + V + "CA"
    T = V + "GT" + V + "AC" + V + "CA"
    check(len(S) == len(T) == 3 * L, "pair length 3L")
    # extent <= L-1: blind (sample of (a,d,b))
    for (a, d, b) in [(1, 0, 1), (2, 5, 3), (3, 10, 6), (5, 20, 10), (1, 100, 1),
                      (7, 50, 20), (2, 200, 30)]:
        if d + b <= L - 1:
            check(two_block_profile(S, L, a, d, b) == two_block_profile(T, L, a, d, b),
                  "explicit pair: extent <= L-1 blind")
    # extent exactly L: prefix letter and suffix letter separate.
    pS = two_block_profile(S, L, 1, L - 1, 1)
    pT = two_block_profile(T, L, 1, L - 1, 1)
    check(pS != pT, "extent L prefix/suffix 1-mer separates the pair")


# --------------------------------------------------------------------------

def main():
    block_A()
    block_B()
    block_C()
    block_D_small()
    block_D_pair()
    print(f"{CHECKS} exact checks passed")


if __name__ == "__main__":
    main()
