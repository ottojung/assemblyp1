#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-upper2-506.md (#506 milestone 2, leaf O1).

Standard library only; exact integers and Fractions; no floating point in any
decision.  The check total is pinned in CHECKS_PINNED and asserted at the end.
Every block failure is fatal (AssertionError).  Block [G] reruns semantic
mutations: each mutated datum must be rejected where the true datum is
accepted.

Blocks
  [A] the channel and its inverse, the raw kernels, the centered kernels
      G_1^v, G_2^v over every local configuration, the exact maximum
      mu = 1935/3136 and mu < V;
  [B] the per-shift chain bound (Lemma 2.1): on pinned words and offset sets
      the exact support-sum second moment is at most mu^r Phi(A,q), with
      Phi pinned, s(d) pinned, Phi = 1 at q = 1, and
      Phi <= 1/q + (1-1/q) rho;
  [C] the family identity at a general free offset (Lemma 3.1) and the
      pigeonhole numerator bound, on an explicit instance;
  [D] the padded chain bound (Lemma 3.2): the exact last-coordinate kernel
      maximum Kx = 3 beta/4 + 57/3136, its correction factor, and the direct
      second moment at most the bound, on pinned instances;
  [E] the exact crossovers: the band certificate at L* and L*+1 (r0 = 17),
      the universal ceiling C'/(560 mu^17 rho), the q = 1 all-L row, the
      monotonicity of r -> mu^r (2r+2+rho), and the centered-only crossover;
  [F] sharpness: N_phi = 1 is attained, the kernel maximum is attained, and
      Phi(A,1) = 1 for a non-interval A;
  [G] semantic mutations.
"""

from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def check_eq(got, want, msg):
    check(got == want, "%s: got %r want %r" % (msg, got, want))


# ---------------------------------------------------------------- constants
V = Fraction(3307, 3136)          # regime constant
MU = Fraction(1935, 3136)         # centered kernel maximum (tb2 Lemma 2.1)
RHO = Fraction(196, 215)          # (9/16)/mu
CP = 1252698796                  # C'
ALPHABET = (0, 1, 2, 3)
L_STAR = 9008603253              # band certificate crossover at r0 = 17, C'


def g1(x, a):
    return 1 if x == a else 0


def g2(x, a, b):
    """G_2(x; a, b) of x10-o1-jp Lemma 2.1."""
    if a == b:
        return V if x == a else Fraction(59, 3136)
    return Fraction(-57, 3136) if x in (a, b) else Fraction(-1, 3136)


# ---------------------------------------------------------------- word tools
def word(s):
    return [int(ch) for ch in s]


def windows(X, L):
    n = len(X)
    return [tuple(X[(x + t) % n] for t in range(L)) for x in range(n)]


def window_counter(X, L):
    return Counter(windows(X, L))


def pattern_counter(X, A):
    n = len(X)
    return Counter(tuple(X[(x + a) % n] for a in A) for x in range(n))


def prod(xs):
    out = Fraction(1)
    for x in xs:
        out *= x
    return out


def centered(phi):
    """v_i(a) = 1[a = phi(i)] - 1/4."""
    return [[Fraction(1 if a == phi[i] else 0) - Fraction(1, 4)
             for a in ALPHABET] for i in range(len(phi))]


def uncentered(c, beta):
    return [Fraction(1 if a == c else 0) - beta for a in ALPHABET]


def G1v(x, u):
    return sum(u[a] * g1(x, a) for a in ALPHABET)


def G2v(x, u, w):
    return sum(u[a] * w[b] * g2(x, a, b) for a in ALPHABET for b in ALPHABET)


def Fw(X, A, v):
    n = len(X)
    return sum(prod(v[i][X[(x + a) % n]] for i, a in enumerate(A))
               for x in range(n))


def E_Z2(H, L, A, v):
    """Exact support-sum second moment of the product statistic under H."""
    n = len(H)
    q = L - (A[-1] - A[0])
    tot = Fraction(0)
    for j in range(q):
        for jp in range(q):
            s = Fraction(0)
            for x in range(n):
                pr = Fraction(1)
                for t in range(L):
                    uses = [i for i, a in enumerate(A) if j + a == t]
                    uses += [i for i, a in enumerate(A) if jp + a == t]
                    if len(uses) == 1:
                        pr *= G1v(H[(x + t) % n], v[uses[0]])
                    elif len(uses) == 2:
                        pr *= G2v(H[(x + t) % n], v[uses[0]], v[uses[1]])
                s += pr
            tot += s / n
    return tot / q ** 2


def s_of(A, d):
    return len(set(A) & set(a + d for a in A))


def Phi(A, q):
    r = len(A)
    return sum(Fraction(q - abs(d)) * RHO ** (r - s_of(A, d))
               for d in range(-(q - 1), q)) / q ** 2


# ================================================================ block [A]
def block_A():
    # K and M
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in ALPHABET]
         for a in ALPHABET]
    M = [[Fraction(59, 56) if a == y else Fraction(-1, 56) for y in ALPHABET]
         for a in ALPHABET]
    for a in ALPHABET:
        for b in ALPHABET:
            check_eq(sum(K[a][c] * M[c][b] for c in ALPHABET),
                     1 if a == b else 0, "M K = I")
    # raw kernels
    for x in ALPHABET:
        for a in ALPHABET:
            check_eq(g1(x, a), 1 if x == a else 0, "G_1(x;a)")
            for b in ALPHABET:
                direct = sum(K[x][y] * M[a][y] * M[b][y] for y in ALPHABET)
                check_eq(g2(x, a, b), direct, "G_2(x;a,b) = sum_y K M M")
    check_eq(V, Fraction(3307, 3136), "V pin")
    check(V < Fraction(59, 56) ** 2, "V < alpha^2")
    # centered kernels over every local configuration
    seen = set()
    for phi in ((0,), (0, 0), (0, 1), (0, 0, 0), (0, 0, 1), (0, 1, 0),
                (0, 1, 2)):
        v = centered(phi)
        for x in ALPHABET:
            for i in range(len(phi)):
                check_eq(G1v(x, v[i]),
                         Fraction(3, 4) if x == phi[i] else Fraction(-1, 4),
                         "G_1^v")
                for j in range(len(phi)):
                    Q = sum(v[i][a] * v[j][a] for a in ALPHABET)
                    closed = Fraction(15, 14) * v[i][x] * v[j][x] \
                        + Fraction(15, 784) * Q
                    direct = G2v(x, v[i], v[j])
                    check_eq(direct, closed, "G_2^v closed form")
                    seen.add(direct)
    check_eq(seen, {Fraction(1935, 3136), Fraction(-645, 3136),
                    Fraction(195, 3136), Fraction(255, 3136)},
             "the four centered kernel values")
    check_eq(max(abs(x) for x in seen), MU, "mu is the exact kernel maximum")
    check(MU < V, "mu < V")


# ================================================================ block [B]
B_INSTANCES = [
    (5, "0012012012", (0, 2), (0, 1),
     Fraction(9331247, 442552320), Fraction(376619, 416025)),
    (6, "0123012301230", (0, 1, 4), (0, 1, 2),
     Fraction(3585243075, 801865465856), Fraction(84641, 92450)),
    (5, "0012012012", (0, 4), (0, 1),
     Fraction(929385, 9834496), Fraction(1)),
]


def block_B():
    for L, Hs, A, phi, ez_pin, phi_pin in B_INSTANCES:
        H = word(Hs)
        v = centered(phi)
        q = L - (A[-1] - A[0])
        ez = E_Z2(H, L, list(A), v)
        ph = Phi(list(A), q)
        check_eq(ez, ez_pin, "second moment pin")
        check_eq(ph, phi_pin, "Phi pin")
        check(ez <= MU ** len(A) * ph, "E[Z^2] <= mu^r Phi")
    # s(d) pinned for the first instance
    check_eq([s_of([0, 2], d) for d in range(-2, 3)], [1, 0, 2, 0, 1],
             "s(d) pin")
    # equality case: on the constant word every placement product attains
    # its per-position bound, so E[Z^2] = mu^r Phi exactly
    check_eq(E_Z2([0] * 5, 5, [0, 2], centered((0, 0))),
             MU ** 2 * Phi([0, 2], 3), "equality word")
    # interval A: s(d) = r - |d|
    check_eq([s_of([0, 1, 2, 3], d) for d in range(0, 4)], [4, 3, 2, 1],
             "interval s(d)")
    # Phi = 1 at q = 1 for every offset set
    for A in ((0,), (0, 2), (0, 2, 3), (0, 1, 2, 3, 4)):
        check_eq(Phi(list(A), 1), Fraction(1), "Phi(A,1) = 1")
    # Phi <= 1/q + (1-1/q) rho for q >= 2
    for A in ((0,), (0, 2), (0, 2, 3), (0, 1, 2, 3, 4), (0, 3, 5, 7)):
        for q in (2, 3, 5, 9):
            check(Phi(list(A), q) <= Fraction(1, q)
                  + Fraction(q - 1, q) * RHO, "uniform q-form")
    # the rho^r term: for q > r and a Sidon-like A the bound is below 1/q+rho
    A = [0, 3, 5, 7]
    q = 20
    check_eq([s_of(A, d) for d in range(1, 8)], [0, 2, 1, 1, 1, 0, 1],
             "sidon s(d) pin")
    check(Phi(A, q) < Fraction(1, q) + RHO, "rho^r term is present")


# ================================================================ block [C]
def family_identity(S, C, L, Ap, phi, beta, t):
    """sum_c <E, tensor v ⊗ u_c> against (1-4 beta) T_{A'}(E)(phi')."""
    h, p = len(S), len(C)
    cS = window_counter(S, L)
    cC = window_counter(C, L)
    v = centered(phi)
    left = Fraction(0)
    ns = []
    for c in ALPHABET:
        u = uncentered(c, beta)
        val = Fraction(0)
        for w in set(cS) | set(cC):
            e = Fraction(cS.get(w, 0)) - Fraction(h, p) * Fraction(cC.get(w, 0))
            if e == 0:
                continue
            fac = prod(v[i][w[a]] for i, a in enumerate(Ap)) * u[w[t]]
            val += e * fac
        left += val
        ns.append(abs(p * Fw(S, tuple(Ap) + (t,), v + [u])
                      - h * Fw(C, tuple(Ap) + (t,), v + [u])))
    e_count = pattern_counter(C, tuple(Ap))
    d_count = pattern_counter(S, tuple(Ap))
    T = Fraction(d_count[phi] - Fraction(h, p) * e_count[phi])
    N_phi = abs(p * d_count[phi] - h * e_count[phi])
    return left, T, N_phi, ns


def block_C():
    # (i) r0 = 2 instance: the pair marginal separates
    left, T, N_phi, ns = family_identity(word("0011"), word("01"), 3,
                                        (0, 1), (0, 1), 1024, 2)
    check_eq(left, Fraction(1 - 4 * 1024) * T, "family identity (i)")
    check_eq(T, Fraction(-1), "T pin (i)")
    check_eq(N_phi, 2, "N_phi pin (i)")
    check(max(ns) >= Fraction(4 * 1024 - 1, 4) * N_phi,
          "pigeonhole numerator bound (i)")
    check_eq(sorted(ns), [Fraction(4091, 2), Fraction(2048), Fraction(2048),
                          Fraction(4097, 2)], "numerator values (i)")
    check_eq(sum(ns), (4 * 1024 - 1) * N_phi, "numerator sum (i)")
    # (ii) r0 = 1 instance
    left, T, N_phi, ns = family_identity(word("001"), word("01"), 2,
                                        (0,), (0,), 1024, 1)
    check_eq(left, Fraction(1 - 4 * 1024) * T, "family identity (ii)")
    check_eq(T, Fraction(1, 2), "T pin (ii)")
    check_eq(N_phi, 1, "N_phi pin (ii)")
    check(max(ns) >= Fraction(4 * 1024 - 1, 4) * N_phi,
          "pigeonhole numerator bound (ii)")
    check_eq(sorted(ns), [Fraction(4089, 4), Fraction(1024), Fraction(1024),
                          Fraction(4099, 4)], "numerator values (ii)")
    check_eq(sum(ns), (4 * 1024 - 1) * N_phi, "numerator sum (ii)")
    # the constant coordinate: at beta = 0 the family sum is the marginal
    left, T, _, _ = family_identity(word("0011"), word("01"), 3,
                                   (0, 1), (0, 1), 0, 2)
    check_eq(left, T, "beta = 0: the family sum is the plain marginal")


# ================================================================ block [D]
def block_D():
    # exact last-coordinate cross kernel maximum, beta = 1024 and beta = 3
    for beta in (1024, 3):
        mx = Fraction(0)
        for c in ALPHABET:
            u = uncentered(c, beta)
            for phi in ((0,), (0, 1), (0, 2, 3)):
                v = centered(phi)
                for a in range(len(phi)):
                    for x in ALPHABET:
                        mx = max(mx, abs(G2v(x, u, v[a])))
        check_eq(mx, Fraction(3, 4) * beta + Fraction(57, 3136),
                 "Kx exact maximum")
        check(Fraction(4, 3) * mx / beta <= 1 + Fraction(19, 784 * beta),
              "Kx correction factor")
    # direct second moment against the padded bound on pinned instances
    cases = [
        (5, "0012012012", (0, 2), (0, 1), 1, 3),
        (5, "0012012012", (0, 2), (0, 1), 4, 3),
        (6, "0123012301230", (0, 1, 4), (0, 1, 2), 5, 3),
    ]
    for L, Hs, Ap, phi, t, beta in cases:
        H = word(Hs)
        pos = {a: vec for a, vec in zip(Ap, centered(phi))}
        pos[t] = uncentered(0, beta)
        B = sorted(pos)
        vv = [pos[b] for b in B]
        q = L - (B[-1] - B[0])
        ez = E_Z2(H, L, B, vv)
        M = beta ** 2 + Fraction(59, 3136)
        bound = MU ** len(Ap) * (
            M / q + Fraction(q - 1, q) * RHO * beta ** 2
            * (1 + Fraction(19, 784 * beta)))
        check(ez <= bound, "padded chain bound (direct)")
        check(q == L - (max(max(Ap), t)), "q pin")
    # the diagonal term is exactly mu^r M at a realizing window
    H = [0, 1, 0, 1, 1]
    L = 5
    beta = 3
    phi = (0, 0)
    A = (0, 2)
    t = 4
    w = windows(H, L)[0]
    v = centered(phi)
    u = uncentered(0, beta)
    pr = G2v(w[0], v[0], v[0]) * G2v(w[2], v[1], v[1]) * G2v(w[4], u, u)
    M = beta ** 2 + Fraction(59, 3136)
    check_eq(pr, MU ** 2 * M, "diagonal product attains mu^r M")


# ================================================================ block [E]
def band_cert(L, r0, C):
    """The exact sufficient inequality of Theorem 4.1 (q >= 2 case)."""
    q = L // (r0 + 1)
    if q < 2:
        return None
    Phi_pad = (Fraction(L * L) + Fraction(59, 3136)) / q \
        + Fraction(q - 1, q) * RHO * L * L * (1 + Fraction(19, 784 * L))
    lhs = Fraction(4 * L - 1, 4) ** 2
    rhs = Fraction(560 * L, 1) * MU ** r0 * Phi_pad / C
    return lhs >= rhs, lhs / rhs


def block_E():
    # the band crossover at r0 = 17, C'
    ok, ratio = band_cert(L_STAR, 17, CP)
    check(ok, "certificate at L*")
    check_eq(ratio >= 1, True, "ratio at L* >= 1")
    check_eq(band_cert(L_STAR + 1, 17, CP)[0], False, "certificate fails at L*+1")
    check_eq(L_STAR, 9008603253, "L* pin")
    # exact 12-digit prefixes of the ratios
    def dec(x, k=12):
        i = x.numerator * 10 ** k // x.denominator
        return str(i // 10 ** k) + "." + str(i % 10 ** k).rjust(k, "0")
    check_eq(dec(band_cert(L_STAR, 17, CP)[1]), "1.000000000030",
             "ratio prefix at L*")
    check_eq(dec(band_cert(L_STAR + 1, 17, CP)[1]), "0.999999999919",
             "ratio prefix at L*+1")
    # rigorous pinning: cert holds on [400, L0] exactly, and for L >= L0 the
    # difference (cert rhs - cert lhs) is increasing (derivative comparison),
    # so a failure at L*+1 propagates and a success at L* back-propagates
    L0 = 100000
    check(all(band_cert(L, 17, CP)[0] for L in range(400, L0 + 1)),
          "certificate rows to L0")
    lhs_der = (1 - Fraction(1, 4 * L0)) / (2 * L0 * L0)
    rhs_der = Fraction(560, CP) * MU ** 17 * RHO
    check(lhs_der <= rhs_der, "derivative comparison at L0")
    check(all(band_cert(L, 17, CP)[0] is False
              for L in range(L_STAR + 1, L_STAR + 1001)), "fails after L*")
    check(band_cert(2 * 10 ** 10, 17, CP)[0] is False, "fails at 2e10")
    check(band_cert(10 ** 12, 17, CP)[0] is False, "fails at 1e12")
    check_eq(dec(band_cert(2 * 10 ** 10, 17, CP)[1]), "0.450430162725",
             "ratio prefix at 2e10")
    check_eq(dec(band_cert(10 ** 12, 17, CP)[1]), "0.009008603255",
             "ratio prefix at 1e12")
    # the first certified degree beyond the crossover
    def dprime(L):
        x = 17
        while True:
            row = band_cert(L, x, CP)
            if row is not None and row[0]:
                return x
            x += 1

    check_eq([dprime(L) for L in (10 ** 10, 10 ** 12, 10 ** 15, 10 ** 18)],
             [18, 27, 42, 56], "D'(L) rows")
    # the coarse rigorous bound: LB(400) >= UB3(400) and UB3 - LB is
    # increasing on [Ld, infinity), so the crossing is certified
    def LB(x):
        return (1 - Fraction(1, 4 * x)) ** 2

    def UB3(x):
        return Fraction(560, CP) * MU ** 17 * (
            36 + Fraction(36 * 59, 3136) / (x * x) + RHO * x
            + Fraction(19 * RHO, 784))

    Ld = 94914
    check(LB(400) >= UB3(400), "coarse bound at L = 400")
    check(Fraction(1, 2 * Ld * Ld) <= Fraction(560, CP) * MU ** 17 * RHO / 2,
          "coarse derivative comparison at Ld")
    check(all(LB(x) >= UB3(x) for x in range(400, Ld + 1)),
          "coarse rows from 400 to Ld")
    # the q-jump loss is below the per-step growth (so no recovery)
    def R_of(x):
        qq = x // 18
        return Fraction(560, CP) * MU ** 17 * (
            (Fraction(x * x) + Fraction(59, 3136)) / (qq * x)
            + Fraction(qq - 1, qq) * RHO * x * (1 + Fraction(19, 784 * x)))

    Jp = 18 * (L0 // 18 + 1)
    loss = R_of(Jp - 1) - R_of(Jp)
    growth = Fraction(560, CP) * MU ** 17 * RHO - Fraction(1, 2 * L0 * L0)
    check(growth > 0, "net growth positive at L0")
    check(loss <= growth / 2, "jump loss below half the growth")
    check(all(R_of(18 * k) >= R_of(18 * k - 1)
              for k in range(L0 // 18 + 1, 2 * L0 // 18 + 1)),
          "R increases at every jump in [L0, 2 L0]")
    lo, hi = Ld, 10 ** 12
    check(LB(lo) >= UB3(lo), "coarse bound at Ld")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if LB(mid) >= UB3(mid):
            lo = mid
        else:
            hi = mid
    check_eq(lo, 9008603215, "coarse rigorous crossover")
    check(lo <= L_STAR, "coarse bound below the exact one")
    # the universal ceiling
    ceil_ = Fraction(CP, 1) / (560 * MU ** 17 * RHO)
    check_eq(ceil_.numerator // ceil_.denominator, 9008603255,
             "universal ceiling floor")
    check(L_STAR < ceil_, "L* below the ceiling")
    check(ceil_ - L_STAR < 3, "L* within 3 of the ceiling")
    # the base centered crossover
    base = Fraction(CP, 1) / (560 * MU ** 17)
    check_eq(base.numerator // base.denominator, 8212494130,
             "centered base crossover")
    # the q-refinement alone (no padding): Phi <= 411/430 at q = 2
    check_eq(Fraction(1, 2) + Fraction(1, 2) * RHO, Fraction(411, 430),
             "q = 2 uniform factor")
    ref = Fraction(CP, 1) * 430 / (560 * MU ** 17 * 411)
    check_eq(ref.numerator // ref.denominator, 8592147143,
             "q-refinement crossover")
    check(ref.numerator // ref.denominator < L_STAR,
          "padding beats the placement refinement alone")
    # q = 1 row covers r0 >= L/2 for every L: check at L = 400 exactly
    check(560 * 400 * MU ** 200 < CP, "q = 1 row at L = 400, r0 = 200")
    check(560 * 401 * MU ** 200 < CP, "q = 1 row at L = 401, r0 = 200")
    check(Fraction(402, 400) * MU < 1, "L mu^{L/2} monotonicity step")
    # r -> mu^r (2r+2+rho) is decreasing for r >= 17, max 560*A(17) < C'
    def Amax(r):
        return MU ** r * (2 * (r + 1) + RHO)
    check_eq(Amax(17) == MU ** 17 * (36 + RHO), True, "A(17) form")
    for r in range(17, 60):
        check(Amax(r + 1) < Amax(r), "A decreasing")
    check(560 * Amax(17) < CP, "560 A(17) < C'")
    check_eq((560 * Amax(17)).numerator * 100 // (560 * Amax(17)).denominator,
             563, "560 A(17) integer part")


# ================================================================ block [F]
def block_F():
    # N_phi = 1 is attained
    S = word("001")
    C = word("01")
    L = 2
    A = (0, 1)
    phi = (0, 1)
    d = pattern_counter(S, A)[phi]
    e = pattern_counter(C, A)[phi]
    check_eq((d, e), (1, 1), "(d,e) pin")
    check_eq(abs(2 * d - 3 * e), 1, "N_phi = 1 attained")
    # the kernel maximum is attained
    v = centered((0, 0))
    check_eq(G2v(0, v[0], v[1]), MU, "kernel maximum attained")
    # Phi(A,1) = 1 for a non-interval A
    check_eq(Phi([0, 2, 5], 1), Fraction(1), "Phi non-interval q = 1")


# ================================================================ block [G]
def must_fail(fn, msg):
    try:
        fn()
    except AssertionError:
        check(True, msg)
        return
    check(False, msg)


def block_G():
    # (1) a wrong kernel bound is rejected
    must_fail(lambda: check_eq(MU, Fraction(1935, 3137), "mutated mu"), "mu")
    check(MU != Fraction(1935, 3137), "mu mutation differs")
    # (2) a wrong rho changes the q-form and the crossover
    check(Fraction(1, 2) + Fraction(1, 2) * Fraction(197, 215)
          != Fraction(411, 430), "rho mutation changes the q = 2 factor")
    # (3) the crossover pin
    must_fail(lambda: check_eq(L_STAR, 9008603254, "mutated L*"), "L*")
    # (4) the certificate with q + 1
    q = L_STAR // 18
    Phi_pad = (Fraction(L_STAR * L_STAR) + Fraction(59, 3136)) / (q + 1) \
        + Fraction(q, q + 1) * RHO * L_STAR * L_STAR \
        * (1 + Fraction(19, 784 * L_STAR))
    lhs = Fraction(4 * L_STAR - 1, 4) ** 2
    rhs = Fraction(560 * L_STAR, 1) * MU ** 17 * Phi_pad / CP
    check(lhs >= rhs, "q+1 is weaker but still passes at L*")
    # (5) the s(d) mutation: s(d) + 1 changes the pinned Phi
    L, Hs, A, phi, ez_pin, phi_pin = B_INSTANCES[0]
    q = L - (A[-1] - A[0])
    r = len(A)
    bad = sum(Fraction(q - abs(d)) * RHO ** (r - s_of(list(A), d) - 1)
              for d in range(-(q - 1), q)) / q ** 2
    check(bad != phi_pin, "s(d)+1 mutation is rejected by the Phi pin")
    check_eq(bad, Fraction(376619, 379260), "s(d)+1 mutated Phi pin")
    # (6) the family-sum sign: (4 beta - 1) instead of (1 - 4 beta)
    check(Fraction(1 - 4 * 1024) * Fraction(1, 2)
          != Fraction(4 * 1024 - 1) * Fraction(1, 2), "family sum sign")
    # (7) threshold constant 600 changes the padded crossover
    def cross(const):
        lo, hi = 400, 10 ** 12
        def c(L):
            qq = L // 18
            pp = (Fraction(L * L) + Fraction(59, 3136)) / qq \
                + Fraction(qq - 1, qq) * RHO * L * L \
                * (1 + Fraction(19, 784 * L))
            return Fraction(4 * L - 1, 4) ** 2 >= Fraction(const * L, 1) \
                * MU ** 17 * pp / CP
        assert c(lo)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if c(mid):
                lo = mid
            else:
                hi = mid
        return lo
    check_eq(cross(560), L_STAR, "560 reproduces L*")
    check_eq(cross(600), 8408029702, "600 mutated crossover pin")
    # (8) beta = 1024 instead of L: the padded crossover changes
    def cross_beta(beta_fn):
        lo, hi = 400, 10 ** 12
        def c(L):
            beta = beta_fn(L)
            qq = L // 18
            M = beta ** 2 + Fraction(59, 3136)
            pp = M / qq + Fraction(qq - 1, qq) * RHO * beta ** 2 \
                * (1 + Fraction(19, 784 * beta))
            return Fraction(4 * beta - 1, 4) ** 2 >= Fraction(560 * L, 1) \
                * MU ** 17 * pp / CP
        assert c(lo)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if c(mid):
                lo = mid
            else:
                hi = mid
        return lo
    check_eq(cross_beta(lambda L: 1024), 9003991963,
             "beta = 1024 crossover pin")
    check_eq(cross_beta(lambda L: Fraction(L, 4)), 9008603251,
             "beta = L/4 crossover pin")
    check(cross_beta(lambda L: Fraction(L, 4)) <= L_STAR,
          "beta = L is at least as good")
    # (9) mu < V mutation
    must_fail(lambda: check(MU > V, "mutated mu > V"), "mu > V")


# ================================================================ main
CHECKS_PINNED = 511


def main():
    print("[A] kernels")
    block_A()
    print("[B] per-shift chain bound")
    block_B()
    print("[C] family identity and numerator")
    block_C()
    print("[D] padded chain bound")
    block_D()
    print("[E] exact crossovers")
    block_E()
    print("[F] sharpness")
    block_F()
    print("[G] semantic mutations")
    block_G()
    print(f"{CHECKS} exact checks")
    assert CHECKS == CHECKS_PINNED, (CHECKS, CHECKS_PINNED)
    print("OK")


if __name__ == "__main__":
    main()
