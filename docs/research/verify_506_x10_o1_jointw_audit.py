#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-jointw-506.md
(#506, milestone 2, leaf O1, gap-map entry E10).

Written from scratch by the auditor; it imports nothing from the packet
verifier verify_506_x10_o1_jointw.py.  Standard library only, exact integers
and Fractions, no floating point in any decision.  The total is pinned at the
bottom and asserted at the end; every block failure is fatal.

Blocks:
  [A] inverse-channel primitives and the imported kernel values;
  [B] the full-window second-moment matrix: support sum = direct read law,
      inverse, mean and covariance in both coordinate systems;
  [C] the optimal weight z* = (mu_S - mu_C)/mu_S and the exact value;
  [D] product weights are exactly the pure tensors;
  [E] the slice decomposition (inequality for arbitrary z_t, equality at the
      optimal z_t) and the F_a normalisation;
  [F] purity criterion, attainment and the variance-ratio counterexample;
  [G] the constant-factor product bounds;
  [H] every pinned exact value of the note and certified product enclosures;
  [I] semantic mutations, including statement-level ones.
"""

from fractions import Fraction as Q
from itertools import product, combinations
import math

letters = (0, 1, 2, 3)


def kernel(a, b):
    return Q(19, 20) if a == b else Q(1, 60)


def inverse_kernel(a, b):
    return Q(59, 56) if a == b else Q(-1, 56)


checks = 0


def require(condition, label):
    global checks
    if not condition:
        raise AssertionError(label)
    checks += 1


def require_equal(got, want, label):
    require(got == want, f"{label}: got {got!r}, want {want!r}")


# --------------------------------------------------------------- utilities
def cyclic_windows(word, L):
    n = len(word)
    return [tuple(word[(x + t) % n] for t in range(L)) for x in range(n)]


def window_law(word, L):
    counts = {}
    for w in cyclic_windows(word, L):
        counts[w] = counts.get(w, 0) + 1
    n = len(word)
    return {w: Q(c, n) for w, c in counts.items()}


def patterns(L):
    return list(product(letters, repeat=L))


def tensor_apply(vec, L, op):
    """out(y) = sum_x vec(x) prod_t op(x_t, y_t); vec is a dict."""
    out = {}
    for y in product(letters, repeat=L):
        total = Q(0)
        for x, value in vec.items():
            term = value
            for t in range(L):
                term *= op(x[t], y[t])
            total += term
        out[y] = total
    return out


def fill(vec, L):
    return {y: vec.get(y, Q(0)) for y in product(letters, repeat=L)}


def tensor_product(vectors):
    L = len(vectors)
    return {y: math.prod(vectors[t][y[t]] for t in range(L))
            for y in product(letters, repeat=L)}


def instance(S, C, L):
    PS = fill(window_law(S, L), L)
    PC = fill(window_law(C, L), L)
    mu = tensor_apply(PS, L, kernel)
    mu_C = tensor_apply(PC, L, kernel)
    f = {y: mu[y] - mu_C[y] for y in mu}
    z_star = {y: f[y] / mu[y] for y in mu}
    sum_f2_mu = sum(f[y] * f[y] / mu[y] for y in mu)
    h, p = len(S), len(C)
    return dict(PS=PS, PC=PC, mu=mu, mu_C=mu_C, f=f, z=z_star,
                sum_f2_mu=sum_f2_mu, chi2=Q(p * p * h * h) * sum_f2_mu,
                h=h, p=p)


def ratio(dat, z):
    """(p h)^2 <f,z>^2 / Var_S(Z_z)."""
    num = dat["p"] * dat["h"] * sum(dat["f"][y] * z[y] for y in z)
    sec = sum(dat["mu"][y] * z[y] * z[y] for y in z)
    mean = sum(dat["mu"][y] * z[y] for y in z)
    var = sec - mean * mean
    if var == 0:
        return None
    return num * num / var


def kappa(dat, z):
    """<f,z>^2 / ((z^T D z) sum f^2/mu) = N^2 / (E[Z^2] chi^2)."""
    num = sum(dat["f"][y] * z[y] for y in z)
    sec = sum(dat["mu"][y] * z[y] * z[y] for y in z)
    return num * num / (sec * dat["sum_f2_mu"])


def matrix_op(vec, L, op):
    """Matrix times vector in the pattern basis: (op^{tensor L} vec)(P)."""
    out = {}
    for P in product(letters, repeat=L):
        total = Q(0)
        for y, value in vec.items():
            term = value
            for t in range(L):
                term *= op(P[t], y[t])
            total += term
        out[P] = total
    return out


# ------------------------------------------------------------------ block A
def block_A():
    for a in letters:
        for b in letters:
            require(kernel(a, b) in (Q(19, 20), Q(1, 60)), "K entry")
    for a in letters:
        for b in letters:
            require_equal(sum(inverse_kernel(a, x) * kernel(x, b) for x in letters),
                          Q(1) if a == b else Q(0), "M K = I")
            require_equal(sum(kernel(a, x) * inverse_kernel(x, b) for x in letters),
                          Q(1) if a == b else Q(0), "K M = I")
    V = Q(3307, 3136)
    alpha2 = Q(59, 56) ** 2
    for x in letters:
        for a in letters:
            for b in letters:
                direct = sum(kernel(x, y) * inverse_kernel(a, y) * inverse_kernel(b, y)
                             for y in letters)
                if a == b == x:
                    want = V
                elif a == b:
                    want = Q(59, 3136)
                elif x in (a, b):
                    want = Q(-57, 3136)
                else:
                    want = Q(-1, 3136)
                require_equal(direct, want, f"G2({x};{a},{b})")
    for x in letters:
        for a in letters:
            require_equal(sum(sum(kernel(x, y) * inverse_kernel(a, y) * inverse_kernel(b, y)
                                  for y in letters) for b in letters),
                          Q(1) if a == x else Q(0), "sum_b G2 = 1[x=a]")
    require(V < alpha2, "V < alpha^2")
    require_equal(Q(560), Q(60) * Q(28) / Q(3), "560 = 60*28/3")


# ------------------------------------------------------------------ block B
def second_moment_support(mu, L):
    pats = patterns(L)
    M = [[math.prod(inverse_kernel(P[t], y[t]) for t in range(L)) for y in pats]
         for P in pats]
    return [[sum(mu[pats[k]] * M[i][k] * M[j][k] for k in range(len(pats)))
             for j in range(len(pats))] for i in range(len(pats))], M


def second_moment_direct(S, L):
    h = len(S)
    pats = patterns(L)
    M = [[math.prod(inverse_kernel(P[t], y[t]) for t in range(L)) for y in pats]
         for P in pats]
    Sig = [[Q(0)] * len(pats) for _ in pats]
    for x in range(h):
        for k, y in enumerate(pats):
            prob = Q(1, h)
            for t in range(L):
                prob *= kernel(y[t], S[(x + t) % h])
            if prob == 0:
                continue
            for i in range(len(pats)):
                if M[i][k] == 0:
                    continue
                for j in range(i, len(pats)):
                    if M[j][k] != 0:
                        Sig[i][j] += prob * M[i][k] * M[j][k]
    for i in range(len(pats)):
        for j in range(i):
            Sig[i][j] = Sig[j][i]
    return Sig


def matmul(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)]


def block_B():
    L = 2
    truths = [(0, 2, 1, 3, 0), (0, 0, 2, 1)]
    for S in truths:
        PS = fill(window_law(S, L), L)
        mu = tensor_apply(PS, L, kernel)
        require(all(mu[y] > 0 for y in mu), "mu positive")
        require_equal(sum(mu.values()), Q(1), "mu probability")
        Sig, M = second_moment_support(mu, L)
        Dir = second_moment_direct(S, L)
        pats = patterns(L)
        n = len(pats)
        for i in range(n):
            for j in range(n):
                require_equal(Dir[i][j], Sig[i][j], "Sigma = direct read law")
                require_equal(Sig[i][j], Sig[j][i], "Sigma symmetric")
        # inverse K^{tensor L} diag(mu)^{-1} K^{tensor L}
        Kinv = [[math.prod(kernel(P[t], y[t]) for t in range(L)) for y in pats]
                for P in pats]
        Inv = [[sum(Kinv[i][k] / mu[pats[k]] * Kinv[k][j] for k in range(n))
                for j in range(n)] for i in range(n)]
        Prod = matmul(Inv, Sig)
        for i in range(n):
            for j in range(n):
                require_equal(Prod[i][j], Q(1) if i == j else Q(0),
                              "inverse identity")
        # quadratic form <mu, (M v)^2>
        for seed in range(2):
            v = {P: Q((i * 5 + seed * 3 + 2), 7) for i, P in enumerate(pats)}
            Mv = matrix_op(v, L, inverse_kernel)
            left = sum(mu[P] * Mv[P] * Mv[P] for P in pats)
            right = sum(v[pats[i]] * Sig[i][j] * v[pats[j]]
                        for i in range(n) for j in range(n))
            require_equal(left, right, "quadratic form")
        # covariance in z coordinates: D - mu mu^T
        for seed in range(2):
            z = {P: Q((i * 3 + seed + 1), 11) for i, P in enumerate(pats)}
            e2 = sum(mu[P] * z[P] * z[P] for P in pats)
            mean = sum(mu[P] * z[P] for P in pats)
            direct_cov = e2 - mean * mean
            dz = e2 - mean * mean  # z^T D z - <mu,z>^2
            require_equal(direct_cov, dz, "z covariance")
            # and the w-coordinate covariance Sigma - P_S P_S^T
            w = matrix_op(z, L, kernel)
            mean_w = sum(PS[P] * w[P] for P in pats)
            require_equal(mean_w, mean, "mean <mu,z> = <P_S,w>")
            cov_w = sum(w[pats[i]] * Sig[i][j] * w[pats[j]]
                        for i in range(n) for j in range(n)) - mean_w * mean_w
            require_equal(cov_w, direct_cov, "w covariance")
            claim = sum(w[pats[i]] * Sig[i][j] * w[pats[j]]
                        for i in range(n) for j in range(n)) \
                - sum(PS[P] * w[P] for P in pats) ** 2
            require_equal(claim, direct_cov, "w covariance formula")
            # the note's displayed Sigma - mu mu^T (not P_S P_S^T) is wrong
            wrong = sum(w[pats[i]] * Sig[i][j] * w[pats[j]]
                        for i in range(n) for j in range(n)) \
                - sum(mu[P] * w[P] for P in pats) ** 2
            require(wrong != direct_cov, "Sigma - mu mu^T is not the covariance")


# ------------------------------------------------------------------ block C
def block_C():
    for S, C in [((0, 0, 1), (0, 1, 1)), ((0, 0, 1, 2), (0, 1, 0, 2))]:
        dat = instance(S, C, 2)
        z = dat["z"]
        pats = patterns(2)
        # z* has mean zero
        require_equal(sum(dat["mu"][P] * z[P] for P in pats), Q(0), "mean(z*)")
        # z* attains chi^2 exactly for the variance ratio
        require_equal(ratio(dat, z), dat["chi2"], "z* attains chi2")
        # w* = K^{tensor L} z* round trips through M
        w = matrix_op(z, 2, kernel)
        back = matrix_op(w, 2, inverse_kernel)
        require(all(back[P] == z[P] for P in pats), "w* roundtrip")
        # Cauchy-Schwarz bound for a family of z, including product z
        samples = []
        for seed in range(3):
            samples.append({P: Q((i * 5 + seed + 1), 13) for i, P in enumerate(pats)})
        for vs in ([[Q(1), Q(2), Q(0), Q(1)], [Q(1), Q(-1), Q(3), Q(0)]],
                   [[Q(3), Q(0), Q(-2), Q(1)], [Q(1), Q(4), Q(0), Q(-1)]]):
            samples.append(tensor_product(vs))
        for zz in samples:
            require(ratio(dat, zz) <= dat["chi2"], "variance bound")
        # shift invariance of N and Var, and the corrected proof step
        for seed in range(3):
            zz = {P: Q((i * 7 + seed + 2), 17) for i, P in enumerate(pats)}
            mean = sum(dat["mu"][P] * zz[P] for P in pats)
            shifted = {P: zz[P] - mean for P in pats}
            require_equal(ratio(dat, shifted), ratio(dat, zz), "shift invariance")
            require_equal(sum(dat["mu"][P] * shifted[P] for P in pats), Q(0),
                          "shifted mean zero")
        # the naive Var <= E[Z^2] inequality gives a lower, not an upper, bound
        zz = tensor_product([[Q(1), Q(2), Q(0), Q(1)], [Q(1), Q(-1), Q(3), Q(0)]])
        num = (dat["p"] * dat["h"] * sum(dat["f"][P] * zz[P] for P in pats)) ** 2
        var = sum(dat["mu"][P] * zz[P] ** 2 for P in pats) \
            - sum(dat["mu"][P] * zz[P] for P in pats) ** 2
        e2 = sum(dat["mu"][P] * zz[P] ** 2 for P in pats)
        require(num / var > num / e2, "Var <= E2 gives lower bound")
        # the constant p^2 h^2 is exact and p h^2 is not
        require(Q(dat["p"] * dat["h"] ** 2) * dat["sum_f2_mu"] != dat["chi2"],
                "p h^2 is wrong")
        # z* = f/mu is optimal, f/mu^2 is not
        zz = {P: dat["f"][P] / dat["mu"][P] ** 2 for P in pats}
        require(ratio(dat, zz) < dat["chi2"], "f/mu^2 not optimal")
    # abstract instance: arbitrary positive mu and arbitrary f with sum f = 0
    pats = patterns(2)
    mu = {P: Q(2 * i + 1, 256) for i, P in enumerate(pats)}
    raw = {P: Q((i * 7) % 13 - 6, 9) for i, P in enumerate(pats)}
    shift = sum(raw.values()) / 16
    f = {P: raw[P] - shift for P in pats}
    h, p = 7, 5
    S2 = sum(f[P] * f[P] / mu[P] for P in pats)
    chi = Q(p * p * h * h) * S2
    z = {P: f[P] / mu[P] for P in pats}
    num = p * h * sum(f[P] * z[P] for P in pats)
    var = sum(mu[P] * z[P] ** 2 for P in pats) \
        - sum(mu[P] * z[P] for P in pats) ** 2
    require_equal(num * num / var, chi, "abstract chi^2 attained")
    for seed in range(3):
        zz = {P: Q((i * 11 + seed + 1), 19) for i, P in enumerate(pats)}
        num = p * h * sum(f[P] * zz[P] for P in pats)
        var = sum(mu[P] * zz[P] ** 2 for P in pats) \
            - sum(mu[P] * zz[P] for P in pats) ** 2
        require(num * num / var <= chi, "abstract bound")


# ------------------------------------------------------------------ block D
def block_D():
    L = 2
    vs = [[Q(1), Q(-2), Q(0), Q(3)], [Q(2), Q(1), Q(-1), Q(0)]]
    w = tensor_product(vs)
    Mv = [[matrix_op({(a,): vs[t][a] for a in letters}, 1,
                     inverse_kernel)[(a,)] for a in letters] for t in range(L)]
    require_equal(matrix_op(w, L, inverse_kernel), tensor_product(Mv),
                  "product weight maps to pure tensor")
    zs = [[Q(3), Q(0), Q(-1), Q(2)], [Q(1), Q(2), Q(1), Q(-1)]]
    z = tensor_product(zs)
    Kz = [[matrix_op({(a,): zs[t][a] for a in letters}, 1,
                     kernel)[(a,)] for a in letters] for t in range(L)]
    w2 = tensor_product(Kz)
    require_equal(matrix_op(w2, L, inverse_kernel), z, "pure tensor is a product weight")
    # a non-pure tensor has a non-vanishing minor
    impure = dict(z)
    impure[(0, 0)] = impure[(0, 0)] + Q(1)
    rows = [[impure[(a, b)] for b in letters] for a in letters]
    require(any(rows[i][j] * rows[i2][j2] - rows[i][j2] * rows[i2][j] != 0
                for i, i2 in combinations(range(4), 2)
                for j, j2 in combinations(range(4), 2)), "impure has a nonzero minor")
    # the same correspondence at L = 3
    L = 3
    vs = [[Q(1), Q(-1), Q(2), Q(0)], [Q(0), Q(3), Q(1), Q(-2)],
          [Q(2), Q(1), Q(0), Q(1)]]
    w = tensor_product(vs)
    Mv = [[matrix_op({(a,): vs[t][a] for a in letters}, 1,
                     inverse_kernel)[(a,)] for a in letters] for t in range(L)]
    require_equal(matrix_op(w, L, inverse_kernel), tensor_product(Mv),
                  "L=3 product weight maps to pure tensor")
    zs = [[Q(1), Q(2), Q(0), Q(-1)], [Q(3), Q(0), Q(1), Q(1)],
          [Q(0), Q(-1), Q(2), Q(2)]]
    z = tensor_product(zs)
    Kz = [[matrix_op({(a,): zs[t][a] for a in letters}, 1,
                     kernel)[(a,)] for a in letters] for t in range(L)]
    require_equal(matrix_op(tensor_product(Kz), L, inverse_kernel), z,
                  "L=3 pure tensor is a product weight")


# ------------------------------------------------------------------ block E
def slice_data(dat, L, t, zprime):
    f, mu = dat["f"], dat["mu"]
    b, g = {}, {}
    for a in letters:
        ba = Q(0)
        ga = Q(0)
        for y in product(letters, repeat=L):
            if y[t] != a:
                continue
            yp = y[:t] + y[t + 1:]
            zp = math.prod(zprime[s if s < t else s - 1][yp[s if s < t else s - 1]]
                           for s in range(L) if s != t)
            ba += f[y] * zp
            ga += mu[y] * zp * zp
        b[a] = ba
        g[a] = ga
    return b, g


def slice_ratio(dat, L, t, zprime, zt):
    num = Q(0)
    den = Q(0)
    for y in product(letters, repeat=L):
        yp = y[:t] + y[t + 1:]
        zp = math.prod(zprime[s if s < t else s - 1][yp[s if s < t else s - 1]]
                       for s in range(L) if s != t)
        pr = zt[y[t]] * zp
        sq = zt[y[t]] ** 2 * zp * zp
        num += dat["f"][y] * pr
        den += dat["mu"][y] * sq
    return num * num / den


def block_E():
    for tag, (S, C, L) in [("A", ((0, 0, 1), (0, 1, 1), 2)),
                          ("E", ((0, 0, 1, 1, 2), (0, 1, 2), 3))]:
        dat = instance(S, C, L)
        zprime = [[Q((s * 3 + j + 2), 5) for j in letters] for s in range(L - 1)]
        for t in range(L):
            b, g = slice_data(dat, L, t, zprime)
            best = sum(b[a] * b[a] / g[a] for a in letters)
            for zt in ([Q(1), Q(2), Q(0), Q(1)], [Q(-1), Q(3), Q(2), Q(0)]):
                require(slice_ratio(dat, L, t, zprime, zt) <= best,
                        f"slice inequality {tag} t={t}")
            require_equal(slice_ratio(dat, L, t, zprime, {a: b[a] / g[a] for a in letters}),
                          best, f"slice identity {tag} t={t}")
            # F_a: the note's displayed equality omits the mu_t(a) factor
            mut = {a: sum(dat["mu"][y] for y in product(letters, repeat=L)
                          if y[t] == a) for a in letters}
            F_direct = {a: sum(dat["f"][y] ** 2 / dat["mu"][y]
                               for y in product(letters, repeat=L)
                               if y[t] == a) for a in letters}
            F_scaled = {a: sum(dat["f"][y] ** 2 /
                               (dat["mu"][y] / mut[a])
                               for y in product(letters, repeat=L)
                               if y[t] == a) for a in letters}
            for a in letters:
                require_equal(F_scaled[a], mut[a] * F_direct[a], "F_a factor")
            require_equal(sum(F_direct.values()), dat["sum_f2_mu"], "sum F_a")
            require(any(mut[a] != 1 for a in letters), "mu_t not one")
            require(sum(F_scaled.values()) != dat["sum_f2_mu"],
                    "unscaled F_a would break the sum")


# ------------------------------------------------------------------ block F
def flatten(dat, L):
    return [[dat["z"][(a,) + yp] for yp in product(letters, repeat=L - 1)]
            for a in letters]


def minor_counts(dat, L):
    rows = flatten(dat, L)
    ncol = len(rows[0])
    nonzero = 0
    total = 0
    for i, i2 in combinations(range(4), 2):
        for j, j2 in combinations(range(ncol), 2):
            total += 1
            if rows[i][j] * rows[i2][j2] - rows[i][j2] * rows[i2][j] != 0:
                nonzero += 1
    return nonzero, total


def rank(matrix):
    A = [row[:] for row in matrix]
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        pivot = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        for i in range(r + 1, rows):
            if A[i][c] != 0:
                factor = A[i][c] / A[r][c]
                for j in range(c, cols):
                    A[i][j] -= factor * A[r][j]
        r += 1
    return r


def block_F():
    # P: z* = u (x) u, pure, attains chi^2
    dat = instance((0, 0, 1, 1), (0, 1), 2)
    u = [Q(28, 29), Q(-28, 29), Q(0), Q(0)]
    require(all(dat["z"][(a, b)] == u[a] * u[b]
                for a in letters for b in letters), "P z* = u xu")
    require_equal(minor_counts(dat, 2), (0, 36), "P minors")
    require_equal(rank(flatten(dat, 2)), 1, "P rank")
    require_equal(kappa(dat, tensor_product([u, u])), Q(1), "P kappa one")
    require_equal(ratio(dat, tensor_product([u, u])), dat["chi2"], "P variance chi2")
    # A: impure
    dat = instance((0, 0, 1), (0, 1, 1), 2)
    require_equal(minor_counts(dat, 2), (25, 36), "A minors")
    require(rank(flatten(dat, 2)) > 1, "A rank > 1")
    # E: impure at L = 3
    dat = instance((0, 0, 1, 1, 2), (0, 1, 2), 3)
    require_equal(minor_counts(dat, 3), (718, 720), "E minors")
    # f = 0: z* = 0 has every minor zero but rank 0, so "rank 1 iff
    # all minors vanish" needs f != 0
    dat = instance((0, 1, 2), (0, 1, 2), 2)
    require(all(dat["f"][P] == 0 for P in dat["f"]), "f zero when S = C")
    require_equal(minor_counts(dat, 2), (0, 36), "zero minors")
    require_equal(rank(flatten(dat, 2)), 0, "zero rank")
    # the variance bound chi^2 is attained on the affine line z* + t 1
    S, C, L = (0, 2, 2, 0), (2, 1, 1, 2), 2
    dat = instance(S, C, L)
    require(rank(flatten(dat, L)) > 1, "counterexample z* impure")
    zs = dict(dat["z"])
    t = Q(-1)
    shifted = {P: zs[P] + t for P in zs}
    require_equal(rank([[shifted[(a,) + yp] for yp in product(letters, repeat=L - 1)]
                        for a in letters]), 1, "z* - 1 pure")
    require_equal(ratio(dat, shifted), dat["chi2"], "shifted attains chi2")
    require(kappa(dat, shifted) < Q(1), "shifted kappa below one")


# ------------------------------------------------------------------ block G
def marginal(dat, L, a):
    return sum(dat["mu"][(a,) + yp] for yp in product(letters, repeat=L - 1))


def slice_weights(dat, L):
    F = [sum(dat["f"][(a,) + yp] ** 2 / dat["mu"][(a,) + yp]
             for yp in product(letters, repeat=L - 1)) for a in letters]
    total = sum(F)
    return [x / total for x in F], F


def construct(dat, L):
    """Greedy product of Theorem 3.7: returns L vectors."""
    if L == 1:
        return [[dat["f"][(a,)] / dat["mu"][(a,)] for a in letters]]
    w, F = slice_weights(dat, L)
    a0 = max(range(4), key=lambda a: w[a])
    f_slice = {yp: dat["f"][(a0,) + yp] for yp in product(letters, repeat=L - 1)}
    m = marginal(dat, L, a0)
    mu_slice = {yp: dat["mu"][(a0,) + yp] / m for yp in product(letters, repeat=L - 1)}
    sub = dict(f=f_slice, mu=mu_slice)
    zprime = construct(sub, L - 1)
    b = {a: sum(dat["f"][(a,) + yp] *
                math.prod(zprime[s][yp[s]] for s in range(L - 1))
                for yp in product(letters, repeat=L - 1)) for a in letters}
    g = {a: sum(dat["mu"][(a,) + yp] *
                math.prod(zprime[s][yp[s]] ** 2 for s in range(L - 1))
                for yp in product(letters, repeat=L - 1)) for a in letters}
    return [{a: b[a] / g[a] for a in letters}] + zprime


def block_G():
    for S, C in [((0, 0, 1), (0, 1, 1)), ((0, 0, 1, 2), (0, 1, 0, 2)),
                 ((0, 1, 1, 2, 2, 2), (0, 1, 2)), ((0, 0, 1, 1), (0, 1))]:
        dat = instance(S, C, 2)
        w, F = slice_weights(dat, 2)
        require(max(w) >= Q(1, 4), "max w_a >= 1/4")
        z = construct(dat, 2)
        require(kappa(dat, tensor_product(z)) >= max(w), "kappa >= max w_a")
    for S, C, L in [((0, 0, 1, 1, 2), (0, 1, 2), 3),
                    ((0, 1, 2, 0, 1, 3), (0, 2, 1), 3)]:
        dat = instance(S, C, L)
        z = construct(dat, L)
        require(kappa(dat, tensor_product(z)) >= Q(1, 4) ** (L - 1),
                "kappa >= 4^-(L-1)")


# ------------------------------------------------------------------ block H
PINS = {
    "A": ((0, 0, 1), (0, 1, 1), 2,
          "2300974144/3222875", "2300974144/261052875",
          "26076751037927535685115524487360/26997339533892380338066306080441"),
    "G": ((0, 0, 1, 2), (0, 1, 0, 2), 2,
          "14147787931648/6615116775", "55264796608/6615116775",
          "125892108938782814183935376479311/238689256300549193267736945634757"),
    "C": ((0, 1, 1, 2, 2, 2), (0, 1, 2), 2,
          "14392587187536010432/52928564888252625",
          "3598146796884002608/4287213755948462625",
          "105015770843720745153094844772283503931970630324068583656484745/"
          "110661767888786693121283730859366694044362957308622291145639776"),
    "E": ((0, 0, 1, 1, 2), (0, 1, 2), 3,
          "1116420476910828486522822546708179722214412256/"
          "183183836863596703586933181028963441729065",
          "1116420476910828486522822546708179722214412256/"
          "41216363294309258307059965731516774389039625",
          "8049369522780194446044942972922873395072110842893978131230184768883930505896238755947110208992200505427100683408397/"
          "16152254076438628714638833902546784010665828338905416730606302919544096394992984292522048017951810112707605330469280"),
    "P": ((0, 0, 1, 1), (0, 1), 2,
          "9834496/189225", "153664/189225", "1"),
}

# exact product-tensor witnesses for the lower ends (found by the auditor's
# own exact coordinate ascent and rational reconstruction, not copied)
WITNESSES = {
    "A": [["-3/4072", "87991/4650", "2946/4633", "2946/4633"],
          ["0", "9647/4781", "147/2168", "147/2168"]],
    "G": [["67/336", "-17759/4822", "0", "0"],
          ["-33729/4471", "0", "1864/4419", "0"]],
    "C": [["2947/3921", "-1273/1728", "2851/3661", "175/673"],
          ["-2262/3845", "-3016/4827", "1099/1753", "7/1817"]],
    "E": [["-86248/4125", "981/2237", "-862/3619", "-1294/4271"],
          ["-61/1645", "-1449/1462", "-107/215", "-1369/2074"],
          ["49/2496", "-305/4738", "14012/4815", "125/3467"]],
}


# interval arithmetic for the certified upper ends
def mul_iv(X, Y):
    vals = [X[0] * Y[0], X[0] * Y[1], X[1] * Y[0], X[1] * Y[1]]
    return (min(vals), max(vals))


def add_iv(X, Y):
    return (X[0] + Y[0], X[1] + Y[1])


def sq_iv(X):
    lo, hi = X
    if lo >= 0:
        return (lo * lo, hi * hi)
    if hi <= 0:
        return (hi * hi, lo * lo)
    return (Q(0), max(lo * lo, hi * hi))


def dot_iv(row, box):
    total = (Q(0), Q(0))
    for coeff, B in zip(row, box):
        total = add_iv(total, mul_iv((coeff, coeff), B))
    return total


def bound_box(F, MU, box):
    total = Q(0)
    for i in range(4):
        b = dot_iv(F[i], box)
        g = dot_iv(MU[i], [sq_iv(B) for B in box])
        if g[0] <= 0:
            return None
        bs = sq_iv(b)
        total += max(abs(bs[0]), abs(bs[1])) / g[0]
    return total


def certify(F, MU, target, cap):
    """Return the number of boxes when max kappa <= target is certified."""
    stack = [((Q(0), Q(1)), (Q(-1), Q(1)), (Q(-1), Q(1)), (Q(-1), Q(1)))]
    seen = 0
    while stack:
        box = stack.pop()
        seen += 1
        if seen > cap:
            return None
        sphere = (Q(0), Q(0))
        for B in box:
            sphere = add_iv(sphere, sq_iv(B))
        if sphere[1] < 1 or sphere[0] > 1:
            continue
        bound = bound_box(F, MU, box)
        if bound is not None and bound <= target:
            continue
        widths = [B[1] - B[0] for B in box]
        k = widths.index(max(widths))
        lo, hi = box[k]
        mid = (lo + hi) / 2
        left = list(box)
        left[k] = (lo, mid)
        right = list(box)
        right[k] = (mid, hi)
        stack.append(tuple(left))
        stack.append(tuple(right))
    return seen


def block_H():
    for tag, (S, C, L, chi_pin, s2_pin, lower_pin) in PINS.items():
        dat = instance(S, C, L)
        require_equal(dat["chi2"], Q(chi_pin), f"{tag} chi2 pin")
        require_equal(dat["sum_f2_mu"], Q(s2_pin), f"{tag} sum f2/mu pin")
        witness = [[Q(x) for x in row] for row in WITNESSES[tag]] \
            if tag in WITNESSES else None
        if witness is not None:
            z = tensor_product(witness)
            value = kappa(dat, z)
            require(value >= Q(lower_pin), f"{tag} witness reaches the lower pin")
            require(value < Q(1), f"{tag} witness below the full optimum")
    # P is pure and attains 1 exactly
    dat = instance(*PINS["P"][:3])
    u = [Q(28, 29), Q(-28, 29), Q(0), Q(0)]
    require_equal(kappa(dat, tensor_product([u, u])), Q(1), "P pin one")
    # sign invariance used by the [0,1] box restriction
    dat = instance((0, 0, 1), (0, 1, 1), 2)
    F = [[dat["f"][(i, j)] for j in letters] for i in letters]
    MU = [[dat["mu"][(i, j)] for j in letters] for i in letters]
    v = [Q(2), Q(-1), Q(3), Q(0)]
    def phi(x):
        return sum(dot_iv(F[i], [(a, a) for a in x])[0] ** 2 /
                   dot_iv(MU[i], [(a * a, a * a) for a in x])[0] for i in range(4))
    require_equal(phi(v), phi([-a for a in v]), "sign invariance")
    # certified upper ends, independently
    for tag, target, cap in [("A", Q(99, 100), 60000), ("G", Q(3, 5), 60000)]:
        dat = instance(*PINS[tag][:3])
        F = [[dat["f"][(i, j)] for j in letters] for i in letters]
        MU = [[dat["mu"][(i, j)] for j in letters] for i in letters]
        seen = certify(F, MU, dat["sum_f2_mu"] * target, cap)
        require(seen is not None, f"{tag} certified <= {target}")
        require(target < Q(1), "nontrivial target")
    # a target below the true value cannot be certified within a small cap
    dat = instance(*PINS["G"][:3])
    F = [[dat["f"][(i, j)] for j in letters] for i in letters]
    MU = [[dat["mu"][(i, j)] for j in letters] for i in letters]
    require(certify(F, MU, dat["sum_f2_mu"] * Q(53, 100), 2000) is None,
            "below-value target not certified")


# ------------------------------------------------------------------ block I
def block_I():
    # (1) a wrong kernel entry breaks M K = I
    bad_k = {(a, b): (Q(18, 20) if a == b else Q(1, 60)) for a in letters for b in letters}
    ok = all(sum(inverse_kernel(a, x) * bad_k[(x, b)] for x in letters)
             == (Q(1) if a == b else Q(0)) for a in letters for b in letters)
    require(not ok, "mutated K rejected")
    # (2) a wrong inverse entry breaks M K = I
    bad_m = {(a, b): (Q(58, 56) if a == b else Q(-1, 56)) for a in letters for b in letters}
    ok = all(sum(bad_m[(a, x)] * kernel(x, b) for x in letters)
             == (Q(1) if a == b else Q(0)) for a in letters for b in letters)
    require(not ok, "mutated M rejected")
    # (3) a wrong mu entry breaks the second-moment identity
    S = (0, 2, 1, 3, 0)
    mu = tensor_apply(fill(window_law(S, 2), 2), 2, kernel)
    Sig, _ = second_moment_support(mu, 2)
    Dir = second_moment_direct(S, 2)
    mu2 = dict(mu)
    mu2[(0, 0)] = mu2[(0, 0)] + Q(1, 1000)
    Sig2, _ = second_moment_support(mu2, 2)
    require(Sig2 != Dir, "mutated mu rejected")
    # (4) a wrong z* entry breaks the optimal value
    dat = instance((0, 0, 1), (0, 1, 1), 2)
    z = dict(dat["z"])
    z[(1, 1)] = z[(1, 1)] + Q(1, 100)
    require(ratio(dat, z) != dat["chi2"], "mutated z* rejected")
    # (5) the constant p h^2 instead of p^2 h^2 is rejected
    require(Q(dat["p"] * dat["h"] ** 2) * dat["sum_f2_mu"] != dat["chi2"],
            "wrong constant rejected")
    # (6) z* = f/mu^2 is not the optimizer
    z = {P: dat["f"][P] / dat["mu"][P] ** 2 for P in dat["f"]}
    require(ratio(dat, z) < dat["chi2"], "wrong optimizer rejected")
    # (7) the w-coordinate covariance is Sigma - P_H P_H^T, not Sigma - mu mu^T
    pats = patterns(2)
    w = matrix_op(dat["z"], 2, kernel)
    mean_w = sum(dat["PS"][P] * w[P] for P in pats)
    Sig, _ = second_moment_support(dat["mu"], 2)
    true_cov = sum(w[pats[i]] * Sig[i][j] * w[pats[j]]
                   for i in range(16) for j in range(16)) - mean_w * mean_w
    wrong = sum(w[pats[i]] * Sig[i][j] * w[pats[j]]
                for i in range(16) for j in range(16)) \
        - sum(dat["mu"][P] * w[P] for P in pats) ** 2
    require(wrong != true_cov, "wrong covariance rejected")
    # (8) the F_a display without the mu_t factor breaks the normalisation
    L = 2
    mut = [marginal(dat, L, a) for a in letters]
    Fscaled = [sum(dat["f"][(a,) + yp] ** 2 / (dat["mu"][(a,) + yp] / mut[a])
                  for yp in product(letters, repeat=L - 1)) for a in letters]
    require(sum(Fscaled) != dat["sum_f2_mu"], "unscaled F_a rejected")
    # (9) the slice equality for an arbitrary z_t is false
    dat = instance((0, 0, 1), (0, 1, 1), 2)
    zprime = [[Q(1), Q(2), Q(0), Q(1)]]
    b, g = slice_data(dat, 2, 0, zprime)
    best = sum(b[a] * b[a] / g[a] for a in letters)
    require(slice_ratio(dat, 2, 0, zprime, [Q(1), Q(0), Q(2), Q(1)]) != best,
            "arbitrary z_t equality rejected")
    # (10) N^2/Var = kappa chi^2 is false when the mean is nonzero
    z = tensor_product([[Q(1), Q(2), Q(0), Q(1)], [Q(1), Q(-1), Q(3), Q(0)]])
    num = (dat["p"] * dat["h"] * sum(dat["f"][P] * z[P] for P in pats)) ** 2
    var = sum(dat["mu"][P] * z[P] ** 2 for P in pats) \
        - sum(dat["mu"][P] * z[P] for P in pats) ** 2
    require(num / var != kappa(dat, z) * dat["chi2"], "kappa chi2 equality rejected")
    # (11) the iff "z* pure" for the variance bound is false
    S, C = (0, 2, 2, 0), (2, 1, 1, 2)
    dat2 = instance(S, C, 2)
    require(rank(flatten(dat2, 2)) > 1, "iff counterexample z* impure")
    shifted = {P: dat2["z"][P] - 1 for P in dat2["z"]}
    require_equal(ratio(dat2, shifted), dat2["chi2"], "iff counterexample attains")
    # (12) rank 1 iff all minors vanish needs f != 0
    dat3 = instance((0, 1, 2), (0, 1, 2), 2)
    require_equal(minor_counts(dat3, 2), (0, 36), "zero minors")
    require_equal(rank(flatten(dat3, 2)), 0, "zero rank")
    # (13) a pure tensor with one entry changed fails the minor test
    pure = {(a, b): Q(a + 1) * Q(b + 2) for a in letters for b in letters}
    impure = dict(pure)
    impure[(0, 0)] = impure[(0, 0)] + 1
    def minors_zero(Z):
        return all(Z[(i, j)] * Z[(i2, j2)] - Z[(i, j2)] * Z[(i2, j)] == 0
                   for i, i2 in combinations(range(4), 2)
                   for j, j2 in combinations(range(4), 2))
    require(minors_zero(pure), "pure passes minors")
    require(not minors_zero(impure), "mutated pure fails minors")
    # (14) G_2(a;a,a) is V, not alpha^2
    require(Q(3307, 3136) != Q(59, 56) ** 2, "V != alpha^2")
    # (15) a wrong minor count is rejected
    dat = instance((0, 0, 1), (0, 1, 1), 2)
    require(minor_counts(dat, 2) != (24, 36), "wrong minor count rejected")
    # (16) a wrong witness entry loses the pin
    dat = instance((0, 0, 1), (0, 1, 1), 2)
    witness = [[Q(x) for x in row] for row in WITNESSES["A"]]
    witness[0][0] = witness[0][0] + Q(1, 100)
    require(kappa(dat, tensor_product(witness)) <
            Q(PINS["A"][5]), "mutated witness rejected")


# -------------------------------------------------------------------- main
def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    if checks != PINNED:
        raise AssertionError(f"pinned total: got {checks}, want {PINNED}")
    print(f"OK: {checks} checks passed")


PINNED = 1856

if __name__ == "__main__":
    main()
