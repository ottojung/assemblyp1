#!/usr/bin/env python3
"""Exact finite check for docs/research/x10-o1-jointw-506.md (#506, milestone 2, leaf O1).

Standard library only; exact integers and Fractions; no floating point in any
decision.  The check total is pinned below and asserted at the end; every block
failure is fatal; block [G] reruns semantic mutations.

Checks the computed instances of the note, not its analytical proofs:
  [A] the inverse-channel kernels;
  [B] the exact full-window second-moment matrix, its inverse, the mean, the
      covariance, the optimal weight and the exact optimal value;
  [C] the slice identity for product weights;
  [D] the purity criterion and its attainment consequences;
  [E] exact certified product-arm enclosures (interval branch and bound);
  [F] the constant-factor product bounds;
  [G] semantic mutations.
"""

from fractions import Fraction as Fr
from itertools import product, combinations
import sys

CHECKS_PINNED = 1005
checks = 0


def check(cond, msg):
    global checks
    if not cond:
        raise AssertionError(msg)
    checks += 1


def check_eq(got, want, msg):
    check(got == want, f"{msg}: got {got!r}, want {want!r}")


# ---------------------------------------------------------------- primitives
q = 4
letters = tuple(range(q))


def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def M(a, b):
    return Fr(59, 56) if a == b else Fr(-1, 56)


def windows(word, L):
    N = len(word)
    return [tuple(word[(x + t) % N] for t in range(L)) for x in range(N)]


def window_law(word, L):
    d = {}
    for w in windows(word, L):
        d[w] = d.get(w, 0) + 1
    return {w: Fr(c, len(word)) for w, c in d.items()}


def apply_factor(vec, L, t, mat):
    """Apply the 4x4 matrix mat at coordinate t of a function on [4]^L."""
    out = {}
    for y in product(letters, repeat=L):
        s = Fr(0)
        for a in letters:
            if a == y[t]:
                continue
            vals = vec.get(y[:t] + (a,) + y[t + 1:])
            if vals:
                s += vals * mat(a, y[t])
        v = vec.get(y)
        if v:
            s += v * mat(y[t], y[t])
        out[y] = s
    return out


def apply_channel(vec, L, mat):
    cur = dict(vec)
    for t in range(L):
        cur = apply_factor(cur, L, t, mat)
    return cur


def full(vec, L):
    return {y: vec.get(y, Fr(0)) for y in product(letters, repeat=L)}


def setup(S, C, L):
    PS = full(window_law(S, L), L)
    PC = full(window_law(C, L), L)
    mu = apply_channel(PS, L, K)
    muC = apply_channel(PC, L, K)
    f = {y: mu[y] - muC[y] for y in mu}
    zstar = {y: f[y] / mu[y] for y in mu}
    h, p = len(S), len(C)
    sumf2mu = sum(f[y] * f[y] / mu[y] for y in mu)
    chi2 = p * p * h * h * sumf2mu
    return dict(PS=PS, PC=PC, mu=mu, muC=muC, f=f, zstar=zstar, h=h, p=p,
                sumf2mu=sumf2mu, chi2=chi2)


def matvec(Mx, v, dim):
    return [sum(Mx[i][j] * v[j] for j in range(dim)) for i in range(dim)]


def matmul(A, B, dim):
    return [[sum(A[i][k] * B[k][j] for k in range(dim)) for j in range(dim)]
            for i in range(dim)]


# ------------------------------------------------------------------ instance
INST = {
    'A': ((0, 0, 1), (0, 1, 1), 2),
    'B': ((0, 0, 1, 1), (0, 1, 0, 1), 2),
    'G': ((0, 0, 1, 2), (0, 1, 0, 2), 2),
    'C': ((0, 1, 1, 2, 2, 2), (0, 1, 2), 2),
    'E': ((0, 0, 1, 1, 2), (0, 1, 2), 3),
    'P': ((0, 0, 1, 1), (0, 1), 2),
}


def instance(tag):
    S, C, L = INST[tag]
    return setup(S, C, L), L


# ------------------------------------------------------------------ block [A]
def block_A():
    for a in letters:
        for b in letters:
            check(K(a, b) in (Fr(19, 20), Fr(1, 60)), 'K value')
    # M K = I exactly
    for a in letters:
        for b in letters:
            check_eq(sum(M(a, x) * K(x, b) for x in letters),
                     Fr(1) if a == b else Fr(0), f'MK[{a}][{b}]')
    # raw kernel G_2
    for x in letters:
        for a in letters:
            for b in letters:
                direct = Fr(0)
                for y in letters:
                    direct += K(x, y) * M(a, y) * M(b, y)
                want = Fr(3307, 3136) if (a == b == x) else (
                    Fr(59, 3136) if a == b else (
                        Fr(-57, 3136) if x in (a, b) else Fr(-1, 3136)))
                check_eq(direct, want, f'G2({x};{a},{b})')
    check(Fr(3307, 3136) < Fr(59, 56) ** 2, 'V < alpha^2')


# ------------------------------------------------------------------ block [B]
def second_moment_matrix(dat, L):
    """Sigma[(P,P')] = sum_y mu(y) prod_t M(P_t,y_t) M(P'_t,y_t)."""
    mu = dat['mu']
    pats = list(product(letters, repeat=L))
    idx = {P: i for i, P in enumerate(pats)}
    n = len(pats)
    Sig = [[Fr(0)] * n for _ in range(n)]
    for y in mu:
        m = mu[y]
        if m == 0:
            continue
        vals = []
        for P in pats:
            v = Fr(1)
            for t in range(L):
                v *= M(P[t], y[t])
            vals.append(v)
        for i in range(n):
            if vals[i] == 0:
                continue
            for j in range(i, n):
                if vals[j] != 0:
                    Sig[i][j] += m * vals[i] * vals[j]
    for i in range(n):
        for j in range(i):
            Sig[i][j] = Sig[j][i]
    return Sig, pats, idx


def direct_second_moment(dat, L, S):
    """Direct read-law enumeration: E[Z_P Z_P'] over clean starts x and noisy y."""
    h = len(S)
    pats = list(product(letters, repeat=L))
    n = len(pats)
    Sig = [[Fr(0)] * n for _ in range(n)]
    for x in range(h):
        for y in product(letters, repeat=L):
            prob = Fr(1, h)
            for t in range(L):
                prob *= K(y[t], S[(x + t) % h])
            if prob == 0:
                continue
            vals = []
            for P in pats:
                v = Fr(1)
                for t in range(L):
                    v *= M(P[t], y[t])
                vals.append(v)
            for i in range(n):
                if vals[i] == 0:
                    continue
                for j in range(i, n):
                    if vals[j] != 0:
                        Sig[i][j] += prob * vals[i] * vals[j]
    for i in range(n):
        for j in range(i):
            Sig[i][j] = Sig[j][i]
    return Sig, pats


def block_B():
    dat, L = instance('A')
    S = INST['A'][0]
    mu, f, h, p = dat['mu'], dat['f'], dat['h'], dat['p']
    pats = list(product(letters, repeat=L))
    n = len(pats)
    Sig, pats2, idx = second_moment_matrix(dat, L)
    check_eq(pats, pats2, 'pattern order')
    # symmetry
    for i in range(n):
        for j in range(n):
            check_eq(Sig[i][j], Sig[j][i], 'Sigma symmetric')
    # direct read-law enumeration for a few pinned entries and the whole matrix
    Dir, pats3 = direct_second_moment(dat, L, S)
    check_eq(pats, pats3, 'direct pattern order')
    for i in range(n):
        for j in range(n):
            check_eq(Dir[i][j], Sig[i][j], 'Sigma = direct read law')
    # K^{otimes L} diag(mu)^{-1} K^{otimes L} is the inverse
    KL = kron_power(K, L, pats)
    inv = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = Fr(0)
            for u in pats:
                acc += KL[i][idx[u]] * (Fr(1) / mu[u]) * KL[idx[u]][j]
            inv[i][j] = acc
    prod = matmul(inv, Sig, n)
    for i in range(n):
        for j in range(n):
            check_eq(prod[i][j], Fr(1) if i == j else Fr(0), 'inverse identity')
    # mean: E[Z_w] = <mu_H, z> = <q_H, w> with w = K^{otimes L} z
    for seed in range(3):
        z = {P: Fr((i * 7 + seed * 3 + 1), 5) for i, P in enumerate(pats)}
        w = apply_channel(z, L, K)
        left = sum(mu[P] * z[P] for P in pats)
        right = sum(dat['PS'][P] * w[P] for P in pats)
        check_eq(left, right, 'mean <mu,z> = <q,w>')
    # optimal weight and exact value
    zs = [dat['zstar'][P] for P in pats]
    d = [Fr(h * p) * f[P] for P in pats]
    num = sum(d[i] * zs[i] for i in range(n)) ** 2
    den = sum(mu[pats[i]] * zs[i] ** 2 for i in range(n))
    check_eq(num / den, dat['chi2'], 'optimal value chi2')
    check_eq(sum(d[i] * zs[i] for i in range(n)),
             h * p * dat['sumf2mu'], 'optimal numerator')
    # w* = K^{otimes L} z*
    wstar = apply_channel({P: dat['zstar'][P] for P in pats}, L, K)
    # z* = M^{otimes L} w*
    back = apply_channel(wstar, L, M)
    for P in pats:
        check_eq(back[P], dat['zstar'][P], 'w* roundtrip')
    # PSD certificate chi2 D - (pq)^2 f f^T by exact LDL^T
    Dm = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        Dm[i][i] = mu[pats[i]]
    Cert = [[dat['chi2'] * Dm[i][j] - d[i] * d[j] for j in range(n)] for i in range(n)]
    check_psd_ldl(Cert, n)
    # chi2 equals r04's p^2 h^2 sum (mu - mu_C)^2/mu
    check_eq(dat['chi2'],
             Fr(p * p * h * h) * sum((dat['mu'][y] - dat['muC'][y]) ** 2 / dat['mu'][y]
                                    for y in dat['mu']), 'chi2 form')
    # N_w^2 <= chi2 Var_w for arbitrary z, equality at z*
    for seed in range(4):
        z = {P: Fr((i * 5 + seed + 2), 7) for i, P in enumerate(pats)}
        num = sum(d[i] * z[P] for i, P in enumerate(pats)) ** 2
        sec = sum(mu[P] * z[P] ** 2 for P in pats)
        mean = sum(mu[P] * z[P] for P in pats)
        var = sec - mean * mean
        check(num <= dat['chi2'] * var, 'Cauchy-Schwarz bound')
    z = {P: dat['zstar'][P] for P in pats}
    num = sum(d[i] * z[P] for i, P in enumerate(pats)) ** 2
    var = sum(mu[P] * z[P] ** 2 for P in pats) - sum(mu[P] * z[P] for P in pats) ** 2
    check_eq(num, dat['chi2'] * var, 'equality at z*')


def kron_power(base, L, pats):
    idx = {P: i for i, P in enumerate(pats)}
    n = len(pats)
    out = [[Fr(0)] * n for _ in range(n)]
    for P in pats:
        for P2 in pats:
            v = Fr(1)
            for t in range(L):
                v *= base(P[t], P2[t])
            out[idx[P]][idx[P2]] = v
    return out


def check_psd_ldl(A, n):
    """Exact certificate: A symmetric PSD via an LDL^T with nonnegative pivots."""
    B = [row[:] for row in A]
    for k in range(n):
        piv = B[k][k]
        check(piv >= 0, f'LDL pivot {k} nonnegative')
        if piv == 0:
            for i in range(k + 1, n):
                check_eq(B[i][k], Fr(0), f'LDL zero column {k}')
            continue
        for i in range(k + 1, n):
            if B[i][k] == 0:
                continue
            factor = B[i][k] / piv
            for j in range(k, n):
                B[i][j] -= factor * B[k][j]
    for i in range(n):
        check(B[i][i] >= 0, 'final pivots nonnegative')


# ------------------------------------------------------------------ block [C]
def block_C():
    for tag in ['A', 'G', 'E']:
        dat, L = instance(tag)
        f, mu = dat['f'], dat['mu']
        for trial in range(2):
            zs = [[Fr((t * 7 + a * 5 + trial + 1), 7) for a in letters] for t in range(L)]
            for t in range(L):
                # b_a, g_a for the fixed product z_{-t}
                b = {}
                g = {}
                for a in letters:
                    ba = Fr(0)
                    ga = Fr(0)
                    for y in product(letters, repeat=L):
                        if y[t] != a:
                            continue
                        yp = y[:t] + y[t + 1:]
                        zp = Fr(1)
                        for s in range(L):
                            if s == t:
                                continue
                            zp *= zs[s][yp[s if s < t else s - 1]]
                        ba += f[y] * zp
                        ga += mu[y] * zp * zp
                    b[a] = ba
                    g[a] = ga
                rhs = sum(b[a] * b[a] / g[a] for a in letters)

                def ratio(z_t):
                    num = Fr(0)
                    den = Fr(0)
                    for y in product(letters, repeat=L):
                        pr = z_t[y[t]]
                        sq = z_t[y[t]] ** 2
                        for s in range(L):
                            if s == t:
                                continue
                            pr *= zs[s][y[s]]
                            sq *= zs[s][y[s]] ** 2
                        num += f[y] * pr
                        den += mu[y] * sq
                    return num * num / den

                # arbitrary z_t: inequality
                check(ratio(zs[t]) <= rhs, f'slice inequality {tag} t={t}')
                # optimal z_t = diag(g)^{-1} b: equality
                zopt = {a: b[a] / g[a] for a in letters}
                check_eq(ratio(zopt), rhs, f'slice identity {tag} t={t}')
        # sum_a F_a = sum f^2/mu
        F = []
        for a in letters:
            F.append(sum(f[(a,) + y[1:]] ** 2 / mu[(a,) + y[1:]]
                         for y in product(letters, repeat=L) if y[0] == a))
        check_eq(sum(F), dat['sumf2mu'], f'slice sums {tag}')


# ------------------------------------------------------------------ block [D]
def flatten_rows(dat, L):
    pats = list(product(letters, repeat=L))
    rows = []
    for a in letters:
        rows.append([dat['zstar'][(a,) + y] for y in product(letters, repeat=L - 1)])
    return rows


def minors_nonzero(dat, L):
    rows = flatten_rows(dat, L)
    ncol = len(rows[0])
    nz = 0
    total = 0
    for i, i2 in combinations(range(q), 2):
        for j, j2 in combinations(range(ncol), 2):
            total += 1
            if rows[i][j] * rows[i2][j2] - rows[i][j2] * rows[i2][j] != 0:
                nz += 1
    return nz, total


def block_D():
    # P is pure: z* = u (x) v explicitly
    dat, L = instance('P')
    u = [Fr(28, 29), Fr(-28, 29), Fr(0), Fr(0)]
    for a in letters:
        for b in letters:
            check_eq(dat['zstar'][(a, b)], u[a] * u[b], 'P zstar pure')
    nz, total = minors_nonzero(dat, L)
    check_eq((nz, total), (0, 36), 'P minors')
    # at a pure z*, the product z = z* attains chi2 exactly
    zs = [[u[a] for a in letters], [u[a] for a in letters]]
    R = product_second(dat, zs, L)
    check_eq(R, dat['sumf2mu'], 'P attainment')
    # A is impure
    dat, L = instance('A')
    nz, total = minors_nonzero(dat, L)
    check_eq((nz, total), (25, 36), 'A minors')
    # E is impure at L=3
    dat, L = instance('E')
    nz, total = minors_nonzero(dat, L)
    check_eq((nz, total), (718, 720), 'E minors')


def product_second(dat, zs, L):
    num = Fr(0)
    sec = Fr(0)
    for y in product(letters, repeat=L):
        pr = Fr(1)
        sq = Fr(1)
        for t in range(L):
            pr *= zs[t][y[t]]
            sq *= zs[t][y[t]] ** 2
        num += dat['f'][y] * pr
        sec += dat['mu'][y] * sq
    return num * num / sec


# ------------------------------------------------------------------ block [E]
def ival_mul(A, B):
    vals = [A[0] * B[0], A[0] * B[1], A[1] * B[0], A[1] * B[1]]
    return (min(vals), max(vals))


def ival_add(A, B):
    return (A[0] + B[0], A[1] + B[1])


def ival_sq(A):
    lo, hi = A
    if lo >= 0:
        return (lo * lo, hi * hi)
    if hi <= 0:
        return (hi * hi, lo * lo)
    return (Fr(0), max(lo * lo, hi * hi))


def dot_ival(row, box):
    s = (Fr(0), Fr(0))
    for c, B in zip(row, box):
        s = ival_add(s, ival_mul((c, c), B))
    return s


def box_ub(F, MU, box):
    tot = Fr(0)
    for i in range(q):
        b = dot_ival(F[i], box)
        g = dot_ival(MU[i], [ival_sq(B) for B in box])
        if g[0] <= 0:
            return None
        bs = ival_sq(b)
        tot += max(abs(bs[0]), abs(bs[1])) / g[0]
    return tot


def bnb(F, MU, target, max_boxes):
    """Certify max over the sphere of sum_i (F_i.v)^2/(MU_i.v^2) <= target."""
    stack = [((Fr(0), Fr(1)), (Fr(-1), Fr(1)), (Fr(-1), Fr(1)), (Fr(-1), Fr(1)))]
    seen = 0
    while stack:
        box = stack.pop()
        seen += 1
        if seen > max_boxes:
            raise AssertionError('bnb box cap')
        s = (Fr(0), Fr(0))
        for B in box:
            s = ival_add(s, ival_sq(B))
        if s[1] < 1 or s[0] > 1:
            continue
        ub = box_ub(F, MU, box)
        if ub is not None and ub <= target:
            continue
        widths = [B[1] - B[0] for B in box]
        k = widths.index(max(widths))
        lo, hi = box[k]
        mid = (lo + hi) / 2
        b1 = list(box)
        b1[k] = (lo, mid)
        b2 = list(box)
        b2[k] = (mid, hi)
        stack.append(tuple(b1))
        stack.append(tuple(b2))
    return seen


def block_E():
    # A: certify kappa <= 99/100
    dat, L = instance('A')
    F = [[dat['f'][(i, j)] for j in letters] for i in letters]
    MU = [[dat['mu'][(i, j)] for j in letters] for i in letters]
    target = dat['sumf2mu'] * Fr(99, 100)
    seen = bnb(F, MU, target, 30000)
    check_eq(seen, 16407, 'A bnb boxes')
    check(target < dat['sumf2mu'], 'A target below the trivial bound')
    # G: certify kappa <= 3/5
    dat, L = instance('G')
    F = [[dat['f'][(i, j)] for j in letters] for i in letters]
    MU = [[dat['mu'][(i, j)] for j in letters] for i in letters]
    target = dat['sumf2mu'] * Fr(3, 5)
    seen = bnb(F, MU, target, 30000)
    check_eq(seen, 10743, 'G bnb boxes')
    check(target < dat['sumf2mu'], 'G target below the trivial bound')
    # exact witness lower bounds
    witness = {
        'A': [['0', '886/887', '53/1579', '53/1579'],
              ['0', '-886/887', '-53/1579', '-53/1579']],
        'G': [['1921/1924', '-80/1433', '0', '0'],
              ['107/1979', '0', '-1365/1367', '0']],
        'C': [['-790/1403', '101/183', '-1077/1846', '-383/1966'],
              ['274/495', '515/876', '-548/929', '-7/1931']],
        'E': [['-1999/2000', '33/1574', '-11/966', '-26/1795'],
              ['-11/383', '-1100/1433', '-567/1471', '-91/178'],
              ['-7/1038', '9/407', '-1999/2000', '-23/1857']],
    }
    pins = {
        'A': '26076751037927535685115524487360/26997339533892380338066306080441',
        'G': '125892108938782814183935376479311/238689256300549193267736945634757',
        'C': '105015770843720745153094844772283503931970630324068583656484745/110661767888786693121283730859366694044362957308622291145639776',
        'E': '8049369522780194446044942972922873395072110842893978131230184768883930505896238755947110208992200505427100683408397/16152254076438628714638833902546784010665828338905416730606302919544096394992984292522048017951810112707605330469280',
    }
    for tag in ['A', 'G', 'C', 'E']:
        dat, L = instance(tag)
        zs = [[Fr(x) for x in row] for row in witness[tag]]
        R = product_second(dat, zs, L)
        kap = R / dat['sumf2mu']
        check_eq(str(kap), pins[tag], f'{tag} witness kappa pin')
        check(kap < 1, f'{tag} witness below full optimum')


# ------------------------------------------------------------------ block [F]
def block_F():
    pins = {
        'A': '5663121/5869832',
        'B': '1/2',
        'G': '179974/359647',
        'C': '18456208519250875/36715783641673496',
        'P': '1/2',
    }
    maxes = {}
    for tag, pin in pins.items():
        dat, L = instance(tag)
        F = []
        for a in letters:
            F.append(sum(dat['f'][(a,) + y[1:]] ** 2 / dat['mu'][(a,) + y[1:]]
                         for y in product(letters, repeat=L) if y[0] == a))
        maxes[tag] = max(F) / dat['sumf2mu']
        check_eq(str(maxes[tag]), pin, f'{tag} max w_a')
    # the witness kappa is at least max w_a
    for tag in ['A', 'G']:
        dat, L = instance(tag)
        F = []
        for a in letters:
            F.append(sum(dat['f'][(a,) + y[1:]] ** 2 / dat['mu'][(a,) + y[1:]]
                         for y in product(letters, repeat=L) if y[0] == a))
        check(proxy_kappa(tag) >= max(F) / dat['sumf2mu'], f'{tag} kappa >= max w_a')
    # L = 2 lower bound 1/4: every instance's max_a w_a is at least 1/4
    # [audit repair R-O1JW-6: the earlier check was Fr(1,4) <= Fr(1)]
    check(all(m >= Fr(1, 4) for m in maxes.values()), 'one-quarter bound')


def proxy_kappa(tag):
    witness = {
        'A': [['0', '886/887', '53/1579', '53/1579'],
              ['0', '-886/887', '-53/1579', '-53/1579']],
        'G': [['1921/1924', '-80/1433', '0', '0'],
              ['107/1979', '0', '-1365/1367', '0']],
    }[tag]
    dat, L = instance(tag)
    zs = [[Fr(x) for x in row] for row in witness]
    return product_second(dat, zs, L) / dat['sumf2mu']


# ------------------------------------------------------------------ block [G]
def block_G():
    # mutation: a wrong kernel entry breaks M K = I
    bad = (Fr(18, 20), Fr(1, 60))
    ok = all(sum((bad[0] if a == x else M(a, x)) * K(x, b) for x in letters)
             == (Fr(1) if a == b else Fr(0)) for a in letters for b in letters)
    check(not ok, 'mutated kernel rejected')
    # mutation: a wrong mu entry breaks the second-moment matrix identity
    dat, L = instance('A')
    S = INST['A'][0]
    sig, pats, idx = second_moment_matrix(dat, L)
    dir_, _ = direct_second_moment(dat, L, S)
    mu2 = dict(dat['mu'])
    key = (0, 0)
    mu2[key] = mu2[key] + Fr(1, 1000)
    dat2 = dict(dat)
    dat2['mu'] = mu2
    sig2, _, _ = second_moment_matrix(dat2, L)
    check(sig2 != dir_, 'mutated mu rejected')
    # mutation: a wrong z* entry breaks the optimal value pin
    zs = dict(dat['zstar'])
    zs[(1, 1)] = zs[(1, 1)] + Fr(1, 100)
    d = [Fr(dat['h'] * dat['p']) * dat['f'][P] for P in pats]
    num = sum(d[i] * zs[pats[i]] for i in range(len(pats))) ** 2
    den = sum(dat['mu'][pats[i]] * zs[pats[i]] ** 2 for i in range(len(pats)))
    check(num / den != dat['chi2'], 'mutated zstar rejected')
    # mutation: a wrong target below the certified value fails to certify within the cap
    dat, L = instance('G')
    F = [[dat['f'][(i, j)] for j in letters] for i in letters]
    MU = [[dat['mu'][(i, j)] for j in letters] for i in letters]
    try:
        bnb(F, MU, dat['sumf2mu'] * Fr(1, 2), 2000)
        raised = False
    except AssertionError:
        raised = True
    check(raised, 'mutated bnb target rejected')
    # mutation: a pure tensor passes the minor test, an impure one does not
    pure = {(a, b): Fr(a + 1) * Fr(b + 2) for a in letters for b in letters}
    impure = dict(pure)
    impure[(0, 0)] = impure[(0, 0)] + 1
    def pure_minors(Z):
        return all(Z[(i, j)] * Z[(i2, j2)] - Z[(i, j2)] * Z[(i2, j)] == 0
                   for i, i2 in combinations(range(q), 2)
                   for j, j2 in combinations(range(q), 2))
    check(pure_minors(pure), 'pure passes minors')
    check(not pure_minors(impure), 'impure fails minors')


# ------------------------------------------------------------------ main
def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    global CHECKS_PINNED
    if CHECKS_PINNED:
        if checks != CHECKS_PINNED:
            raise AssertionError(f'pinned check total: got {checks}, want {CHECKS_PINNED}')
    print(f'OK: {checks} checks passed')


if __name__ == '__main__':
    main()
