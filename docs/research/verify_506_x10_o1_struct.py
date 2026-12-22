#!/usr/bin/env python3
"""Exact finite check for docs/research/x10-o1-struct-506.md (#506, milestone 2, leaf O1, E10).

Standard library only; exact integers and Fractions; no floating point in any
decision.  The check total is pinned below and asserted at the end; every block
failure is fatal; block [I] reruns semantic mutations.

Checks the computed instances of the note, not its analytical proofs:
  [A] the inverse-channel kernels;
  [B] the exact read-law setup identities of every pinned instance;
  [C] the cosine form and the exact slice update (inequality, exact maximum,
      equality iff the slice is optimal);
  [D] the exactly solvable coordinate-subset families (one nontrivial factor,
      single pattern);
  [E] the L = 2 reduction to P^3, its critical system, and the exact decision
      kappa_best = 1 for the pure instances;
  [F] exact rational witnesses by rounded slice ascent (pinned 25-digit
      prefixes, monotone at every accepted step, improving the jointw pins);
  [G] the exact slice recursion: weights, inequality, weighted slice bound and
      the branch-and-bound cap obstruction;
  [H] the pair-marginal family at L = 3 with a certified upper end;
  [I] semantic mutations.
"""

from fractions import Fraction as Fr
from itertools import product, combinations

CHECKS_PINNED = 473
checks = 0


def check(cond, msg):
    global checks
    if not cond:
        raise AssertionError(msg)
    checks += 1


def check_eq(got, want, msg):
    check(got == want, f"{msg}: got {got!r}, want {want!r}")


def check_pin(value, digits, scale, msg):
    """Pin the leading `scale` decimal digits of a nonnegative rational."""
    lo = Fr(digits, 10 ** scale)
    check(lo <= value < lo + Fr(1, 10 ** scale),
          f"{msg}: {value} not pinned by {digits}e-{scale}")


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
    """Apply the 4x4 matrix `mat` at coordinate `t` of a function on [4]^L."""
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


# ------------------------------------------------------------ generic helpers
def pure_ratio(dat, zs, L):
    """R(z) = <f,z>^2 / (z^T diag(mu) z) for the pure tensor z = tensor zs."""
    num = Fr(0)
    sec = Fr(0)
    for y in product(letters, repeat=L):
        pr = tensor_at(zs, y, L)
        sq = pr * pr
        num += dat['f'][y] * pr
        sec += dat['mu'][y] * sq
    return num * num / sec


def tensor_at(zs, y, L):
    pr = Fr(1)
    for s in range(L):
        pr *= zs[s][y[s]]
    return pr


def update_slice(dat, zs, t, L):
    """The exact maximizer z_t of R over the t-th factor with the rest fixed."""
    b = {a: Fr(0) for a in letters}
    g = {a: Fr(0) for a in letters}
    for y in product(letters, repeat=L):
        zp = Fr(1)
        for s in range(L):
            if s != t:
                zp *= zs[s][y[s]]
        b[y[t]] += dat['f'][y] * zp
        g[y[t]] += dat['mu'][y] * zp * zp
    return {a: (b[a] / g[a] if g[a] != 0 else Fr(0)) for a in letters}, b, g


def proportional(x, y):
    keys = list(x)
    for a in keys:
        for a2 in keys:
            if x[a] * y[a2] - x[a2] * y[a] != 0:
                return False
    return True


def marginal(dat, L, keep):
    """The `keep`-coordinate marginal problem (f_B, mu_B)."""
    rest = [t for t in range(L) if t not in keep]
    F = {}
    MU = {}
    for a in product(letters, repeat=len(keep)):
        F[a] = Fr(0)
        MU[a] = Fr(0)
        for r in product(letters, repeat=len(rest)):
            y = [None] * L
            for k, t in enumerate(keep):
                y[t] = a[k]
            for k, t in enumerate(rest):
                y[t] = r[k]
            y = tuple(y)
            F[a] += dat['f'][y]
            MU[a] += dat['mu'][y]
    return F, MU


def rnd(x, D=10 ** 18):
    return Fr(round(x * D), D)


def ascent(dat, zs, L, D=10 ** 18, steps=400):
    """Rounded exact slice ascent; every accepted step strictly increases R."""
    zs = [dict(z) for z in zs]
    cur = pure_ratio(dat, zs, L)
    vals = [cur]
    for step in range(steps):
        t = step % L
        zt, _, _ = update_slice(dat, zs, t, L)
        m = max(abs(v) for v in zt.values())
        if m == 0:
            break
        zt = {a: rnd(v / m, D) for a, v in zt.items()}
        old = zs[t]
        zs[t] = zt
        new = pure_ratio(dat, zs, L)
        if new <= cur:
            zs[t] = old
            break
        cur = new
        vals.append(cur)
    return cur, vals, zs


def start(seed, L):
    return [{a: Fr((7 * t + 3 * a + seed) % 11 - 5 or 1) for a in letters}
            for t in range(L)]


def ascent_problem(F, MU, L, v0, D=10 ** 18, steps=300):
    """Rounded exact ascent for an abstract problem (F, MU) on [4]^L."""
    pats = list(product(letters, repeat=L))
    zs = [dict(v) for v in v0]

    def ratio(zs):
        num = Fr(0)
        sec = Fr(0)
        for y in pats:
            pr = Fr(1)
            sq = Fr(1)
            for s in range(L):
                pr *= zs[s][y[s]]
                sq *= zs[s][y[s]] ** 2
            num += F[y] * pr
            sec += MU[y] * sq
        return num * num / sec

    def upd(zs, t):
        b = {a: Fr(0) for a in letters}
        g = {a: Fr(0) for a in letters}
        for y in pats:
            zp = Fr(1)
            for s in range(L):
                if s != t:
                    zp *= zs[s][y[s]]
            b[y[t]] += F[y] * zp
            g[y[t]] += MU[y] * zp * zp
        return {a: (b[a] / g[a] if g[a] else Fr(0)) for a in letters}

    cur = ratio(zs)
    for step in range(steps):
        t = step % L
        zt = upd(zs, t)
        m = max(abs(v) for v in zt.values())
        if m == 0:
            break
        zt = {a: rnd(v / m, D) for a, v in zt.items()}
        old = zs[t]
        zs[t] = zt
        new = ratio(zs)
        if new <= cur:
            zs[t] = old
            break
        cur = new
    return cur


# ------------------------------------- certified interval branch and bound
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


# ------------------------------------------------------------------ block [A]
def block_A():
    for a in letters:
        for b in letters:
            check(K(a, b) in (Fr(19, 20), Fr(1, 60)), 'K value')
    for a in letters:
        for b in letters:
            check_eq(sum(M(a, x) * K(x, b) for x in letters),
                     Fr(1) if a == b else Fr(0), f'MK[{a}][{b}]')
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
def block_B():
    for tag in INST:
        dat, L = instance(tag)
        mu, f = dat['mu'], dat['f']
        check_eq(sum(mu.values()), Fr(1), f'{tag} mu is a law')
        check(all(v > 0 for v in mu.values()), f'{tag} mu positive')
        check_eq(sum(f.values()), Fr(0), f'{tag} f sums to zero')
        for y in mu:
            check_eq(dat['zstar'][y] * mu[y], f[y], f'{tag} z* mu = f')
        check(dat['sumf2mu'] > 0, f'{tag} Varf positive')
        check_eq(dat['chi2'], Fr(dat['p'] ** 2 * dat['h'] ** 2) * dat['sumf2mu'],
                 f'{tag} chi2 form')
        Fsum = sum(sum(f[y] ** 2 / mu[y] for y in product(letters, repeat=L)
                       if y[0] == a) for a in letters)
        check_eq(Fsum, dat['sumf2mu'], f'{tag} sum_a F_a = Varf')


# ------------------------------------------------------------------ block [C]
def block_C():
    for tag in ['A', 'G', 'E']:
        dat, L = instance(tag)
        Varf = dat['sumf2mu']
        for trial in range(2):
            zs = [{a: Fr((5 * t + 7 * a + trial + 2), 3) for a in letters}
                  for t in range(L)]
            for t in range(L):
                num = Fr(0)
                sec = Fr(0)
                for y in product(letters, repeat=L):
                    pr = Fr(1)
                    sq = Fr(1)
                    for s in range(L):
                        pr *= zs[s][y[s]]
                        sq *= zs[s][y[s]] ** 2
                    num += dat['f'][y] * pr
                    sec += dat['mu'][y] * sq
                # the cosine form: kappa = <f,z>^2/((z^T D z) Varf) = cos_D^2,
                # with <z,z*>_D = <f,z> computed independently.
                check_eq(num, sum(dat['mu'][y] * dat['zstar'][y] * tensor_at(zs, y, L)
                                  for y in product(letters, repeat=L)),
                         f'{tag} cosine numerator t={t}')
                zt, b, g = update_slice(dat, zs, t, L)
                check(any(v != 0 for v in zt.values()), f'{tag} update nonzero')
                rhs = sum(b[a] * b[a] / g[a] for a in letters)
                old = zs[t]
                zs[t] = zt
                check_eq(pure_ratio(dat, zs, L), rhs, f'{tag} slice maximum t={t}')
                zs[t] = old
                cur = pure_ratio(dat, zs, L)
                check(cur <= rhs, f'{tag} slice inequality t={t}')
                check_eq(cur == rhs, proportional(zs[t], zt),
                         f'{tag} equality iff optimal t={t}')


# ------------------------------------------------------------------ block [D]
def block_D():
    one_factor = {
        'A': '2565/50602', 'B': '0', 'G': '0',
        'C': '2084172632974575/9178945910418374',
        'E': '2523900419165897321850697697610770879925/712002855172722249057922542543481965697967',
        'P': '0',
    }
    pattern = {
        'A': ('97527/101204', (1, 1)),
        'B': ('1/4', (0, 0)),
        'G': ('683733/1438588', (0, 2)),
        'C': ('6240032923686705/18357891820836748', (2, 2)),
        'E': ('1693830545124042846455138278962901338611286/3560014275863611245289612712717409828489835', (0, 1, 2)),
        'P': ('1/4', (0, 0)),
    }
    for tag in INST:
        dat, L = instance(tag)
        vals = {}
        for t in range(L):
            ft = {a: sum(dat['f'][y] for y in dat['f'] if y[t] == a) for a in letters}
            mt = {a: sum(dat['mu'][y] for y in dat['mu'] if y[t] == a) for a in letters}
            vals[t] = sum(ft[a] * ft[a] / mt[a] for a in letters) / dat['sumf2mu']
        best = max(vals.values())
        check_eq(str(best), one_factor[tag], f'{tag} one-factor maximum')
        tbest = max(vals, key=lambda t: vals[t])
        ft = {a: sum(dat['f'][y] for y in dat['f'] if y[tbest] == a) for a in letters}
        mt = {a: sum(dat['mu'][y] for y in dat['mu'] if y[tbest] == a) for a in letters}
        zs = [{a: Fr(1) for a in letters} for _ in range(L)]
        if all(ft[a] == 0 for a in letters):
            zs[tbest] = {a: Fr(1) for a in letters}
        else:
            zs[tbest] = {a: ft[a] / mt[a] for a in letters}
        check_eq(pure_ratio(dat, zs, L) / dat['sumf2mu'], best,
                 f'{tag} one-factor attained')
        pats = {y: dat['f'][y] ** 2 / dat['mu'][y] / dat['sumf2mu'] for y in dat['f']}
        pmax = max(pats.values())
        check_eq(str(pmax), pattern[tag][0], f'{tag} pattern maximum')
        check_eq(max(pats, key=lambda y: pats[y]), pattern[tag][1],
                 f'{tag} pattern argmax')
        check(all(v <= pmax for v in pats.values()), f'{tag} pattern bound')
        zs = [{a: Fr(1) if a == pat else Fr(0) for a in letters}
              for t, pat in enumerate(pattern[tag][1])]
        check_eq(pure_ratio(dat, zs, L) / dat['sumf2mu'], pmax,
                 f'{tag} pattern attained')


# ------------------------------------------------------------------ block [E]
def block_E():
    # L = 2: the exact reduction to Phi(v) = max_u R(u tensor v) on P^3.
    for tag in ['A', 'B', 'G', 'C', 'P']:
        dat, L = instance(tag)
        Fm = [[dat['f'][(i, j)] for j in letters] for i in letters]
        MUm = [[dat['mu'][(i, j)] for j in letters] for i in letters]
        for trial in range(2):
            v = {a: Fr((3 * a + trial + 1), 2) for a in letters}
            g = [sum(MUm[i][j] * v[j] ** 2 for j in letters) for i in letters]
            u = {i: sum(Fm[i][j] * v[j] for j in letters) / g[i] for i in letters}
            phi = sum(sum(Fm[i][j] * v[j] for j in letters) ** 2 / g[i]
                      for i in letters)
            check_eq(pure_ratio(dat, [u, v], L), phi, f'{tag} Phi exact trial {trial}')
    # P and B: the exact fixed point and the exact decision kappa_best = 1.
    # (For A, G, C, E the fixed point is not rational; the rounded ascent
    # witness is not a fixed point, so no exact fixed-point identity is
    # asserted there -- see the note, Sec. 3.3.)
    for tag in ['P', 'B']:
        dat, L = instance(tag)
        Fm = [[dat['f'][(i, j)] for j in letters] for i in letters]
        MUm = [[dat['mu'][(i, j)] for j in letters] for i in letters]
        u = [Fr(28, 29), Fr(-28, 29), Fr(0), Fr(0)]
        v = u
        g = [sum(MUm[i][j] * v[j] ** 2 for j in letters) for i in letters]
        h = [sum(MUm[i][j] * u[i] ** 2 for i in letters) for j in letters]
        check(all(u[i] * g[i] == sum(Fm[i][j] * v[j] for j in letters)
                  for i in letters), f'{tag} exact fixed point row')
        check(all(v[j] * h[j] == sum(Fm[i][j] * u[i] for i in letters)
                  for j in letters), f'{tag} exact fixed point column')
        val, vals, zs = ascent(dat, start(0, L), L)
        check_eq(val, dat['sumf2mu'], f'{tag} ascent attains kappa = 1')
        rows = [[dat['zstar'][(i, j)] for j in letters] for i in letters]
        nz = sum(1 for i, i2 in combinations(range(q), 2)
                 for j, j2 in combinations(range(q), 2)
                 if rows[i][j] * rows[i2][j2] - rows[i][j2] * rows[i2][j] != 0)
        check_eq(nz, 0, f'{tag} z* pure (all minors vanish)')


# ------------------------------------------------------------------ block [F]
def block_F():
    witness = {
        'A': (9659008567435505409724076,
              '26076751037927535685115524487360/26997339533892380338066306080441'),
        'B': (10 ** 25, None),
        'G': (5274309825183425167397552,
              '125892108938782814183935376479311/238689256300549193267736945634757'),
        'C': (9489796959450965094405548,
              '105015770843720745153094844772283503931970630324068583656484745/110661767888786693121283730859366694044362957308622291145639776'),
        'E': (4983434193330018614027864,
              '8049369522780194446044942972922873395072110842893978131230184768883930505896238755947110208992200505427100683408397/16152254076438628714638833902546784010665828338905416730606302919544096394992984292522048017951810112707605330469280'),
        'P': (10 ** 25, None),
    }
    for tag in INST:
        dat, L = instance(tag)
        best = None
        for seed in range(6):
            val, vals, zs = ascent(dat, start(seed, L), L)
            check(all(vals[i + 1] > vals[i] for i in range(len(vals) - 1)),
                  f'{tag} ascent strictly monotone seed {seed}')
            if best is None or val > best[0]:
                best = (val, seed)
        kap = best[0] / dat['sumf2mu']
        check_pin(kap, witness[tag][0], 25, f'{tag} witness kappa')
        if witness[tag][1] is not None:
            check(kap > Fr(witness[tag][1]), f'{tag} improves the jointw pin')
        else:
            check_eq(kap, Fr(1), f'{tag} witness attains one')


# ------------------------------------------------------------------ block [G]
def block_G():
    dat, L = instance('E')
    Varf = dat['sumf2mu']
    weights = {}
    slices = {}
    for a in letters:
        F = {}
        MU = {}
        Fa = Fr(0)
        for yp in product(letters, repeat=L - 1):
            y = (a,) + yp
            F[yp] = dat['f'][y]
            MU[yp] = dat['mu'][y]
            Fa += dat['f'][y] ** 2 / dat['mu'][y]
        weights[a] = Fa / Varf
        slices[a] = (F, MU)
    check_pin(weights[0], 4984350091948926140203662, 25, 'E w_0')
    check_pin(weights[1], 94693358992326437415159, 25, 'E w_1')
    check_pin(weights[2], 4917523591226561746701979, 25, 'E w_2')
    check_pin(weights[3], 3432957832185675679197, 25, 'E w_3')
    check_eq(sum(weights.values()), Fr(1), 'E weights sum to one')
    # the recursion inequality on an explicit z, with independent cos_a.
    for trial in range(2):
        zs = [{a: Fr((5 * t + 7 * a + trial + 2), 3) for a in letters}
              for t in range(L)]
        acc = Fr(0)
        for a in letters:
            F, MU = slices[a]
            num = Fr(0)
            sec = Fr(0)
            for yp in product(letters, repeat=L - 1):
                zp = Fr(1)
                for s in range(L - 1):
                    zp *= zs[s][yp[s]]
                num += F[yp] * zp
                sec += MU[yp] * zp * zp
            normF = sum(F[yp] ** 2 / MU[yp] for yp in F)
            acc += weights[a] * num * num / (sec * normF)
        check(pure_ratio(dat, zs, L) / Varf <= acc, f'E recursion inequality {trial}')
    # the weighted slice lower bound (not an upper end): slice witnesses.
    starts = [{x: Fr(1) for x in letters},
              {x: Fr(x + 1) for x in letters},
              {x: Fr((3 * x) % 5 - 2) for x in letters}]
    lower = Fr(0)
    for a in letters:
        F, MU = slices[a]
        S2 = sum(F[y] ** 2 / MU[y] for y in F)
        val = max(ascent_problem(F, MU, L - 1, [s] * (L - 1), D=10 ** 20)
                  for s in starts)
        lower += weights[a] * val / S2
    check(lower >= Fr(993, 1000), 'E weighted slice lower bound')
    # the branch-and-bound cap obstruction at an L = 3 slice.
    F, MU = slices[0]
    Fm = [[F[(i, j)] for j in letters] for i in letters]
    MUm = [[MU[(i, j)] for j in letters] for i in letters]
    S2 = sum(F[y] ** 2 / MU[y] for y in F)
    raised = False
    try:
        bnb(Fm, MUm, S2 * Fr(999, 1000), 2000)
    except AssertionError:
        raised = True
    check(raised, 'E slice bnb cap obstruction')


# ------------------------------------------------------------------ block [H]
def block_H():
    dat, L = instance('E')
    F, MU = marginal(dat, L, (0, 2))
    check_eq(sum(F.values()), Fr(0), 'pair f marginal sums to zero')
    check_eq(sum(MU.values()), Fr(1), 'pair mu marginal is a law')
    S2 = sum(F[y] ** 2 / MU[y] for y in F)
    Fm = [[F[(i, j)] for j in letters] for i in letters]
    MUm = [[MU[(i, j)] for j in letters] for i in letters]
    v0 = [{x: Fr(1) for x in letters}] * 2
    val = ascent_problem(F, MU, 2, v0)
    check_pin(val / S2, 5074818563273244962096736, 25, 'pair (0,2) witness kappa')
    check(val / dat['sumf2mu'] < Fr(4983434193330018614027864, 10 ** 25),
          'pair witness does not beat the full ascent in ambient kappa')
    seen = bnb(Fm, MUm, S2 * Fr(19, 20), 20000)
    check_eq(seen, 1535, 'pair (0,2) bnb boxes')
    check(S2 * Fr(19, 20) < S2, 'pair target below the trivial bound')


# ------------------------------------------------------------------ block [I]
def block_I():
    # mutation: a wrong kernel entry breaks M K = I
    bad = (Fr(18, 20), Fr(1, 60))
    ok = all(sum((bad[0] if a == x else M(a, x)) * K(x, b) for x in letters)
             == (Fr(1) if a == b else Fr(0)) for a in letters for b in letters)
    check(not ok, 'mutated kernel rejected')
    # mutation: a wrong mu entry breaks the slice update
    dat, L = instance('A')
    mu2 = dict(dat['mu'])
    mu2[(0, 0)] = mu2[(0, 0)] + Fr(1, 1000)
    dat2 = dict(dat)
    dat2['mu'] = mu2
    zs = [{a: Fr((5 * t + 7 * a + 2), 3) for a in letters} for t in range(L)]
    zt, b, g = update_slice(dat, zs, 0, L)
    zt2, b2, g2 = update_slice(dat2, zs, 0, L)
    check(zt != zt2 or b != b2 or g != g2, 'mutated mu rejected')
    # mutation: a mutated z* entry breaks the full-window optimal value
    pats = list(product(letters, repeat=L))
    zstar = dict(dat['zstar'])
    zstar[(1, 1)] = zstar[(1, 1)] + Fr(1, 100)
    d = [Fr(dat['h'] * dat['p']) * dat['f'][P] for P in pats]
    num = sum(d[i] * zstar[pats[i]] for i in range(len(pats))) ** 2
    den = sum(dat['mu'][pats[i]] * zstar[pats[i]] ** 2 for i in range(len(pats)))
    check(num / den != dat['chi2'], 'mutated zstar rejected')
    # mutation: a target below the certified pair value fails within the cap
    dat, L = instance('E')
    F, MU = marginal(dat, L, (0, 2))
    Fm = [[F[(i, j)] for j in letters] for i in letters]
    MUm = [[MU[(i, j)] for j in letters] for i in letters]
    S2 = sum(F[y] ** 2 / MU[y] for y in F)
    raised = False
    try:
        bnb(Fm, MUm, S2 * Fr(1, 2), 2000)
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
    # mutation: a wrong update denominator gives a strictly worse slice
    dat, L = instance('A')
    zs = start(0, L)
    zt, b, g = update_slice(dat, zs, 0, L)
    check(b[0] != 0, 'mutated update is nontrivial')
    zbad = {a: b[a] / (g[a] + (1 if a == 0 else 0)) for a in letters}
    old = zs[0]
    zs[0] = zbad
    rbad = pure_ratio(dat, zs, L)
    zs[0] = zt
    ropt = pure_ratio(dat, zs, L)
    check(rbad < ropt, 'mutated update rejected')
    check(not proportional(zbad, zt), 'mutated update is not proportional')


# ------------------------------------------------------------------ main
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
    global CHECKS_PINNED
    if CHECKS_PINNED:
        if checks != CHECKS_PINNED:
            raise AssertionError(f'pinned check total: got {checks}, want {CHECKS_PINNED}')
    print(f'OK: {checks} checks passed')


if __name__ == '__main__':
    main()
