#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-struct-506.md (#506, milestone 2, leaf O1, E10).

Written for the independent audit; it shares no code with the packet verifier
verify_506_x10_o1_struct.py.  Standard library only; exact integers and
Fractions; no floating point in any decision.  The check total is pinned and
asserted at the end; every block failure is fatal.  Block [M] mutates copies of
the packet verifier and requires each mutation to be caught.

What it checks (the finite and algebraic content of the note, not its
analytical proofs):
  [A] the inverse-channel kernels and the raw G_2 table;
  [B] the read-law identities of all six pinned instances;
  [C] the cosine form, the exact slice update and its equality criterion;
  [D] the coordinate-subset families (Table 3.1) and the two normalizations;
  [E] the L = 2 reduction, its critical system and the exact decisions at P, B;
  [F] the rounded-ascent witnesses (strict monotonicity, 25-digit pins,
      improvement over the jointw pins);
  [G] the slice recursion at E (weights, inequality, weighted lower bound) and
      the branch-and-bound records;
  [H] the (0,2) marginal of E: its value, its ambient conversion and its
      certified upper end;
  [I] data-level semantic mutations;
  [M] mutations of the packet verifier (each must be caught).
"""

import os
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import product

CHECKS_PINNED = 769
checks = 0


def check(cond, msg):
    global checks
    if not cond:
        raise AssertionError(msg)
    checks += 1


def check_eq(got, want, msg):
    check(got == want, f"{msg}: got {got!r}, want {want!r}")


def pin(value, digits, scale, msg):
    lo = F(digits, 10 ** scale)
    check(lo <= value < lo + F(1, 10 ** scale),
          f"{msg}: {value} not pinned by {digits}e-{scale}")


def frac(text):
    """Exact parsing of a rational literal 'a/b' or 'a' (no substrings)."""
    if '/' in text:
        a, b = text.split('/')
        return F(int(a), int(b))
    return F(int(text))


# ------------------------------------------------------------------ setups
Q = 4
KER = [[F(19, 20) if a == b else F(1, 60) for b in range(Q)] for a in range(Q)]
INV = [[F(59, 56) if a == b else F(-1, 56) for b in range(Q)] for a in range(Q)]


def window_counts(word, L):
    n = len(word)
    counts = [0] * (Q ** L)
    for x in range(n):
        code = 0
        for t in range(L):
            code = code * Q + word[(x + t) % n]
        counts[code] += 1
    return counts


def channel(counts, L):
    """Apply the substitution kernel at every coordinate of a dense table."""
    cur = {i: F(c) for i, c in enumerate(counts) if c}
    for t in range(L):
        stride = Q ** (L - 1 - t)
        nxt = {}
        for code, val in cur.items():
            y = (code // stride) % Q
            base = code - y * stride
            for a in range(Q):
                if KER[a][y]:
                    key = base + a * stride
                    nxt[key] = nxt.get(key, F(0)) + val * KER[a][y]
        cur = nxt
    return cur


def decode(code, L):
    out = []
    for _ in range(L):
        out.append(code % Q)
        code //= Q
    return tuple(reversed(out))


def encode(seq):
    code = 0
    for a in seq:
        code = code * Q + a
    return code


INST = {
    'A': ((0, 0, 1), (0, 1, 1), 2),
    'B': ((0, 0, 1, 1), (0, 1, 0, 1), 2),
    'G': ((0, 0, 1, 2), (0, 1, 0, 2), 2),
    'C': ((0, 1, 1, 2, 2, 2), (0, 1, 2), 2),
    'E': ((0, 0, 1, 1, 2), (0, 1, 2), 3),
    'P': ((0, 0, 1, 1), (0, 1), 2),
}


def setup(tag):
    S, C, L = INST[tag]
    ps = [F(c, len(S)) for c in window_counts(S, L)]
    pc = [F(c, len(C)) for c in window_counts(C, L)]
    mu = channel(ps, L)
    mu_c = channel(pc, L)
    f = {y: mu[y] - mu_c.get(y, F(0)) for y in mu}
    return mu, f, L, len(S), len(C)


def varf(mu, f):
    return sum(f[y] * f[y] / mu[y] for y in mu)


def marginal(mu, f, L, keep):
    rest = [t for t in range(L) if t not in keep]
    ff, mm = {}, {}
    for a in product(range(Q), repeat=len(keep)):
        ff[a] = F(0)
        mm[a] = F(0)
        for r in product(range(Q), repeat=len(rest)):
            y = [0] * L
            for k, t in enumerate(keep):
                y[t] = a[k]
            for k, t in enumerate(rest):
                y[t] = r[k]
            code = encode(y)
            ff[a] += f.get(code, F(0))
            mm[a] += mu.get(code, F(0))
    return ff, mm


def tensor_at(zs, y, L):
    val = F(1)
    for s in range(L):
        val *= zs[s][y[s]]
    return val


def pure_ratio(mu, f, L, zs):
    num = F(0)
    sec = F(0)
    for code, m in mu.items():
        y = decode(code, L)
        pr = tensor_at(zs, y, L)
        num += f.get(code, F(0)) * pr
        sec += m * pr * pr
    return num * num / sec


def update(mu, f, L, zs, t):
    b = [F(0)] * Q
    g = [F(0)] * Q
    for code, m in mu.items():
        y = decode(code, L)
        other = F(1)
        for s in range(L):
            if s != t:
                other *= zs[s][y[s]]
        b[y[t]] += f.get(code, F(0)) * other
        g[y[t]] += m * other * other
    upd = [b[a] / g[a] if g[a] else F(0) for a in range(Q)]
    return upd, b, g


def proportional(x, y):
    for a in range(len(x)):
        for a2 in range(len(x)):
            if x[a] * y[a2] - x[a2] * y[a] != 0:
                return False
    return True


def start(seed, L):
    return [[F((7 * t + 3 * a + seed) % 11 - 5 or 1) for a in range(Q)]
            for t in range(L)]


def rnd(x, den=10 ** 18):
    return F(round(x * den), den)


def ascent(mu, f, L, zs, den=10 ** 18, steps=400):
    zs = [list(z) for z in zs]
    cur = pure_ratio(mu, f, L, zs)
    vals = [cur]
    for step in range(steps):
        t = step % L
        upd, _, _ = update(mu, f, L, zs, t)
        big = max(abs(v) for v in upd)
        if big == 0:
            break
        upd = [rnd(v / big, den) for v in upd]
        old = zs[t]
        zs[t] = upd
        new = pure_ratio(mu, f, L, zs)
        if new <= cur:
            zs[t] = old
            break
        cur = new
        vals.append(cur)
    return cur, vals, zs


def kappa(mu, f, L, zs):
    return pure_ratio(mu, f, L, zs) / varf(mu, f)


# ------------------------------------------------- interval branch and bound
def imul(A, B):
    vals = (A[0] * B[0], A[0] * B[1], A[1] * B[0], A[1] * B[1])
    return (min(vals), max(vals))


def iadd(A, B):
    return (A[0] + B[0], A[1] + B[1])


def isq(A):
    lo, hi = A
    if lo >= 0:
        return (lo * lo, hi * hi)
    if hi <= 0:
        return (hi * hi, lo * lo)
    return (F(0), max(lo * lo, hi * hi))


def box_ub(fm, mm, box):
    tot = F(0)
    for i in range(Q):
        dot = (F(0), F(0))
        for j in range(Q):
            dot = iadd(dot, imul((fm[i][j], fm[i][j]), box[j]))
        glo = F(0)
        for j in range(Q):
            glo += mm[i][j] * isq(box[j])[0]
        if glo <= 0:
            return None
        top = max(abs(dot[0]), abs(dot[1]))
        tot += top * top / glo
    return tot


def bnb(fm, mm, target, cap):
    """Certify max sum_i (fm_i.v)^2/(mm_i.v^2) <= target; None if cap hit."""
    box0 = ((F(0), F(1)),) + tuple((F(-1), F(1)) for _ in range(Q - 1))
    stack = [box0]
    seen = 0
    while stack:
        box = stack.pop()
        seen += 1
        if seen > cap:
            return None, seen
        slo = F(0)
        shi = F(0)
        for B in box:
            sq = isq(B)
            slo += sq[0]
            shi += sq[1]
        if shi < 1 or slo > 1:
            continue
        ub = box_ub(fm, mm, box)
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
    return True, seen


# ------------------------------------------------------------------ block [A]
def block_A():
    for a in range(Q):
        for b in range(Q):
            check(KER[a][b] in (F(19, 20), F(1, 60)), 'K value')
            check_eq(sum(INV[a][x] * KER[x][b] for x in range(Q)),
                     F(1) if a == b else F(0), f'M K [{a}][{b}]')
    for x in range(Q):
        for a in range(Q):
            for b in range(Q):
                direct = sum(KER[x][y] * INV[a][y] * INV[b][y] for y in range(Q))
                if a == b == x:
                    want = F(3307, 3136)
                elif a == b:
                    want = F(59, 3136)
                elif x in (a, b):
                    want = F(-57, 3136)
                else:
                    want = F(-1, 3136)
                check_eq(direct, want, f'G2({x};{a},{b})')
    # the two support sums used by the centered-weight argument
    for x in range(Q):
        for a in range(Q):
            check_eq(sum(sum(KER[x][y] * INV[a][y] * INV[b][y]
                             for y in range(Q)) for b in range(Q)),
                     F(1) if x == a else F(0), f'sum_b G2({x};{a},.)')
        check_eq(sum(sum(sum(KER[x][y] * INV[a][y] * INV[b][y]
                             for y in range(Q)) for b in range(Q))
                     for a in range(Q)), F(1), f'sum_ab G2({x})')
    check(F(3307, 3136) < F(59, 56) ** 2, 'V < alpha^2')


# ------------------------------------------------------------------ block [B]
def block_B():
    for tag in INST:
        mu, f, L, h, p = setup(tag)
        check_eq(sum(mu.values()), F(1), f'{tag} mu is a law')
        check(all(v > 0 for v in mu.values()), f'{tag} mu positive')
        check_eq(sum(f.values()), F(0), f'{tag} f sums to zero')
        for y in mu:
            check_eq(f[y] / mu[y] * mu[y], f[y], f'{tag} z* mu = f')
        vf = varf(mu, f)
        check(vf > 0, f'{tag} Varf positive')
        # the full-window optimum at z*: N(z*)^2 / Var(z*) = chi^2
        zstar = {y: f[y] / mu[y] for y in mu}
        num = sum(F(h * p) * f[y] * zstar[y] for y in mu)
        mean = sum(mu[y] * zstar[y] for y in mu)
        sec = sum(mu[y] * zstar[y] ** 2 for y in mu)
        check_eq(mean, F(0), f'{tag} mean(z*) = 0')
        check_eq(num * num / (sec - mean * mean), p * p * h * h * vf,
                 f'{tag} z* attains chi^2')
        fsum = sum(sum(f[y] ** 2 / mu[y] for y in f if decode(y, L)[0] == a)
                   for a in range(Q))
        check_eq(fsum, vf, f'{tag} sum_a F_a = Varf')


# ------------------------------------------------------------------ block [C]
def block_C():
    for tag in INST:
        mu, f, L, h, p = setup(tag)
        vf = varf(mu, f)
        zstar = {y: f[y] / mu[y] for y in mu}
        zstar_flat = [zstar[y] for y in sorted(zstar)]
        for trial in range(2):
            zs = [[F(5 * t + 7 * a + trial + 2, 3) for a in range(Q)]
                  for t in range(L)]
            for t in range(L):
                lhs = sum(mu[y] * zstar[y] * tensor_at(zs, decode(y, L), L)
                          for y in mu)
                rhs = sum(f[y] * tensor_at(zs, decode(y, L), L) for y in mu)
                check_eq(lhs, rhs, f'{tag} <z,z*>_D = <f,z> t={t}')
                sec = sum(mu[y] * tensor_at(zs, decode(y, L), L) ** 2
                          for y in mu)
                check(rhs * rhs <= sec * vf, f'{tag} Cauchy-Schwarz t={t}')
                upd, b, g = update(mu, f, L, zs, t)
                check(any(v != 0 for v in upd), f'{tag} update nonzero')
                bound = sum(b[a] * b[a] / g[a] for a in range(Q))
                old = zs[t]
                zs[t] = upd
                check_eq(pure_ratio(mu, f, L, zs), bound,
                         f'{tag} exact slice maximum t={t}')
                upd2 = update(mu, f, L, zs, t)[0]
                check_eq(upd2, upd, f'{tag} update is idempotent t={t}')
                zs[t] = old
                cur = pure_ratio(mu, f, L, zs)
                check(cur <= bound, f'{tag} slice inequality t={t}')
                check_eq(cur == bound, proportional(zs[t], upd),
                         f'{tag} equality iff optimal t={t}')
                # equality in Cauchy-Schwarz iff z is proportional to z*
                equal = (rhs * rhs == sec * vf)
                zflat = [tensor_at(zs, decode(y, L), L) for y in sorted(zstar)]
                prop = proportional(zflat, zstar_flat)
                check_eq(equal, prop, f'{tag} equality iff z ~ z* t={t}')
                # the update does not depend on z_t
                zs2 = [list(z) for z in zs]
                zs2[t] = [F(3), F(-1), F(2), F(5)]
                check_eq(update(mu, f, L, zs2, t)[0], upd,
                         f'{tag} update depends on z\' only t={t}')


# ------------------------------------------------------------------ block [D]
TABLE_ONE = {
    'A': '2565/50602', 'B': '0', 'G': '0',
    'C': '2084172632974575/9178945910418374',
    'E': '2523900419165897321850697697610770879925/712002855172722249057922542543481965697967',
    'P': '0',
}
TABLE_PAT = {
    'A': ('97527/101204', (1, 1)),
    'B': ('1/4', (0, 0)),
    'G': ('683733/1438588', (0, 2)),
    'C': ('6240032923686705/18357891820836748', (2, 2)),
    'E': ('1693830545124042846455138278962901338611286/3560014275863611245289612712717409828489835',
          (0, 1, 2)),
    'P': ('1/4', (0, 0)),
}


def block_D():
    for tag in INST:
        mu, f, L, h, p = setup(tag)
        vf = varf(mu, f)
        vals = {}
        for t in range(L):
            ft = [sum(f[y] for y in f if decode(y, L)[t] == a) for a in range(Q)]
            mt = [sum(mu[y] for y in mu if decode(y, L)[t] == a) for a in range(Q)]
            vals[t] = sum(ft[a] * ft[a] / mt[a] for a in range(Q))
        best = max(vals.values())
        tbest = max(vals, key=lambda t: vals[t])
        check_eq(best / vf, frac(TABLE_ONE[tag]), f'{tag} one-factor value')
        ft = [sum(f[y] for y in f if decode(y, L)[tbest] == a) for a in range(Q)]
        mt = [sum(mu[y] for y in mu if decode(y, L)[tbest] == a) for a in range(Q)]
        zs = [[F(1)] * Q for _ in range(L)]
        if any(ft):
            zs[tbest] = [ft[a] / mt[a] for a in range(Q)]
        check_eq(pure_ratio(mu, f, L, zs) / vf, best / vf,
                 f'{tag} one-factor attained')
        if any(ft):
            check_eq(best / sum(ft[a] * ft[a] / mt[a] for a in range(Q)),
                     F(1), f'{tag} kappa_B marginal = 1')
        else:
            check_eq(best, F(0), f'{tag} degenerate one-factor is zero')
        pats = {y: f[y] ** 2 / mu[y] for y in f}
        pmax = max(pats.values())
        check_eq(pmax / vf, frac(TABLE_PAT[tag][0]), f'{tag} pattern value')
        check_eq(decode(max(pats, key=lambda y: pats[y]), L), TABLE_PAT[tag][1],
                 f'{tag} pattern argmax')
        check(all(v <= pmax for v in pats.values()), f'{tag} pattern is the max')
        zs = [[F(1) if a == pat else F(0) for a in range(Q)]
              for t, pat in enumerate(TABLE_PAT[tag][1])]
        check_eq(pure_ratio(mu, f, L, zs) / vf, pmax / vf,
                 f'{tag} pattern attained')
        # the table values are strictly below the Sec. 3.3 witnesses
        wlo = F(WITNESS[tag], 10 ** 25)
        check(best / vf < wlo and pmax / vf < wlo,
              f'{tag} table values below the witnesses')
        # data processing: every coordinate marginal has Varf_B <= Varf
        keeps = [(t,) for t in range(L)] + ([(0, 1)] if L == 2 else [(0, 2)])
        for keep in keeps:
            ff, mm = marginal(mu, f, L, keep)
            check(sum(ff[a] ** 2 / mm[a] for a in ff) <= vf,
                  f'{tag} Varf_{keep} <= Varf')



# ------------------------------------------------------------------ block [E]
def block_E():
    for tag in ('A', 'B', 'G', 'C', 'P'):
        mu, f, L, h, p = setup(tag)
        fm = [[f.get(encode((i, j)), F(0)) for j in range(Q)] for i in range(Q)]
        mm = [[mu.get(encode((i, j)), F(0)) for j in range(Q)] for i in range(Q)]
        for trial in range(2):
            v = [F(3 * a + trial + 1, 2) for a in range(Q)]
            g = [sum(mm[i][j] * v[j] ** 2 for j in range(Q)) for i in range(Q)]
            u = [sum(fm[i][j] * v[j] for j in range(Q)) / g[i]
                 for i in range(Q)]
            phi = sum(sum(fm[i][j] * v[j] for j in range(Q)) ** 2 / g[i]
                      for i in range(Q))
            check_eq(pure_ratio(mu, f, L, [u, v]), phi,
                     f'{tag} L=2 reduction trial {trial}')
            # Phi(-v) = Phi(v): the sign restriction of the branch and bound
            gneg = [sum(mm[i][j] * v[j] ** 2 for j in range(Q)) for i in range(Q)]
            phineg = sum(sum(fm[i][j] * (-v[j]) for j in range(Q)) ** 2 / gneg[i]
                         for i in range(Q))
            check_eq(phi, phineg, f'{tag} Phi(-v) = Phi(v) trial {trial}')
            # a random v is not a critical point
            if trial == 0:
                hh = [sum(mm[i][j] * u[i] ** 2 for i in range(Q))
                      for j in range(Q)]
                check(any(sum(fm[i][j] * u[i] for i in range(Q)) != v[j] * hh[j]
                          for j in range(Q)), f'{tag} random v not critical')
        if tag in ('P', 'B'):
            u = [F(28, 29), F(-28, 29), F(0), F(0)]
            v = u
            g = [sum(mm[i][j] * v[j] ** 2 for j in range(Q)) for i in range(Q)]
            hh = [sum(mm[i][j] * u[i] ** 2 for i in range(Q)) for j in range(Q)]
            check(all(u[i] * g[i] == sum(fm[i][j] * v[j] for j in range(Q))
                      for i in range(Q)), f'{tag} fixed point row')
            check(all(v[j] * hh[j] == sum(fm[i][j] * u[i] for i in range(Q))
                      for j in range(Q)), f'{tag} fixed point column')
            cross = sum(f.get(encode((i, j)), F(0)) * u[i] * v[j]
                        for i in range(Q) for j in range(Q))
            check_eq(sum(u[i] ** 2 * g[i] for i in range(Q)), cross,
                     f'{tag} fixed point identity left')
            check_eq(sum(v[j] ** 2 * hh[j] for j in range(Q)), cross,
                     f'{tag} fixed point identity right')
            zstar = [[f.get(encode((i, j)), F(0)) / mu[encode((i, j))]
                      for j in range(Q)] for i in range(Q)]
            check(all(zstar[i][j] == u[i] * u[j]
                      for i in range(Q) for j in range(Q)),
                  f'{tag} z* = u tensor u')
            nz = sum(1 for i in range(Q) for i2 in range(i + 1, Q)
                     for j in range(Q) for j2 in range(j + 1, Q)
                     if zstar[i][j] * zstar[i2][j2]
                     - zstar[i][j2] * zstar[i2][j] != 0)
            check_eq(nz, 0, f'{tag} all 36 minors vanish')
            check_eq(pure_ratio(mu, f, L, [u, u]), varf(mu, f),
                     f'{tag} kappa = 1 attained exactly')
        else:
            zstar = [[f.get(encode((i, j)), F(0)) / mu[encode((i, j))]
                      for j in range(Q)] for i in range(Q)]
            nz = sum(1 for i in range(Q) for i2 in range(i + 1, Q)
                     for j in range(Q) for j2 in range(j + 1, Q)
                     if zstar[i][j] * zstar[i2][j2]
                     - zstar[i][j2] * zstar[i2][j] != 0)
            check(nz > 0, f'{tag} z* is impure')


# ------------------------------------------------------------------ block [F]
JOINTW_PIN = {
    'A': F(26076751037927535685115524487360, 26997339533892380338066306080441),
    'G': F(125892108938782814183935376479311, 238689256300549193267736945634757),
    'C': F(105015770843720745153094844772283503931970630324068583656484745,
           110661767888786693121283730859366694044362957308622291145639776),
    'E': F(8049369522780194446044942972922873395072110842893978131230184768883930505896238755947110208992200505427100683408397,
           16152254076438628714638833902546784010665828338905416730606302919544096394992984292522048017951810112707605330469280),
}
WITNESS = {
    'A': 9659008567435505409724076,
    'B': 10 ** 25,
    'G': 5274309825183425167397552,
    'C': 9489796959450965094405548,
    'E': 4983434193330018614027864,
    'P': 10 ** 25,
}


def block_F():
    for tag in INST:
        mu, f, L, h, p = setup(tag)
        vf = varf(mu, f)
        best = (F(-1), None, None)
        for seed in range(6):
            val, vals, zs = ascent(mu, f, L, start(seed, L))
            check(all(vals[i + 1] > vals[i] for i in range(len(vals) - 1)),
                  f'{tag} ascent strictly monotone seed {seed}')
            if val > best[0]:
                best = (val, seed, zs)
        kap = best[0] / vf
        pin(kap, WITNESS[tag], 25, f'{tag} witness kappa')
        if tag in JOINTW_PIN:
            check(kap > JOINTW_PIN[tag], f'{tag} improves the jointw pin')
        else:
            check_eq(kap, F(1), f'{tag} witness attains one')
        # the rounded terminal is not a fixed point for the impure instances
        if tag in ('A', 'G', 'C'):
            zs = best[2]
            residual = any(not proportional(update(mu, f, L, zs, t)[0], zs[t])
                           for t in range(L))
            check(residual, f'{tag} terminal is not a fixed point')


# ------------------------------------------------------------------ block [G]
WEIGHT_PIN = (4984350091948926140203662, 94693358992326437415159,
              4917523591226561746701979, 3432957832185675679197)


def slice_data(tag, a):
    mu, f, L, h, p = setup(tag)
    ff, mm = {}, {}
    for yp in product(range(Q), repeat=L - 1):
        y = (a,) + yp
        ff[yp] = f.get(encode(y), F(0))
        mm[yp] = mu[encode(y)]
    return ff, mm


def kappa_abstract(fd, md, L, zs):
    num = F(0)
    sec = F(0)
    for key in fd:
        y = key
        pr = F(1)
        for s in range(L):
            pr *= zs[s][y[s]]
        num += fd[key] * pr
        sec += md[key] * pr * pr
    s2 = sum(fd[key] ** 2 / md[key] for key in fd)
    return num * num / (sec * s2)


def update_abstract(fd, md, L, zs, t):
    b = [F(0)] * Q
    g = [F(0)] * Q
    for key in fd:
        y = key
        other = F(1)
        for s in range(L):
            if s != t:
                other *= zs[s][y[s]]
        b[y[t]] += fd[key] * other
        g[y[t]] += md[key] * other * other
    return [b[a] / g[a] if g[a] else F(0) for a in range(Q)]


def ascent_abstract(fd, md, L, zs, den=10 ** 18, steps=200):
    zs = [list(z) for z in zs]
    cur = kappa_abstract(fd, md, L, zs)
    for step in range(steps):
        t = step % L
        upd = update_abstract(fd, md, L, zs, t)
        big = max(abs(v) for v in upd)
        if big == 0:
            break
        upd = [rnd(v / big, den) for v in upd]
        old = zs[t]
        zs[t] = upd
        new = kappa_abstract(fd, md, L, zs)
        if new <= cur:
            zs[t] = old
            break
        cur = new
    return cur


def block_G():
    mu, f, L, h, p = setup('E')
    vf = varf(mu, f)
    weights = []
    slices = []
    for a in range(Q):
        fd, md = slice_data('E', a)
        fa = sum(fd[key] ** 2 / md[key] for key in fd)
        weights.append(fa / vf)
        slices.append((fd, md))
    for a in range(Q):
        pin(weights[a], WEIGHT_PIN[a], 25, f'E w_{a}')
    check_eq(sum(weights), F(1), 'E weights sum to one')
    # the recursion inequality with independent cos_a
    for trial in range(2):
        zs = [[F(5 * t + 7 * a + trial + 2, 3) for a in range(Q)]
              for t in range(L)]
        acc = F(0)
        for a in range(Q):
            fd, md = slices[a]
            num = F(0)
            sec = F(0)
            norm = sum(fd[key] ** 2 / md[key] for key in fd)
            for key in fd:
                y = key
                zp = F(1)
                for s in range(L - 1):
                    zp *= zs[s][y[s]]
                num += fd[key] * zp
                sec += md[key] * zp * zp
            acc += weights[a] * num * num / (sec * norm)
        check(pure_ratio(mu, f, L, zs) / vf <= acc,
              f'E recursion inequality {trial}')
    # weighted slice lower bound with our own slice witnesses
    starts = [
        [[F(1)] * Q for _ in range(L - 1)],
        [[F(a + 1) for a in range(Q)] for _ in range(L - 1)],
        [[F(2), F(-1), F(3), F(5)], [F(-2), F(3), F(1), F(7)]],
        [[F((3 * a) % 5 - 2) for a in range(Q)] for _ in range(L - 1)],
    ]
    best = [F(0)] * Q
    for a in range(Q):
        fd, md = slices[a]
        for st in starts:
            for den in (10 ** 18, 10 ** 20):
                val = ascent_abstract(fd, md, L - 1, st, den)
                if val > best[a]:
                    best[a] = val
    lower = sum(weights[a] * best[a] for a in range(Q))
    check(lower >= F(993, 1000), 'E weighted slice lower bound')
    # branch and bound: the cap obstruction at slice 0, target 999/1000
    fd, md = slices[0]
    fm = [[fd[(i, j)] for j in range(Q)] for i in range(Q)]
    mm = [[md[(i, j)] for j in range(Q)] for i in range(Q)]
    s2 = sum(fd[key] ** 2 / md[key] for key in fd)
    certified, seen = bnb(fm, mm, s2 * F(999, 1000), 2000)
    check(certified is None and seen == 2001, 'E slice cap obstruction')
    # ... and the same target is certified with a larger cap (a record)
    certified, seen = bnb(fm, mm, s2 * F(999, 1000), 200000)
    check(certified is True and seen == 154617, 'E slice certified with 200k cap')
    # L = 2 caps: A <= 99/100 and G <= 3/5 with our own branch and bound
    for tag, target, boxes in (('A', F(99, 100), 16407), ('G', F(3, 5), 10743)):
        mu2, f2, L2, _, _ = setup(tag)
        vf2 = varf(mu2, f2)
        fm = [[f2.get(encode((i, j)), F(0)) for j in range(Q)]
              for i in range(Q)]
        mm = [[mu2.get(encode((i, j)), F(0)) for j in range(Q)]
              for i in range(Q)]
        certified, seen = bnb(fm, mm, vf2 * target, 100000)
        check(certified is True and seen == boxes, f'{tag} cap {target} boxes')


# ------------------------------------------------------------------ block [H]
def block_H():
    mu, f, L, h, p = setup('E')
    vf = varf(mu, f)
    ff, mm = marginal(mu, f, L, (0, 2))
    check_eq(sum(ff.values()), F(0), 'pair f sums to zero')
    check_eq(sum(mm.values()), F(1), 'pair mu is a law')
    s2 = sum(ff[a] ** 2 / mm[a] for a in ff)
    val = F(0)
    for st in ([[F(1)] * Q, [F(1)] * Q],
               [[F(1), F(2), F(3), F(4)]] * 2,
               [[F(2), F(-1), F(3), F(5)], [F(-2), F(3), F(1), F(7)]]):
        for den in (10 ** 18, 10 ** 20):
            val = max(val, ascent_abstract(ff, mm, 2, st, den))
    kap_pair = val
    pin(kap_pair, 5074818563273244962096736, 25, 'pair (0,2) marginal kappa')
    # the same witness read in the ambient normalization
    ambient = val * s2 / vf
    check(ambient < F(4983434193330018614027864, 10 ** 25),
          'pair witness does not beat the full-space witness in ambient kappa')
    pin(ambient, 3449834516678167632919915, 25, 'pair ambient kappa')
    check_eq(s2 / vf, F(484015732803649553222799442105354357907770,
                        712002855172722249057922542543481965697967),
             'pair Varf ratio')
    # certified upper end 19/20 for the marginal problem
    fm = [[ff[(i, j)] for j in range(Q)] for i in range(Q)]
    md = [[mm[(i, j)] for j in range(Q)] for i in range(Q)]
    certified, seen = bnb(fm, md, s2 * F(19, 20), 20000)
    check(certified is True and seen == 1535, 'pair bnb 19/20')
    # a target below the true pair value cannot be certified
    certified, seen = bnb(fm, md, s2 * F(1, 2), 2000)
    check(certified is None, 'pair bnb rejects target 1/2')


# ------------------------------------------------------------------ block [I]
def block_I():
    mu, f, L, h, p = setup('A')
    vf = varf(mu, f)
    # 1. a mutated kernel entry breaks M K = I
    bad = F(18, 20)
    ok = all(sum((bad if a == x else INV[a][x]) * KER[x][b] for x in range(Q))
             == (F(1) if a == b else F(0)) for a in range(Q) for b in range(Q))
    check(not ok, 'mutated K rejected')
    # 2. a mutated inverse entry breaks M K = I
    bad_inv = [row[:] for row in INV]
    bad_inv[0][1] = F(1, 56)
    ok = all(sum(bad_inv[a][x] * KER[x][b] for x in range(Q))
             == (F(1) if a == b else F(0)) for a in range(Q) for b in range(Q))
    check(not ok, 'mutated M rejected')
    # 3. a mutated mu entry changes the slice update
    zs = start(0, L)
    upd, b, g = update(mu, f, L, zs, 0)
    mu2 = dict(mu)
    mu2[encode((0, 0))] += F(1, 1000)
    upd2, b2, g2 = update(mu2, f, L, zs, 0)
    check(upd != upd2 or b != b2 or g != g2, 'mutated mu rejected')
    # 4. a mutated z* entry breaks the optimal value
    zstar = {y: f[y] / mu[y] for y in mu}
    zstar[encode((1, 1))] += F(1, 100)
    num = sum(F(h * p) * f[y] * zstar[y] for y in mu)
    den = sum(mu[y] * zstar[y] ** 2 for y in mu)
    check(num * num / den != p * p * h * h * vf, 'mutated z* rejected')
    # 5. the wrong constant p h^2 is rejected
    check(p * h * h * vf != p * p * h * h * vf, 'wrong constant rejected')
    # 6. z* = f/mu^2 is not optimal
    zbad = {y: f[y] / mu[y] ** 2 for y in mu}
    num = sum(F(h * p) * f[y] * zbad[y] for y in mu)
    den = sum(mu[y] * zbad[y] ** 2 for y in mu)
    check(num * num / den != p * p * h * h * vf, 'f/mu^2 rejected')
    # 7. the slice Varf without the mu_t factor is not the ambient Varf
    fa = {}
    va = {}
    mtot = {}
    for a in range(Q):
        fd = {yp: f[encode((a,) + yp)] for yp in product(range(Q), repeat=L - 1)}
        md = {yp: mu[encode((a,) + yp)] for yp in product(range(Q), repeat=L - 1)}
        mtot[a] = sum(md.values())
        fa[a] = sum(fd[k] ** 2 / md[k] for k in fd)
        va[a] = sum(fd[k] ** 2 / (md[k] / mtot[a]) for k in fd)
        check_eq(va[a], mtot[a] * fa[a], f'slice Varf factor a={a}')
    check_eq(sum(fa.values()), vf, 'sum_a F_a = Varf')
    check(any(mtot[a] != 1 and va[a] != vf for a in range(Q)),
          'normalized slice Varf is not the ambient Varf')
    check(sum(va.values()) != vf, 'unnormalized slice Varf sum rejected')
    # 8. the slice equality is false for a non-optimal z_t
    upd, b, g = update(mu, f, L, zs, 0)
    bound = sum(b[a] * b[a] / g[a] for a in range(Q))
    check(pure_ratio(mu, f, L, zs) < bound, 'arbitrary slice is not optimal')
    # 9. N^2/Var = p^2 h^2 kappa fails for a product z with nonzero mean
    z = [list(s) for s in zs]
    z[0] = [F(1) for a in range(Q)]
    num = sum(f[y] * tensor_at(z, decode(y, L), L) for y in mu)
    mean = sum(mu[y] * tensor_at(z, decode(y, L), L) for y in mu)
    sec = sum(mu[y] * tensor_at(z, decode(y, L), L) ** 2 for y in mu)
    check(mean != 0, 'nonzero mean')
    ratio = num * num / (sec - mean * mean)
    check(ratio != p * p * h * h * pure_ratio(mu, f, L, z) / vf,
          'N^2/Var = p^2 h^2 kappa rejected')
    # 10. G_2(a;a,a) = alpha^2 is rejected
    g2aa = sum(KER[0][y] * INV[0][y] * INV[0][y] for y in range(Q))
    check(g2aa != F(59, 56) ** 2, 'alpha^2 rejected')
    # 11. rank 1 iff all minors vanish fails on the zero tensor
    zero = [[F(0)] * Q for _ in range(Q)]
    minors_zero = all(zero[i][j] * zero[i2][j2] - zero[i][j2] * zero[i2][j]
                      == 0 for i in range(Q) for i2 in range(i + 1, Q)
                      for j in range(Q) for j2 in range(j + 1, Q))
    check(minors_zero, 'zero tensor has all minors zero')
    # 12. a one-entry mutation of a pure tensor fails the minor test
    impure = [[F(a + 1) * F(b + 2) for b in range(Q)] for a in range(Q)]
    impure[0][0] += 1
    ok = all(impure[i][j] * impure[i2][j2] - impure[i][j2] * impure[i2][j]
             == 0 for i in range(Q) for i2 in range(i + 1, Q)
             for j in range(Q) for j2 in range(j + 1, Q))
    check(not ok, 'one-entry mutation fails minors')
    # 13. a one-entry mutation of a witness loses its pin
    val, vals, zs2 = ascent(mu, f, L, start(0, L))
    zs2[0][0] += F(1, 10 ** 6)
    kap2 = pure_ratio(mu, f, L, zs2) / vf
    lo = F(WITNESS['A'], 10 ** 25)
    check(not (lo <= kap2 < lo + F(1, 10 ** 25)), 'mutated witness loses its pin')
    # 14. the marginal pair value, read as an ambient lower bound, is rejected
    muE, fE, LE, _, _ = setup('E')
    vfE = varf(muE, fE)
    ff, mm = marginal(muE, fE, LE, (0, 2))
    s2E = sum(ff[a] ** 2 / mm[a] for a in ff)
    check(s2E < vfE, 'pair Varf is below the ambient Varf')
    check(F(5074818563273244962096736, 10 ** 25) * s2E / vfE
          < F(4983434193330018614027864, 10 ** 25),
          'marginal pair value is not an ambient value')


# ------------------------------------------------------------------ block [M]
PACKET = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                      'verify_506_x10_o1_struct.py')

MUTATIONS = [
    ('CHECKS_PINNED = 473', 'CHECKS_PINNED = 474'),
    ('check_pin(kap, witness[tag][0], 25, f\'{tag} witness kappa\')',
     'check_pin(kap, witness[tag][0] + 1, 25, f\'{tag} witness kappa\')'),
    ('check_eq(seen, 1535, \'pair (0,2) bnb boxes\')',
     'check_eq(seen, 1536, \'pair (0,2) bnb boxes\')'),
    ('seen = bnb(Fm, MUm, S2 * Fr(19, 20), 20000)',
     'seen = bnb(Fm, MUm, S2 * Fr(1, 2), 20000)'),
    ('check(lower >= Fr(993, 1000), \'E weighted slice lower bound\')',
     'check(lower >= Fr(994, 1000), \'E weighted slice lower bound\')'),
    ('Fr(3307, 3136) if (a == b == x) else', 'Fr(3308, 3136) if (a == b == x) else'),
    ('check_eq(dat[\'chi2\'], Fr(dat[\'p\'] ** 2 * dat[\'h\'] ** 2) * dat[\'sumf2mu\'],',
     'check_eq(dat[\'chi2\'], Fr(dat[\'p\'] * dat[\'h\'] ** 2) * dat[\'sumf2mu\'],'),
    ('check_eq(cur == rhs, proportional(zs[t], zt),',
     'check_eq(cur == rhs, True,'),
    ('check_eq(str(best), one_factor[tag], f\'{tag} one-factor maximum\')',
     'check_eq(str(best), one_factor[tag] + \'/2\', f\'{tag} one-factor maximum\')'),
    ('check_eq(nz, 0, f\'{tag} z* pure (all minors vanish)\')',
     'check_eq(nz, 1, f\'{tag} z* pure (all minors vanish)\')'),
    ('check(kap > Fr(witness[tag][1]), f\'{tag} improves the jointw pin\')',
     'check(kap >= Fr(1), f\'{tag} improves the jointw pin\')'),
    ('check_pin(weights[0], 4984350091948926140203662, 25, \'E w_0\')',
     'check_pin(weights[0], 4984350091948926140203663, 25, \'E w_0\')'),
    ("check(val / dat['sumf2mu'] < Fr(4983434193330018614027864, 10 ** 25),",
     "check(val / dat['sumf2mu'] > Fr(4983434193330018614027864, 10 ** 25),"),
    ('check(not ok, \'mutated kernel rejected\')',
     'check(ok, \'mutated kernel rejected\')'),
    ('    block_A()\n', ''),
]


def block_M():
    with open(PACKET) as fh:
        source = fh.read()
    for old, new in MUTATIONS:
        check_eq(source.count(old), 1, f'mutation target unique: {old[:40]!r}')
        mutated = source.replace(old, new)
        with tempfile.NamedTemporaryFile('w', suffix='.py', delete=False) as out:
            out.write(mutated)
            path = out.name
        try:
            res = subprocess.run([sys.executable, path], capture_output=True,
                                 text=True, timeout=600)
        finally:
            os.unlink(path)
        check(res.returncode != 0, f'mutation caught: {old[:40]!r}')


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
    block_M()
    if CHECKS_PINNED:
        if checks != CHECKS_PINNED:
            raise AssertionError(f'pinned check total: got {checks}, want {CHECKS_PINNED}')
    print(f'OK: {checks} checks passed')


if __name__ == '__main__':
    main()
