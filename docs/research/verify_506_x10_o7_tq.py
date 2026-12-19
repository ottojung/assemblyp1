#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-tq-506.md (#506, M2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; every check is fatal.  Own code, no code
shared with any other 506 verifier.  Prints an exact check count and OK.

Blocks
  [A] the two-run pair at L = 4, n = 1, w = A^L: the exact read law, the
      exact scalar Z laws under both truths, the monotone coupling, the
      exact E|Z-Z'| and E[Psi_Z(|Z-Z'|)], the smoothing inequality at every
      atom, the two-endpoint marginal inequality for every interval, and
      the repaired one-coordinate conclusion (every interval carrying
      >= 7/8 under g carries > 1/8 under S).  Also the n = 2 and n = 3
      values E[Psi] > 3/8.
  [B] the exact counterexample to the marginal inference: K = 20 centred
      coordinates with a (7/8,1/8) box witness, a marginal J with
      mu_S(J) = 7/8 > 1/8, and E[Psi] = 1/8 < 3/8.
  [C] exhaustive search over every (6.1)-box at the pair, L = 4,
      n = 1 and n = 2: the inert upper side, the exact number of boxes
      with Pr_g >= 7/8, the maximum Pr_S among them, and the absence of a
      witness.
  [D] mutations: each semantic mutation of a checked quantity must make
      its check fail.
"""

from fractions import Fraction as Fr
from itertools import product
from collections import defaultdict
from math import comb

CHECKS = 0


class CheckFailure(AssertionError):
    pass


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckFailure("FAIL: " + msg)


def killed(fn, msg):
    """A mutation is killed iff its check fails."""
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except CheckFailure:
        return
    raise CheckFailure("SURVIVOR: " + msg)


# ---------------------------------------------------------------- basics
def windows(word, L):
    m = len(word)
    return sorted({"".join(word[(i + t) % m] for t in range(L)) for i in range(m)})


def read_law(word, L):
    """Exact read law: uniform start over the circular word, 1/20 subst."""
    m = len(word)
    law = defaultdict(Fr)
    for Y in map("".join, product("ACGT", repeat=L)):
        p = Fr(0)
        for v in range(m):
            q = Fr(1)
            for i in range(L):
                q *= Fr(19, 20) if Y[i] == word[(v + i) % m] else Fr(1, 60)
            p += q
        law[Y] += p / m
    return dict(law)


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def hamming(Y, w):
    return sum(a != b for a, b in zip(Y, w))


def Fval(L, K, Y, w, base=59):
    k = hamming(Y, w)
    if k <= K:
        return Fr(0)
    return Fr(base, 56) ** L * (Fr(-1, base)) ** k


def Zval(L, K, Y, w, base=59):
    k = hamming(Y, w)
    if k <= K:
        return Fr(0)
    j = k - K - 1
    return Fr((-1) ** j, base ** j)


def psi_closed(law, delta):
    """sup_t Pr[Z in [t, t+delta]] for a finite exact law."""
    vals = sorted(law)
    best = Fr(0)
    for v in vals:
        for t in (v - delta, v):
            m = sum(p for z, p in law.items() if t <= z <= t + delta)
            if m > best:
                best = m
    return best


def psi_half_open(law, delta):
    """The wrong (half-open) convention, used only as a mutation."""
    vals = sorted(law)
    best = Fr(0)
    for v in vals:
        for t in (v - delta, v):
            m = sum(p for z, p in law.items() if t < z <= t + delta)
            if m > best:
                best = m
    return best


def monotone(p, q):
    """Monotone coupling of two exact 1-D laws (dict value -> mass)."""
    A, B = sorted(p), sorted(q)
    res = defaultdict(Fr)
    ia = ib = 0
    ra, rb = p[A[0]], q[B[0]]
    while ia < len(A) and ib < len(B):
        m = min(ra, rb)
        res[(A[ia], B[ib])] += m
        ra -= m
        rb -= m
        if ra == 0:
            ia += 1
            if ia < len(A):
                ra = p[A[ia]]
        if rb == 0:
            ib += 1
            if ib < len(B):
                rb = q[B[ib]]
    return dict(res)


def independent(p, q):
    return {(a, b): pa * pb for a, pa in p.items() for b, pb in q.items()}


def cdf(law, t):
    return sum((p for v, p in law.items() if v <= t), Fr(0))


def nfold_scalar(law, n):
    d = {Fr(0): Fr(1)}
    for _ in range(n):
        nd = defaultdict(Fr)
        for a, pa in d.items():
            for b, pb in law.items():
                nd[a + b] += pa * pb
        d = nd
    return dict(d)


def marginal(law, coord):
    d = defaultdict(Fr)
    for key, p in law.items():
        d[key[coord]] += p
    return dict(d)


def box_mass(law, allowed):
    return sum((p for key, p in law.items()
                if all(key[c] in allowed[c] for c in range(len(allowed)))), Fr(0))


# ---------------------------------------------------------------- [A]
def pair_scalar_laws(L=4):
    K = L // 25
    S, g = two_run(L)
    Tg = windows(g, L)
    w = Tg[0]  # A^L
    lawg, lawS = read_law(g, L), read_law(S, L)
    zg, zs = defaultdict(Fr), defaultdict(Fr)
    for Y, p in lawg.items():
        zg[Zval(L, K, Y, w)] += p
    for Y, p in lawS.items():
        zs[Zval(L, K, Y, w)] += p
    return dict(zg), dict(zs)


def e_psi(zg, zs, coupling=None, psif=psi_closed):
    cpl = coupling(zg, zs) if coupling else monotone(zg, zs)
    return sum(p * psif(zg, abs(a - b)) for (a, b), p in cpl.items())


def block_A():
    L = 4
    zg, zs = pair_scalar_laws(L)
    check(sum(zg.values()) == 1 and sum(zs.values()) == 1, "[A] Z laws normalised")
    cpl = monotone(zg, zs)
    check(all(sum(p for (a, b), p in cpl.items() if a == v) == zg[v]
              for v in zg), "[A] coupling g marginal")
    check(all(sum(p for (a, b), p in cpl.items() if b == v) == zs[v]
              for v in zs), "[A] coupling S marginal")
    e_abs = sum(p * abs(a - b) for (a, b), p in cpl.items())
    check(e_abs == Fr(6932161271, 92420550000), "[A] E|Z-Z'| pin")
    # the monotone coupling is optimal for the |.| cost: E|Z-Z'| = int |F-G|
    vals = sorted(set(zg) | set(zs))
    e_int = sum((abs(cdf(zg, a) - cdf(zs, a)) * (b - a)
                 for a, b in zip(vals, vals[1:])), Fr(0))
    check(e_int == e_abs, "[A] monotone coupling optimal for |.|")
    pmax = max(zg.values())
    check(pmax == Fr(768569, 1440000), "[A] pmax pin")
    check(psi_closed(zg, Fr(0)) == pmax, "[A] Psi(0) = pmax")
    check(pmax > Fr(3, 8),
          "[A] every coupling has E[Psi] >= Psi(0) > 3/8 at L=4, n=1")
    E = e_psi(zg, zs)
    check(E == Fr(1944124937837, 3456000000000), "[A] monotone E[Psi] pin")
    check(E > Fr(3, 8), "[A] monotone E[Psi] > 3/8 at L=4, n=1")
    gap = max(abs(cdf(zg, t) - cdf(zs, t)) for t in sorted(set(zg) | set(zs)))
    check(gap == Fr(931, 12500), "[A] sup CDF gap pin")
    check(gap <= E, "[A] smoothing inequality")
    vals = sorted(set(zg) | set(zs))
    ext = [vals[0] - 1] + vals + [vals[-1] + 1]
    n_int = 0
    n_complete = 0
    min_muS = Fr(10)
    for a in ext:
        for b in ext:
            if b < a:
                continue
            n_int += 1
            mg = sum(p for v, p in zg.items() if a <= v <= b)
            ms = sum(p for v, p in zs.items() if a <= v <= b)
            check(abs(mg - ms) <= 2 * E, "[A] two-endpoint marginal inequality")
            if mg >= Fr(7, 8):
                n_complete += 1
                check(ms > Fr(1, 8), "[A] repaired one-coordinate conclusion")
                if ms < min_muS:
                    min_muS = ms
    check(n_int == (len(ext) * (len(ext) + 1)) // 2, "[A] interval count")
    check(n_complete == 8, "[A] count of intervals with mu_g >= 7/8")
    check(min_muS == Fr(2252471, 2400000), "[A] min mu_S pin")
    witnesses = [(a, b) for a in ext for b in ext if a <= b
                 and sum(p for v, p in zg.items() if a <= v <= b) >= Fr(7, 8)
                 and sum(p for v, p in zs.items() if a <= v <= b) <= Fr(1, 8)]
    check(witnesses == [], "[A] no 1-D witness at L=4, n=1")
    # n-fold values: all above 3/8 at L = 4
    for n, pin in ((2, Fr(971101150945441993343819,
                         2239488000000000000000000)),
                   (3, Fr(54367600071328151834529491914900981,
                         143327232000000000000000000000000000))):
        a, b = nfold_scalar(zg, n), nfold_scalar(zs, n)
        En = e_psi(a, b)
        check(En == pin, f"[A] monotone E[Psi] pin n={n}")
        check(En > Fr(3, 8), f"[A] monotone E[Psi] > 3/8 at L=4, n={n}")


# ---------------------------------------------------------------- [B]
# A centred box refuting Theorem Q for general laws: K = 20 coordinates,
# X has mean 0 with 7/8 mass on 1..10 and 1/8 at -77/2; under g every
# coordinate is X, under S coordinate w is X + w.  The box [-10,10]^20 is
# centred at the g-mean of every coordinate, carries 7/8 under g and 0
# under S; at coordinate 0 the marginals are identical and Psi(0) = 1/8.
TOY_X = {i: Fr(7, 80) for i in range(1, 11)}
TOY_X[Fr(-77, 2)] = Fr(1, 8)
TOY_K = 20


def toy_meanshifts():
    g = {tuple([v] * TOY_K): p for v, p in TOY_X.items()}
    S = {}
    for v, p in TOY_X.items():
        key = tuple(v + w for w in range(TOY_K))
        S[key] = S.get(key, Fr(0)) + p
    return g, S


def block_B():
    check(sum(TOY_X.values()) == 1, "[B] toy law normalised")
    check(sum(v * p for v, p in TOY_X.items()) == 0, "[B] toy mean is the box centre")
    g, S = toy_meanshifts()
    check(sum(g.values()) == 1 and sum(S.values()) == 1, "[B] toy joint laws normalised")
    allowed = [tuple(range(-10, 11)) for _ in range(TOY_K)]
    prg = box_mass(g, allowed)
    prs = box_mass(S, allowed)
    check(prg == Fr(7, 8), "[B] box mass under g")
    check(prs == Fr(0), "[B] box mass under S")
    check(prs <= Fr(1, 8), "[B] box is a (7/8,1/8) witness")
    J = tuple(range(-10, 11))
    mu_g = sum(p for v, p in marginal(g, 0).items() if v in J)
    mu_S = sum(p for v, p in marginal(S, 0).items() if v in J)
    check(mu_g == Fr(7, 8), "[B] marginal mass under g")
    check(mu_g == mu_S, "[B] coordinate 0 has identical marginals")
    check(mu_S > Fr(1, 8), "[B] the displayed marginal step mu_S <= 1/8 is FALSE")
    E = psi_closed(TOY_X, Fr(0))
    check(E == Fr(1, 8), "[B] E[Psi] pin at coordinate 0 (identity coupling)")
    check(E < Fr(3, 8), "[B] E[Psi] < 3/8")
    check(abs(mu_g - mu_S) <= 2 * E, "[B] two-endpoint inequality still holds")
    check(prg >= Fr(7, 8) and prs <= Fr(1, 8), "[B] conclusion false for general laws")


# ---------------------------------------------------------------- [C]
def joint_law(law, L, K, Tg):
    d = defaultdict(Fr)
    for Y, p in law.items():
        d[tuple(Fval(L, K, Y, w) for w in Tg)] += p
    return dict(d)


def nfold(J, n):
    d = {tuple(Fr(0) for _ in range(len(next(iter(J))))): Fr(1)}
    for _ in range(n):
        nd = defaultdict(Fr)
        for a, pa in d.items():
            for b, pb in J.items():
                nd[tuple(x + y for x, y in zip(a, b))] += pa * pb
        d = dict(nd)
    return d


def box_search(L, n, threshold=Fr(7, 8), center=True):
    """Exhaustive search over all boxes with Pr_g >= threshold.

    Pr_g only decreases as more coordinates are intersected, so pruning
    branches whose partial Pr_g is below the threshold is exact.  No
    pruning on Pr_S is possible (a partial Pr_S is an upper bound for the
    final one).  Returns (support, boxes, max Pr_S, min Pr_S).
    """
    K = L // 25
    S, g = two_run(L)
    Tg = windows(g, L)
    Jg = nfold(joint_law(read_law(g, L), L, K, Tg), n)
    JS = nfold(joint_law(read_law(S, L), L, K, Tg), n)
    keys = sorted(set(Jg) | set(JS))
    idx = {k: i for i, k in enumerate(keys)}
    N = len(keys)
    den = 1
    for v in list(Jg.values()) + list(JS.values()):
        from math import gcd
        den = den * v.denominator // gcd(den, v.denominator)
    wg = [0] * N
    ws = [0] * N
    for k, v in Jg.items():
        wg[idx[k]] = int(v * den)
    for k, v in JS.items():
        ws[idx[k]] = int(v * den)
    # (6.1) centres the box at the clean window probability p_g(w) = D_w(g)/|g|,
    # not at phi_g(w) = E_g[F_w] (E_g[T_w] = p_g(w), not E_g[F_w] = p_g(w)).
    pgv = [Fr(sum(1 for i in range(len(g))
                  if "".join(g[(i + t) % len(g)] for t in range(L)) == w), len(g))
           for w in Tg]
    vals = [sorted({keys[i][c] for i in range(N)}) for c in range(len(Tg))]
    cand = []
    for c in range(len(Tg)):
        vs = vals[c]
        seen = []
        for lo in [None] + vs:
            for hi in [None] + vs:
                if lo is not None and hi is not None and lo > hi:
                    continue
                if center:
                    if lo is not None and lo > pgv[c]:
                        continue
                    if hi is not None and hi < pgv[c]:
                        continue
                inc = tuple(j for j, v in enumerate(vs)
                            if (lo is None or v >= lo) and (hi is None or v <= hi))
                if inc not in seen:
                    seen.append(inc)
        cand.append(seen)
    masks = [[0] * len(cand[c]) for c in range(len(Tg))]
    for c in range(len(Tg)):
        for ci, inc in enumerate(cand[c]):
            allowed = {vals[c][j] for j in inc}
            m = 0
            for i in range(N):
                if keys[i][c] in allowed:
                    m |= 1 << i
            masks[c][ci] = m
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def wsum(mask, which):
        W = wg if which == 0 else ws
        t = 0
        mm = mask
        while mm:
            bit = mm & -mm
            t += W[bit.bit_length() - 1]
            mm ^= bit
        return t

    full = (1 << N) - 1
    boxes = 0
    best_ps = Fr(-1)
    worst_ps = Fr(2)
    sel = []

    def dfs(c, mask):
        nonlocal boxes, best_ps, worst_ps
        if c == len(Tg):
            boxes += 1
            ps = Fr(wsum(mask, 1), den)
            if ps > best_ps:
                best_ps = ps
            if ps < worst_ps:
                worst_ps = ps
            return
        for ci in range(len(cand[c])):
            nm = mask & masks[c][ci]
            if nm == 0:
                continue
            if wsum(nm, 0) < threshold * den:
                continue

            sel.append(ci)
            dfs(c + 1, nm)
            sel.pop()

    dfs(0, full)
    return N, boxes, best_ps, worst_ps


def block_C():
    L = 4
    K = L // 25
    S, g = two_run(L)
    eta = Fr(59, 56) ** L * Fr(1, 59 ** (K + 1))
    check(eta < Fr(1, len(g)), "[C] inert upper box side: eta_L < 1/m")
    N1, b1, m1, l1 = box_search(L, 1)
    check(N1 == 81, "[C] support pin n=1")
    check(b1 == 2, "[C] boxes with Pr_g >= 7/8 pin n=1")
    check(m1 == 1, "[C] max Pr_S among them is 1 pin n=1")
    check(l1 == Fr(4390259, 5400000), "[C] min Pr_S pin n=1")
    check(l1 > Fr(1, 8), "[C] min Pr_S above 1/8: no witness n=1")
    N2, b2, m2, l2 = box_search(L, 2)
    check(N2 == 2965, "[C] support pin n=2")
    check(b2 == 5, "[C] boxes with Pr_g >= 7/8 pin n=2")
    check(m2 == 1, "[C] max Pr_S among them is 1 pin n=2")
    check(l2 == Fr(12697791279209, 14580000000000), "[C] min Pr_S pin n=2")
    check(l2 > Fr(1, 8), "[C] min Pr_S above 1/8: no witness n=2")


# ---------------------------------------------------------------- [D]
def block_D():
    zg, zs = pair_scalar_laws(4)
    E = e_psi(zg, zs)
    # M1: base 58 instead of 59 in F/Z
    L, K = 4, 0
    S, g = two_run(L)
    w = windows(g, L)[0]
    zg58 = defaultdict(Fr)
    for Y, p in read_law(g, L).items():
        zg58[Zval(L, K, Y, w, base=58)] += p
    E58 = e_psi(dict(zg58), zs)
    killed(lambda: check(E58 == Fr(1944124937837, 3456000000000), "[D] M1"),
           "[D] M1 base 58 must change the E[Psi] pin")
    # M2: half-open window convention breaks the smoothing inequality
    Ehalf = e_psi(zg, zs, psif=psi_half_open)
    gap = max(abs(cdf(zg, t) - cdf(zs, t)) for t in sorted(set(zg) | set(zs)))
    killed(lambda: check(gap <= Ehalf, "[D] M2"),
           "[D] M2 half-open convention must break the smoothing inequality")
    # M3: a different coupling changes the pin
    Eind = e_psi(zg, zs, coupling=independent)
    killed(lambda: check(Eind == E, "[D] M3"),
           "[D] M3 independent coupling must change E[Psi]")
    # M4: the toy marginal bound claimed by the broken step
    mu_S = sum(p for v, p in TOY_X.items() if -10 <= v <= 10)
    killed(lambda: check(mu_S <= Fr(1, 8), "[D] M4"),
           "[D] M4 toy marginal bound must fail")
    # M5: the box threshold pin at L=4, n=1 (1/2 gives 15 boxes)
    N, boxes_half, _, _ = box_search(4, 1, threshold=Fr(1, 2))
    killed(lambda: check(boxes_half == 2, "[D] M5"),
           "[D] M5 threshold 1/2 must change the box count")
    # M6: shifting only 9 coordinates changes the box mass under S
    g, S = toy_meanshifts()
    allowed9 = [tuple(range(-10, 11)) for _ in range(9)]
    prs9 = box_mass({k[:9]: p for k, p in S.items()}, allowed9)
    killed(lambda: check(prs9 == Fr(0), "[D] M6"),
           "[D] M6 fewer shifted coordinates must change the S mass")
    # M7: a non-centred interval family finds boxes that are not (6.1) boxes
    N, boxes_uncentred, _, _ = box_search(4, 1, center=False)
    killed(lambda: check(boxes_uncentred == 2, "[D] M7"),
           "[D] M7 uncentred family must differ from the (6.1) family")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
