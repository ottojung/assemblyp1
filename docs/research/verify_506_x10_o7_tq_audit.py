#!/usr/bin/env python3
"""Independent exact verifier for the o7tq audit of docs/research/x10-o7-tq-506.md
(#506, milestone 2, leaf O7, exactly epsilon = 1/20).

Written from scratch for this audit; no code is shared with
verify_506_x10_o7_tq.py or any other 506 verifier.  Standard library only;
integers and Fractions only; no randomness; no floating point in any
decision; every check is fatal.  Prints an exact check count and OK.

Blocks
  [A] the two-run pair at L = 4: exact read laws, exact scalar Z laws, the
      monotone coupling, the pinned E|Z-Z'| (equal to the CDF integral, so
      optimal for the |.| cost), Psi(0) = pmax > 3/8 (hence E[Psi] > 3/8 for
      every coupling), the pinned monotone E[Psi] at n = 1, 2, 3, the pinned
      supremum CDF gap, the exact two-endpoint inequality
      |mu_g - mu_S| <= 2 E[Psi] for every interval, the exact
      F(a^-)-display, the count and minimum of intervals with mu_g >= 7/8,
      and the absence of a one-interval witness.
  [B] the exact centred K = 20 counterexample to the general marginal
      inference: box masses 7/8 and 0, mu_S(J) = 7/8, E[Psi] = 1/8 < 3/8,
      and every threshold above 1/8 refuted.
  [C] the actual (6.1) box family at L = 4, n = 1, 2: six distinct window
      coordinates, p_g(w) > eta_L for every window (inert upper side), joint
      support sizes, exhaustive box counts with Pr_g >= 7/8, the minimum
      Pr_S among them, and no witness.
  [D] diagnosis of the packet verifier's [C] family: its coordinate list
      contains the whole genome as a seventh, duplicate coordinate, and its
      intervals are centred at phi_g instead of p_g; the pinned counts
      9 and 389 are reproduced for that family and shown to contain
      intervals that are not (6.1) boxes.
  [E] the marginal facts: a marginal dominates the joint; Proposition 3.1's
      two bounds at L = 4; the repaired one-coordinate form; and the
      literal reading of Proposition 3.2 refuted by the [B] toy.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd

COUNT = 0


def ck(cond, label):
    global COUNT
    COUNT += 1
    if not cond:
        raise SystemExit("FAILED: " + label)


# ------------------------------------------------------------------ basics
def pair(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def windows(word, L):
    m = len(word)
    return sorted({tuple(word[(i + t) % m] for t in range(L)) for i in range(m)})


def read_law(word, L):
    """Uniform start on the circular word, iid substitution with
    P(match) = 19/20 and P(each mismatch) = 1/60."""
    m = len(word)
    law = defaultdict(Q)
    for start in range(m):
        for read in product("ACGT", repeat=L):
            p = Q(1, m)
            for i, ch in enumerate(read):
                p *= Q(19, 20) if ch == word[(start + i) % m] else Q(1, 60)
            law[read] += p
    return dict(law)


def mismatch(read, w):
    return sum(a != b for a, b in zip(read, w))


def eta(L, K):
    return Q(59, 56) ** L * Q(1, 59 ** (K + 1))


def z_atom(L, K, read, w):
    k = mismatch(read, w)
    if k <= K:
        return Q(0)
    j = k - K - 1
    return Q((-1) ** j, 59 ** j)


def f_atom(L, K, read, w):
    k = mismatch(read, w)
    if k <= K:
        return Q(0)
    return Q(59, 56) ** L * Q(-1, 59) ** k


def scalar_law(readlaw, L, K, w, atom=z_atom):
    d = defaultdict(Q)
    for read, p in readlaw.items():
        d[atom(L, K, read, w)] += p
    return dict(d)


def convolve(law, n):
    out = {Q(0): Q(1)}
    for _ in range(n):
        nxt = defaultdict(Q)
        for a, pa in out.items():
            for b, pb in law.items():
                nxt[a + b] += pa * pb
        out = dict(nxt)
    return out


def monotone(p, q):
    """Monotone (quantile) coupling of two exact one-dimensional laws."""
    pa, qa = sorted(p), sorted(q)
    res = defaultdict(Q)
    ia = ib = 0
    ra, rb = p[pa[0]], q[qa[0]]
    while ia < len(pa) and ib < len(qa):
        m = min(ra, rb)
        res[(pa[ia], qa[ib])] += m
        ra -= m
        rb -= m
        if ra == 0:
            ia += 1
            if ia < len(pa):
                ra = p[pa[ia]]
        if rb == 0:
            ib += 1
            if ib < len(qa):
                rb = q[qa[ib]]
    return dict(res)


def cdf(law, t):
    return sum((p for v, p in law.items() if v <= t), Q(0))


def cdf_left(law, t):
    return sum((p for v, p in law.items() if v < t), Q(0))


def interval_mass(law, a, b):
    return sum(p for v, p in law.items() if a <= v <= b)


def window_mass(law, delta):
    """sup_t Pr[Z in [t, t+delta]] exactly for a finite law."""
    atoms = sorted(law)
    best = Q(0)
    for a in atoms:
        for t in (a - delta, a):
            m = sum(p for v, p in law.items() if t <= v <= t + delta)
            if m > best:
                best = m
    return best


def e_psi(law_g, coupling):
    return sum(p * window_mass(law_g, abs(a - b))
               for (a, b), p in coupling.items())


# ------------------------------------------------------------------ [A]
def block_A():
    L = 4
    K = L // 25
    S, g = pair(L)
    w = windows(g, L)[0]
    ck(w == tuple("AAAA"), "[A] first sorted window is A^L")
    lawg, lawS = read_law(g, L), read_law(S, L)
    ck(sum(lawg.values()) == 1 and sum(lawS.values()) == 1,
       "[A] read laws normalised")
    ck(len(windows(g, L)) == 6, "[A] six distinct width-4 windows of g")
    # the F/Z identity per read and window
    ck(all(f_atom(L, K, Y, w) == eta(L, K) * (-1) ** (K + 1) * z_atom(L, K, Y, w)
           for Y in lawg), "[A] F = eta (-1)^(K+1) Z per read")
    zg = scalar_law(lawg, L, K, w)
    zs = scalar_law(lawS, L, K, w)
    ck(sum(zg.values()) == 1 and sum(zs.values()) == 1, "[A] Z laws normalised")
    cpl = monotone(zg, zs)
    ck(all(sum(p for (a, b), p in cpl.items() if a == v) == zg[v] for v in zg),
       "[A] coupling g marginal")
    ck(all(sum(p for (a, b), p in cpl.items() if b == v) == zs[v] for v in zs),
       "[A] coupling S marginal")
    e_abs = sum(p * abs(a - b) for (a, b), p in cpl.items())
    ck(e_abs == Q(6932161271, 92420550000), "[A] E|Z-Z'| pin")
    vals = sorted(set(zg) | set(zs))
    e_int = sum((abs(cdf(zg, a) - cdf(zs, a)) * (b - a)
                 for a, b in zip(vals, vals[1:])), Q(0))
    ck(e_int == e_abs, "[A] monotone coupling optimal for the |.| cost")
    pmax = max(zg.values())
    ck(pmax == Q(768569, 1440000), "[A] max atom pin")
    ck(window_mass(zg, Q(0)) == pmax, "[A] Psi(0) = max atom")
    ck(pmax > Q(3, 8), "[A] Psi(0) > 3/8")
    deltas = {abs(a - b) for a in zg for b in zs}
    ck(all(window_mass(zg, d) >= pmax for d in deltas),
       "[A] Psi(delta) >= Psi(0): every coupling has E[Psi] >= 3/8-bound")
    E = e_psi(zg, cpl)
    ck(E == Q(1944124937837, 3456000000000), "[A] monotone E[Psi] pin n=1")
    ck(E > Q(3, 8), "[A] monotone E[Psi] > 3/8")
    gap = max(abs(cdf(zg, t) - cdf(zs, t)) for t in vals)
    ck(gap == Q(931, 12500), "[A] sup CDF gap pin")
    ck(gap <= E, "[A] smoothing inequality at the instance")
    atoms = sorted(set(zg) | set(zs))
    n_complete = 0
    min_muS = Q(10)
    events = set()
    for i, a in enumerate(atoms):
        for b in atoms[i:]:
            mg, ms = interval_mass(zg, a, b), interval_mass(zs, a, b)
            ck(abs(mg - ms) <= 2 * E, "[A] |mu_g-mu_S| <= 2 E for every interval")
            ck(abs(mg - ms) <= (abs(cdf_left(zg, a) - cdf_left(zs, a))
                                + abs(cdf(zg, b) - cdf(zs, b))),
               "[A] exact two-endpoint display with F(a^-)")
            if mg >= Q(7, 8):
                n_complete += 1
                events.add(tuple(v for v in atoms if a <= v <= b))
                ck(ms > Q(1, 8), "[A] mu_g >= 7/8 forces mu_S > 1/8")
                if ms < min_muS:
                    min_muS = ms
    ck(n_complete == 3, "[A] three distinct intervals with mu_g >= 7/8")
    ck(len(events) == 3, "[A] the three are distinct events")
    ext = [atoms[0] - 1] + atoms + [atoms[-1] + 1]
    ck(sum(1 for i, a in enumerate(ext) for b in ext[i:]
           if interval_mass(zg, a, b) >= Q(7, 8)) == 8,
       "[A] eight endpoint pairs in the packet's extended convention")
    ck(min_muS == Q(2252471, 2400000), "[A] min mu_S pin")
    ck(not any(interval_mass(zg, a, b) >= Q(7, 8)
               and interval_mass(zs, a, b) <= Q(1, 8)
               for i, a in enumerate(atoms) for b in atoms[i:]),
       "[A] no one-interval witness")
    for n, pin in ((2, Q(971101150945441993343819,
                        2239488000000000000000000)),
                   (3, Q(54367600071328151834529491914900981,
                        143327232000000000000000000000000000))):
        ag, ass = convolve(zg, n), convolve(zs, n)
        En = e_psi(ag, monotone(ag, ass))
        ck(En == pin, "[A] monotone E[Psi] pin n=%d" % n)
        ck(En > Q(3, 8), "[A] monotone E[Psi] > 3/8 at n=%d" % n)
        ck(En < Q(1, 2), "[A] monotone E[Psi] < 1/2 at n=%d" % n)


# ------------------------------------------------------------------ [B]
def toy_X():
    X = {Q(i): Q(7, 80) for i in range(1, 11)}
    X[Q(-77, 2)] = Q(1, 8)
    return X


def toy_laws(K):
    X = toy_X()
    g = {tuple([v] * K): p for v, p in X.items()}
    S = defaultdict(Q)
    for v, p in X.items():
        S[tuple(v + w for w in range(K))] += p
    return g, dict(S)


def marginal(law, c):
    d = defaultdict(Q)
    for key, p in law.items():
        d[key[c]] += p
    return dict(d)


def box_mass(law, allowed):
    return sum((p for key, p in law.items()
                if all(key[c] in allowed[c] for c in range(len(allowed)))), Q(0))


def block_B():
    K = 20
    X = toy_X()
    ck(sum(X.values()) == 1, "[B] toy law normalised")
    ck(sum(v * p for v, p in X.items()) == 0, "[B] toy mean is 0 (box centre)")
    ck(len(X) == 11, "[B] toy law has 11 atoms")
    g, S = toy_laws(K)
    ck(sum(g.values()) == 1 and sum(S.values()) == 1, "[B] toy joints normalised")
    mg = marginal(g, 0)
    mS = marginal(S, 0)
    ck(mg == X and mS == X, "[B] coordinate 0 marginals are both X")
    allowed = [tuple(range(-10, 11)) for _ in range(K)]
    ck(box_mass(g, allowed) == Q(7, 8), "[B] box mass under g is 7/8")
    ck(box_mass(S, allowed) == Q(0), "[B] box mass under S is 0")
    J = tuple(range(-10, 11))
    mu_g = sum(p for v, p in mg.items() if v in J)
    mu_S = sum(p for v, p in mS.items() if v in J)
    ck(mu_g == Q(7, 8), "[B] marginal under g at coordinate 0")
    ck(mu_S == Q(7, 8), "[B] marginal under S at coordinate 0")
    ck(mu_S > Q(1, 8), "[B] the displayed step mu_S(J) <= 1/8 is FALSE")
    ck(mu_S >= box_mass(S, allowed), "[B] the marginal dominates the joint")
    E = window_mass(mg, Q(0))
    ck(E == Q(1, 8), "[B] E[Psi] pin (identity coupling)")
    ck(all(window_mass(mg, d) >= E for d in {abs(a - b) for a in mg for b in mS}),
       "[B] E[Psi] >= 1/8 for every coupling")
    ck(E < Q(3, 8), "[B] E[Psi] < 3/8")
    ck(abs(mu_g - mu_S) <= 2 * E, "[B] two-endpoint inequality holds")
    for M in (Q(1, 8) + Q(1, 1000), Q(1, 4), Q(3, 8)):
        ck(E < M and box_mass(g, allowed) >= Q(7, 8)
           and box_mass(S, allowed) <= Q(1, 8),
           "[B] threshold %s is refuted for general laws" % M)


# ------------------------------------------------------------------ [C]
def joint_law(readlaw, L, K, coords):
    d = defaultdict(Q)
    for read, p in readlaw.items():
        d[tuple(f_atom(L, K, read, w) for w in coords)] += p
    return dict(d)


def nfold_joint(J, n):
    out = {tuple(Q(0) for _ in range(len(next(iter(J))))): Q(1)}
    for _ in range(n):
        nxt = defaultdict(Q)
        for a, pa in out.items():
            for b, pb in J.items():
                nxt[tuple(x + y for x, y in zip(a, b))] += pa * pb
        out = dict(nxt)
    return out


def common_den(laws):
    den = 1
    for law in laws:
        for v in law.values():
            den = den * v.denominator // gcd(den, v.denominator)
    return den


def box_scan(Jg, JS, coords, centre=None, threshold=Q(7, 8)):
    """Exhaustive scan over boxes prod_c [lo_c, hi_c] of support values (with
    None = unbounded) that contain centre[c].  Pr_g decreases when a
    coordinate interval shrinks, so the partial-Pr_g pruning is exact.
    Returns (boxes with Pr_g >= threshold, max Pr_S, min Pr_S)."""
    keys = sorted(set(Jg) | set(JS))
    idx = {k: i for i, k in enumerate(keys)}
    N = len(keys)
    den = common_den([Jg, JS])
    wg = [0] * N
    ws = [0] * N
    for k, v in Jg.items():
        wg[idx[k]] = int(v * den)
    for k, v in JS.items():
        ws[idx[k]] = int(v * den)
    vals = [sorted({keys[i][c] for i in range(N)}) for c in range(len(coords))]
    cand = []
    for c in range(len(coords)):
        vs = vals[c]
        seen = []
        for lo in [None] + vs:
            for hi in [None] + vs:
                if lo is not None and hi is not None and lo > hi:
                    continue
                if centre is not None:
                    if lo is not None and lo > centre[c]:
                        continue
                    if hi is not None and hi < centre[c]:
                        continue
                inc = tuple(j for j, v in enumerate(vs)
                            if (lo is None or v >= lo) and (hi is None or v <= hi))
                if inc not in seen:
                    seen.append(inc)
        cand.append(seen)
    masks = [[0] * len(cand[c]) for c in range(len(coords))]
    for c in range(len(coords)):
        for ci, inc in enumerate(cand[c]):
            allowed = {vals[c][j] for j in inc}
            m = 0
            for i in range(N):
                if keys[i][c] in allowed:
                    m |= 1 << i
            masks[c][ci] = m

    def wsum(mask, which):
        W = wg if which == 0 else ws
        t = 0
        while mask:
            bit = mask & -mask
            t += W[bit.bit_length() - 1]
            mask ^= bit
        return t

    full = (1 << N) - 1
    state = {"boxes": 0, "max": Q(-1), "min": Q(2)}

    def dfs(c, mask):
        if c == len(coords):
            state["boxes"] += 1
            ps = Q(wsum(mask, 1), den)
            if ps > state["max"]:
                state["max"] = ps
            if ps < state["min"]:
                state["min"] = ps
            return
        for ci in range(len(cand[c])):
            nm = mask & masks[c][ci]
            if nm == 0:
                continue
            if wsum(nm, 0) < threshold * den:
                continue
            dfs(c + 1, nm)

    dfs(0, full)
    return state["boxes"], state["max"], state["min"]


def pair_joints(L, n, coords):
    S, g = pair(L)
    K = L // 25
    return (nfold_joint(joint_law(read_law(g, L), L, K, coords), n),
            nfold_joint(joint_law(read_law(S, L), L, K, coords), n))


def brute_lower(Jg, JS, coords):
    """Independent exhaustive enumeration of every lower-orthant threshold
    vector (no pruning), by intersecting precomputed support masks."""
    keys = sorted(set(Jg) | set(JS))
    N = len(keys)
    opts = []
    for c in range(len(coords)):
        vs = sorted({k[c] for k in keys})
        seen = []
        for v in vs:
            m = 0
            for i, k in enumerate(keys):
                if k[c] >= v:
                    m |= 1 << i
            if m not in seen:
                seen.append(m)
        opts.append(seen)
    cache = {}

    def sums(mask):
        if mask not in cache:
            pg = ps = Q(0)
            mm = mask
            while mm:
                bit = mm & -mm
                i = bit.bit_length() - 1
                pg += Jg.get(keys[i], Q(0))
                ps += JS.get(keys[i], Q(0))
                mm ^= bit
            cache[mask] = (pg, ps)
        return cache[mask]

    count = 0
    mn = Q(2)
    for combo in product(*opts):
        m = combo[0]
        for x in combo[1:]:
            m &= x
        if m == 0:
            continue
        pg, ps = sums(m)
        if pg >= Q(7, 8):
            count += 1
            if ps < mn:
                mn = ps
    return count, mn


def block_C():
    L = 4
    S, g = pair(L)
    coords = windows(g, L)
    ck(len(coords) == 6, "[C] six distinct window coordinates")
    ck(len(set(coords)) == 6, "[C] no duplicate coordinate")
    p_g = {w: Q(sum(1 for i in range(len(g))
                    if tuple(g[(i + t) % len(g)] for t in range(L)) == w), len(g))
           for w in coords}
    ck(all(p > eta(L, L // 25) for p in p_g.values()),
       "[C] upper box side inert: eta_L < p_g(w) for every window")
    ck(max(p_g.values()) == Q(13, 20), "[C] max clean window probability")
    for n, nsup, nbox, minps in (
            (1, 81, 2, Q(4390259, 5400000)),
            (2, 2965, 5, Q(12697791279209, 14580000000000))):
        Jg, JS = pair_joints(L, n, coords)
        ck(len(set(Jg) | set(JS)) == nsup, "[C] joint support pin n=%d" % n)
        boxes, mx, mn = box_scan(Jg, JS, coords,
                                 centre=[p_g[w] for w in coords])
        ck(boxes == nbox, "[C] box count with Pr_g >= 7/8 pin n=%d" % n)
        ck(mx == 1, "[C] max Pr_S is 1 pin n=%d" % n)
        ck(mn == minps, "[C] min Pr_S pin n=%d" % n)
        ck(mn > Q(1, 8), "[C] no (6.1) witness n=%d" % n)
        if n == 1:
            bc, bm = brute_lower(Jg, JS, coords)
            ck(bc == nbox and bm == minps,
               "[C] unpruned enumeration agrees at n=1")


# ------------------------------------------------------------------ [D]
def block_D():
    L = 4
    S, g = pair(L)
    coords6 = windows(g, L)
    coords7 = sorted({tuple(g)} | set(coords6))
    ck(len(coords7) == 7, "[D] packet verifier's coordinate list has 7 entries")
    full = tuple(g)
    reads = list(read_law(g, L))
    ck(all(mismatch(Y, full) == mismatch(Y, tuple("AAAA")) for Y in reads),
       "[D] the whole genome is a duplicate of A^L under hamming")
    for n, nbox, minps in (
            (1, 9, Q(2252471, 2400000)),
            (2, 389, Q(6992651881303, 8640000000000))):
        Jg, JS = pair_joints(L, n, coords7)
        phi = [sum(v * p for v, p in marginal_from_joint(Jg, c).items())
               for c in range(len(coords7))]
        boxes, mx, mn = box_scan(Jg, JS, coords7, centre=phi)
        ck(boxes == nbox, "[D] packet counts reproduced by the phi-centred family n=%d" % n)
        ck(mn == minps, "[D] packet min Pr_S reproduced n=%d" % n)
        # the family is not the (6.1) family: it admits an interval whose
        # upper side lies below p_g at that coordinate, which is impossible
        # for [p_g-tau, p_g+tau] with tau >= 0.
        pgv = [Q(sum(1 for i in range(len(g))
                    if tuple(g[(i + t) % len(g)] for t in range(L)) == w), len(g))
               for w in coords7]
        any_bad = False
        for c in range(len(coords7)):
            vs = sorted({k[c] for k in set(Jg) | set(JS)})
            for hi in vs:
                if hi < pgv[c] and hi >= phi[c]:
                    any_bad = True
        ck(any_bad, "[D] phi-centred family admits intervals with hi < p_g")


def marginal_from_joint(J, c):
    d = defaultdict(Q)
    for key, p in J.items():
        d[key[c]] += p
    return dict(d)


# ------------------------------------------------------------------ [E]
def block_E():
    L = 4
    K = L // 25
    S, g = pair(L)
    w = windows(g, L)[0]
    zg = scalar_law(read_law(g, L), L, K, w)
    zs = scalar_law(read_law(S, L), L, K, w)
    cpl = monotone(zg, zs)
    E = e_psi(zg, cpl)
    # Proposition 3.1 at every interval
    for a in sorted(set(zg) | set(zs)):
        for b in sorted(v for v in set(zg) | set(zs) if v >= a):
            mg, ms = interval_mass(zg, a, b), interval_mass(zs, a, b)
            ck(abs(mg - ms) <= 2 * E, "[E] Prop 3.1 third bound")
            if mg >= Q(7, 8):
                ck(ms >= Q(7, 8) - 2 * E, "[E] Prop 3.1 second bound")
    # the repaired one-coordinate form: no box with Pr_g >= 7/8,
    # Pr_S <= 1/8 and some coordinate mu_S <= 1/8 (E < 3/8 assumed)
    ck(E > Q(3, 8), "[E] at L=4 E[Psi] > 3/8, so the repaired form is vacuous here")
    # literal Proposition 3.2 refuted by the toy: a box with both
    # probabilities exists while another coordinate interval has mu_S = 0
    K = 20
    gT, ST = toy_laws(K)
    allowed = [tuple(range(-10, 11)) for _ in range(K)]
    ck(box_mass(gT, allowed) >= Q(7, 8) and box_mass(ST, allowed) <= Q(1, 8),
       "[E] toy box has both probabilities")
    mu_lo = sum(p for v, p in marginal(ST, 0).items() if -10 <= v <= -9)
    ck(mu_lo == 0 and mu_lo <= Q(1, 8),
       "[E] a coordinate interval with mu_S = 0 exists")
    ck(window_mass(marginal(gT, 0), Q(0)) < Q(3, 8), "[E] toy E[Psi] < 3/8")
    # the literal statement would say no box has both; the toy has one
    # (this is exactly why the wording must fix the same box)


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print("OK (%d exact checks)" % COUNT)


if __name__ == "__main__":
    main()
