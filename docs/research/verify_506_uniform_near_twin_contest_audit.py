#!/usr/bin/env python3
"""Independent audit checker for uniform-near-twin-contest-506.md (#506, eps = 1/20).

Standard library only; run with `python3 -I`.  Shares no code with the note's
verifier.  Prints a line starting "OK:" and exits 0 on success; prints the
failures and exits 1 otherwise.

Blocks
  [K] constants in rational arithmetic with rigorous ln 2 / e brackets:
      c_A, G0 (Theorem G, including lcm = 2), the B L bound of (R1), the
      2.0794 slip, Q_B, Q_LC, the (R2) threshold, the delta budget of
      Theorem 5 for every k <= 16, kappa and the range term, Prop. F's
      promise step, and 1 - (1 - 2 delta)^2 <= 4 delta.
  [V] Lemmas 3.1-3.2 on arbitrary words, arbitrary J (including configurations
      where selected shifts OVERLAP, c >= 2, nu >= 2) and random integer
      pure-top f: exact read enumeration of E[F|X], the variance split and the
      Efron-Stein bound c m nu E f^2.  Mutations recorded.
  [P] class pairs (membership by brute-force fibres, no BEST): greedy J,
      f_* = lcm D_J integral and pure-top, Phi >= 2^m, Theorem A first bound
      against the exact certified exponent, and the exact contest failure
      probability (ties = failure) for n2 <= 8 against exp(-n2 e(f)).
  [G] the equal-(L-1)-window-law cross-length class pairs over {A,C}
      (L = 3 up to length 9, L = 4 up to length 10), by brute-force fibres;
      count, J spans the read, lcm <= 2 max length; extended search to 12.
  [F] Proposition F: exact certified exponents of the one-C pair (f_*) and
      the Theorem P pair (contrast e_T - e_G) with an own de Bruijn word,
      plus the closed-form inequalities for L up to 10^6.
  [S] spread table: beta(f_*) under both truths for the FKM de Bruijn word.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Q

BAD = []
N_OK = [0]


def ok(cond, msg):
    N_OK[0] += 1
    if not cond:
        BAD.append(msg)


LETTERS = "ACGT"
LAMBDA = Q(14, 15)
P_SAME = Q(57, 60)
P_DIFF = Q(1, 60)


def kern(y, x):
    return P_SAME if y == x else P_DIFF


# ------------------------------------------------------------ rigorous logs
def ln2_bracket(terms=60):
    # ln 2 = sum_{k>=1} 1/(k 2^k); tail after K terms < 1/(K 2^K)
    s = sum(Q(1, k * 2 ** k) for k in range(1, terms + 1))
    return s, s + Q(1, terms * 2 ** terms)


LN2L, LN2H = ln2_bracket()
E_LO = sum(Q(1, math.factorial(k)) for k in range(0, 25))
E_HI = E_LO + Q(1, 10 ** 20)
C = 3 * 10 ** 14
V5 = Q(45472, 855)
CB_L, CB_H = LN2L / (684 * V5), LN2H / (684 * V5)
KAP_L, KAP_H = Q(1808, 100) / (C * CB_H), Q(1808, 100) / (C * CB_L)


def block_K():
    lam2 = 2 * LAMBDA ** 2
    vals = [lam2 ** m / (8 * m * (1 + m * m)) for m in range(1, 300)]
    cA = min(vals)
    ok(vals.index(cA) == 4, "[K] c_A argmin is not m = 5")
    ok(Q(15434, 10 ** 6) <= cA <= Q(15435, 10 ** 6), "[K] c_A value %r" % float(cA))
    # consecutive ratio for m >= 6 is >= ratio at m = 6 > 1 (ratio increases)
    prev = None
    for m in range(6, 2000):
        r = lam2 * Q(m * (1 + m * m), (m + 1) * (1 + (m + 1) ** 2))
        ok(r > 1, "[K] c_A tail m=%d" % m)
        if prev is not None:
            ok(r >= prev, "[K] tail ratio not increasing m=%d" % m)
        prev = r
    ok(lam2 * 222 > 350, "[K] 2 lambda^2 x 222/350 > 1")
    # kappa and range term
    ok(Q(3162, 10 ** 12) <= KAP_L and KAP_H <= Q(3164, 10 ** 12), "[K] kappa ~ 3.163e-9")
    ok((Q(16, 3)) ** 2 * 2 <= 64, "[K] (16/3) sqrt 2 <= 8")
    ok((Q(16, 3)) ** 2 * 2 * KAP_H <= Q(425, 10 ** 6) ** 2, "[K] (16/3) sqrt(2 kappa) <= 4.25e-4")
    # Theorem G threshold: Gamma* (t, lcm) = C (t-2) ln2 / (4((225/98)(t ln2 + ln64 + 1/2) + 1/(2 lcm^2)))
    def gstar_lo(t, lc):
        return C * (t - 2) * LN2L / (4 * (Q(225, 98) * (t * LN2H + 6 * LN2H + Q(1, 2)) + Q(1, 2 * lc * lc)))
    G0 = Q(111, 10000) * C
    for lc in (2, 3, 4, 10, 10 ** 9):
        for t in (Q(3), Q(301, 100), Q(7, 2), Q(4), Q(10), Q(100), Q(10 ** 6)):
            ok(gstar_lo(t, lc) >= G0, "[K] Theorem G fails t=%s lcm=%d" % (t, lc))
    ok(gstar_lo(Q(3), 3) <= Q(11162, 10 ** 6) * C, "[K] G0 sharp at t=3 lcm=3")
    ok(gstar_lo(Q(3), 2) < Q(11112, 10 ** 6) * C, "[K] lcm=2 value 0.011111 C")
    # direct check: at Gamma = G0, n2 (98/225)/lcm^2 >= ln(4k/delta) + 1/2
    for lc in (2, 3, 1000):
        for t in (Q(3), Q(5), Q(60)):
            DB = G0 / (lc * lc)
            n = C * (t - 2) * LN2L / (2 * DB)  # Lemma LC at t ln 2 with ln(1/(4 delta)) = (t-2) ln 2
            n2 = (n - 1) / 2
            ok(n2 * Q(98, 225) / (lc * lc) >= t * LN2H + 6 * LN2H + Q(1, 2),
               "[K] Theorem G direct lc=%d t=%s" % (lc, t))
    # (R1): B L > G0/kappa.  Note claims 1.06e21; exact with G0 = 0.0111 C is 1.0528e21
    blo = G0 / KAP_H
    bhi = G0 / KAP_L
    ok(Q(105, 100) * 10 ** 21 < blo and bhi < Q(1054, 1000) * 10 ** 21, "[K] G0/kappa = 1.0528e21")
    K_R1_OVERCLAIM = bhi < Q(106, 100) * 10 ** 21    # True: '1.06e21' overstates
    ok(K_R1_OVERCLAIM, "[K] expected the 1.06e21 slip")
    # 2.0794 slip: t ln2 + ln 64 at t = 3 exceeds 2.0794 * 3; 2.07945 suffices
    ok(3 * LN2L + 6 * LN2L > Q(20794, 10000) * 3, "[K] expected 2.0794 slip at t=3")
    for t in (Q(3), Q(31, 10), Q(10), Q(1000)):
        ok(t * LN2H + 6 * LN2H <= Q(207945, 100000) * t, "[K] 2.07945 bound t=%s" % t)
        ok(t * LN2H + 6 * LN2H + Q(1, 2) <= Q(22462, 10000) * t, "[K] 2.2462 bound t=%s" % t)
    cA_lo = Q(15434, 10 ** 6)
    # Q_B: exact constant C c_B c_A / (2 (ln2 + ln64/3)) and the -1/2 term
    QB = Q(21, 10) * 10 ** 7
    qb_exact = C * CB_L * cA_lo / (2 * (LN2H + 2 * LN2H))
    ok(qb_exact >= Q(212, 10) * 10 ** 6, "[K] Q_B exact >= 2.12e7 (%r)" % float(qb_exact))
    for t in (Q(3), Q(4), Q(100)):
        for L in (2, 10 ** 9):
            # worst case: (1+beta)(L/N)(lcm/B^2)^2 = Q_B, N = L, lcm^2 <= B^4, -1/2 costs c_A N/(2 lcm^2) <= c_A/(2L)
            main = C * CB_L * t * cA_lo / (2 * QB)
            loss = cA_lo / (2 * L)
            ok(main - loss >= t * LN2H + 6 * LN2H, "[K] Q_B t=%s L=%d" % (t, L))
    QLC = Q(42, 100000) * C
    for t in (Q(3), Q(4), Q(100)):
        main = C * (t - 2) * LN2L * cA_lo / (4 * QLC)
        ok(main - Q(1, 10 ** 6) >= t * LN2H + 6 * LN2H, "[K] Q_LC t=%s" % t)
    qlc_exact = C * LN2L * cA_lo / (4 * (9 * LN2H))
    ok(qlc_exact >= Q(4287, 10 ** 7) * C, "[K] Q_LC exact 4.287e-4 C")
    # (R2): certified when L lcm^2/B^4 <= 5.5e8
    for t in (Q(3), Q(4), Q(100)):
        L = Q(55, 10) * 10 ** 8
        # n2 (98/225)/lcm^2 >= (98/225)(C c_B B^4 t/L - 1)/(2 lcm^2); worst at lcm^2 = B^4,
        # and the -1 costs (49/225)/lcm^2 <= (49/225)/36 (cross-length lcm >= 6)
        lhs = Q(49, 225) * C * CB_L * t / L - Q(49, 225) / 36
        ok(lhs >= t * LN2H + 6 * LN2H + Q(1, 2), "[K] (R2) t=%s" % t)
    r2_exact = Q(49, 225) * C * CB_L / (LN2H + (6 * LN2H + Q(1, 2)) / 3)
    ok(Q(554, 100) * 10 ** 8 <= r2_exact <= Q(5545, 1000) * 10 ** 8, "[K] (R2) exact ~5.54e8")
    # Theorem 5 budget for all k <= 16
    for k in range(1, 17):
        tot = Q(1, 2) + Q(k - 1, 8 * k) + Q(k - 1, 8 * k) / E_LO + Q(k - 1, 4 * k)
        ok(tot < Q(91, 100), "[K] budget k=%d" % k)
    tot16 = Q(1, 2) + Q(15, 128) + Q(15, 128) / E_LO + Q(15, 64)
    ok(Q(894, 1000) < tot16 < Q(895, 1000), "[K] budget value at k=16")
    # Prop F promise step: 0.06 C c_B t - 1 > 3e8 t and >> 2.08 t
    ok(Q(6, 100) * C * CB_L - 1 > 3 * 10 ** 8, "[K] Prop F promise")
    # 1 - (1 - 2 d)^2 <= 4 d
    for d in (Q(1, 8), Q(1, 100), Q(1, 10 ** 9)):
        ok(1 - (1 - 2 * d) ** 2 <= 4 * d, "[K] 4 delta")
    # 1 - sqrt(1 - x) >= x/2 (Cor. US-spread), via (1 - x/2)^2 >= 1 - x
    for x in (Q(0), Q(1, 3), Q(1)):
        ok((1 - x / 2) ** 2 >= 1 - x, "[K] Le Cam step")


# ------------------------------------------------------------ word utilities
def wins(word, L):
    h = len(word)
    ext = word * (L // h + 2)
    return [ext[i:i + L] for i in range(h)]


def multiset_key(word, L):
    return tuple(sorted(wins(word, L)))


def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


FIBRES = {}


def fibre_table(alpha, h, L):
    key = (alpha, h, L)
    if key not in FIBRES:
        tab = {}
        for t in itertools.product(alpha, repeat=h):
            w = "".join(t)
            tab.setdefault(multiset_key(w, L), []).append(w)
        FIBRES[key] = tab
    return FIBRES[key]


def member(word, L):
    """primitive and singleton fibre, by brute force over the word's own letters."""
    if len(word) < L:
        return False
    if len(rotations(word)) != len(word):
        return False
    alpha = "".join(sorted(set(word)))
    fib = fibre_table(alpha, len(word), L)[multiset_key(word, L)]
    return set(fib) == rotations(word)


def lcm(a, b):
    return a * b // math.gcd(a, b)


def marg(word, L, J):
    out = {}
    h = len(word)
    for x in wins(word, L):
        v = tuple(x[j] for j in J)
        out[v] = out.get(v, Q(0)) + Q(1, h)
    return out


def diffJ(S, g, L, J):
    a, b = marg(S, L, J), marg(g, L, J)
    return {v: a.get(v, Q(0)) - b.get(v, Q(0)) for v in set(a) | set(b)}


def nonzero(d):
    return any(x != 0 for x in d.values())


def greedy(S, g, L):
    J = list(range(L))
    for i in range(L):
        cand = [j for j in J if j != i]
        if cand and nonzero(diffJ(S, g, L, cand)):
            J = cand
    return J


def is_pure_top(f, m):
    for j in range(m):
        for rest in itertools.product(LETTERS, repeat=m - 1):
            tot = 0
            for a in LETTERS:
                v = rest[:j] + (a,) + rest[j:]
                tot += f.get(v, 0)
            if tot != 0:
                return False
    return True


# ------------------------------------------------------------ the statistic
class Agg:
    def __init__(self, L, J, f):
        self.L, self.J, self.f = L, list(J), dict(f)
        self.m = len(J)
        self.d = max(J) - min(J)
        shifts = [s for s in range(L) if all(0 <= j + s < L for j in J)] + \
                 [s for s in range(-L, 0) if all(0 <= j + s < L for j in J)]
        shifts = sorted(shifts)
        self.N = len(shifts)
        self.sel = shifts[::self.m]
        self.nu = len(self.sel)
        # own computation of c: max number of selected shifts covering a coordinate
        cover = [0] * L
        for s in self.sel:
            for j in J:
                cover[j + s] += 1
        self.c_true = max(cover)
        self.c = min(self.m, -(-(self.d + 1) // self.m))
        vals = list(self.f.values()) + [0]
        self.R = self.nu * (max(vals) - min(vals))

    def F(self, y):
        return sum(self.f.get(tuple(y[j + s] for j in self.J), 0) for s in self.sel)

    def Wvals(self, T):
        return [self.F(x) for x in wins(T, self.L)]

    def varW(self, T):
        ws = self.Wvals(T)
        h = len(ws)
        mu = Q(sum(ws), h)
        return sum((w - mu) ** 2 for w in ws) / h

    def Ef2(self, T):
        h = len(T)
        tot = Q(0)
        for x in wins(T, self.L):
            xJ = [x[j] for j in self.J]
            for v, a in self.f.items():
                if a:
                    pr = Q(1)
                    for yy, xx in zip(v, xJ):
                        pr *= kern(yy, xx)
                    tot += a * a * pr
        return tot / h

    def sigma2(self, T):
        return LAMBDA ** (2 * self.m) * self.varW(T) + self.c * self.m * self.nu * self.Ef2(T)


def cond_law(x, L):
    """list of (read, prob) given noiseless window x."""
    out = []
    for y in itertools.product(LETTERS, repeat=L):
        pr = Q(1)
        for a, b in zip(y, x):
            pr *= kern(a, b)
        out.append((y, pr))
    return out


def random_pure_top(m, rng):
    f = {v: rng.randint(-4, 4) for v in itertools.product(LETTERS, repeat=m)}
    for j in range(m):
        g = {}
        for v in f:
            s = sum(f[v[:j] + (a,) + v[j + 1:]] for a in LETTERS)
            g[v] = 4 * f[v] - s
        f = g
    return {v: a for v, a in f.items() if a}


STATS = {}


def block_V():
    rng = random.Random(424242)
    configs = [(5, [0, 2]), (5, [0, 1, 3]), (6, [0, 2]), (6, [0, 3]), (6, [1, 2, 4]),
               (5, [0, 1]), (4, [0, 2]), (6, [0, 1, 2]), (6, [0, 4])]
    worst_c1 = Q(0)
    worst_ratio = Q(0)
    mut_lam = 0
    seen_overlap = 0
    for L, J in configs:
        for trial in range(2 if L == 6 else 3):
            h = rng.randint(L, L + 4)
            T = "".join(rng.choice("ACGT"[:rng.randint(2, 4)]) for _ in range(h))
            f = random_pure_top(len(J), rng)
            if not f:
                continue
            ok(is_pure_top(f, len(J)), "[V] pure-top construction")
            st = Agg(L, J, f)
            ok(st.c_true <= st.c, "[V] c bound c_true=%d c=%d" % (st.c_true, st.c))
            if st.c_true >= 2 and st.nu >= 2:
                seen_overlap += 1
            m, nu = st.m, st.nu
            ws = wins(T, L)
            EV = Q(0)
            EF = Q(0)
            EF2 = Q(0)
            for x in ws:
                law = cond_law(x, L)
                e1 = sum(p * st.F(y) for y, p in law)
                e2 = sum(p * st.F(y) ** 2 for y, p in law)
                ok(e1 == LAMBDA ** m * st.F(x), "[V] E[F|X] = lambda^m W")
                EV += (e2 - e1 * e1) / h
                EF += e1 / h
                EF2 += e2 / h
            var = EF2 - EF * EF
            ok(var == LAMBDA ** (2 * m) * st.varW(T) + EV, "[V] variance split")
            if var != LAMBDA ** m * st.varW(T) + EV:
                mut_lam += 1
            bound = st.c * m * nu * st.Ef2(T)
            ok(EV <= bound, "[V] Efron-Stein c m nu")
            if m * nu * st.Ef2(T) > 0:
                worst_c1 = max(worst_c1, EV / (m * nu * st.Ef2(T)))
            if bound > 0:
                worst_ratio = max(worst_ratio, EV / bound)
            # mean formula
            mp = sum(p * f.get(v, 0) for v, p in marg(T, L, J).items())
            ok(EF == nu * LAMBDA ** m * mp, "[V] mean formula")
    STATS["V_overlap"] = seen_overlap
    STATS["V_worst_ratio"] = float(worst_ratio)
    STATS["V_worst_c1"] = float(worst_c1)
    STATS["V_mut_lam"] = mut_lam
    ok(seen_overlap >= 5, "[V] too few overlapping configurations tested")
    ok(mut_lam > 0, "[V] lambda^m mutation not caught")


# ------------------------------------------------------------ class pairs
def members(alpha, L, hmin, hmax):
    out = {}
    for h in range(hmin, hmax + 1):
        for t in itertools.product(alpha, repeat=h):
            w = "".join(t)
            if w == min(rotations(w)) and member(w, L):
                out.setdefault(h, []).append(w)
    return out


def contrast(v, w):
    m = len(v)
    f = {}
    for bits in itertools.product((0, 1), repeat=m):
        z = tuple(w[j] if bits[j] else v[j] for j in range(m))
        f[z] = f.get(z, 0) + (-1) ** sum(bits)
    return {z: a for z, a in f.items() if a}


def shift(a, s):
    return LETTERS[(LETTERS.index(a) + s) % 4]


def read_dist_F(st, T):
    """exact law of F(Y) under truth T."""
    h = len(T)
    dist = {}
    for x in wins(T, st.L):
        for y, p in cond_law(x, st.L):
            v = st.F(y)
            dist[v] = dist.get(v, Q(0)) + p / h
    return dist


def block_P():
    rng = random.Random(9090)
    pairs = []
    for alpha, L, hmax, take in (("ACG", 3, 6, 14), ("AC", 4, 9, 10), ("AC", 5, 10, 8)):
        mem = members(alpha, L, L, hmax)
        hs = sorted(mem)
        cand = [(S, g, L) for i, h1 in enumerate(hs) for h2 in hs[i + 1:]
                for S in mem[h1] for g in mem[h2]]
        rng.shuffle(cand)
        multi = [c for c in cand[:300] if len(greedy(*c)) >= 2]
        pairs += cand[:take] + multi[:4]
    min_ratio_A = None
    max_bern = 0.0
    nb = 0
    mut_half = 0
    for S, g, L in pairs:
        J = greedy(S, g, L)
        m = len(J)
        # inclusion-minimality: every proper nonempty subset has zero marginal
        for r in range(1, m):
            for sub in itertools.combinations(J, r):
                ok(not nonzero(diffJ(S, g, L, list(sub))), "[P] J not minimal %s %s" % (S, g))
        D = diffJ(S, g, L, J)
        l = lcm(len(S), len(g))
        fs = {v: x * l for v, x in D.items() if x}
        ok(all(x.denominator == 1 for x in fs.values()), "[P] lcm D_J integral")
        fs = {v: int(x) for v, x in fs.items()}
        ok(is_pure_top(fs, m), "[P] f_* pure-top")
        Phi = sum(a * a for a in fs.values())
        ok(Phi >= 2 ** m and len(fs) >= 2 ** m, "[P] Phi >= 2^m")
        items = [fs]
        for v in sorted(fs)[:2]:
            for s in (1, 2, 3):
                items.append(contrast(v, tuple(shift(a, s) for a in v)))
        for f in items:
            dot = sum(f.get(v, 0) * x for v, x in D.items())
            if dot == 0:
                continue
            if dot < 0:
                f = {v: -a for v, a in f.items()}
                dot = -dot
            st = Agg(L, J, f)
            Delta = st.nu * LAMBDA ** m * dot
            mS = sum(p * f.get(v, 0) for v, p in marg(S, L, J).items())
            mg = sum(p * f.get(v, 0) for v, p in marg(g, L, J).items())
            tau = st.nu * LAMBDA ** m * (mS + mg) / 2
            es = []
            for T in (S, g):
                es.append(Delta ** 2 / (8 * st.sigma2(T) + Q(4, 3) * st.R * Delta))
            e = min(es)
            if f is items[0] or f == fs:
                beta = max(st.varW(S), st.varW(g)) / (st.nu * Phi)
                lam2m = LAMBDA ** (2 * m)
                l2 = math.sqrt(sum(float(x) ** 2 for x in D.values()))
                lb = st.nu * float(lam2m) * Phi / l ** 2 / (
                    8 * (float(lam2m * beta) + m * m) + (8 / 3) * st.nu * float(LAMBDA ** m) * l2)
                ok(float(e) >= lb * (1 - 1e-12), "[P] Theorem A first bound %s %s" % (S, g))
                rr = float(e) / lb
                min_ratio_A = rr if min_ratio_A is None else min(min_ratio_A, rr)
            for T, sgn in ((S, 1), (g, -1)):
                dist = read_dist_F(st, T)
                conv = {0: Q(1)}
                for n2 in range(1, 9):
                    nxt = {}
                    for a, pa in conv.items():
                        for b, pb in dist.items():
                            nxt[a + b] = nxt.get(a + b, Q(0)) + pa * pb
                    conv = nxt
                    thr = n2 * tau
                    if sgn == 1:
                        fail = sum(p for v, p in conv.items() if v <= thr)
                    else:
                        fail = sum(p for v, p in conv.items() if v >= thr)
                    bnd = math.exp(-n2 * float(e))
                    ok(float(fail) <= bnd * (1 + 1e-12), "[P] Bernstein %s %s n2=%d" % (S, g, n2))
                    nb += 1
                    max_bern = max(max_bern, float(fail) / bnd)
                    if float(fail) > bnd / 2:
                        mut_half += 1
    STATS["P_pairs"] = len(pairs)
    STATS["P_minA"] = min_ratio_A
    STATS["P_bern"] = (nb, max_bern, mut_half)
    ok(mut_half > 0, "[P] half-bound mutation not caught")


# ------------------------------------------------------------ [G]
def block_G():
    found = []
    for L, hmax in ((3, 9), (4, 10)):
        mem = members("AC", L, L, hmax)
        for h1 in sorted(mem):
            for h2 in sorted(mem):
                if h2 <= h1:
                    continue
                for S in mem[h1]:
                    lawS1 = {}
                    for x in wins(S, L - 1):
                        lawS1[x] = lawS1.get(x, Q(0)) + Q(1, h1)
                    for g in mem[h2]:
                        lawg1 = {}
                        for x in wins(g, L - 1):
                            lawg1[x] = lawg1.get(x, Q(0)) + Q(1, h2)
                        if lawS1 == lawg1:
                            found.append((L, S, g))
    STATS["G_found"] = found
    ok(len(found) == 16, "[G] expected 16 pairs, found %d" % len(found))
    quot = set()
    for L, S, g in found:
        J = greedy(S, g, L)
        ok(J == [0, L - 1], "[G] J spans the read %s %s" % (S, g))
        ok(nonzero(diffJ(S, g, L, list(range(L)))), "[G] L-laws differ")
        ok(lcm(len(S), len(g)) <= 2 * max(len(S), len(g)), "[G] lcm <= 2 max")
        a, b = len(S), len(g)
        gg = math.gcd(a, b)
        quot.add((a // gg, b // gg))
    STATS["G_quot"] = sorted(quot)
    ok(quot <= {(1, 2), (1, 3), (2, 3)}, "[G] quotients %s" % sorted(quot))
    # extended search (informational): L = 3 up to 12, L = 4 up to 12
    ext = []
    for L, hmax in ((3, 12), (4, 12)):
        mem = members("AC", L, L, hmax)
        keyed = {}
        for h in mem:
            for w in mem[h]:
                law = {}
                for x in wins(w, L - 1):
                    law[x] = law.get(x, Q(0)) + Q(1, h)
                keyed.setdefault(tuple(sorted(law.items())), []).append(w)
        for k, ws in keyed.items():
            for S, g in itertools.combinations(ws, 2):
                if len(S) != len(g):
                    ext.append((L, S, g))
    q2 = set()
    for L, S, g in ext:
        a, b = len(S), len(g)
        gg = math.gcd(a, b)
        q2.add((min(a, b) // gg, max(a, b) // gg))
    STATS["G_ext"] = (len(ext), sorted(q2))


# ------------------------------------------------------------ [F]
def de_bruijn_prefer_one(r):
    # greedy prefer-one construction, then rotate so that it is a cyclic de Bruijn word
    seq = [0] * r
    seen = {tuple(seq)}
    while True:
        for b in (1, 0):
            cand = tuple(seq[-(r - 1):] + [b]) if r > 1 else (b,)
            if cand not in seen:
                seen.add(cand)
                seq.append(b)
                break
        else:
            break
    word = seq[:2 ** r]
    return "".join("AC"[b] for b in word)


def exact_e_singleton(S, g, L, f):
    """certified two-sided exponent for m = 1, J = {0}, computed from scratch."""
    J = [0]
    D = diffJ(S, g, L, J)
    dot = sum(f.get(v, 0) * x for v, x in D.items())
    if dot < 0:
        f = {v: -a for v, a in f.items()}
        dot = -dot
    st = Agg(L, J, f)
    Delta = st.nu * LAMBDA * dot
    return min(Delta ** 2 / (8 * st.sigma2(T) + Q(4, 3) * st.R * Delta) for T in (S, g)), st


def block_F():
    nF = 0
    for L in range(2, 13):
        for h in range(L + 1, L + 16):
            S, g = "A" * (h - 1) + "C", "A" * h + "C"
            if L <= 4 and h <= 9:
                ok(member(S, L) and member(g, L), "[F] one-C membership")
            ok(len(greedy(S, g, L)) == 1, "[F] one-C singleton")
            e, st = exact_e_singleton(S, g, L, {("C",): 1, ("A",): -1})
            l = lcm(h, h + 1)
            ok(e >= Q(12, 100) * L / l ** 2, "[F] one-C 0.12 L=%d h=%d" % (L, h))
            nF += 1
    worstP = None
    for r in range(1, 6):
        u = de_bruijn_prefer_one(r)
        p = len(u)
        # check de Bruijn property
        ok(len(set(wins(u, r))) == p, "[F] de Bruijn r=%d" % r)
        for L in range(max(2, r + 1), p + 1):
            for k in (2, 3, 4):
                S = "T" + (u * k)[1:]
                g = "T" + (u * (k + 1))[1:]
                if len(g) <= 10:
                    ok(member(S, L) and member(g, L), "[F] Theorem P membership")
                ok(len(greedy(S, g, L)) == 1, "[F] P singleton")
                e, st = exact_e_singleton(S, g, L, {("T",): 1, ("G",): -1})
                l = lcm(k * p, (k + 1) * p)
                ratio = e * l * l / L
                worstP = ratio if worstP is None else min(worstP, ratio)
                ok(e >= Q(235, 1000) * L / l ** 2, "[F] P 0.235 r=%d L=%d k=%d" % (r, L, k))
                nF += 1
    STATS["F_n"] = nF
    STATS["F_worstP"] = float(worstP)
    # closed forms for large L
    lam = LAMBDA
    for L in list(range(2, 2000)) + [10 ** 4, 10 ** 5, 10 ** 6]:
        lc = (L + 1) * (L + 2)
        lb = 4 * lam ** 2 * L * L / (8 * L + 32 + Q(16, 3) * lam * L * L / lc)
        ok(lb >= Q(12, 100) * L, "[F] one-C closed form L=%d" % L)
        lbP = lam ** 2 * L * L / (8 * (Q(3, 10) * L + lam ** 2 / 4) + Q(8, 3) * L * L * lam / (6 * L))
        ok(lbP >= Q(235, 1000) * L, "[F] P closed form L=%d" % L)


# ------------------------------------------------------------ [S]
def fkm_de_bruijn(r):
    # Lyndon-word concatenation (Fredricksen-Kessler-Maiorana), own iterative version
    out = []
    w = [0]
    while w:
        if r % len(w) == 0:
            out.extend(w)
        nxt = [w[i % len(w)] for i in range(r)]
        while nxt and nxt[-1] == 1:
            nxt.pop()
        if nxt:
            nxt[-1] += 1
        w = nxt
    return "".join("AC"[b] for b in out)


def beta_singleton(word, L, val):
    a = [val.get(c, 0) for c in word]
    h = len(a)
    ext = a + a[:L]
    cur = sum(ext[:L])
    ws = []
    for i in range(h):
        ws.append(cur)
        cur += ext[i + L] - ext[i]
    mu = Q(sum(ws), h)
    return sum((w - mu) ** 2 for w in ws) / h


def block_S():
    rows = []
    for r in (6, 8, 10, 12):
        u = fkm_de_bruijn(r)
        p = len(u)
        ok(len(set(wins(u, r))) == p and u[0] == "A", "[S] FKM r=%d" % r)
        L = p // 4
        k = 2
        S = "T" + (u * k)[1:]
        g = "T" + (u * (k + 1))[1:]
        bS = beta_singleton(S, L, {"T": 1, "A": -1}) / (2 * L)
        bg = beta_singleton(g, L, {"T": 1, "A": -1}) / (2 * L)
        cS = beta_singleton(S, L, {"T": 1}) / (2 * L)
        ok(cS < Q(1, 2 * k * p), "[S] contrast beta r=%d" % r)
        rows.append((r, L, float(bS), float(bg), float(cS)))
    STATS["S_rows"] = rows
    claimed = {6: 0.17, 8: 0.37, 10: 1.06, 12: 3.25}
    for r, L, bS, bg, cS in rows:
        ok(abs(bS - claimed[r]) < 0.01, "[S] beta(f_*) r=%d %.3f vs %.2f" % (r, bS, claimed[r]))


def main():
    block_K()
    block_V()
    block_P()
    block_G()
    block_F()
    block_S()
    if BAD:
        for b in BAD[:40]:
            print("FAIL:", b)
        print("FAILED: %d of %d checks" % (len(BAD), N_OK[0]))
        sys.exit(1)
    print("[V] overlapping configs=%d worst EVar/(c m nu Ef2)=%.3f worst EVar/(m nu Ef2)=%.3f lambda^m mutation caught=%d"
          % (STATS["V_overlap"], STATS["V_worst_ratio"], STATS["V_worst_c1"], STATS["V_mut_lam"]))
    nb, mb, mh = STATS["P_bern"]
    print("[P] pairs=%d min ratio e(f_*)/TheoremA=%.4f Bernstein comparisons=%d max exact/bound=%.3f half-bound mutation violated %d"
          % (STATS["P_pairs"], STATS["P_minA"], nb, mb, mh))
    print("[G] equal-(L-1)-law pairs=%d quotients=%s; extended (len<=12) pairs=%d quotients=%s"
          % (len(STATS["G_found"]), STATS["G_quot"], STATS["G_ext"][0], STATS["G_ext"][1]))
    print("[F] family instances=%d, Theorem P worst e lcm^2/L=%.4f" % (STATS["F_n"], STATS["F_worstP"]))
    for row in STATS["S_rows"]:
        print("[S] r=%d L=%d beta_S(f*)=%.3f beta_g(f*)=%.3f beta_S(e_T-e_G)=%.2e" % row)
    print("OK: %d checks passed" % N_OK[0])


if __name__ == "__main__":
    main()
