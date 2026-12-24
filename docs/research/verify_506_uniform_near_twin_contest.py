#!/usr/bin/env python3
"""Verifier for uniform-near-twin-contest-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting
"OK:" and exits 0 when every check passes; otherwise prints the failures
and exits 1.

Blocks
  [A] Collapse for pure-top functions: K^{(x)m} f = lambda^m f exactly, and
      lcm * D_J is an integer pure-top function for the greedy
      (inclusion-minimal) J of class pairs.
  [B] The aggregated statistic F(Y) = sum_{s in Sel} f(Y_{J+s}) on class
      pairs (exact Fractions, all reads enumerated): the mean formula
      E_T F = nu lambda^m <f, (p_T)_J>, the drift formula, the exact
      variance decomposition Var_T F = lambda^{2m} Var_{p_T}(W) + E Var(F|X),
      the Efron-Stein bound E Var(F|X) <= c m nu E_T f(Y_J)^2, and the
      pre-near-twin lower bound of Theorem A for f = lcm D_J.
  [C] Bernstein contest: exact failure probability of the threshold contest
      (ties count as failures) for n2 <= 10 reads, against the certified
      bound exp(-n2 e_T), for both truths of each pair.
  [D] Constants: c_A, its monotone tail, the range term eps_R, G0 (Theorem
      G), Q_B and Q_LC (Corollary A), the L threshold of (R2), the error
      budget of Theorem 5, and the Le Cam inequality
      sum min(P^n, Q^n) >= BC^{2n}/2 on random small laws.
  [E] Families: the one-C pair and Theorem P pairs.  Greedy J is a
      singleton, f_* = lcm D_J is as stated, the menu contrast e_T - e_G
      exists, and the certified two-sided exponents satisfy
      e >= 0.12 L/lcm^2 (one-C, f_*) and e >= 0.235 L/lcm^2 (Theorem P,
      contrast), computed exactly as the algorithm computes them.
  [F] Numerical: for Theorem P with the standard (FKM) de Bruijn word and
      L = p/4, the spread beta of f_* = e_T - e_A grows with r (no uniform
      bound), while the contrast e_T - e_G has beta < 1/(2 k p).
  [G] Exhaustive small search: cross-length class pairs whose (L-1)-window
      laws agree (so every separating marginal spans the whole read, N = 1).
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

FAIL = []
COUNT = [0]


def check(cond, msg):
    COUNT[0] += 1
    if not cond:
        FAIL.append(msg)


LAM = Fr(14, 15)
SIG = "ACGT"
KD = Fr(19, 20)
KO = Fr(1, 60)


def K(a, b):
    return KD if a == b else KO


# ---------------------------------------------------------------- words
def cyc_windows(w, L):
    h = len(w)
    ww = w * (L // h + 2)
    return [ww[i: i + L] for i in range(h)]


def counts(w, L):
    c = {}
    for x in cyc_windows(w, L):
        c[x] = c.get(x, 0) + 1
    return c


def is_primitive(w):
    h = len(w)
    return all((w[i:] + w[:i]) != w for i in range(1, h))


def det_fraction(M):
    n = len(M)
    A = [row[:] for row in M]
    d = Fr(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fr(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            d = -d
        d *= A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] / A[col][col]
                for cc in range(col, n):
                    A[r][cc] -= f * A[col][cc]
    return d


def in_class(w, L):
    """Primitive and singleton L-spectrum fibre, via BEST (ec == prod m_x!)."""
    if len(w) < L or not is_primitive(w):
        return False
    c = counts(w, L)
    verts = sorted({x[:-1] for x in c} | {x[1:] for x in c})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    outdeg = [0] * n
    A = [[0] * n for _ in range(n)]
    for x, m in c.items():
        u, v = idx[x[:-1]], idx[x[1:]]
        outdeg[u] += m
        A[u][v] += m
    Lap = [[Fr((outdeg[i] if i == j else 0) - A[i][j]) for j in range(n)]
           for i in range(n)]
    minor = [row[1:] for row in Lap[1:]]
    tw = det_fraction(minor) if n > 1 else Fr(1)
    ec = tw
    for d in outdeg:
        ec *= math.factorial(d - 1)
    prod = 1
    for m in c.values():
        prod *= math.factorial(m)
    return ec == prod


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def marg_counts(w, L, J):
    c = {}
    for x in cyc_windows(w, L):
        v = "".join(x[j] for j in J)
        c[v] = c.get(v, 0) + 1
    return c


def DJ(S, g, L, J):
    cS, cg = marg_counts(S, L, J), marg_counts(g, L, J)
    hS, hg = len(S), len(g)
    keys = set(cS) | set(cg)
    return {v: Fr(cS.get(v, 0), hS) - Fr(cg.get(v, 0), hg) for v in keys}


def greedy_J(S, g, L):
    J = list(range(L))
    for i in range(L):
        Jp = [j for j in J if j != i]
        if not Jp:
            continue
        if any(x != 0 for x in DJ(S, g, L, Jp).values()):
            J = Jp
    return J


def lcm(a, b):
    return a * b // math.gcd(a, b)


# ---------------------------------------------------------------- statistic
class Stat:
    """Aggregated statistic F(Y) = sum_{s in Sel} f(Y_{J+s}) for one pair."""

    def __init__(self, J, L, f):
        self.J = J
        self.L = L
        self.m = len(J)
        self.d = max(J) - min(J)
        allowed = list(range(-min(J), L - max(J)))
        self.N = len(allowed)
        self.Sel = allowed[0::self.m]
        self.nu = len(self.Sel)
        self.f = f  # dict pattern-string -> int
        self.c = min(self.m, -(-(self.d + 1) // self.m))
        vals = list(f.values()) + [0]
        self.R = self.nu * (max(vals) - min(vals))

    def fv(self, v):
        return self.f.get(v, 0)

    def F_of(self, y):
        return sum(self.fv("".join(y[j + s] for j in self.J)) for s in self.Sel)

    def W_of(self, x):
        return self.F_of(x)

    # exact quantities computed from the word only (what the algorithm does)
    def mean_pf(self, T):
        """<f, (p_T)_J>."""
        c = marg_counts(T, self.L, self.J)
        return sum(Fr(n, len(T)) * self.fv(v) for v, n in c.items())

    def var_W(self, T):
        vals = [self.W_of(x) for x in cyc_windows(T, self.L)]
        h = len(vals)
        mu = Fr(sum(vals), h)
        return sum((Fr(v) - mu) ** 2 for v in vals) / h

    def Ef2(self, T):
        """E_T f(Y_J)^2 = (1/h) sum_windows sum_z f(z)^2 prod K(z_j|x_j)."""
        tot = Fr(0)
        sup = [v for v, a in self.f.items() if a != 0]
        for x in cyc_windows(T, self.L):
            xj = "".join(x[j] for j in self.J)
            for v in sup:
                pr = Fr(1)
                for a, b in zip(v, xj):
                    pr *= K(a, b)
                tot += self.f[v] ** 2 * pr
        return tot / len(T)

    def sigma2_cert(self, T):
        return (LAM ** (2 * self.m)) * self.var_W(T) + \
            self.c * self.m * self.nu * self.Ef2(T)


def read_law(T, L):
    """dict y -> exact probability, and per-window conditional laws."""
    wins = cyc_windows(T, L)
    h = len(T)
    out = {}
    for y in itertools.product(SIG, repeat=L):
        p = Fr(0)
        for x in wins:
            pr = Fr(1)
            for a, b in zip(y, x):
                pr *= K(a, b)
            p += pr
        out["".join(y)] = p / h
    return out


def cond_moments(st, x):
    """E[F|X=x], Var(F|X=x) exactly by enumeration of reads."""
    e1 = Fr(0)
    e2 = Fr(0)
    for y in itertools.product(SIG, repeat=st.L):
        pr = Fr(1)
        for a, b in zip(y, x):
            pr *= K(a, b)
        v = st.F_of(y)
        e1 += pr * v
        e2 += pr * v * v
    return e1, e2 - e1 * e1


def pure_top(f, m):
    """Check that every one-coordinate sum of f vanishes."""
    for j in range(m):
        for rest in itertools.product(SIG, repeat=m - 1):
            s = 0
            for a in SIG:
                v = "".join(rest[:j]) + a + "".join(rest[j:])
                s += f.get(v, 0)
            if s != 0:
                return False
    return True


def apply_Km(f, m):
    """(K^{(x)m} f)(x) = sum_y prod K(y_j|x_j) f(y)."""
    out = {}
    for x in itertools.product(SIG, repeat=m):
        x = "".join(x)
        s = Fr(0)
        for y, val in f.items():
            if val == 0:
                continue
            pr = Fr(1)
            for a, b in zip(y, x):
                pr *= K(a, b)
            s += pr * val
        out[x] = s
    return out


def contrast(v, w):
    """Product contrast prod_j (e_{v_j} - e_{w_j}) as an integer dict."""
    m = len(v)
    f = {}
    for eps in itertools.product((0, 1), repeat=m):
        z = "".join(w[j] if eps[j] else v[j] for j in range(m))
        f[z] = f.get(z, 0) + (-1) ** sum(eps)
    return {z: a for z, a in f.items() if a != 0}


def shift_letter(a, s):
    return SIG[(SIG.index(a) + s) % 4]


# ---------------------------------------------------------------- [A]
def block_A(pairs):
    rng = random.Random(5061)
    for m in (1, 2, 3):
        for _ in range(6):
            # random integer f, projected to pure-top times 4^m (integer)
            g = {"".join(v): rng.randint(-5, 5)
                 for v in itertools.product(SIG, repeat=m)}
            f = dict(g)
            for j in range(m):
                nf = {}
                for v in f:
                    s = sum(f[v[:j] + a + v[j + 1:]] for a in SIG)
                    nf[v] = 4 * f[v] - s
                f = nf
            check(pure_top(f, m), "[A] projection not pure-top m=%d" % m)
            Kf = apply_Km(f, m)
            check(all(Kf[v] == LAM ** m * f[v] for v in f),
                  "[A] collapse fails m=%d" % m)
            for _ in range(3):
                v = "".join(rng.choice(SIG) for _ in range(m))
                w = "".join(shift_letter(a, rng.randint(1, 3)) for a in v)
                cf = contrast(v, w)
                check(pure_top(cf, m), "[A] contrast not pure-top")
                Kc = apply_Km(cf, m)
                check(all(Kc[z] == LAM ** m * cf.get(z, 0) for z in Kc),
                      "[A] contrast collapse fails")
    for S, g, L in pairs:
        J = greedy_J(S, g, L)
        D = DJ(S, g, L, J)
        l = lcm(len(S), len(g))
        fs = {v: x * l for v, x in D.items()}
        check(all(x.denominator == 1 for x in fs.values()),
              "[A] lcm D_J not integral %s %s" % (S, g))
        fs = {v: int(x) for v, x in fs.items() if x != 0}
        check(pure_top(fs, len(J)), "[A] lcm D_J not pure-top %s %s" % (S, g))
        Phi = sum(x * x for x in fs.values())
        check(Phi >= 2 ** len(J) and Phi >= max(abs(x) for x in fs.values()) ** 2,
              "[A] Phi bound %s %s" % (S, g))


# ---------------------------------------------------------------- [B],[C]
BSTATS = {"pairs": 0, "stats": 0, "minratioA": None, "bern": 0,
          "maxbern": 0.0, "Nvals": set()}


def menu(S, g, L, J):
    D = DJ(S, g, L, J)
    l = lcm(len(S), len(g))
    fs = {v: int(x * l) for v, x in D.items() if x != 0}
    out = [("f*", fs)]
    for v in sorted(v for v, x in D.items() if x != 0)[:3]:
        for s in (1, 2, 3):
            w = "".join(shift_letter(a, s) for a in v)
            out.append(("c%s/%d" % (v, s), contrast(v, w)))
    return out, D, l


def block_BC(pairs):
    for S, g, L in pairs:
        J = greedy_J(S, g, L)
        items, D, l = menu(S, g, L, J)
        BSTATS["pairs"] += 1
        lawS, lawg = read_law(S, L), read_law(g, L)
        for name, f in items:
            st = Stat(J, L, f)
            BSTATS["Nvals"].add(st.N)
            m, nu = st.m, st.nu
            dotD = sum(f.get(v, 0) * x for v, x in D.items())
            if dotD == 0:
                continue
            if dotD < 0:
                f = {v: -a for v, a in f.items()}
                st = Stat(J, L, f)
                dotD = -dotD
            BSTATS["stats"] += 1
            Delta = nu * LAM ** m * dotD
            tau = nu * LAM ** m * (st.mean_pf(S) + st.mean_pf(g)) / 2
            for T, law, sgn in ((S, lawS, 1), (g, lawg, -1)):
                EF = sum(p * st.F_of(y) for y, p in law.items())
                EF2 = sum(p * st.F_of(y) ** 2 for y, p in law.items())
                VarF = EF2 - EF * EF
                check(EF == nu * LAM ** m * st.mean_pf(T),
                      "[B] mean formula %s %s %s" % (S, g, name))
                # conditional decomposition
                wins = cyc_windows(T, L)
                cm = [cond_moments(st, x) for x in wins]
                h = len(T)
                EVc = sum(v for _, v in cm) / h
                # E[F|X] = lambda^m W(X)
                check(all(e == LAM ** m * st.W_of(x)
                          for (e, _), x in zip(cm, wins)),
                      "[B] E[F|X] != lambda^m W %s %s %s" % (S, g, name))
                check(VarF == LAM ** (2 * m) * st.var_W(T) + EVc,
                      "[B] variance decomposition %s %s %s" % (S, g, name))
                check(EVc <= st.c * m * nu * st.Ef2(T),
                      "[B] Efron-Stein bound %s %s %s" % (S, g, name))
                sig2 = st.sigma2_cert(T)
                check(VarF <= sig2, "[B] certified variance %s" % name)
                e_T = float(Delta ** 2) / float(8 * sig2 + Fr(4, 3) * st.R * Delta)
                if name == "f*":
                    Phi = sum(a * a for a in f.values())
                    beta = float(st.var_W(T)) / (nu * Phi)
                    lam2m = float(LAM) ** (2 * m)
                    lb = nu * lam2m * Phi / (l * l) / (
                        8 * (lam2m * beta + m * m) +
                        (8.0 / 3) * nu * float(LAM) ** m * math.sqrt(Phi) / l)
                    r = e_T / lb
                    check(r >= 1 - 1e-12, "[B] Theorem A bound %s %s" % (S, g))
                    if BSTATS["minratioA"] is None or r < BSTATS["minratioA"]:
                        BSTATS["minratioA"] = r
                # [C] exact failure probability vs Bernstein
                dist = {}
                for y, p in law.items():
                    v = st.F_of(y)
                    dist[v] = dist.get(v, 0) + p
                conv = {0: Fr(1)}
                for n2 in range(1, 11):
                    new = {}
                    for a, pa in conv.items():
                        for b, pb in dist.items():
                            new[a + b] = new.get(a + b, 0) + pa * pb
                    conv = new
                    thr = n2 * tau
                    if sgn == 1:
                        fail = sum(p for v, p in conv.items() if v <= thr)
                    else:
                        fail = sum(p for v, p in conv.items() if v >= thr)
                    bound = math.exp(-n2 * e_T)
                    BSTATS["bern"] += 1
                    if float(fail) > math.exp(-n2 * e_T) / 2:
                        BSTATS["mut_bern"] = BSTATS.get("mut_bern", 0) + 1
                    check(float(fail) <= bound * (1 + 1e-12),
                          "[C] Bernstein %s %s %s n2=%d" % (S, g, name, n2))
                    BSTATS["maxbern"] = max(BSTATS["maxbern"], float(fail) / bound)


def make_pairs():
    rng = random.Random(20261224)
    pairs = []
    for L, sigma, hmax, want in ((3, "ACG", 7, 10), (4, "ACG", 7, 8),
                                 (3, "ACGT", 6, 6), (4, "AC", 9, 6)):
        mem = {}
        for h in range(L, hmax + 1):
            for t in itertools.product(sigma, repeat=h):
                w = "".join(t)
                if w == canon(w) and in_class(w, L):
                    mem.setdefault(h, []).append(w)
        cand = []
        hs = sorted(mem)
        for h1 in hs:
            for h2 in hs:
                if h2 > h1:
                    for S in mem[h1]:
                        for g in mem[h2]:
                            cand.append((S, g, L))
        rng.shuffle(cand)
        pairs.extend(cand[:want])
        # also pairs whose inclusion-minimal J has two or more positions
        multi = [c for c in cand[:400] if len(greedy_J(*c)) >= 2]
        pairs.extend(multi[:4])
    # two pairs whose separating marginals all span the read (block [G])
    pairs.extend([("AAC", "AAACAC", 3), ("AAAC", "AAAACAAC", 4)])
    return pairs


# ---------------------------------------------------------------- [D]
LN2_LO = Fr(6931471805, 10 ** 10)
LN2_HI = Fr(6931471806, 10 ** 10)
LN64_HI = 6 * LN2_HI
C_CONST = 3 * 10 ** 14
V5 = Fr(45472, 855)
CB_LO = LN2_LO / (684 * V5)       # c_B lower bound
CB_HI = LN2_HI / (684 * V5)
KAPPA_HI = Fr(1808, 100) / (C_CONST * CB_LO)
CA = Fr(154, 10000)                # claimed c_A lower bound
G0_COEF = Fr(111, 10000)           # claimed G0 / C
QB_CLAIM = Fr(21, 10) * 10 ** 7    # claimed Q_B
QLC_COEF = Fr(42, 100000)          # claimed Q_LC / C
L_R2 = Fr(55, 10) * 10 ** 8        # claimed (R2) threshold


def block_D():
    lam2 = 2 * LAM * LAM
    vals = [lam2 ** m / (8 * m * (1 + m * m)) for m in range(1, 401)]
    mn = min(vals)
    check(mn >= CA, "[D] c_A min %s" % float(mn))
    check(vals.index(mn) == 4, "[D] c_A minimiser not m = 5")
    for m in range(6, 400):
        # ratio of consecutive terms >= 1 for m >= 6 (monotone tail)
        r = lam2 * m * (1 + m * m) / ((m + 1) * (1 + (m + 1) ** 2))
        check(r >= 1, "[D] c_A tail m=%d" % m)
    # tail ratio decreasing in m means it stays >= lam2 * lim = lam2 > 1;
    # the bound (m+1)(1+(m+1)^2)/(m(1+m^2)) <= 350/222 for m >= 6 suffices
    check(lam2 * 222 >= 350, "[D] tail ratio bound")
    # eps_R = (16/3) sqrt(2 kappa) <= 4.25e-4 and <= 8
    epsR2 = Fr(16, 3) ** 2 * 2 * KAPPA_HI
    check(epsR2 <= Fr(425, 10 ** 6) ** 2, "[D] eps_R")
    check(Fr(425, 10 ** 6) / 8 <= Fr(54, 10 ** 6), "[D] eps_R/8")
    # (beta + m^2 + eps/8) <= (1+beta)(1+m^2)
    for beta in (Fr(0), Fr(1, 10), Fr(1), Fr(10 ** 7)):
        for m in range(1, 30):
            check(beta + m * m + Fr(54, 10 ** 6) <= (1 + beta) * (1 + m * m),
                  "[D] denominator absorption")
    # Theorem G: certificate holds when Gamma <= G0 = 0.0111 C, all t >= 3.
    # need C (t-2) ln2 /(4 Gamma) - 1/2 >= (225/98)(t ln2 + ln64 + 1/2),
    # using lcm >= 3 is not needed: we keep the -1/2 explicitly and
    # use lcm^2 >= 1 in the divided form below.
    for t in [Fr(3), Fr(301, 100), Fr(4), Fr(10), Fr(100), Fr(10 ** 4)]:
        for lc in (3, 10, 10 ** 6):
            Gam = G0_COEF * C_CONST
            DBl = Gam / (lc * lc)
            n = C_CONST * (t - 2) * LN2_LO / (2 * DBl)
            n2 = (n - 1) / 2
            need = Fr(225, 98) * lc * lc * (t * LN2_HI + LN64_HI + Fr(1, 2))
            check(n2 >= need, "[D] Theorem G t=%s lcm=%d" % (float(t), lc))
    # G0 is not much below the exact threshold at t = 3
    ex = C_CONST * LN2_LO / (4 * (Fr(225, 98) * (3 * LN2_HI + LN64_HI + Fr(1, 2)) + Fr(1, 18)))
    check(G0_COEF * C_CONST <= ex <= Fr(1125, 100000) * C_CONST, "[D] G0 sharpness")
    # Corollary A, B^4 form: (1+beta)(L/N)(lcm/B^2)^2 <= Q_B suffices.
    # n2 >= (C c_B B^4 t/L - 1)/2, e >= c_A N/((1+beta) lcm^2);
    # n2 e >= t ln2 + ln 64 needed (ln(4k/delta), k <= 16).
    for t in [Fr(3), Fr(4), Fr(50), Fr(10 ** 4)]:
        for (L, N) in ((10 ** 9, 10 ** 9), (10 ** 9, 5 * 10 ** 8), (2, 1)):
            B = L + 1
            lc2 = Fr(B ** 4)
            onepb = QB_CLAIM * N / L
            e = CA * N / (onepb * lc2)
            n2 = (C_CONST * CB_LO * B ** 4 * t / L - 1) / 2
            check(n2 * e >= t * LN2_HI + LN64_HI,
                  "[D] Q_B t=%s L=%d N=%d" % (float(t), L, N))
    # Corollary A, two-point form: (1+beta) Gamma / N <= Q_LC = 4.2e-4 C.
    for t in [Fr(3), Fr(4), Fr(100)]:
        for (N, lc) in ((1, 3), (10 ** 6, 10 ** 12), (10 ** 9, 10 ** 30)):
            Gam = Fr(1)            # (1+beta) absorbs; take beta s.t. bound tight
            onepb = QLC_COEF * C_CONST * N / Gam
            DBl = Gam / lc ** 2
            n2 = (C_CONST * (t - 2) * LN2_LO / (2 * DBl) - 1) / 2
            e = CA * N / (onepb * lc ** 2)
            check(n2 * e >= t * LN2_HI + LN64_HI,
                  "[D] Q_LC t=%s N=%d" % (float(t), N))
    # (R2): marginal uncertified under the promise forces L lcm^2/B^4 > 5.5e8.
    # certified if (98/225) n2/lcm^2 >= t ln2 + ln64 + 1/2 with
    # n2 >= (C c_B B^4 t/L - 1)/2.  Check: if L lcm^2/B^4 <= 5.5e8 it holds.
    for t in [Fr(3), Fr(4), Fr(100)]:
        for B in (10 ** 9 + 1, 10 ** 15):
            lc2 = Fr(B ** 4)
            L = L_R2           # worst case at equality, lcm^2 = B^4
            n2 = (C_CONST * CB_LO * B ** 4 * t / L - 1) / 2
            check(Fr(98, 225) * n2 / lc2 >= t * LN2_HI + LN64_HI + Fr(1, 2),
                  "[D] (R2) t=%s" % float(t))
    # error budget of Theorem 5 at k = 16 (worst): 1/2 + 1/8 + 1/(8e) + 1/4 < 1
    e_lo = Fr(271828, 100000)
    check(Fr(1, 2) + Fr(15, 128) + Fr(15, 16) / (8 * e_lo) + Fr(15, 64) < 1,
          "[D] error budget")
    # t ln2 + ln(4k) <= 2.0794 t and t ln2 + ln(4k) + 1/2 <= 2.2462 t, t >= 3
    for t in [Fr(3), Fr(31, 10), Fr(10), Fr(1000)]:
        check(t * LN2_HI + LN64_HI <= Fr(207945, 100000) * t, "[D] 2.07945")
        check(t * LN2_HI + LN64_HI + Fr(1, 2) <= Fr(22462, 10000) * t, "[D] 2.2462")
    # Le Cam: sum min(P^n,Q^n) >= BC^{2n}/2 on random small laws
    rng = random.Random(77)
    for _ in range(40):
        k = rng.randint(2, 4)
        P = [rng.random() + 1e-3 for _ in range(k)]
        Q = [rng.random() + 1e-3 for _ in range(k)]
        sP, sQ = sum(P), sum(Q)
        P = [x / sP for x in P]
        Q = [x / sQ for x in Q]
        bc = sum(math.sqrt(a * b) for a, b in zip(P, Q))
        for n in (1, 2, 3, 4):
            s = 0.0
            for idx in itertools.product(range(k), repeat=n):
                pa = math.prod(P[i] for i in idx)
                qa = math.prod(Q[i] for i in idx)
                s += min(pa, qa)
            check(s >= bc ** (2 * n) / 2 - 1e-12, "[D] Le Cam")


# ---------------------------------------------------------------- [E]
def de_bruijn_binary(r):
    a = [0] * (2 * r + 1)
    seq = []

    def db(t, p):
        if t > r:
            if r % p == 0:
                seq.extend(a[1: p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return "".join("AC"[b] for b in seq)


def two_sided_e(S, g, L, J, f):
    """Certified two-sided exponent min_T Delta^2/(8 sigma_T^2 + 4/3 R Delta)."""
    st = Stat(J, L, f)
    D = DJ(S, g, L, J)
    dotD = sum(f.get(v, 0) * x for v, x in D.items())
    if dotD < 0:
        f = {v: -a for v, a in f.items()}
        st = Stat(J, L, f)
        dotD = -dotD
    if dotD == 0:
        return Fr(0), st
    Delta = st.nu * LAM ** st.m * dotD
    es = []
    for T in (S, g):
        s2 = st.sigma2_cert(T)
        es.append(Delta ** 2 / (8 * s2 + Fr(4, 3) * st.R * Delta))
    return min(es), st


def block_E():
    nE = 0
    # one-C pairs
    for L in (2, 3, 4, 5, 6):
        for h in range(L + 1, L + 9):
            S, g = "A" * (h - 1) + "C", "A" * h + "C"
            check(in_class(S, L) and in_class(g, L), "[E] one-C class")
            J = greedy_J(S, g, L)
            check(len(J) == 1, "[E] one-C greedy singleton")
            l = lcm(h, h + 1)
            D = DJ(S, g, L, J)
            fs = {v: int(x * l) for v, x in D.items() if x != 0}
            check(fs == {"C": 1, "A": -1}, "[E] one-C f_*")
            st = Stat(J, L, fs)
            check(st.var_W(S) == 4 * Fr(L, h) * (1 - Fr(L, h)), "[E] one-C VarW")
            e, _ = two_sided_e(S, g, L, J, fs)
            check(e >= Fr(12, 100) * L / l ** 2, "[E] one-C exponent L=%d h=%d" % (L, h))
            nE += 1
    # Theorem P pairs
    for r in (1, 2, 3):
        u = de_bruijn_binary(r)
        p = len(u)
        for L in range(r + 1, p + 1):
            if L < 2:
                continue
            for k in (2, 3):
                S = "T" + (u * k)[1:]
                g = "T" + (u * (k + 1))[1:]
                check(in_class(S, L) and in_class(g, L), "[E] P class")
                J = greedy_J(S, g, L)
                check(len(J) == 1, "[E] P greedy singleton")
                l = lcm(k * p, (k + 1) * p)
                D = DJ(S, g, L, J)
                fs = {v: int(x * l) for v, x in D.items() if x != 0}
                check(fs == {"T": 1, u[0]: -1}, "[E] P f_*")
                # the menu contains the contrast e_T - e_G
                cf = contrast("T", shift_letter("T", 3))
                check(cf == {"T": 1, "G": -1}, "[E] contrast T-G")
                e, st = two_sided_e(S, g, L, J, cf)
                check(e >= Fr(235, 1000) * L / l ** 2,
                      "[E] P exponent r=%d L=%d k=%d" % (r, L, k))
                check(st.var_W(S) <= Fr(1, 4), "[E] P VarW contrast")
                nE += 1
    return nE


# ---------------------------------------------------------------- [F]
def _spreads(S, L):
    """beta of f_* = e_T - e_A and of the contrast e_T - e_G for truth S."""
    h = len(S)
    out = []
    for vals in ([1 if c == "T" else (-1 if c == "A" else 0) for c in S],
                 [1 if c == "T" else 0 for c in S]):
        ext = vals + vals[:L]
        cur = sum(ext[:L])
        Ws = []
        for i in range(h):
            Ws.append(cur)
            cur += ext[i + L] - ext[i]
        mu = Fr(sum(Ws), h)
        var = sum((Fr(w) - mu) ** 2 for w in Ws) / h
        out.append(var / (L * 2))     # nu = L, Phi = 2
    return out


def block_F():
    # R-UN-10: beta is taken as the maximum over both truths S_k, S_{k+1}.
    rows = []
    prev = None
    for r in range(6, 17, 2):
        u = de_bruijn_binary(r)
        p = len(u)
        L = p // 4
        k = 2
        bS, cS = _spreads("T" + (u * k)[1:], L)
        bG, cG = _spreads("T" + (u * (k + 1))[1:], L)
        beta = max(bS, bG)
        betac = max(cS, cG)
        check(betac < Fr(1, 2 * k * p), "[F] contrast beta r=%d" % r)
        if prev is not None:
            check(beta > prev, "[F] beta(f_*) not increasing at r=%d" % r)
        prev = beta
        rows.append((r, L, float(beta), float(betac)))
    check(rows[-1][2] > 30, "[F] beta(f_*) at r=16 not large")
    return rows


# ---------------------------------------------------------------- [G]
def block_G():
    found = []
    for L, sigma, hmax in ((3, "AC", 9), (4, "AC", 10)):
        mem = {}
        for h in range(L, hmax + 1):
            for t in itertools.product(sigma, repeat=h):
                w = "".join(t)
                if w == canon(w) and in_class(w, L):
                    mem.setdefault(h, []).append(w)

        def lawk(w, kk):
            c = counts(w, kk)
            return {x: Fr(v, len(w)) for x, v in c.items()}

        for h1 in sorted(mem):
            for h2 in sorted(mem):
                if h2 <= h1:
                    continue
                for S in mem[h1]:
                    l1 = lawk(S, L - 1)
                    for g in mem[h2]:
                        if lawk(g, L - 1) == l1 and lawk(g, L) != lawk(S, L):
                            J = greedy_J(S, g, L)
                            check(J == [0, L - 1], "[G] J spans the read")
                            check(lcm(len(S), len(g)) <= 2 * len(g),
                                  "[G] lcm <= 2 max length")
                            found.append((L, S, g))
    check(any(x[0] == 4 for x in found), "[G] no L=4 example")
    return found


def main():
    pairs = make_pairs()
    block_A(pairs)
    block_BC(pairs)
    # mutations: half the Bernstein bound, or a 2x larger Theorem A
    # bound, must be violated somewhere (the checks are sensitive)
    check(BSTATS.get("mut_bern", 0) > 0, "[C] mutation half-bound not caught")
    check(BSTATS["minratioA"] < 2, "[B] mutation 2x Theorem A not caught")
    block_D()
    nE = block_E()
    rows = block_F()
    found = block_G()
    if FAIL:
        for f in FAIL[:50]:
            print("FAIL:", f)
        print("FAILED: %d of %d checks" % (len(FAIL), COUNT[0]))
        sys.exit(1)
    print("[B] pairs=%d statistics=%d N values=%s min ratio to Theorem A bound=%.4f"
          % (BSTATS["pairs"], BSTATS["stats"], sorted(BSTATS["Nvals"]),
             BSTATS["minratioA"]))
    print("[C] Bernstein comparisons=%d max exact/bound=%.3e; half-bound mutation violated %d times"
          % (BSTATS["bern"], BSTATS["maxbern"], BSTATS.get("mut_bern", 0)))
    print("[E] family instances=%d" % nE)
    print("[F] (r, L, beta(f_*), beta(e_T-e_G)):")
    for row in rows:
        print("    r=%2d L=%6d beta_f*=%9.3f beta_contrast=%.2e" % row)
    print("[G] cross-length class pairs with equal (L-1)-window laws: %d, e.g. %s"
          % (len(found), ", ".join("%s/%s(L=%d)" % (S, g, L)
                                   for L, S, g in found[:3] + [x for x in found if x[0] == 4][:2])))
    print("OK: %d checks passed" % COUNT[0])


if __name__ == "__main__":
    main()
