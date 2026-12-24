#!/usr/bin/env python3
"""Verifier for cross-length-near-twin-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting
"OK:" and exits 0 when every check passes, otherwise prints the failures
and exits 1.

Blocks
  [A] BEST membership test against brute-force fibres (small words).
  [B] Theorem P (periodic-background family): membership, distinct-window
      count p+L, the exact difference D = (delta - r)/lcm, and the exact
      chi-square bound chi2(q_S||q_g) <= L v5/(k^3 (k+1) p), plus
      D_B <= chi2/2, on every small instance.
  [C] Corollary P: explicit large parameters (L = 400, r = 30) and
      (L = 10^9, r = 60): near-twin inequality in exact rational arithmetic,
      B L > 1.377e8, Guard T fails for some n allowed by the promise
      (using Lemma U's upper bound on N*), and distinct windows / L.
  [D] Lemma J (any inclusion-minimal separating coordinate set): on
      class pairs of different and equal lengths, the greedy J is
      inclusion-minimal, 2^|J| <= |supp D_J| <= h + h', and the exact
      noisy J-marginal TV is >= (2 lambda)^|J| / (2 lcm).  Mutation: the
      same bound with J = all L coordinates (no minimality) must fail.
  [E] Constants of Theorem M (the threshold L1), Lemma CAP and Lemma U, and
      Lemma U's union bound checked by enumeration on a tiny class.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as F

FAIL = []
COUNT = [0]


def check(cond, msg):
    COUNT[0] += 1
    if not cond:
        FAIL.append(msg)


LAM = F(14, 15)
V5 = F(45472, 855)
SIG4 = "ACGT"


# ---------------------------------------------------------------- words
def cyc_windows(w, L):
    h = len(w)
    ww = w + w[: L]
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
    d = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            d = -d
        d *= A[col][col]
        inv = 1 / A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] * inv
                for cc in range(col, n):
                    A[r][cc] -= f * A[col][cc]
    return d


def in_class(w, L):
    """Primitive and singleton-fibre at level L, via BEST: ec == prod m_x!."""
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
    # Laplacian minor (remove vertex 0) counts arborescences toward vertex 0
    Lap = [[F((outdeg[i] if i == j else 0) - A[i][j]) for j in range(n)]
           for i in range(n)]
    minor = [row[1:] for row in Lap[1:]]
    tw = det_fraction(minor) if n > 1 else F(1)
    ec = tw
    for d in outdeg:
        ec *= math.factorial(d - 1)
    prod = 1
    for m in c.values():
        prod *= math.factorial(m)
    return ec == prod


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


# ---------------------------------------------------------------- read laws
def mm(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def read_law_int(w, L, sigma=SIG4):
    """N(y) = sum_phi 57^(L - mm); q(y) = N(y)/(h 60^L)."""
    wins = cyc_windows(w, L)
    out = {}
    for y in itertools.product(sigma, repeat=L):
        y = "".join(y)
        out[y] = sum(57 ** (L - mm(y, x)) for x in wins)
    return out


def marg_counts(w, L, J):
    c = {}
    for x in cyc_windows(w, L):
        v = "".join(x[j] for j in J)
        c[v] = c.get(v, 0) + 1
    return c


def DJ_nonzero(cS, hS, cg, hg):
    keys = set(cS) | set(cg)
    return any(hg * cS.get(v, 0) != hS * cg.get(v, 0) for v in keys)


def greedy_J(S, g, L):
    J = list(range(L))
    for i in range(L):
        Jp = [j for j in J if j != i]
        if not Jp:
            continue
        if DJ_nonzero(marg_counts(S, L, Jp), len(S),
                      marg_counts(g, L, Jp), len(g)):
            J = Jp
    return J


def noisy_marg_TV(S, g, L, J):
    """Exact TV between the J-marginals of q_S and q_g."""
    m = len(J)
    cS, cg = marg_counts(S, L, J), marg_counts(g, L, J)
    hS, hg = len(S), len(g)
    tot = F(0)
    for v in itertools.product(SIG4, repeat=m):
        v = "".join(v)
        nS = sum(c * 57 ** (m - mm(v, x)) for x, c in cS.items())
        ng = sum(c * 57 ** (m - mm(v, x)) for x, c in cg.items())
        tot += abs(F(nS, hS) - F(ng, hg))
    return tot / (2 * 60 ** m)


# ---------------------------------------------------------------- [A]
def block_A():
    for sigma, hmax in (("ACGT", 6), ("AC", 9)):
        for L in (2, 3):
            for h in range(L, hmax + 1):
                groups = {}
                for t in itertools.product(sigma, repeat=h):
                    w = "".join(t)
                    key = tuple(sorted(counts(w, L).items()))
                    groups.setdefault(key, set()).add(canon(w))
                for t in itertools.product(sigma, repeat=h):
                    w = "".join(t)
                    if w != canon(w):
                        continue
                    key = tuple(sorted(counts(w, L).items()))
                    brute = is_primitive(w) and len(groups[key]) == 1
                    check(in_class(w, L) == brute,
                          "[A] BEST vs brute %s L=%d" % (w, L))


# ---------------------------------------------------------------- [B]
def de_bruijn_binary(r):
    """Binary de Bruijn sequence of order r over {A,C} (length 2^r)."""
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


def family(u, k):
    w = u * k
    return "T" + w[1:]


def block_B():
    inst = 0
    for L in (2, 3, 4, 5):
        for r in range(1, L):
            u = de_bruijn_binary(r)
            p = len(u)
            if p < L:
                continue
            # cyclic (L-1)-windows of u^infty distinct
            wins = cyc_windows(u * (L // p + 2), L - 1)[:p]
            check(len(set(wins)) == p, "[B] u windows distinct r=%d" % r)
            for k in (2, 3):
                S, g = family(u, k), family(u, k + 1)
                h, hp = len(S), len(g)
                inst += 1
                check(in_class(S, L), "[B] S in class %s L=%d" % (S, L))
                check(in_class(g, L), "[B] g in class %s L=%d" % (g, L))
                check(len(counts(S, L)) == p + L, "[B] distinct S")
                check(len(counts(g, L)) == p + L, "[B] distinct g")
                lcm = k * (k + 1) * p
                check(h * hp // math.gcd(h, hp) == lcm, "[B] lcm")
                # D = (delta - r)/lcm, delta = windows covering pos 0
                cS, cg = counts(S, L), counts(g, L)
                base = counts(u * k, L)
                delta = {}
                rem = {}
                ww = S + S[:L]
                wu = (u * k) + (u * k)[:L]
                for st in range(h - L + 1, h + 1):
                    st %= h
                    xd = ww[st: st + L]
                    xr = wu[st: st + L]
                    delta[xd] = delta.get(xd, 0) + 1
                    rem[xr] = rem.get(xr, 0) + 1
                check(sum(delta.values()) == L and len(delta) == L,
                      "[B] delta size")
                keys = set(cS) | set(cg) | set(delta) | set(rem)
                ok = all(F(cS.get(x, 0), h) - F(cg.get(x, 0), hp) ==
                         F(delta.get(x, 0) - rem.get(x, 0), lcm)
                         for x in keys)
                check(ok, "[B] D formula %s" % S)
                if L <= 5:
                    NS, Ng = read_law_int(S, L), read_law_int(g, L)
                    den = 60 ** L
                    chi2 = F(0)
                    BC = 0.0
                    for y in NS:
                        qS, qg = F(NS[y], h * den), F(Ng[y], hp * den)
                        chi2 += (qS - qg) ** 2 / qg
                        BC += math.sqrt(float(qS) * float(qg))
                    bound = L * V5 / (k ** 3 * (k + 1) * p)
                    check(chi2 <= bound, "[B] chi2 bound %s L=%d" % (S, L))
                    DB = -math.log(BC) if BC < 1 else 0.0
                    check(DB <= float(chi2) / 2 * (1 + 1e-9) + 1e-15,
                          "[B] D_B <= chi2/2")
                    B_ratio.append(float(chi2 / bound))
    check(inst >= 12, "[B] instance count %d" % inst)
    return inst


B_ratio = []


# ---------------------------------------------------------------- [C]
LN2_HI = F(6931471806, 10 ** 10)
LN2_LO = F(6931471805, 10 ** 10)
C_CONST = 3 * 10 ** 14


def kappa_lo():
    # kappa = 18.08 / (C c_B), c_B = ln2/(684 v5)  => kappa = 18.08*684*v5/(C ln2)
    return F(1808, 100) * 684 * V5 / (C_CONST * LN2_HI)


def NstarUB(B, t, ln2=LN2_HI):
    # Lemma U: N* <= (225/98) B^4 (ln|C_B| + t ln2) + 1, |C_B| <= (4/3) 4^B
    ln43 = F(2877, 10 ** 4)  # > ln(4/3) = 0.28768...
    ln4 = 2 * ln2
    return F(225, 98) * B ** 4 * (B * ln4 + ln43 + t * ln2) + 1


def block_C():
    kap = kappa_lo()
    for (L, r) in ((400, 30), (10 ** 9, 60)):
        p = 2 ** r
        check(p >= L and r <= L - 1, "[C] p>=L, r<=L-1")
        k = int(F(9, 8) * V5 * p * p / kap) + 2
        B = (k + 1) * p
        # near-twin: L v5 /(2 k^3 (k+1) p) < kappa_lo * L / B^3
        lhs = L * V5 / (2 * k ** 3 * (k + 1) * p)
        rhs = kap * L / F(B) ** 3
        check(lhs < rhs, "[C] near-twin inequality L=%d" % L)
        check(B * L > F(1377, 10) * 10 ** 6, "[C] BL > 1.377e8")
        # Guard T can fail: C * N*UB < 4^L (B+1); compare via bit length
        ub = C_CONST * NstarUB(B, 3)
        ubi = ub.numerator // ub.denominator + 1
        check(ubi.bit_length() < 2 * L, "[C] open regime nonempty L=%d" % L)
        # (also t up to 100)
        ub100 = C_CONST * NstarUB(B, 100)
        check((ub100.numerator // ub100.denominator + 1).bit_length() < 2 * L,
              "[C] open regime t=100")
        C_info.append((L, r, p, k, B, (p + L) / L,
                       float(math.log10(B))))


C_info = []


# ---------------------------------------------------------------- [D]
def block_D():
    rnd = random.Random(506)
    members = {}
    for L in (2, 3):
        mem = []
        for h in range(L, 7 if L == 2 else 8):
            for t in itertools.product("ACG", repeat=h):
                w = "".join(t)
                if w == canon(w) and in_class(w, L):
                    mem.append(w)
        members[L] = mem
    tested = 0
    cross = 0
    worst = None
    mutation_fail = 0
    for L in (2, 3):
        mem = members[L]
        pairs = [(a, b) for a in mem for b in mem if a < b]
        rnd.shuffle(pairs)
        for (S, g) in pairs[:350]:
            h, hp = len(S), len(g)
            lcm = h * hp // math.gcd(h, hp)
            J = greedy_J(S, g, L)
            cS, cg = marg_counts(S, L, J), marg_counts(g, L, J)
            check(DJ_nonzero(cS, h, cg, hp), "[D] D_J != 0")
            for i in J:
                Jp = [j for j in J if j != i]
                if Jp:
                    check(not DJ_nonzero(marg_counts(S, L, Jp), h,
                                         marg_counts(g, L, Jp), hp),
                          "[D] minimality")
            supp = sum(1 for v in set(cS) | set(cg)
                       if hp * cS.get(v, 0) != h * cg.get(v, 0))
            m = len(J)
            check(2 ** m <= supp <= h + hp, "[D] support %s %s" % (S, g))
            tv = noisy_marg_TV(S, g, L, J)
            bnd = (2 * LAM) ** m / (2 * lcm)
            check(tv >= bnd, "[D] TV_J bound %s %s J=%s" % (S, g, J))
            ratio = tv / bnd
            if worst is None or ratio < worst[0]:
                worst = (ratio, S, g, J)
            # mutation: J = all coordinates with exponent L (no minimality)
            Jall = list(range(L))
            if len(J) < L:
                tva = noisy_marg_TV(S, g, L, Jall)
                if tva < (2 * LAM) ** L / (2 * lcm):
                    mutation_fail += 1
            tested += 1
            if h != hp:
                cross += 1
    check(mutation_fail > 0, "[D] mutation (no minimality) should fail")
    D_info.append((tested, cross, float(worst[0]), worst[1], worst[2],
                   worst[3], mutation_fail))


D_info = []


# ---------------------------------------------------------------- [E]
def block_E():
    # Theorem M threshold: need (49/225) C c_B t / L >= t ln2 + ln(2k) + 1/2
    # (plus a negligible -49/225 B^-4 term).  Uniform constant 2.0150 t.
    for t in range(3, 301):
        for k in range(1, 17):
            need = t * LN2_HI + F(math.log(2 * k) + 1e-12) + F(1, 2)
            check(need <= F(2016, 1000) * t, "[E] 2.016 t bound")
    cB_lo = LN2_LO / (684 * V5)
    L1 = F(49, 225) * C_CONST * cB_lo / F(202, 100)
    E_info.append(float(L1))
    check(L1 > 6 * 10 ** 8, "[E] L1 > 6e8")
    # slack 0.004 t >= 0.012 absorbs the -(49/225)/B^4 term (B >= 3)
    check(F(4, 1000) * 3 > F(49, 225) / 81, "[E] slack for B^-4 term")
    # Lemma CAP: Chernoff at theta = ln 2 gives exponent (2 ln 2 - 1) > 1/3
    check(2 * LN2_LO - 1 > F(1, 3), "[E] Lemma CAP constant")
    # Lemma U by exact enumeration: tiny class L=2, lengths 2..3 over ACGT,
    # n = 1, 2 reads: MLE (ties against S) error <= sum_g BC^n.
    L = 2
    mem = []
    for h in (2, 3):
        for t in itertools.product(SIG4, repeat=h):
            w = "".join(t)
            if w == canon(w) and in_class(w, L):
                mem.append(w)
    laws = {}
    for w in mem:
        N = read_law_int(w, L)
        laws[w] = {y: N[y] / (len(w) * 60.0 ** L) for y in N}
    ys = list(laws[mem[0]].keys())
    for n in (1, 2):
        for S in mem[:12]:
            err = 0.0
            for yy in itertools.product(ys, repeat=n):
                pS = math.prod(laws[S][y] for y in yy)
                if any(math.prod(laws[g][y] for y in yy) >= pS
                       for g in mem if g != S):
                    err += pS
            ub = sum(sum(math.sqrt(laws[S][y] * laws[g][y]) for y in ys) ** n
                     for g in mem if g != S)
            check(err <= ub * (1 + 1e-9), "[E] Lemma U union bound")
    E_info.append(len(mem))


E_info = []


def main():
    block_A()
    inst = block_B()
    block_C()
    block_D()
    block_E()
    if FAIL:
        for f in FAIL[:40]:
            print("FAIL:", f)
        print("FAILED: %d of %d checks" % (len(FAIL), COUNT[0]))
        sys.exit(1)
    print("[B] %d family instances; chi2/bound ratios in [%.3f, %.3f]"
          % (inst, min(B_ratio), max(B_ratio)))
    for (L, r, p, k, B, dr, lgB) in C_info:
        print("[C] L=%d r=%d p=2^%d k~10^%.1f B~10^%.1f distinct/L=%.3g"
              % (L, r, r, math.log10(k), lgB, dr))
    t, c, w, S, g, J, mf = D_info[0]
    print("[D] %d pairs (%d cross-length); min TV_J/bound = %.4f (%s vs %s, J=%s);"
          " mutation fails on %d pairs" % (t, c, w, S, g, J, mf))
    print("[E] L1 = %.4g; Lemma U tiny class size %d" % (E_info[0], E_info[1]))
    print("OK: %d checks passed" % COUNT[0])


if __name__ == "__main__":
    main()
