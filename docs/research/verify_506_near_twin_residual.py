#!/usr/bin/env python3
"""Verifier for near-twin-residual-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting
"OK:" on success and exits 1 on any failure.

Sections (see the note, section 6):
  [A] Morse-Hedlund for primitive circular words: p(n) >= min(n+1, h).
  [B] Lemma K: the first level k at which the window laws of two primitive
      circular words differ satisfies k <= gcd(|S|, |g|).
  [C] Lemma GJ: Lemma J's greedy separating set lies in the last k read
      positions and contains both of their ends (d = k - 1, N = L - k + 1).
  [D] Lemma DV: lcm D(x) = b c_S(x) - a c_g(x) is non-zero whenever a does
      not divide c_S(x); at most gcd(|S|, |g|) distinct windows of S have a
      positive count divisible by a.
  [E] Proposition E: S_a = A^a (A^{L-2} C)^a is in C_506(L), has
      (L-1)-spectrum a * (all ones), and lcm D for (S_a, S_{a+1}) is the
      stated product contrast; gcd of lengths is L, so (R2) fails.
  [F] Proposition E's chi-square bound, exactly (Fractions) on small cases;
      the uniform constant U; float Gamma table and D_B <= chi^2/2.
  [G] Constants: U < G0, the near-twin threshold a0, residual arithmetic,
      the one-C exponent constant of Corollary F'.
  [H] Equal-(L-1)-law cross-length class pairs over {A, C} up to length 12
      (L = 3, 4, 5): all have gcd of lengths >= L, greedy J = {1, L}.
  Mutations: each structural claim is weakened or strengthened by one
  step and must then fail on the data.
"""
import itertools
import math
import sys
from collections import Counter
from fractions import Fraction as F

CHECKS = 0
FAILS = []
# `--mutate`: assert the false strengthening k <= gcd - 1 of Lemma K in [B];
# the run must then end with FAILED and exit status 1.
MUTATE = "--mutate" in sys.argv[1:]


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


# ------------------------------------------------------------------ words
def windows(w, n):
    h = len(w)
    ww = w * (n // h + 2)
    return [ww[i:i + n] for i in range(h)]


def counts(w, n):
    return Counter(windows(w, n))


def is_primitive(w):
    return all(w[i:] + w[:i] != w for i in range(1, len(w)))


def necklaces(alpha, n):
    out = []
    for t in itertools.product(alpha, repeat=n):
        w = "".join(t)
        if w == min(w[i:] + w[:i] for i in range(n)) and is_primitive(w):
            out.append(w)
    return out


def laws_equal(cS, hS, cg, hg):
    if set(cS) != set(cg):
        return False
    return all(cS[x] * hg == cg[x] * hS for x in cS)


def first_diff_level(S, g, top):
    for n in range(1, top + 1):
        if not laws_equal(counts(S, n), len(S), counts(g, n), len(g)):
            return n
    return None


def marg(w, L, J):
    c = Counter()
    for x in windows(w, L):
        c["".join(x[j] for j in J)] += 1
    return c


def dj_nonzero(S, g, L, J):
    return not laws_equal(marg(S, L, J), len(S), marg(g, L, J), len(g))


def greedy_J(S, g, L):
    """Lemma J's greedy pass (0-based positions): drop i = 0..L-1 in turn
    whenever the remaining set still separates."""
    J = list(range(L))
    for i in range(L):
        Jp = [j for j in J if j != i]
        if Jp and dj_nonzero(S, g, L, Jp):
            J = Jp
    return J


# --------------------------------------------------------- BEST membership
def det_int(M):
    """Bareiss fraction-free determinant of an integer matrix."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def in_class(w, L):
    """Primitive with singleton L-spectrum fibre: T_r prod (outdeg-1)! ==
    prod m_e! (BEST, as in Lemma A of nstar8)."""
    if len(w) < L or not is_primitive(w):
        return False
    c = counts(w, L)
    verts = sorted({x[:-1] for x in c} | {x[1:] for x in c})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    out = [0] * n
    A = [[0] * n for _ in range(n)]
    for x, m in c.items():
        u, v = idx[x[:-1]], idx[x[1:]]
        out[u] += m
        A[u][v] += m
    lap = [[(out[i] if i == j else 0) - A[i][j] for j in range(n)]
           for i in range(n)]
    minor = [row[1:] for row in lap[1:]]
    ec = det_int(minor)
    for d in out:
        ec *= math.factorial(d - 1)
    prod = 1
    for m in c.values():
        prod *= math.factorial(m)
    return ec == prod


def brute_fibre_singleton(w, L, alpha):
    """Every circular word of length |w| over alpha with the same L-spectrum
    is a rotation of w (brute force)."""
    h = len(w)
    c = counts(w, L)
    rot = {w[i:] + w[:i] for i in range(h)}
    for t in itertools.product(alpha, repeat=h):
        u = "".join(t)
        if u not in rot and counts(u, L) == c:
            return False
    return True


# ------------------------------------------------------------------- [A]
def block_A():
    worst_tight = 0
    for alpha, top in (("AC", 14), ("ACG", 8), ("ACGT", 6)):
        for n in range(2, top + 1):
            for w in necklaces(alpha, n):
                h = len(w)
                for m in range(1, h + 1):
                    p = len(set(windows(w, m)))
                    check(p >= min(m + 1, h), "[A] Morse-Hedlund %s %d" % (w, m))
                    if p == min(m + 1, h):
                        worst_tight += 1
    check(worst_tight > 0, "[A] bound attained somewhere")


# ------------------------------------------------------------------- [B]
def pairs(alpha, top):
    words = [w for n in range(2, top + 1) for w in necklaces(alpha, n)]
    for i, S in enumerate(words):
        for g in words[i + 1:]:
            yield S, g


def block_B():
    tot = tight = mut = 0
    for alpha, top in (("AC", 11), ("ACG", 6)):
        for S, g in pairs(alpha, top):
            k = first_diff_level(S, g, min(len(S), len(g)))
            if k is None:
                continue
            tot += 1
            g0 = math.gcd(len(S), len(g))
            bound = g0 - 1 if MUTATE else g0
            check(k <= bound, "[B] Lemma K %s %s k=%d g0=%d" % (S, g, k, g0))
            if k == g0 and k >= 2:
                tight += 1
            if k > g0 - 1:
                mut += 1
    check(tot > 80000, "[B] pair count %d" % tot)
    check(tight > 0, "[B] tight cases exist")
    check(mut > 0, "[B] mutation k <= g0 - 1 must fail")
    return tot, tight, mut


# --------------------------------------------------------------- [C], [D]
def block_CD():
    nC = nD = mutC = mutD = 0
    supp_frac_min = 1.0
    for alpha, top in (("AC", 9), ("ACG", 5)):
        for S, g in pairs(alpha, top):
            h, hp = len(S), len(g)
            g0 = math.gcd(h, hp)
            a, b = h // g0, hp // g0
            for L in range(2, min(h, hp) + 1):
                cS, cg = counts(S, L), counts(g, L)
                if laws_equal(cS, h, cg, hp):
                    continue
                k = first_diff_level(S, g, L)
                # [C]
                J = greedy_J(S, g, L)
                nC += 1
                check(min(J) == L - k and max(J) == L - 1,
                      "[C] greedy J location %s %s L=%d J=%s k=%d"
                      % (S, g, L, J, k))
                if not min(J) >= L - k + 1:   # mutated claim: J in last k-1
                    mutC += 1
                # [D]
                nD += 1
                aligned = 0
                ns = 0
                for x, c in cS.items():
                    lD = b * c - a * cg.get(x, 0)
                    if c % a != 0:
                        check(lD != 0, "[D] DV S-side %s %s %s" % (S, g, x))
                    else:
                        aligned += 1
                    if lD != 0:
                        ns += 1
                for x, c in cg.items():
                    lD = b * cS.get(x, 0) - a * c
                    if c % b != 0:
                        check(lD != 0, "[D] DV g-side %s %s %s" % (S, g, x))
                check(aligned <= g0, "[D] aligned count %s %s" % (S, g))
                if aligned > g0 - 1:
                    mutD += 1
                supp_frac_min = min(supp_frac_min, ns / len(cS))
    check(nC > 1000, "[C] count")
    check(mutC == nC, "[C] mutated claim (J in last k-1) fails every case")
    check(mutD > 0, "[D] mutation aligned <= g0 - 1 must fail")
    return nC, nD, mutD


# ------------------------------------------------------------------- [E]
def S_fam(a, L):
    return "A" * a + ("A" * (L - 2) + "C") * a


def lcmD_family(a, L):
    """Stated lcm D for (S_a, S_{a+1}): -(e_A - e_C) x e_{A^{L-2}} x
    (e_A - e_C)."""
    mid = "A" * (L - 2)
    return {"A" + mid + "A": -1, "A" + mid + "C": 1,
            "C" + mid + "A": 1, "C" + mid + "C": -1}


def block_E():
    nmem = 0
    mut = 0
    for L in range(3, 9):
        for a in range(1, 13):
            w = S_fam(a, L)
            check(len(w) == a * L, "[E] length")
            check(in_class(w, L), "[E] S_a in C_506(L) L=%d a=%d" % (L, a))
            nmem += 1
            c1 = counts(w, L - 1)
            check(len(c1) == L and all(v == a for v in c1.values()),
                  "[E] (L-1)-spectrum a*1 L=%d a=%d" % (L, a))
            if a >= 2:
                b = a + 1
                wb = S_fam(b, L)
                cS, cg = counts(w, L), counts(wb, L)
                lD = {x: b * cS.get(x, 0) - a * cg.get(x, 0)
                      for x in set(cS) | set(cg)}
                lD = {x: v for x, v in lD.items() if v != 0}
                check(lD == lcmD_family(a, L), "[E] lcm D L=%d a=%d" % (L, a))
                g0 = math.gcd(a * L, b * L)
                check(g0 == L, "[E] gcd of lengths")
                lcm = a * b * L
                B = b * L
                check(F(L * lcm * lcm, B ** 4) <= F(1, L), "[E] R2 quantity")
                # first differing level is L, greedy J = {1, L}
                check(first_diff_level(w, wb, L) == L, "[E] k = L")
                if L <= 6 and a <= 4:
                    check(greedy_J(w, wb, L) == [0, L - 1], "[E] J = {1,L}")
                # mutation: claim the spectrum is (a+1)*1
                if any(v != a + 1 for v in c1.values()):
                    mut += 1
    # brute-force fibres on small instances
    for L, a in ((3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)):
        check(brute_fibre_singleton(S_fam(a, L), L, "ACGT" if a * L <= 8
                                    else "AC"),
              "[E] brute fibre L=%d a=%d" % (L, a))
    check(mut > 0, "[E] mutation")
    return nmem


# ------------------------------------------------------------------- [F]
KAA = F(19, 20)
KCA = F(1, 60)          # K(C | A) = K(A | C)
LAM = F(14, 15)


def brackets(L, b):
    """Exact lower brackets of Proposition E for (y1, yL) in {A,C}^2."""
    def K(y, x):
        return KAA if y == x else KCA
    w = {("A", "A"): b - 1, ("A", "C"): 1, ("C", "A"): 1, ("C", "C"): b - 1}
    out = {}
    for y1 in "AC":
        for yL in "AC":
            Q = sum(F(m) * K(y1, u) * K(yL, v) for (u, v), m in w.items())
            out[(y1, yL)] = Q / b + K(y1, "A") * K(yL, "A") * F(L - 2, 57)
    return out


def alpha_beta():
    """(alpha, beta) per (y1, yL): bracket >= alpha + beta (L - 2), b >= 2."""
    return {("A", "A"): (KAA ** 2 / 2, KAA ** 2 / 57),
            ("A", "C"): (KAA * KCA, KAA * KCA / 57),
            ("C", "A"): (KAA * KCA, KAA * KCA / 57),
            ("C", "C"): (KAA ** 2 / 2, KCA ** 2 / 57)}


def U_const():
    s = F(0)
    for al, be in alpha_beta().values():
        s += max(F(3) / (al + be), 1 / be)
    return LAM ** 4 * s / 2, s


def exact_qint(w, L):
    """N(y) with q(y) = N(y) / (|w| 60^L)."""
    c = counts(w, L)
    out = {}
    for y in itertools.product("ACGT", repeat=L):
        s = 0
        for x, m in c.items():
            mm = sum(1 for u, v in zip(x, y) if u != v)
            s += m * 57 ** (L - mm)
        out[y] = s
    return out


def block_F():
    U, s = U_const()
    # alpha/beta are lower bounds of the exact brackets for b >= 2, L >= 3
    for L in (3, 4, 7, 50, 10 ** 6):
        for b in (2, 3, 10, 10 ** 9):
            br = brackets(L, b)
            for key, (al, be) in alpha_beta().items():
                check(br[key] >= al + be * (L - 2), "[F] bracket lb")
                check(F(L) / br[key] <= max(F(3) / (al + be), 1 / be),
                      "[F] sup over L")
    # exact chi-square on small cases
    for L, a in ((3, 2), (3, 3), (3, 5), (4, 2), (4, 3), (5, 2)):
        b = a + 1
        wa, wb = S_fam(a, L), S_fam(b, L)
        Na, Nb = exact_qint(wa, L), exact_qint(wb, L)
        ha, hb = len(wa), len(wb)
        den = 60 ** L
        chi = F(0)
        for y in Na:
            qa = F(Na[y], ha * den)
            qb = F(Nb[y], hb * den)
            chi += (qa - qb) ** 2 / qb
        lcm = a * b * L
        br = brackets(L, b)
        bound = LAM ** 4 * sum(F(L) / v for v in br.values())
        check(chi * lcm * lcm <= bound, "[F] chi2 bound L=%d a=%d" % (L, a))
        check(chi * lcm * lcm <= 2 * U, "[F] chi2 <= 2U")
        # mutation: a bound 50 times smaller fails
        check(chi * lcm * lcm > bound / 50, "[F] mutation /50 must fail")
    # float table and D_B <= chi^2 / 2
    table = []
    for L in (3, 4, 5, 6):
        for a in (2, 8, 32):
            b = a + 1
            wa, wb = S_fam(a, L), S_fam(b, L)
            Na, Nb = exact_qint(wa, L), exact_qint(wb, L)
            den = 60.0 ** L
            BC = chi = 0.0
            for y in Na:
                qa = Na[y] / (len(wa) * den)
                qb = Nb[y] / (len(wb) * den)
                BC += math.sqrt(qa * qb)
                chi += (qa - qb) ** 2 / qb
            DB = -math.log(BC)
            lcm = a * b * L
            check(DB <= chi / 2 * (1 + 1e-9), "[F] D_B <= chi2/2")
            check(DB * lcm * lcm <= float(U), "[F] Gamma <= U")
            table.append((L, a, DB * lcm * lcm))
    return U, s, table


# ------------------------------------------------------------------- [G]
LN2_LO = F(6931471805599453, 10 ** 16)
V5 = F(45472, 855)
CC = F(3 * 10 ** 14)


def block_G(U):
    kappa_lo = F(1808, 100) / (CC * (LN2_LO + F(1, 10 ** 15)) / (684 * V5))
    G0 = F(111, 10000) * CC
    check(U < G0, "[G] U < G0")
    check(U < F(81000), "[G] U < 81000")
    # near-twin threshold: U (a+1) < kappa a^2 (B = (a+1) L, lcm = a(a+1)L)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi) // 2
        if U * (mid + 1) < kappa_lo * mid * mid:
            hi = mid
        else:
            lo = mid + 1
    a0 = lo
    check(U * (a0 + 1) < kappa_lo * a0 * a0, "[G] a0 works")
    check(not (U * a0 < kappa_lo * (a0 - 1) ** 2), "[G] a0 minimal")
    check(2 * 10 ** 13 < a0 < 10 ** 14, "[G] a0 range")
    # Corollary F' (one-C pairs): 4 lam^2 / (8 + 8/L + (16/3) lam) >= 0.205
    for L in (2, 3, 10, 10 ** 9):
        check(4 * LAM ** 2 / (8 + F(8, L) + F(16, 3) * LAM) >= F(205, 1000),
              "[G] one-C exponent L=%d" % L)
    # residual arithmetic: g0^2 < L/5.5e8; k - 1 < g0; L/N < 1 + 2e-9
    T = F(55 * 10 ** 7)
    for L in (551 * 10 ** 6, 10 ** 9, 10 ** 12, 10 ** 20):
        g0max = math.isqrt(int(F(L) / T))      # g0 <= isqrt(L/5.5e8)
        k = g0max
        N = L - k + 1
        check(F(L, N) < 1 + F(2, 10 ** 9), "[G] L/N L=%d" % L)
        # a >= L/g0 > 5.5e8 when g0 >= 1
        check(F(L, max(g0max, 1)) > T, "[G] quotients large L=%d" % L)
    return float(kappa_lo), a0


# ------------------------------------------------------------------- [H]
def block_H():
    found = []
    words = [w for n in range(2, 13) for w in necklaces("AC", n)]
    for L in (3, 4, 5):
        mem = [w for w in words if len(w) >= L and in_class(w, L)]
        for i, S in enumerate(mem):
            for g in mem[i + 1:]:
                if len(S) == len(g):
                    continue
                if not laws_equal(counts(S, L - 1), len(S),
                                  counts(g, L - 1), len(g)):
                    continue
                if laws_equal(counts(S, L), len(S), counts(g, L), len(g)):
                    continue
                g0 = math.gcd(len(S), len(g))
                check(g0 >= L, "[H] g0 >= L %s %s" % (S, g))
                found.append((L, S, g, len(S) // g0, len(g) // g0))
                if len(S) + len(g) <= 18:
                    check(greedy_J(S, g, L) == [0, L - 1], "[H] J={1,L}")
    check(len(found) >= 60, "[H] at least the review's 60 pairs (%d)"
          % len(found))
    fam = {S_fam(a, 3) for a in range(1, 5)}
    canon = {min(w[i:] + w[:i] for i in range(len(w))) for w in fam}
    check(any(S in canon and g in canon for (L, S, g, _, _) in found
              if L == 3), "[H] family pairs appear")
    return found


def main():
    block_A()
    tot, tight, mutB = block_B()
    nC, nD, mutD = block_CD()
    nmem = block_E()
    U, s, table = block_F()
    kap, a0 = block_G(U)
    found = block_H()
    quot = sorted({(x[3], x[4]) for x in found})
    print("[B] pairs %d, tight k = g0 >= 2: %d, mutation hits %d"
          % (tot, tight, mutB))
    print("[C]/[D] (pair, L) cases %d, aligned-count mutation hits %d"
          % (nC, mutD))
    print("[E] family members checked %d" % nmem)
    print("[F] U = %.1f (sum of sups %.1f); Gamma table:" % (float(U), float(s)))
    for L, a, G in table:
        print("    L=%d a=%2d Gamma=%.3f" % (L, a, G))
    print("[G] kappa >= %.4e, near-twin from a0 = %d" % (kap, a0))
    print("[H] %d equal-(L-1)-law class pairs, quotients %s" % (len(found), quot))
    if FAILS:
        for m in FAILS[:20]:
            print("FAIL:", m)
        print("FAILED: %d of %d checks" % (len(FAILS), CHECKS))
        sys.exit(1)
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
