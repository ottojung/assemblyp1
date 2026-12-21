#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-tb2-506.md (#506 milestone 2, leaf O1).

Standard library only; exact integers and Fractions; no floating point in any
decision.  The check total is pinned in CHECKS_PINNED and asserted at the end.
Every block failure is fatal (AssertionError).  Block [F] reruns semantic
mutations: each mutated datum must be rejected where the true datum is
accepted.

Blocks
  [A] the centered kernels G_1^v, G_2^v: the closed form against the double
      sum at every x and every pair of a pinned letter family, the exact
      maximum mu = 1935/3136, mu < V and the four kernel values;
  [B] the isolation identity N_v = N_phi on two pinned instances, one with
      r0 < L and the L = 3, r0 = L instance of the tbdec note, after
      asserting that every marginal below r0 vanishes;
  [C] the chain rational form against the direct covariance formula at every
      k, the exact chain maximum pinned, and Sigma(k) <= mu^r at every k;
  [D] the L = 400 constants, the exact crossovers and their sharpness;
  [E] the L = 465 comparison of the previous full-window route;
  [F] semantic mutations.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- constants
V = Fraction(3307, 3136)          # regime constant
MU = Fraction(1935, 3136)         # centered kernel bound
CP = 1252698796                  # C'
ALPHABET = (0, 1, 2, 3)


def g1(x, a):
    return 1 if x == a else 0


def g2(x, a, b):
    """G_2(x; a, b) of x10-o1-jp Lemma 2.1."""
    if a == b:
        return V if x == a else Fraction(59, 3136)
    return Fraction(-57, 3136) if x in (a, b) else Fraction(-1, 3136)


def centered(phi):
    """The centered product weight: v_i(a) = 1[a = phi(i)] - 1/4."""
    return [[Fraction(1 if a == phi[i] else 0) - Fraction(1, 4)
             for a in ALPHABET] for i in range(len(phi))]


def Q_of(v, i, j):
    return sum(v[i][a] * v[j][a] for a in ALPHABET)


# ---------------------------------------------------------------- word tools
def windows(X, L):
    n = len(X)
    return [tuple(X[(x + t) % n] for t in range(L)) for x in range(n)]


def window_counter(X, L):
    return Counter(windows(X, L))


def pattern_counter(X, A):
    n = len(X)
    return Counter(tuple(X[(x + a) % n] for a in A) for x in range(n))


def pattern_count(X, A, phi):
    return pattern_counter(X, A)[phi]


def is_simple_cycle(C, L):
    verts = windows(C, L - 1)
    return len(set(verts)) == len(verts)


def is_primitive(X):
    n = len(X)
    for d in range(1, n):
        if n % d == 0 and all(X[x] == X[x % d] for x in range(n)):
            return False
    return True


def offset_sets(r, size):
    return [t for t in _combinations(tuple(range(r)), size)]


def _combinations(pool, r):
    pool = list(pool)
    if r == 0:
        yield ()
        return
    for i in range(len(pool)):
        for rest in _combinations(pool[i + 1:], r - 1):
            yield (pool[i],) + rest


def separating_data(S, C, L):
    h, p = len(S), len(C)
    for r in range(1, L + 1):
        for A in offset_sets(L, r):
            cs, cc = pattern_counter(S, A), pattern_counter(C, A)
            for phi in set(cs) | set(cc):
                if p * cs[phi] != h * cc[phi]:
                    return r, A, phi
    return None, None, None


def difference_windows(S, C, L):
    h, p = len(S), len(C)
    cs, cc = window_counter(S, L), window_counter(C, L)
    out = Counter()
    for e in set(cs) | set(cc):
        val = Fraction(cs[e]) - Fraction(h, p) * cc[e]
        if val != 0:
            out[e] = val
    return out


def F_weight(X, A, v):
    return sum(prod(v[i][X[(x + a) % len(X)]] for i, a in enumerate(A))
               for x in range(len(X)))


def prod(it):
    out = Fraction(1)
    for z in it:
        out *= z
    return out


def numerator(S, C, A, phi):
    return abs(len(C) * pattern_count(S, A, phi)
               - len(S) * pattern_count(C, A, phi))


# ================================================================ block [A]
def block_A():
    phi = (0, 1, 2, 0, 3)          # pinned pattern of degree 5
    v = centered(phi)
    r = len(phi)
    Q = {(i, j): Q_of(v, i, j) for i in range(r) for j in range(r)}
    for (i, j), val in Q.items():
        check(val == (Fraction(3, 4) if (i == j or phi[i] == phi[j])
                      else Fraction(-1, 4)), "Q value")
    seen_max = Fraction(0)
    values = set()
    for x in ALPHABET:
        for i in range(r):
            check(sum(v[i][a] * g1(x, a) for a in ALPHABET) == v[i][x],
                  "G1 closed form")
            check(abs(v[i][x]) <= Fraction(3, 4), "G1 bound")
            for j in range(r):
                direct = sum(v[i][a] * v[j][b] * g2(x, a, b)
                             for a in ALPHABET for b in ALPHABET)
                closed = (Fraction(15, 14) * v[i][x] * v[j][x]
                          + Fraction(15, 784) * Q[i, j])
                check(direct == closed, "G2 closed form")
                values.add(closed)
                seen_max = max(seen_max, abs(closed))
    check(seen_max == MU, "exact kernel maximum is mu")
    check(MU < V, "mu < V")
    check(values == {MU, Fraction(-645, 3136), Fraction(195, 3136),
                     Fraction(255, 3136)}, "the four kernel values")


# ================================================================ block [B]
def block_B():
    # --- pinned instance with r0 < L
    L = 3
    S = list(map(int, "0011"))
    C = list(map(int, "01"))
    check(len(S) == 4 and len(C) == 2, "instance lengths")
    check(is_simple_cycle(C, L) and is_primitive(C), "instance C simple")
    check(is_primitive(S), "instance S primitive")
    r0, A, phi = separating_data(S, C, L)
    check((r0, A, phi) == (2, (0, 1), (0, 1)), "instance r0 pinned")
    h, p = len(S), len(C)
    for r in range(1, r0):
        for B in offset_sets(L, r):
            for psi in set(pattern_counter(S, B)) | set(pattern_counter(C, B)):
                check(p * pattern_count(S, B, psi)
                      == h * pattern_count(C, B, psi), "marginal below r0")
    E = difference_windows(S, C, L)
    check(sum(E.values()) == 0, "E total zero")
    check(sum(E[e] for e in E if e[:2] == phi) * p
          == p * pattern_count(S, A, phi) - h * pattern_count(C, A, phi),
          "E marginal at A")
    Nv = abs(p * F_weight(S, A, centered(phi))
             - h * F_weight(C, A, centered(phi)))
    check(Nv == numerator(S, C, A, phi), "isolation identity (r0 < L)")
    check(Nv == 2, "instance numerator pinned")

    # --- the tbdec L = 3, r0 = L instance (Proposition 4.3 there)
    C3 = list(map(int, "0001011"))
    W3 = list(map(int, "1001001"))
    S3 = C3 + W3
    L3 = 3
    h3, p3 = len(S3), len(C3)
    check((h3, p3) == (14, 7), "tbdec instance lengths")
    for r in range(1, L3):
        for B in offset_sets(L3, r):
            for psi in set(pattern_counter(S3, B)) | set(pattern_counter(C3, B)):
                check(p3 * pattern_count(S3, B, psi)
                      == h3 * pattern_count(C3, B, psi), "tbdec balanced below L")
    E3 = difference_windows(S3, C3, L3)
    check(len(E3) == 8, "tbdec D has eight nonzero entries")
    check(sum(E3.values()) == 0, "tbdec D total zero")
    e_star = max(E3, key=lambda e: (abs(E3[e]), e))
    v3 = centered(e_star)
    A3 = (0, 1, 2)
    Nv3 = abs(p3 * F_weight(S3, A3, v3) - h3 * F_weight(C3, A3, v3))
    check(Nv3 == p3 * abs(E3[e_star]), "isolation identity (r0 = L)")
    check(Nv3 >= p3, "full-window numerator at least p")


# ================================================================ block [C]
def U_pair(cX, L, A, v, j, jj):
    """sum_w c_X(w) prod_t G_{j,jj}^v(w_t) for one placement pair."""
    total = Fraction(0)
    for w, mult in cX.items():
        val = Fraction(1)
        for t in range(L):
            o1 = [i for i, a in enumerate(A) if a + j == t]
            o2 = [i for i, a in enumerate(A) if a + jj == t]
            if o1 and o2:
                i, ii = o1[0], o2[0]
                val *= (Fraction(15, 14) * v[i][w[t]] * v[ii][w[t]]
                        + Fraction(15, 784) * Q_of(v, i, ii))
            elif o1:
                val *= v[o1[0]][w[t]]
            elif o2:
                val *= v[o2[0]][w[t]]
        total += mult * val
    return total


def chain_counter(H, C, k, L):
    out = window_counter(H, L).copy()
    for e, m in window_counter(C, L).items():
        out[e] += k * m
    return out


def block_C():
    L = 4
    H = list(map(int, "0010001"))
    C = list(map(int, "0010"))
    check(is_simple_cycle(C, L), "chain C simple")
    check(set(windows(C, L)) <= set(windows(H, L)), "chain C supported in H")
    A = (0, 2)
    phi = (1, 1)
    v = centered(phi)
    r, p, Hm = len(A), len(C), len(H)
    q = L - A[-1]
    K = 5
    Acoef = sum(U_pair(window_counter(H, L), L, A, v, j, jj)
                for j in range(q) for jj in range(q)) / (q * q)
    Bcoef = sum(U_pair(window_counter(C, L), L, A, v, j, jj)
                for j in range(q) for jj in range(q)) / (q * q)
    a = F_weight(H, A, v)
    b = F_weight(C, A, v)
    values = []
    for k in range(K + 1):
        Hk = Hm + k * p
        cX = chain_counter(H, C, k, L)
        direct = (sum(U_pair(cX, L, A, v, j, jj)
                      for j in range(q) for jj in range(q)) / (q * q * Hk))
        mean = sum(mult * prod(v[i][w[a]] for i, a in enumerate(A))
                   for w, mult in cX.items()) / Hk
        direct -= mean ** 2
        rational = (Acoef + k * Bcoef) / Hk - (a + k * b) ** 2 / Hk ** 2
        check(direct == rational, "chain rational form")
        check(rational <= MU ** r, "chain maximum bound")
        values.append(rational)
    vmax = max(values)
    check(vmax == values[0] and vmax > 0, "chain maximum at k = 0, pinned")
    check(vmax == Fraction(133425, 19668992), "chain maximum exact value")
    check(MU ** r < Fraction(1, 2), "mu^r below one half at the instance")


# ================================================================ block [D]
def block_D():
    for r in (3, 4, 16, 398, 399, 400):
        check(560 * 400 * 1935 ** r <= CP * 3136 ** r,
              f"L=400 threshold r={r}")
    check(1935 ** 400 * 10 ** 84 < 2 * 3136 ** 400, "mu^400 < 2e-84")
    check(1935 ** 400 * 10 ** 84 >= 3136 ** 400, "mu^400 >= 1e-84")
    for r, pinned in ((3, 9522344), (4, 15432595), (16, 5067339331)):
        x = Fraction(CP, 560) / MU ** r
        check(x.numerator // x.denominator == pinned, f"crossover r={r}")
        check(560 * pinned * 1935 ** r <= CP * 3136 ** r, "crossover holds")
        check(560 * (pinned + 1) * 1935 ** r > CP * 3136 ** r,
              "crossover sharp")
    check(Fraction(560 * 400) * MU ** 3 < 52622, "note mu^3 value")
    check(Fraction(560 * 400) * MU ** 3 > 52621, "note mu^3 value")
    check(Fraction(560 * 400) * MU ** 16 < 99, "note mu^16 value")
    check(Fraction(560 * 400) * MU ** 16 > 98, "note mu^16 value")
    # L mu^L is decreasing: sampled exactly, and at the regime edge
    for L in (400, 401, 465, 1000, 10000):
        check(Fraction(L) * MU ** L > Fraction(L + 1) * MU ** (L + 1),
              f"L mu^L decreasing at {L}")
    for L in range(400, 410):
        check(560 * L * 1935 ** L <= CP * 3136 ** L,
              f"r0 = L threshold at {L}")
        check(560 * L * 1935 ** (L - 1) <= CP * 3136 ** (L - 1),
              f"r0 = L-1 threshold at {L}")


# ================================================================ block [E]
def block_E():
    L = 465
    d0 = Fraction(560 * L) * V ** L * (Fraction(1, L) + Fraction(59, 3307))
    check(d0 > L ** 2 * CP, "d0 comparison fails at 465")
    d0_prev = (Fraction(560 * (L - 1)) * V ** (L - 1)
               * (Fraction(1, L - 1) + Fraction(59, 3307)))
    check(d0_prev <= (L - 1) ** 2 * CP, "d0 comparison holds at 464")
    check(560 * L * MU ** L <= CP, "centered comparison holds at 465")
    ratio = d0 / (L ** 2 * CP)
    check(ratio > 1, "failure factor above one")
    check(ratio < Fraction(102, 100), "failure factor below 1.02")
    check(ratio.numerator * 10 ** 5 // ratio.denominator == 101337,
          "failure factor digits")


# ================================================================ block [F]
def block_F():
    # (1) uncentered weight: with N = p = L and V_v = V^L the J* threshold
    # fails at L = 400 (p^2 C' < 560 L V^L)
    L = 400
    check(L ** 2 * CP < 560 * L * V ** L, "uncentered base fails at L=400")
    check(L ** 2 * CP >= 560 * L * MU ** L, "centered weight passes")

    # (2) centering constant 1/3: the kernel maximum changes
    phi = (0, 1, 2, 0, 3)
    r = len(phi)
    v = [[Fraction(1 if a == phi[i] else 0) - Fraction(1, 3)
          for a in ALPHABET] for i in range(r)]
    seen = Fraction(0)
    for x in ALPHABET:
        for i in range(r):
            for j in range(r):
                Q = Q_of(v, i, j)
                direct = sum(v[i][a] * v[j][b] * g2(x, a, b)
                             for a in ALPHABET for b in ALPHABET)
                Ai = sum(v[i][a] for a in ALPHABET)
                Aj = sum(v[j][a] for a in ALPHABET)
                closed = (
                    V * v[i][x] * v[j][x]
                    + Fraction(59, 3136) * (Q - v[i][x] * v[j][x])
                    - Fraction(57, 3136) * (
                        v[i][x] * (Aj - v[j][x])
                        + v[j][x] * (Ai - v[i][x]))
                    - Fraction(1, 3136) * (
                        (Ai - v[i][x]) * (Aj - v[j][x])
                        - (Q - v[i][x] * v[j][x])))
                check(direct == closed, "mutation G2 closed form")
                seen = max(seen, abs(closed))
    check(seen != MU, "centering 1/3 rejected: kernel maximum differs")
    check(seen == Fraction(14083, 28224), "centering 1/3 maximum pinned")

    # (3) enlarging A by one offset breaks the isolation identity
    S = list(map(int, "0011"))
    C = list(map(int, "01"))
    L3 = 3
    A, phi = (0, 1), (0, 1)
    h, p = len(S), len(C)
    A2 = (0, 1, 2)
    phi2 = (0, 1, 0)
    Nv = abs(p * F_weight(S, A, centered(phi))
             - h * F_weight(C, A, centered(phi)))
    Nv2 = abs(p * F_weight(S, A2, centered(phi2))
              - h * F_weight(C, A2, centered(phi2)))
    check(Nv == numerator(S, C, A, phi), "mutation: true isolation holds")
    check(Nv2 != numerator(S, C, A2, phi2),
          "mutation: enlarged A breaks the isolation identity")

    # (4) threshold constant 600 changes the r0 = 3 crossover
    x600 = Fraction(CP, 600) / MU ** 3
    check(x600.numerator // x600.denominator != 9522344,
          "mutation: threshold 600 changes the crossover")
    check(x600.numerator // x600.denominator == 8887521,
          "mutation crossover pinned")


# ================================================================ main
CHECKS_PINNED = 382


def main():
    print("[A] centered kernels")
    block_A()
    print("[B] isolation identity")
    block_B()
    print("[C] chain maximum")
    block_C()
    print("[D] L = 400 constants")
    block_D()
    print("[E] L = 465 comparison")
    block_E()
    print("[F] semantic mutations")
    block_F()
    print(f"{CHECKS} exact checks")
    assert CHECKS == CHECKS_PINNED, (CHECKS, CHECKS_PINNED)
    print("OK")


if __name__ == "__main__":
    main()
