#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-r04-506.md (#506, milestone 2, leaf O1, E10).

Standard library only.  Every decision is made with integers or
``fractions.Fraction``; no floating point is used in any decision.  The
check total is pinned in ``TOTAL`` and asserted at the end.  A failing
check raises immediately (block failures are fatal).  Block [F] reruns
semantic mutations: each mutated datum must be rejected by the named
assertion.

The script checks the computed claims of the note and no analytical
proof.  Its exhaustive statements are complete only for the stated
bounds.
"""

import sys
from fractions import Fraction
from math import prod
from itertools import combinations, product


CHECKS = []


def check(cond, label):
    if not cond:
        raise AssertionError("FAILED: " + label)
    CHECKS.append(label)


def must_fail(pred, label):
    """The mutated predicate must be False; that rejection is one check."""
    if pred():
        raise AssertionError("MUTATION SURVIVED: " + label)
    CHECKS.append("mutation rejected: " + label)


# ---------------------------------------------------------------- [A] D_2
def D2(P, p):
    """Ordered-pair difference multiset of P^3 (all degree-3 marginals)."""
    s = set(P)
    counts = {}
    for x in P:
        for y in P:
            for z in P:
                key = ((y - x) % p, (z - x) % p)
                counts[key] = counts.get(key, 0) + 1
    return tuple(sorted(counts.items()))


def is_translate(P, Q, p):
    qs = set(Q)
    base = set(P)
    return any(qs == {(x + d) % p for x in base} for d in range(p))


def d2_classes(p, k):
    groups = {}
    for P in combinations(range(p), k):
        groups.setdefault(D2(P, p), []).append(P)
    return groups


def block_A():
    # Exhaustive: at prime p every D_2 class is one translation orbit.
    pinned = {(7, 3): 5, (7, 4): 5, (7, 5): 3,
              (11, 3): 15, (11, 4): 30, (11, 5): 42,
              (13, 3): 22, (13, 4): 55, (13, 5): 99}
    for (p, k), count in pinned.items():
        groups = d2_classes(p, k)
        check(len(groups) == count, f"[A] D_2 class count p={p} k={k}")
        for members in groups.values():
            for Q in members[1:]:
                check(is_translate(members[0], Q, p),
                      f"[A] D_2 class is a translation orbit p={p} k={k}")
    # Exhaustive at a composite p with a Fourier zero (the zero case).
    groups = d2_classes(6, 3)
    check(len(groups) == 4, "[A] D_2 class count p=6 k=3")
    for members in groups.values():
        for Q in members[1:]:
            check(is_translate(members[0], Q, 6),
                  "[A] composite-p D_2 class is a translation orbit")
    # Exact Fourier zero of Y={0,2,4} in Z_6: 1 + t^2 + t^4 mod Phi_6.
    # Phi_6(t) = t^2 - t + 1; t^2 = t - 1, t^4 = -t.
    check(_poly_mod([1, 0, 1, 0, 1], _phi6()) == [], "[A] f_Y(zeta) = 0 at p=6")
    check(_poly_mod([1, 0, 1, 0, 1], [1, 1]) == [3], "[A] f_Y(-1) = 3 != 0 at p=6")
    # Prime p=5: no proper nonempty subset has a vanishing sum.
    for k in (1, 2, 3, 4):
        for P in combinations(range(5), k):
            coeffs = [0] * 5
            for x in P:
                coeffs[x] = 1
            check(_poly_mod(coeffs, _phi5()) != [],
                  f"[A] no zero sum for proper subset p=5 k={k}")


def _phi5():
    return [1, 1, 1, 1, 1]


def _phi6():
    return [1, -1, 1]


def _poly_mod(coeffs, phi):
    """Remainder of the polynomial (low to high) modulo a monic phi."""
    c = list(coeffs)
    d = len(phi) - 1
    while len(c) >= len(phi):
        if c[-1] == 0:
            c.pop()
            continue
        factor = c[-1]
        shift = len(c) - len(phi)
        for i in range(len(phi)):
            c[shift + i] -= factor * phi[i]
        while c and c[-1] == 0:
            c.pop()
    return c


# ------------------------------------------------------------ [B] coverage
def orbit_meets_window(A, p, L):
    """Does some translate of A lie in [0,L-1]?"""
    return any(all(0 <= (a + d) % p <= L - 1 for a in A) for d in range(p))


def gap_criterion(A, p, L):
    s = sorted(A)
    gaps = [s[i + 1] - s[i] for i in range(len(s) - 1)] + [s[0] + p - s[-1]]
    return max(gaps) >= p - L + 1


def block_B():
    # Criterion agrees with brute force and is sufficient.
    p, L = 7, 5
    for r in (2, 3):
        orbits = set()
        for A in combinations(range(p), r):
            key = min(tuple(sorted((a + d) % p for a in A)) for d in range(p))
            orbits.add(key)
        check(len(orbits) == (3 if r == 2 else 5), f"[B] orbit count p=7 r={r}")
        for A in orbits:
            check(orbit_meets_window(A, p, L), f"[B] every r={r} orbit meets L=5 window")
            check(gap_criterion(A, p, L) == orbit_meets_window(A, p, L),
                  f"[B] gap criterion is exact p=7 r={r}")
    # A missed triple orbit at p=11, L=6.
    A = (0, 4, 8)
    check(not orbit_meets_window(A, 11, 6), "[B] {0,4,8} misses the L=6 window")
    check(not gap_criterion(A, 11, 6), "[B] {0,4,8} fails the gap criterion")
    # The span-3 parameters are covered.
    p = 401
    for L in (400,):
        check(p // 3 >= p - L + 1, "[B] triple gap >= p-L+1 at p=401 L=400")
        check(p // 2 >= p - L + 1, "[B] pair gap >= p-L+1 at p=401 L=400")
        check(L >= 2 * p // 3 + 1, "[B] L >= 2p/3+1 at p=401 L=400")


# ------------------------------------------------------- [C] two-petal data
def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def block_C():
    p, L = 401, 400
    check(is_prime(p), "[C] 401 is prime")
    check(p >= L, "[C] p >= L")
    check(L >= 2 * p // 3 + 1, "[C] L >= 2p/3+1")
    check(p <= 3 * (L - 1) // 2, "[C] p <= 3(L-1)/2")
    check(3 <= 4 <= L, "[C] r0 range contains 4")


# --------------------------------------------- [D] the L=6 certificate
E_L6 = [3, 4, 0, -5, -14, 9, 11, -8, 0, -9, -3, 10, 11, -4, -8, 3,
        0, -3, -3, 4, 11, -10, -8, 9, -3, 8, 6, -9, -8, 5, 5, -4,
        4, -9, -5, 8, 5, -2, -4, 3, -3, 10, 4, -9, -6, 1, 5, -2,
        -5, 6, 6, -5, -4, 5, 3, -6, 4, -7, -5, 6, 5, -4, -4, 5]
C_L6 = """111101 111010 110100 101000 010001 100010 000100 001001 010010
100101 001010 010101 101011 010110 101100 011000 110000 100001 000011
000111 001110 011100 111001 110011 100110 001101 011011 110111 101111
011111 111110""".split()


def windows(L):
    return list(product(range(2), repeat=L))


def marginal(E, W, idx, A, phi):
    return sum(E[idx[w]] for w in W
               if all(w[a] == b for a, b in zip(A, phi)))


def E_certificate(E, C):
    """All exact checks of the L=6 certificate; returns a dict of facts."""
    L = 6
    W = windows(L)
    idx = {w: i for i, w in enumerate(W)}
    Cset = set(C)
    facts = {}
    facts["sum zero"] = sum(E) == 0
    facts["circulation"] = all(
        sum(E[idx[w]] for w in W if w[:L - 1] == v)
        == sum(E[idx[w]] for w in W if w[1:] == v)
        for v in product(range(2), repeat=L - 1))
    for r in (1, 2, 3):
        facts[f"order {r} zero"] = all(
            marginal(E, W, idx, A, phi) == 0
            for A in combinations(range(L), r)
            for phi in product(range(2), repeat=r))
    facts["full span zero"] = all(
        marginal(E, W, idx, A, phi) == 0
        for A in combinations(range(L), 4) if A[-1] - A[0] == L - 1
        for phi in product(range(2), repeat=4))
    facts["short nonzero"] = marginal(E, W, idx, (0, 1, 2, 3), (0, 0, 0, 0)) == 2
    facts["all short separate"] = all(
        any(marginal(E, W, idx, A, phi) != 0 for phi in product(range(2), repeat=4))
        for A in combinations(range(L), 4) if A[-1] - A[0] != L - 1)
    facts["neg support is C"] = {w for w in W if E[idx[w]] < 0} == Cset
    facts["nonneg off C"] = all(E[idx[w]] >= 0 for w in W if w not in Cset)
    facts["C is a cycle"] = all(
        C[i][1:] == C[(i + 1) % len(C)][:5] for i in range(len(C)))
    facts["C simple"] = (len(set(C)) == len(C)
                         and len({w[:5] for w in C}) == len(C))
    cS = {w: E[idx[w]] + 15 * (1 if w in Cset else 0) for w in W}
    facts["cS nonnegative"] = all(v >= 0 for v in cS.values())
    facts["cS total"] = sum(cS.values()) == 465
    verts = {w[:5] for w in W} | {w[1:] for w in W}
    facts["cS balanced"] = all(
        sum(cS[w] for w in W if w[:5] == v) == sum(cS[w] for w in W if w[1:] == v)
        for v in verts)
    support = [w for w in W if cS[w] > 0]
    adj = {}
    for w in support:
        adj.setdefault(w[:5], set()).add(w[1:])
        adj.setdefault(w[1:], set()).add(w[:5])
    seen = {support[0][:5]}
    stack = [support[0][:5]]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    facts["cS connected"] = seen == {w[:5] for w in support} | {w[1:] for w in support}
    pos = [w for w in W if E[idx[w]] > 0]
    outdeg = {}
    for w in pos:
        outdeg[w[:5]] = outdeg.get(w[:5], 0) + 1
    facts["positive support not a cycle"] = max(outdeg.values()) >= 2
    return facts


def block_D():
    C = [tuple(map(int, s)) for s in C_L6]
    check(len(C) == 31, "[D] C has 31 windows")
    for name, value in E_certificate(E_L6, C).items():
        check(value, "[D] " + name)


# ------------------------------------------- [E] full-window joint weight
def mat_mul(A, B):
    n, m, q = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(q)]
            for i in range(n)]


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def block_E():
    K = [[Fraction(19, 20), Fraction(1, 60), Fraction(1, 60), Fraction(1, 60)],
         [Fraction(1, 60), Fraction(19, 20), Fraction(1, 60), Fraction(1, 60)],
         [Fraction(1, 60), Fraction(1, 60), Fraction(19, 20), Fraction(1, 60)],
         [Fraction(1, 60), Fraction(1, 60), Fraction(1, 60), Fraction(19, 20)]]
    M = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)]
         for i in range(4)]
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    check(mat_mul(M, K) == I4, "[E] M K = I")
    L = 2
    W = list(product(range(4), repeat=L))
    K2 = kron(K, K)
    M2 = kron(M, M)
    # A small truth and its read window law mu = K^{tensor L} q_S.
    S = (0, 0, 1)
    h = len(S)
    cS = {}
    for x in range(h):
        w = tuple(S[(x + t) % h] for t in range(L))
        cS[w] = cS.get(w, 0) + 1
    qS = [Fraction(cS.get(w, 0), h) for w in W]
    mu = [sum(qS[i] * K2[i][j] for i in range(16)) for j in range(16)]
    check(sum(mu) == 1, "[E] mu is a probability")
    # Exact second-moment matrix from the support sum.
    def G2(x, a, b):
        return sum(K[x][z] * M[a][z] * M[b][z] for z in range(4))
    Sigma = [[sum(Fraction(cS.get(W[x], 0), h)
                  * prod(G2(W[x][t], W[P][t], W[Q][t]) for t in range(L))
                  for x in range(16)) for Q in range(16)] for P in range(16)]
    diagmu = [[mu[i] if i == j else Fraction(0) for j in range(16)]
              for i in range(16)]
    matrix = mat_mul(mat_mul(M2, diagmu), M2)
    check(Sigma == matrix, "[E] support sum = M diag(mu) M")
    check(matrix == [[matrix[j][i] for j in range(16)] for i in range(16)],
          "[E] second-moment matrix is symmetric")
    # Inverse identity.
    diaginv = [[Fraction(1) / mu[i] if i == j else Fraction(0)
                for j in range(16)] for i in range(16)]
    inv = mat_mul(mat_mul(K2, diaginv), K2)
    check(mat_mul(inv, matrix) == [[Fraction(1 if i == j else 0) for j in range(16)]
                                  for i in range(16)], "[E] inverse identity")
    # v^T Sigma v = sum_y mu(y) (M2 v)(y)^2 for arbitrary tensors v.
    for v in ([Fraction(1), Fraction(2)] + [Fraction(0)] * 14,
              [Fraction(i % 3 - 1) for i in range(16)]):
        z = [sum(M2[i][j] * v[j] for j in range(16)) for i in range(16)]
        lhs = sum(v[i] * Sigma[i][j] * v[j] for i in range(16) for j in range(16))
        rhs = sum(mu[i] * z[i] * z[i] for i in range(16))
        check(lhs == rhs, "[E] quadratic form in z coordinates")
    # Cauchy-Schwarz optimum, exact (abstract mu, mu_C).
    mu_vec = [Fraction(1 + i, 136) for i in range(16)]
    check(sum(mu_vec) == 1, "[E] pinned mu sums to 1")
    muC = [Fraction((i * i + 3) % 7 + 1, 100) for i in range(16)]
    t = sum(muC)
    muC = [x / t for x in muC]
    chi2 = sum((a - b) ** 2 / a for a, b in zip(mu_vec, muC))
    zstar = [(a - b) / a for a, b in zip(mu_vec, muC)]
    num = sum((a - b) * z for a, b, z in zip(mu_vec, muC, zstar)) ** 2
    den = sum(a * z * z for a, z in zip(mu_vec, zstar))
    check(num == chi2 * chi2 and den == chi2, "[E] Cauchy-Schwarz attained at z*")
    for z in ([Fraction(1)] * 16,
              [Fraction(i % 3 - 1) for i in range(16)],
              [a - b for a, b in zip(mu_vec, muC)],
              [Fraction(1 if i == 0 else 0) for i in range(16)]):
        num2 = sum((a - b) * zi for a, b, zi in zip(mu_vec, muC, z)) ** 2
        den2 = sum(a * zi * zi for a, zi in zip(mu_vec, z))
        if den2 == 0:
            continue
        check(num2 * den <= num * den2, "[E] no weight beats the optimum")
    # The p^2 h^2 form at the band's parameters.
    p, h = 401, 401 * 4 ** 99
    check(p ** 2 * h ** 2 * num == p ** 2 * h ** 2 * chi2 * den,
          "[E] p^2 h^2 ratio exact")


# ------------------------------------------------------- [F] mutations
def block_F():
    C = [tuple(map(int, s)) for s in C_L6]
    # A moved entry of E breaks circulation (or a marginal).
    Em = list(E_L6)
    Em[0] += 1
    facts = E_certificate(Em, C)
    must_fail(lambda: facts["circulation"] and facts["order 1 zero"],
              "[F] moved E entry")
    # A moved C window: the negative support is no longer C.
    Cm = list(C)
    Cm[0], Cm[1] = Cm[1], Cm[0]
    facts = E_certificate(E_L6, Cm)
    must_fail(lambda: facts["neg support is C"] and facts["C is a cycle"],
              "[F] reordered C")
    # A wrong D_2 class count.
    must_fail(lambda: len(d2_classes(7, 3)) == 6, "[F] wrong D_2 class count")
    # A wrong base kernel: alpha^2 in place of V leaves no exact second moment.
    K = [[Fraction(19, 20), Fraction(1, 60), Fraction(1, 60), Fraction(1, 60)],
         [Fraction(1, 60), Fraction(19, 20), Fraction(1, 60), Fraction(1, 60)],
         [Fraction(1, 60), Fraction(1, 60), Fraction(19, 20), Fraction(1, 60)],
         [Fraction(1, 60), Fraction(1, 60), Fraction(1, 60), Fraction(19, 20)]]
    M = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)]
         for i in range(4)]
    Kbad = [row[:] for row in K]
    Kbad[0][0] = Fraction(3481, 3136)
    must_fail(lambda: mat_mul(M, Kbad) == [[Fraction(1 if i == j else 0)
                                            for j in range(4)] for i in range(4)],
              "[F] wrong base kernel")
    # A wrong chi^2 formula.
    mu_vec = [Fraction(1 + i, 136) for i in range(16)]
    muC = [Fraction((i * i + 3) % 7 + 1, 100) for i in range(16)]
    s = sum(muC)
    muC = [x / s for x in muC]
    chi2 = sum((a - b) ** 2 / a for a, b in zip(mu_vec, muC))
    wrong = sum((a - b) ** 2 for a, b in zip(mu_vec, muC))
    zstar = [(a - b) / a for a, b in zip(mu_vec, muC)]
    num = sum((a - b) * z for a, b, z in zip(mu_vec, muC, zstar)) ** 2
    den = sum(a * z * z for a, z in zip(mu_vec, zstar))
    must_fail(lambda: num == wrong and den == wrong, "[F] wrong chi^2 formula")


TOTAL = 3183


def main():
    global TOTAL
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if "--count" in sys.argv:
        print(len(CHECKS))
        return
    if len(CHECKS) != TOTAL:
        raise AssertionError(
            f"check total moved: {len(CHECKS)} != pinned {TOTAL}")
    print(f"{len(CHECKS)} checks passed (pinned total {TOTAL})")
    print("OK")


if __name__ == "__main__":
    main()
