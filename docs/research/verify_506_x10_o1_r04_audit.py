#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-r04-506.md.

Written from scratch for the audit (no code is imported or copied from
the packet verifier ``verify_506_x10_o1_r04.py``); the only interaction
with the packet verifier is block ``[F]``, which mutates a temporary
copy of it and requires each mutation to be rejected.

Standard library only.  Every decision uses integers or
``fractions.Fraction``; there is no floating point in any decision.
The check total is pinned in ``TOTAL`` and asserted at the end; a failed
check raises immediately.

The script checks the finite and algebraic claims of the note:
  [A] the degree-3 difference classes at p = 7, 11, 13 and p = 6;
  [B] window coverage (the exact gap criterion, an exhaustive check, and
      the span-3 arithmetic);
  [C] the two-petal arithmetic at p = 401, L = 400;
  [D] the L = 6 certificate: E, C, and an explicit Euler circuit S;
  [E] the full-window second-moment identity at L = 2 on two truths;
  [F] mutation testing of the packet verifier (statement-level included).

It checks no analytical proof; the exhaustive statements are complete
only for the stated bounds.
"""

import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path

CHECKS = []


def check(cond, label):
    if not cond:
        raise AssertionError("FAILED: " + label)
    CHECKS.append(label)


def must_reject(run, label):
    """A mutation of the packet verifier must make it exit nonzero."""
    code, out = run()
    if code == 0:
        raise AssertionError("MUTATION SURVIVED: " + label + "\n" + out)
    CHECKS.append("mutation rejected: " + label)


# ------------------------------------------------------------------ [A]
def d2_profile(P, p):
    """Ordered-pair difference multiset of P^3 = all degree-3 marginals."""
    counts = Counter()
    for x, y, z in product(P, repeat=3):
        counts[((y - x) % p, (z - x) % p)] += 1
    return tuple(sorted(counts.items()))


def translate_set(P, d, p):
    return frozenset((x + d) % p for x in P)


def orbit(P, p):
    return frozenset(translate_set(P, d, p) for d in range(p))


def d2_groups(p, k):
    groups = {}
    for P in combinations(range(p), k):
        groups.setdefault(d2_profile(P, p), []).append(frozenset(P))
    return groups


def poly_mod(coeffs, phi):
    """Remainder of the polynomial (low to high) modulo monic phi."""
    c = [int(x) for x in coeffs]
    while len(c) >= len(phi):
        top = c[-1]
        shift = len(c) - len(phi)
        if top:
            for i, pc in enumerate(phi):
                c[shift + i] -= top * pc
        c.pop()
    while c and c[-1] == 0:
        c.pop()
    return c


def block_A():
    pinned = {(7, 3): 5, (7, 4): 5, (7, 5): 3,
              (11, 3): 15, (11, 4): 30, (11, 5): 42,
              (13, 3): 22, (13, 4): 55, (13, 5): 99}
    for (p, k), expected in pinned.items():
        groups = d2_groups(p, k)
        check(len(groups) == expected, f"[A] D2 group count p={p} k={k}")
        for members in groups.values():
            check(frozenset(members) == orbit(members[0], p),
                  f"[A] D2 group is one translation orbit p={p} k={k}")
    # Composite p = 6 with the Fourier zero Y = {0,2,4}: class count only.
    groups = d2_groups(6, 3)
    check(len(groups) == 4, "[A] D2 group count p=6 k=3")
    for members in groups.values():
        check(frozenset(members) == orbit(members[0], 6),
              "[A] D2 group is one translation orbit p=6 k=3")
    # Exact zero of 1 + t^2 + t^4 at a primitive 6th root, and not at -1.
    phi6 = [1, -1, 1]
    check(poly_mod([1, 0, 1, 0, 1], phi6) == [], "[A] 1+t^2+t^4 = 0 mod Phi_6")
    check(poly_mod([1, 0, 1, 0, 1], [1, 1]) == [3],
          "[A] 1+t^2+t^4 = 3 at t = -1")
    # Prime p = 5: no proper nonempty subset has a vanishing sum.
    for k in (1, 2, 3, 4):
        for P in combinations(range(5), k):
            coeffs = [0] * 5
            for x in P:
                coeffs[x] = 1
            check(poly_mod(coeffs, [1, 1, 1, 1, 1]) != [],
                  f"[A] no vanishing proper subset p=5 k={k}")


# ------------------------------------------------------------------ [B]
def fits_window(A, p, L):
    return any(max(B) - min(B) <= L - 1
               for B in ([(a + d) % p for a in A] for d in range(p)))


def max_gap(A, p):
    s = sorted(A)
    gaps = [s[i + 1] - s[i] for i in range(len(s) - 1)] + [s[0] + p - s[-1]]
    return max(gaps)


def block_B():
    # The gap criterion max gap >= p-L+1 is exactly "some translate fits",
    # checked exhaustively for every p <= 9, every r and every L.
    for p in range(2, 10):
        for r in range(1, min(p, 4) + 1):
            for L in range(1, p + 1):
                for A in combinations(range(p), r):
                    check(fits_window(A, p, L) == (max_gap(A, p) >= p - L + 1),
                          f"[B] gap criterion exact p={p} r={r} L={L}")
    p, L = 7, 5
    for r, expected in ((2, 3), (3, 5)):
        orbits = {orbit(A, p) for A in combinations(range(p), r)}
        check(len(orbits) == expected, f"[B] orbit count p=7 r={r}")
        for orb in orbits:
            check(all(fits_window(A, p, L) for A in orb),
                  f"[B] every r={r} orbit meets the L=5 window")
    check(not fits_window((0, 4, 8), 11, 6), "[B] {0,4,8} misses the L=6 window")
    # Span-3 parameters p = 401, L = 400.
    p, L = 401, 400
    check((p + 2) // 3 >= p - L + 1, "[B] triple max gap >= p-L+1")
    check((p + 1) // 2 >= p - L + 1, "[B] pair max gap >= p-L+1")
    check(3 * L >= 2 * p + 3, "[B] L >= 2p/3 + 1 exactly")
    check((2 * p) // 3 + 1 == 268 and L >= 268, "[B] floor(2p/3)+1 = 268 <= L")


# ------------------------------------------------------------------ [C]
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
    check(3 * (L - 1) >= 2 * p, "[C] p <= 3(L-1)/2")
    check(3 <= 4 <= L, "[C] r0 range contains 4")


# ------------------------------------------------------------------ [D]
E_L6 = [3, 4, 0, -5, -14, 9, 11, -8, 0, -9, -3, 10, 11, -4, -8, 3,
        0, -3, -3, 4, 11, -10, -8, 9, -3, 8, 6, -9, -8, 5, 5, -4,
        4, -9, -5, 8, 5, -2, -4, 3, -3, 10, 4, -9, -6, 1, 5, -2,
        -5, 6, 6, -5, -4, 5, 3, -6, 4, -7, -5, 6, 5, -4, -4, 5]
C_L6_TEXT = """111101 111010 110100 101000 010001 100010 000100 001001 010010
100101 001010 010101 101011 010110 101100 011000 110000 100001 000011
000111 001110 011100 111001 110011 100110 001101 011011 110111 101111
011111 111110"""


def words(L):
    return list(product((0, 1), repeat=L))


def marginal(E, A, phi):
    return sum(c for w, c in E.items()
               if all(w[a] == b for a, b in zip(A, phi)))


def euler_circuit(mult):
    """Hierholzer on the multigraph mult: (u,v) -> multiplicity."""
    adj = {}
    for (u, v), m in mult.items():
        adj.setdefault(u, []).extend([v] * m)
    start = sorted(adj)[0]
    stack, circuit = [start], []
    while stack:
        u = stack[-1]
        if adj.get(u):
            stack.append(adj[u].pop())
        else:
            circuit.append(stack.pop())
    circuit.reverse()
    return circuit


def block_D():
    W = words(6)
    check(len(W) == 64 and len(E_L6) == 64, "[D] 64 windows")
    E = dict(zip(W, E_L6))
    C = [tuple(int(ch) for ch in s) for s in C_L6_TEXT.split()]
    check(len(C) == 31, "[D] C has 31 windows")
    check(len(set(C)) == 31, "[D] C windows distinct")
    check(len({w[:5] for w in C}) == 31, "[D] C vertices distinct")
    check(all(C[i][1:] == C[(i + 1) % 31][:5] for i in range(31)),
          "[D] C is a closed walk")
    Cset = set(C)
    # Circulation and total sum.
    check(sum(E.values()) == 0, "[D] sum E = 0")
    for v in words(5):
        out = sum(c for w, c in E.items() if w[:5] == v)
        inn = sum(c for w, c in E.items() if w[1:] == v)
        check(out == inn, "[D] E is a circulation")
    # Marginals of order 1, 2, 3.
    for r in (1, 2, 3):
        for A in combinations(range(6), r):
            for phi in product((0, 1), repeat=r):
                check(marginal(E, A, phi) == 0, f"[D] order {r} marginal zero")
    # Full-span 4-marginals vanish; every short 4-set separates.
    short = [A for A in combinations(range(6), 4) if A[-1] - A[0] != 5]
    full = [A for A in combinations(range(6), 4) if A[-1] - A[0] == 5]
    check(len(short) == 9 and len(full) == 6, "[D] nine short, six full-span")
    for A in full:
        for phi in product((0, 1), repeat=4):
            check(marginal(E, A, phi) == 0, "[D] full-span marginal zero")
    for A in short:
        check(any(marginal(E, A, phi) != 0 for phi in product((0, 1), repeat=4)),
              "[D] short 4-set separates")
    check(marginal(E, (0, 1, 2, 3), (0, 0, 0, 0)) == 2,
          "[D] short marginal at 0123/0000 is 2")
    # Sign structure.
    check({w for w in W if E[w] < 0} == Cset, "[D] negative support is C")
    check(all(E[w] >= 0 for w in W if w not in Cset), "[D] E >= 0 off C")
    # c_S = E + 15 C.
    cS = {w: E[w] + 15 * (1 if w in Cset else 0) for w in W}
    check(all(c >= 0 for c in cS.values()), "[D] cS >= 0")
    check(sum(cS.values()) == 465, "[D] cS total 465")
    for v in words(5):
        check(sum(c for w, c in cS.items() if w[:5] == v)
              == sum(c for w, c in cS.items() if w[1:] == v),
              "[D] cS balanced")
    mult = {(w[:5], w[1:]): c for w, c in cS.items() if c}
    circuit = euler_circuit(mult)
    check(len(circuit) == 466 and circuit[0] == circuit[-1],
          "[D] Euler circuit is closed of length 465")
    S = [circuit[i][0] for i in range(465)]
    h = len(S)
    got = Counter(tuple(S[(i + t) % h] for t in range(6)) for i in range(h))
    check(got == Counter({w: c for w, c in cS.items() if c}),
          "[D] Euler circuit window multiset is cS")
    # The theorem's conclusions, checked directly on the explicit word.
    def word_marg(A, phi):
        return sum(1 for i in range(h) if all(S[(i + a) % h] == b
                                            for a, b in zip(A, phi)))
    for r in (1, 2, 3):
        for A in combinations(range(6), r):
            for phi in product((0, 1), repeat=r):
                check(word_marg(A, phi)
                      == 15 * marginal(dict(zip(W, [1 if w in Cset else 0
                                                    for w in W])), A, phi),
                      f"[D] S is {r}-balanced against C")
    for A in full:
        for phi in product((0, 1), repeat=4):
            check(word_marg(A, phi)
                  == 15 * marginal(dict(zip(W, [1 if w in Cset else 0
                                                for w in W])), A, phi),
                  "[D] S balanced at full-span 4-set")
    check(word_marg((0, 1, 2, 3), (0, 0, 0, 0))
          != 15 * marginal(dict(zip(W, [1 if w in Cset else 0 for w in W])),
                           (0, 1, 2, 3), (0, 0, 0, 0)),
          "[D] S separates at (0,1,2,3)/0000")


# ------------------------------------------------------------------ [E]
def mat_mul(A, B):
    n, m, q = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(q)]
            for i in range(n)]


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def block_E():
    K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)]
         for i in range(4)]
    M = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)]
         for i in range(4)]
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    check(mat_mul(M, K) == I4, "[E] M K = I")
    L = 2
    W = list(product(range(4), repeat=L))
    K2, M2 = kron(K, K), kron(M, M)
    # Kernel identities of the jp lemma, independently.
    def G2(x, a, b):
        return sum(K[x][z] * M[a][z] * M[b][z] for z in range(4))
    check(all(sum(G2(x, a, b) for b in range(4)) == (1 if x == a else 0)
              for x in range(4) for a in range(4)),
          "[E] sum_b G2(x;a,b) = 1[x=a]")
    for H in ((0, 1, 2, 0), (0, 0, 1, 2, 1)):
        h = len(H)
        cH = Counter(tuple(H[(x + t) % h] for t in range(L)) for x in range(h))
        q = [Fraction(cH.get(w, 0), h) for w in W]
        mu = [sum(q[i] * K2[i][j] for i in range(16)) for j in range(16)]
        check(sum(mu) == 1, "[E] mu is a probability")
        check(all(x > 0 for x in mu), "[E] mu is positive")
        # Direct read-law enumeration: for each clean start x, sum over all
        # noisy windows Y of prod_t K(H[x+t],Y_t) Z_P(Y) Z_Q(Y).
        def Z(P, Y):
            return prod(M[P[t]][Y[t]] for t in range(L))
        Sigma = [[sum(Fraction(1, h) * sum(
            prod(K[H[(x + t) % h]][Y[t]] for t in range(L)) * Z(P, Y) * Z(Q, Y)
            for Y in W) for x in range(h))
            for Q in W] for P in W]
        diagmu = [[mu[i] if i == j else Fraction(0) for j in range(16)]
                  for i in range(16)]
        matrix = mat_mul(mat_mul(M2, diagmu), M2)
        check(Sigma == matrix, "[E] direct read law = M diag(mu) M^T")
        check(Sigma == [[Sigma[j][i] for j in range(16)] for i in range(16)],
              "[E] Sigma symmetric")
        diaginv = [[Fraction(1) / mu[i] if i == j else Fraction(0)
                    for j in range(16)] for i in range(16)]
        inv = mat_mul(mat_mul(K2, diaginv), K2)
        I16 = [[Fraction(1 if i == j else 0) for j in range(16)]
               for i in range(16)]
        check(mat_mul(inv, Sigma) == I16, "[E] inverse identity")
        for v in ([Fraction(i % 4 - 2) for i in range(16)],
                  [Fraction(1)] + [Fraction(0)] * 15):
            z = [sum(M2[i][j] * v[j] for j in range(16)) for i in range(16)]
            lhs = sum(v[i] * Sigma[i][j] * v[j]
                      for i in range(16) for j in range(16))
            rhs = sum(mu[i] * z[i] * z[i] for i in range(16))
            check(lhs == rhs, "[E] v^T Sigma v = sum mu (M v)^2")
            check(lhs >= 0, "[E] Sigma is positive semidefinite")
    # Cauchy-Schwarz optimum with an independent abstract pair.
    mu_vec = [Fraction((2 * i + 1), 256) for i in range(16)]
    check(sum(mu_vec) == 1, "[E] abstract mu sums to 1")
    muC = [Fraction((i * i + 2 * i + 1) % 11 + 1, 128) for i in range(16)]
    t = sum(muC)
    muC = [x / t for x in muC]
    chi2 = sum((a - b) ** 2 / a for a, b in zip(mu_vec, muC))
    zstar = [(a - b) / a for a, b in zip(mu_vec, muC)]
    num = sum((a - b) * z for a, b, z in zip(mu_vec, muC, zstar)) ** 2
    den = sum(a * z * z for a, z in zip(mu_vec, zstar))
    check(num == chi2 * chi2 and den == chi2, "[E] Cauchy-Schwarz attained")
    for z in ([Fraction(1)] * 16,
              [Fraction(i % 5 - 2) for i in range(16)],
              [a - b for a, b in zip(mu_vec, muC)]):
        num2 = sum((a - b) * zi for a, b, zi in zip(mu_vec, muC, z)) ** 2
        den2 = sum(a * zi * zi for a, zi in zip(mu_vec, z))
        check(num2 * den <= num * den2, "[E] no z beats the optimum")
    # The variance ratio has the same supremum: subtracting the mean leaves
    # both the numerator (sum d = 0) and the variance unchanged.
    for z in [zstar, [Fraction(1)] * 16,
              [Fraction(i % 5 - 2) for i in range(16)],
              [a - b for a, b in zip(mu_vec, muC)],
              [Fraction(1)] + [Fraction(0)] * 15]:
        mean = sum(a * zi for a, zi in zip(mu_vec, z))
        var = sum(a * zi * zi for a, zi in zip(mu_vec, z)) - mean * mean
        num2 = sum((a - b) * zi for a, b, zi in zip(mu_vec, muC, z)) ** 2
        check(num2 <= chi2 * var, "[E] variance ratio <= chi2")
    mean = sum(a * zi for a, zi in zip(mu_vec, zstar))
    var = sum(a * zi * zi for a, zi in zip(mu_vec, zstar)) - mean * mean
    check(mean == 0 and var == chi2, "[E] variance optimum attained")
    # The maximizer is not a product weight on a concrete instance.
    def mu_of(H):
        h = len(H)
        cH = Counter(tuple(H[(x + t) % h] for t in range(L)) for x in range(h))
        q = [Fraction(cH.get(w, 0), h) for w in W]
        return [sum(q[i] * K2[i][j] for i in range(16)) for j in range(16)]
    muS, muC2 = mu_of((0, 0, 1)), mu_of((0, 1, 1))
    z = [(a - b) / a for a, b in zip(muS, muC2)]
    w = [sum(K2[i][j] * z[j] for j in range(16)) for i in range(16)]
    mat = [[w[4 * i + j] for j in range(4)] for i in range(4)]
    nonzero_minors = sum(
        1 for i1, i2 in combinations(range(4), 2) for j1, j2 in combinations(range(4), 2)
        if mat[i1][j1] * mat[i2][j2] - mat[i1][j2] * mat[i2][j1] != 0)
    check(nonzero_minors == 25, "[E] maximizer is not a product weight")
    p, h = 401, 401 * 4 ** 99
    check(p ** 2 * h ** 2 * num == (p * h) ** 2 * chi2 * den,
          "[E] p^2 h^2 scaling")


# ------------------------------------------------------------------ [F]
def block_F():
    here = Path(__file__).resolve().parent
    source = (here / "verify_506_x10_o1_r04.py").read_text()
    tmp = Path(tempfile.mkdtemp(prefix="o1r04-audit-"))

    def run_text(text, label):
        path = tmp / "mutant.py"
        path.write_text(text)
        return lambda: _run(path, label)

    def _run(path, label):
        proc = subprocess.run([sys.executable, str(path)],
                              capture_output=True, text=True, timeout=300)
        return proc.returncode, (proc.stdout + proc.stderr)[-800:]

    def mutate(old, new, label, count=1):
        if source.count(old) != count:
            raise AssertionError(
                f"mutation anchor occurs {source.count(old)} times, expected "
                f"{count}: {label}")
        must_reject(run_text(source.replace(old, new, 1), label), label)

    mutate("E_L6 = [3, 4, 0,", "E_L6 = [4, 4, 0,",
           "[F-A] moved E entry (semantic)")
    mutate('C_L6 = """111101 111010', 'C_L6 = """111010 111101',
           "[F-B] reordered C windows (semantic)")
    mutate("pinned = {(7, 3): 5,", "pinned = {(7, 3): 6,",
           "[F-C] wrong D2 class count (statement)")
    mutate("TOTAL = 3183", "TOTAL = 3184", "[F-D] pinned total")
    mutate("if A[-1] - A[0] == L - 1", "if A[-1] - A[0] != L - 1",
           "[F-E] full-span condition negated (statement)")
    mutate("if A[-1] - A[0] != L - 1)", "if A[-1] - A[0] == L - 1)",
           "[F-F] short-set scan replaced by full-span (statement)")
    mutate('facts["short nonzero"] = marginal(E, W, idx, (0, 1, 2, 3), '
           "(0, 0, 0, 0)) == 2",
           'facts["short nonzero"] = marginal(E, W, idx, (0, 1, 2, 3), '
           "(0, 0, 0, 0)) == 0",
           "[F-G] short marginal pin changed (statement)")
    mutate("cS = {w: E[idx[w]] + 15 * (1 if w in Cset else 0) for w in W}",
           "cS = {w: E[idx[w]] + 14 * (1 if w in Cset else 0) for w in W}",
           "[F-H] multiplicity 15 -> 14")
    mutate("chi2 = sum((a - b) ** 2 / a for a, b in zip(mu_vec, muC))\n"
           "    zstar",
           "chi2 = sum((a - b) ** 2 for a, b in zip(mu_vec, muC))\n"
           "    zstar",
           "[F-I] wrong chi^2 formula (statement)")
    mutate("check(len(orbits) == (3 if r == 2 else 5)",
           "check(len(orbits) == (4 if r == 2 else 5)",
           "[F-J] wrong orbit count pin")
    mutate("p, L = 401, 400", "p, L = 400, 400", "[F-K] non-prime 401 pin")
    mutate('must_fail(lambda: len(d2_classes(7, 3)) == 6, '
           '"[F] wrong D_2 class count")',
           'must_fail(lambda: len(d2_classes(7, 3)) == 5, '
           '"[F] wrong D_2 class count")',
           "[F-L] surviving mutation must be reported (statement)")
    mutate("    block_A()\n", "", "[F-M] deleted block")
    mutate("    M2 = kron(M, M)", "    M2 = kron(M, K)",
           "[F-N] wrong second-moment factor (statement)")


TOTAL = 5982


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
        raise AssertionError(f"check total moved: {len(CHECKS)} != pinned {TOTAL}")
    print(f"{len(CHECKS)} checks passed (pinned total {TOTAL})")
    print("OK")


if __name__ == "__main__":
    main()
