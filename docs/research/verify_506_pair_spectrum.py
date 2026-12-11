#!/usr/bin/env python3
"""Bounded exact verification for the session-49 pair-spectrum packet (#506).

The note pair-spectrum-phase-ambiguity-506.md reduces the exact labelled pair
counts of a circular word to the rank-one Fourier matrices F(k)F(k)^*. This
script re-derives, with exact integer arithmetic in Z[x]/(x^L-1) and
exhaustive small cases (standard library only):

  * the identity  sum_delta Q_delta(a,b) w^{k delta} = conj(F_a(k)) F_b(k)
    for every word, frequency and letter pair (all 4-letter words L=2..5,
    sampled words L=6..8), and the inverse DFT identity L Q_delta = sum_k
    M_k w^{-k delta};
  * Galois invariance of the Fourier support: F(k)=0 iff F(gk)=0 for units g;
  * for primitive words the support generates Z_L (all words L<=6);
  * the phase graph (diagnostic): its connected components for the two-defect
    family (one component) and for the word A^3 C^3 at L=6 (two components),
    plus the explicit non-rotation phase family preserving every bispectrum
    product for A^3 C^3;
  * triple moments separating the L=6 pair collision (offsets 1,3):
  * the Hamming profile H_delta = L - sum_a Q_delta(a,a) is determined by the
    pair data;
  * the pair-statistics ambiguity census for binary primitive words L=6..16
    (maximum class size, and the explicit L=6 collision (0,0,1,1,0,1) versus
    (0,0,1,0,1,1), which are not rotations);
  * the Galois-equivariance check of the phase ratio epsilon_k=F'_1(k)/F_1(k)
    on that collision;
  * pair rigidity of every two-defect word S_d=A^{L-2}C^2 for L=5..12.

Run from the repository root:
    python3 docs/research/verify_506_pair_spectrum.py
Exits nonzero on any failed assertion.  These are finite checks, not proofs.
"""

from fractions import Fraction
from itertools import product
from math import gcd
import cmath

FAIL = []


def check(name, cond, detail=""):
    tag = "ok" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f": {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ------------------------------------------------ cyclotomic ring Z[x]/(x^L-1)
def ring_mul(a, b, L):
    c = [0] * L
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    c[(i + j) % L] += ai * bj
    return tuple(c)


def ring_conj(a, L):
    return tuple(a[(-i) % L] for i in range(L))


def ring_is_zero(a):
    return all(c == 0 for c in a)


# polynomial arithmetic for reduction modulo a cyclotomic polynomial
def poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p = p[:-1]
    return p


def poly_divmod(a, b):
    a = poly_trim(list(a))
    b = poly_trim(list(b))
    q = [0] * max(1, len(a) - len(b) + 1)
    r = a[:]
    while len(r) >= len(b) and any(r):
        r = poly_trim(r)
        if len(r) < len(b):
            break
        shift = len(r) - len(b)
        coef = r[-1] // b[-1]
        q[shift] = coef
        for i, c in enumerate(b):
            r[i + shift] -= coef * c
        r = poly_trim(r)
    return q, r


def cyclotomic(q):
    cache = {1: [-1, 1]}

    def get(n):
        if n in cache:
            return cache[n]
        p = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                quot, rem = poly_divmod(p, get(d))
                assert all(c == 0 for c in rem)
                p = quot
        cache[n] = poly_trim(p)
        return cache[n]

    return get(q)


def ring_reduce(v, L):
    _, r = poly_divmod(list(v), cyclotomic(L))
    return tuple(poly_trim(r))


def F_letter(S, L, k, letter):
    """F_letter(k) = sum_{x: S_x=letter} w^{kx} as coefficients of w^0..w^{L-1}."""
    v = [0] * L
    for x, a in enumerate(S):
        if a == letter:
            v[(k * x) % L] += 1
    return tuple(v)


def pair_counts(S, L, alpha):
    """Q[delta][a][b] = #{x: S_x=a, S_{x+delta}=b}."""
    Q = [[[0] * alpha for _ in range(alpha)] for _ in range(L)]
    for d in range(L):
        for x in range(L):
            Q[d][S[x]][S[(x + d) % L]] += 1
    return Q


def M_matrix(S, L, k, alpha):
    """M_k(a,b) = conj(F_a(k)) F_b(k) in Z[w]."""
    F = [F_letter(S, L, k, a) for a in range(alpha)]
    return [[ring_mul(ring_conj(F[a], L), F[b], L) for b in range(alpha)] for a in range(alpha)]


def Q_dft(Q, L, k, alpha):
    """sum_delta Q_delta(a,b) w^{k delta} in Z[w]."""
    out = [[[0] * L for _ in range(alpha)] for _ in range(alpha)]
    for d in range(L):
        for a in range(alpha):
            for b in range(alpha):
                out[a][b][(k * d) % L] += Q[d][a][b]
    return [[tuple(out[a][b]) for b in range(alpha)] for a in range(alpha)]


def support(S, L, alpha=4):
    Z = set()
    for k in range(L):
        F = [F_letter(S, L, k, a) for a in range(alpha)]
        if any(not ring_is_zero(ring_reduce(F[a], L)) for a in range(alpha)):
            Z.add(k)
    return Z


def is_primitive(S):
    L = len(S)
    return all(any(S[(i + p) % L] != S[i] for i in range(L)) for p in range(1, L))


def canon(S):
    L = len(S)
    return min(tuple(S[(i + r) % L] for i in range(L)) for r in range(L))


def pair_sig(S, alpha=4):
    L = len(S)
    Q = pair_counts(S, L, alpha)
    return tuple(tuple(tuple(Q[d][a][b] for b in range(alpha)) for a in range(alpha)) for d in range(L))


def hamming_profile(S):
    L = len(S)
    return tuple(sum(1 for x in range(L) if S[x] != S[(x + d) % L]) for d in range(L))


# ---------------------------------------------- 1. pair data equals F F^*
def check_word_pair_spectrum(S, L, alpha=4):
    Q = pair_counts(S, L, alpha)
    for k in range(L):
        M = M_matrix(S, L, k, alpha)
        D = Q_dft(Q, L, k, alpha)
        for a in range(alpha):
            for b in range(alpha):
                if M[a][b] != D[a][b]:
                    return False
    # inverse DFT identity: L Q_delta(a,b) = sum_k M_k(a,b) w^{-k delta},
    # compared in Z[w] = Z[x]/(Phi_L) (the coefficient representation is not
    # unique in Z[x]/(x^L-1) because x^L-1 is not irreducible)
    for d in range(L):
        for a in range(alpha):
            for b in range(alpha):
                acc = [0] * L
                for k in range(L):
                    Mk = M_matrix(S, L, k, alpha)[a][b]
                    for j, c in enumerate(Mk):
                        if c:
                            acc[(j - k * d) % L] += c
                if ring_reduce(acc, L) != ring_reduce([L * Q[d][a][b]] + [0] * (L - 1), L):
                    return False
    return True


pair_ok = True
for L in range(2, 6):
    for S in product(range(4), repeat=L):
        pair_ok &= check_word_pair_spectrum(S, L)
check("pair data equals F(k)F(k)^* and its inverse DFT, all 4-letter words L=2..5", pair_ok)

pair_ok = True
for L in (6, 7, 8):
    for S in [tuple((i * i + 3 * i + 1) % 4 for i in range(L)),
              tuple((2 * i + 1) % 4 for i in range(L)),
              tuple(0 for _ in range(L))]:
        pair_ok &= check_word_pair_spectrum(S, L)
check("pair data equals F(k)F(k)^*, sampled words L=6..8", pair_ok)


# ---------------------------------------------- 2. Galois invariance + generation
def units(L):
    return [g for g in range(1, L) if gcd(g, L) == 1]


galois_ok = True
for L in range(2, 7):
    for S in product(range(4), repeat=L):
        Z = support(S, L)
        for g in units(L):
            for k in range(L):
                if (k in Z) != ((g * k) % L in Z):
                    galois_ok = False
check("Fourier support is Galois invariant (all 4-letter words L<=6)", galois_ok)

gen_ok = True
for L in range(2, 7):
    for S in product(range(3), repeat=L):
        if not is_primitive(S):
            continue
        Z = support(S, L, alpha=3)
        gen = {0}
        changed = True
        while changed:
            changed = False
            for a in list(gen):
                for b in Z:
                    c = (a + b) % L
                    if c not in gen:
                        gen.add(c)
                        changed = True
        if gen != set(range(L)):
            gen_ok = False
check("primitive word => Fourier support generates Z_L (ternary words L<=6)", gen_ok)


# ---------------------------------------------- 3. phase graph components
def phase_graph_components(S, L, alpha=4):
    """Components of the non-trivial bispectrum relations on Z\\{0}, with the
    conjugation k ~ -k identified.  Trivial relations (a=0, b=0, or the
    coefficient functional vanishing identically) are omitted."""
    Z = sorted(k for k in support(S, L, alpha) if k != 0)
    Zs = set(Z)
    parent = {k: k for k in Z}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    for a in Z:
        for b in Z:
            c = (a + b) % L
            if a == b:
                if c in Zs:
                    union(a, c)          # 2 phi_a = phi_c
            else:
                if c in Zs:
                    union(a, b)          # phi_a + phi_b = phi_c
                    union(b, c)
                elif c == 0:
                    union(a, b)          # phi_a + phi_b = 0
    for k in Z:
        if (-k) % L in Zs:
            union(k, (-k) % L)            # phi_{-k} = -phi_k
    return len({find(k) for k in Z})


# two-defect: one component for L=6..12 (even) with odd spacing
two_defect_comp = True
for L in range(6, 13, 2):
    for d in range(1, L // 2, 2):
        S = [0] * L
        S[0] = 1
        S[d] = 1
        two_defect_comp &= phase_graph_components(tuple(S), L) == 1
check("two-defect words with odd spacing have a connected phase graph (L=6..12)", two_defect_comp)

S_AAACCC = (0, 0, 0, 1, 1, 1)
check("A^3 C^3 at L=6 has a disconnected phase graph",
      phase_graph_components(S_AAACCC, 6) == 2,
      f"components={phase_graph_components(S_AAACCC, 6)}")

# component census: how often disconnected among primitive words
for L in (5, 6, 7):
    disc = 0
    tot = 0
    for S in product(range(3), repeat=L):
        if not is_primitive(S):
            continue
        tot += 1
        if phase_graph_components(S, L, alpha=3) > 1:
            disc += 1
    check(f"phase-graph component census L={L}", True, f"disconnected {disc}/{tot}")


# ---------------------------------------------- 3b. bispectrum insufficiency at A^3 C^3
# eps_1 = e^{i theta}, eps_5 = e^{-i theta}, eps_3 = 1 preserves every
# non-vanishing triple product, for every theta: the bispectrum cannot
# determine phi_1.  (Frequencies outside the support contribute factor 0.)
import math as _math

_theta = 0.7
_eps = {0: 1.0 + 0j, 1: cmath.exp(1j * _theta), 3: 1.0 + 0j,
        5: cmath.exp(-1j * _theta)}
_Z6 = support(S_AAACCC, 6)
bispec_ok = True
for _a in range(6):
    for _b in range(6):
        _c = (_a + _b) % 6
        if _a in _Z6 and _b in _Z6 and _c in _Z6:
            bispec_ok &= abs(_eps[_a] * _eps[_b] * _eps[_c].conjugate() - 1) < 1e-9
check("A^3 C^3: a non-rotation phase family preserves every bispectrum product", bispec_ok)

# ---------------------------------------------- 3c. triple moments separate the L=6 collision
def triple_count(S, t2, t3, pattern):
    L = len(S)
    return sum(1 for x in range(L)
               if S[x] == pattern[0] and S[(x + t2) % L] == pattern[1] and S[(x + t3) % L] == pattern[2])


_S1 = (0, 0, 1, 1, 0, 1)
_S2 = (0, 0, 1, 0, 1, 1)
_sep = [(t2, t3, pat) for t2 in range(6) for t3 in range(6) if len({0, t2, t3}) == 3
        for pat in product((0, 1), repeat=3)
        if triple_count(_S1, t2, t3, pat) != triple_count(_S2, t2, t3, pat)]
check("L=6 collision is separated by triple moments (e.g. offsets 1,3, pattern 000: counts 0 vs 1)",
      len(_sep) > 0 and triple_count(_S1, 1, 3, (0, 0, 0)) == 0 and triple_count(_S2, 1, 3, (0, 0, 0)) == 1,
      f"separating triples={len(_sep)}")


# ---------------------------------------------- 4. Hamming profile from pairs
ham_ok = True
for L in range(2, 7):
    for S in product(range(3), repeat=L):
        Q = pair_counts(S, L, 3)
        prof = tuple(L - sum(Q[d][a][a] for a in range(3)) for d in range(L))
        ham_ok &= prof == hamming_profile(S)
check("Hamming profile H_delta = L - sum_a Q_delta(a,a) (ternary L<=6)", ham_ok)


# ---------------------------------------------- 5. pair-ambiguity census
def census_binary(L):
    groups = {}
    for S in product((0, 1), repeat=L):
        if not is_primitive(S):
            continue
        groups.setdefault(pair_sig(S, 2), set()).add(canon(S))
    sizes = sorted((len(v) for v in groups.values()), reverse=True)
    return len(groups), sizes


census_lines = []
for L in range(6, 17):
    ncls, sizes = census_binary(L)
    census_lines.append(f"L={L}: classes={ncls} max={sizes[0]}")

# the explicit L=6 collision
S1 = (0, 0, 1, 1, 0, 1)
S2 = (0, 0, 1, 0, 1, 1)
coll_ok = pair_sig(S1, 2) == pair_sig(S2, 2)
rots = {canon(S2)}
rot2 = {tuple(S2[(i + r) % 6] for i in range(6)) for r in range(6)}
coll_ok &= canon(S1) not in {canon(x) for x in rot2}
check("L=6 collision: same pair data, not rotations", coll_ok,
      f"D={hamming_profile(S1)}")
check("collision census L=6..16", True, "; ".join(census_lines))

# epsilon_k = F'_1(k)/F_1(k) for the collision, and Galois equivariance eps_{gk}=eps_k^g
F1 = [F_letter(S1, 6, k, 1) for k in range(6)]
F2 = [F_letter(S2, 6, k, 1) for k in range(6)]


def ring_eval(v, k, L):
    return sum(c * cmath.exp(2j * cmath.pi * (k * j % L) / L) for j, c in enumerate(v))


eps = {}
for k in range(1, 6):
    a = ring_eval(F1[k], 1, 6)
    b = ring_eval(F2[k], 1, 6)
    if abs(a) > 1e-9:
        eps[k] = b / a
eq_ok = True
for k, e in eps.items():
    for g in units(6):
        if (g * k) % 6 in eps:
            eq_ok &= abs(eps[(g * k) % 6] - e ** g) < 1e-9
check("Galois equivariance eps_{gk} = sigma_g(eps_k) on the L=6 collision", eq_ok,
      "; ".join(f"eps_{k}={eps[k]:.4f}" for k in sorted(eps)))


# ---------------------------------------------- 6. two-defect pair rigidity
def pair_class_binary(S):
    L = len(S)
    sig = pair_sig(S, 2)
    return {canon(T) for T in product((0, 1), repeat=L) if pair_sig(T, 2) == sig}


two_ok = True
for L in range(5, 13):
    for d in range(1, (L + 1) // 2):
        if 2 * d == L:
            continue
        S = [0] * L
        S[0] = 1
        S[d] = 1
        cls = pair_class_binary(tuple(S))
        two_ok &= cls == {canon(tuple(S))}
check("every two-defect word has a singleton pair class (L=5..12)", two_ok)

# A^3 C^3 is pair rigid but phase-graph disconnected
check("A^3 C^3 is pair rigid", pair_class_binary(S_AAACCC) == {canon(S_AAACCC)})


print()
if FAIL:
    print(f"FAILED: {len(FAIL)} checks: {FAIL}")
    raise SystemExit(1)
print("OK: all session-49 pair-spectrum checks passed")
