#!/usr/bin/env python3
"""Independent finite checks for the session-49 decoder/pinning audit (#506).

This script was written for
``docs/research/session49-decoder-pinning-audit-506.md``.  It does not import
or reuse the three audited verifiers.  It re-derives, with exact rational /
integer arithmetic where feasible:

* the inverse 5% channel and the pair-count = rank-one Fourier identity;
* Galois equivariance and support generation on the finite ranges stated;
* the L=6 pair collision (integral phases), the A^3C^3 bispectrum family,
  and two-defect pair rigidity;
* the L=7 non-integral phase (exact coefficients, elementary power check),
  integrality for every DNA pair class with L<=6, and non-integral classes
  for binary L=8..14 (existence only);
* the L=12 pair/triple collision and its order-4 separator, the binary
  first triple collision at L=12, and no DNA triple collision for L<=7;
* Bernstein coefficients for order-r moments (the printed Note-2 constants
  are shown to be about a factor of two too small);
* a repaired cyclic backtracking lister, checked against brute force;
* the clean/noisy per-read covariance identities (including cross terms),
  the block-word variance, and the exact block pair laws;
* the Cramer-Rao quantity on its actual h=10L slice, a counterexample to
  the unqualified "from L=4" wording, and a toy affine mean-model showing
  that covariance alone does not determine a Cramer-Rao bound;
* the analytic constant inequalities behind the block pair-window estimator
  (rational bounds, plus a finite sanity scan), and the integer-step
  survivor quantities z(h') on finite ranges.

Finite checks are labelled as such in the output.  Run from the repo root:

    python3 docs/research/verify_506_session49_bdaudit.py
"""

from __future__ import annotations

import math
import os
import time
from fractions import Fraction
from itertools import combinations, product

FAILS: list[str] = []
_TIMING = bool(os.environ.get("AUDIT_TIMING"))
_LAST = [time.perf_counter()]


def check(label: str, ok: bool, detail: str = "") -> None:
    suffix = f": {detail}" if detail else ""
    if _TIMING:
        now = time.perf_counter()
        suffix += f" [{now - _LAST[0]:.2f}s]"
        _LAST[0] = now
    if ok:
        print(f"[ok] {label}" + suffix)
    else:
        print(f"[FAIL] {label}" + suffix)
        FAILS.append(label)


# --------------------------------------------------------------------------
# Polynomials over Q (coefficients low -> high) and cyclotomic polynomials
# --------------------------------------------------------------------------

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def pmul(a, b):
    if not a or not b:
        return [Fraction(0)]
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] += ca * cb
    return trim(out)


def pdivmod(a, b):
    """Quotient/remainder of Fraction polynomials; b monic or not."""
    a = [Fraction(x) for x in a]
    b = [Fraction(x) for x in b]
    da = len(trim(a)) - 1
    db = len(trim(b)) - 1
    if da < db:
        return [Fraction(0)], trim(a)
    a = a + [Fraction(0)] * (da + 1 - len(a))
    q = [Fraction(0)] * (da - db + 1)
    inv_lead = 1 / b[db]
    for e in range(da - db, -1, -1):
        coeff = a[e + db] * inv_lead
        q[e] = coeff
        if coeff:
            for i in range(db + 1):
                a[e + i] -= coeff * b[i]
    return trim(q), trim(a[:db] if db else a)


_PHI_CACHE: dict[int, tuple[Fraction, ...]] = {}
_PHI_INT_CACHE: dict[int, tuple[int, ...]] = {}


def cyclotomic(n: int) -> tuple[Fraction, ...]:
    if n in _PHI_CACHE:
        return _PHI_CACHE[n]
    if n == 1:
        out = (Fraction(-1), Fraction(1))
        _PHI_CACHE[n] = out
        return out
    prod = [Fraction(1)]
    for d in range(1, n):
        if n % d == 0:
            prod = pmul(prod, list(cyclotomic(d)))
    target = [Fraction(0)] * (n + 1)
    target[0] = Fraction(-1)
    target[n] = Fraction(1)
    q, r = pdivmod(target, prod)
    assert all(v == 0 for v in r), (n, r)
    out = tuple(q)
    _PHI_CACHE[n] = out
    return out


def cyclotomic_int(n: int) -> tuple[int, ...]:
    if n not in _PHI_INT_CACHE:
        vals = cyclotomic(n)
        assert all(v.denominator == 1 for v in vals)
        _PHI_INT_CACHE[n] = tuple(int(v) for v in vals)
    return _PHI_INT_CACHE[n]


def phi_deg(n: int) -> int:
    return len(cyclotomic(n)) - 1


# --------------------------------------------------------------------------
# Cyclotomic field Q(zeta_n) = Q[x]/Phi_n(x), elements as Fraction tuples
# --------------------------------------------------------------------------

def _reduce_mod(coeffs, phi):
    """Reduce a polynomial (list, low->high) modulo monic phi; coeffs may be
    Fraction or int.  Returns a list of length deg(phi)."""
    deg = len(phi) - 1
    p = list(coeffs) + [type(phi[0])(0)] * max(0, deg - len(coeffs))
    # work with a mutable copy long enough for the input
    p = list(coeffs)
    if len(p) < deg:
        p += [p[0] * 0] * (deg - len(p))
    for e in range(len(p) - 1, deg - 1, -1):
        coeff = p[e]
        if coeff:
            base = e - deg
            for i in range(deg):
                p[base + i] -= coeff * phi[i]
            p[e] = coeff * 0
    return p[:deg]


def _mulmod(vals_a, vals_b, phi):
    deg = len(phi) - 1
    if deg == 0:
        return ()
    prod = [vals_a[0] * 0] * (2 * deg - 1)
    for i, ca in enumerate(vals_a):
        if ca:
            for j, cb in enumerate(vals_b):
                if cb:
                    prod[i + j] += ca * cb
    return tuple(_reduce_mod(prod, phi))


def cyc_zero(n):
    return (Fraction(0),) * phi_deg(n)


def cyc_one(n):
    d = phi_deg(n)
    return (Fraction(1),) + (Fraction(0),) * (d - 1)


def cyc_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cyc_scale(a, s):
    return tuple(x * s for x in a)


def cyc_mul(n, a, b):
    return _mulmod(a, b, cyclotomic(n))


def cyc_pow(n, a, e):
    if e < 0:
        a = cyc_inv(n, a)
        e = -e
    out = cyc_one(n)
    base = a
    while e:
        if e & 1:
            out = cyc_mul(n, out, base)
        e >>= 1
        if e:
            base = cyc_mul(n, base, base)
    return out


_INV_CACHE: dict[tuple[int, tuple[Fraction, ...]], tuple[Fraction, ...]] = {}


def _solve(matrix_rows, rhs):
    """Solve matrix_rows * x = rhs over Q (Fractions), square system."""
    n = len(rhs)
    aug = [list(matrix_rows[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        assert piv is not None, "singular system"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    return tuple(aug[i][n] for i in range(n))


def cyc_inv(n, a):
    key = (n, a)
    if key in _INV_CACHE:
        return _INV_CACHE[key]
    deg = phi_deg(n)
    assert any(a), "zero has no inverse"
    # columns: a * zeta^j
    cols = []
    for j in range(deg):
        basis = tuple(Fraction(1) if i == j else Fraction(0) for i in range(deg))
        cols.append(cyc_mul(n, a, basis))
    # matrix rows: row i = [cols[j][i] for j]
    rows = [[cols[j][i] for j in range(deg)] for i in range(deg)]
    rhs = [Fraction(1)] + [Fraction(0)] * (deg - 1)
    inv = _solve(rows, rhs)
    assert cyc_mul(n, a, inv) == cyc_one(n)
    _INV_CACHE[key] = inv
    return inv


def cyc_zeta_pow(n, e):
    """zeta_n^e as an element of Q(zeta_n)."""
    deg = phi_deg(n)
    if deg == 1:
        # Phi_1 = x-1 -> zeta=1; Phi_2 = x+1 -> zeta=-1.
        phi = cyclotomic(n)
        return (Fraction(1),) if e % n == 0 else (-phi[0],)
    poly = [Fraction(0)] * (e % n + 1)
    poly[e % n] = Fraction(1)
    return tuple(_reduce_mod(poly, cyclotomic(n)))


def cyc_sigma(n, a, g):
    """Automorphism zeta_n -> zeta_n^g applied to a (g coprime to n)."""
    out = cyc_zero(n)
    for i, c in enumerate(a):
        if c:
            out = cyc_add(out, cyc_scale(cyc_zeta_pow(n, g * i), c))
    return out


def cyc_is_zero(a):
    return all(v == 0 for v in a)


def cyc_is_integral(a):
    return all(v.denominator == 1 for v in a)


def cyc_denominator(a):
    d = 1
    for v in a:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d


# Integer version of Q(zeta_n) arithmetic for algebraic integers (fast path
# for the pair-Fourier identity, where every element is in Z[zeta_L]).

def _mulmod_int(a, b, phi):
    deg = len(phi) - 1
    prod = [0] * (2 * deg - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    prod[i + j] += ca * cb
    return tuple(_reduce_mod(prod, phi))


def intcyc_zeta_pow(n, e):
    deg = phi_deg(n)
    phi = cyclotomic_int(n)
    if deg == 1:
        return (-phi[0],) if e % n else (1,)
    poly = [0] * (e % n + 1)
    poly[e % n] = 1
    return tuple(_reduce_mod(poly, phi))


# --------------------------------------------------------------------------
# Words: pair counts, rotations, primitivity, Fourier components
# --------------------------------------------------------------------------

def pair_counts_flat(S, alpha):
    L = len(S)
    q = [0] * (L * alpha * alpha)
    for d in range(L):
        base_d = d * alpha * alpha
        for x in range(L):
            q[base_d + S[x] * alpha + S[(x + d) % L]] += 1
    return tuple(q)


def pair_count(S, alpha, d, a, b):
    L = len(S)
    return sum(1 for x in range(L) if S[x] == a and S[(x + d) % L] == b)


def rotations(S):
    L = len(S)
    return [tuple(S[(i + r) % L] for i in range(L)) for r in range(L)]


def canon(S):
    return min(rotations(S))


def is_primitive(S):
    L = len(S)
    return all(rotations(S)[r] != tuple(S) for r in range(1, L))


def hamming_profile(S):
    L = len(S)
    return tuple(sum(1 for x in range(L) if S[x] != S[(x + d) % L]) for d in range(L))


def order_of(k, L):
    return L // math.gcd(k, L)


def f_letter_big(S, k, b):
    """F_b(k) in Q(zeta_L)."""
    L = len(S)
    out = cyc_zero(L)
    for x, letter in enumerate(S):
        if letter == b:
            out = cyc_add(out, cyc_zeta_pow(L, k * x))
    return out


def f_letter_sub(S, k, b):
    """F_b(k) viewed in Q(zeta_d), d = order of k (zeta_L^k = zeta_d^u)."""
    L = len(S)
    d = order_of(k, L)
    g = math.gcd(k, L)
    u = (k // g) % d
    out = cyc_zero(d)
    for x, letter in enumerate(S):
        if letter == b:
            out = cyc_add(out, cyc_zeta_pow(d, u * x))
    return out


def eps_sub(S, Sp, k, alpha, all_letters=False):
    """Phase ratio eps_k in Q(zeta_d); optionally check all letters agree."""
    d = order_of(k, len(S))
    found = None
    for b in range(alpha):
        f = f_letter_sub(S, k, b)
        if cyc_is_zero(f):
            continue
        fp = f_letter_sub(Sp, k, b)
        e = cyc_mul(d, fp, cyc_inv(d, f))
        if found is None:
            found = e
            if not all_letters:
                break
        else:
            assert e == found, (S, Sp, k, b)
    return found, d


def eps_big(S, Sp, k, alpha):
    L = len(S)
    out = None
    for b in range(alpha):
        f = f_letter_big(S, k, b)
        if cyc_is_zero(f):
            continue
        fp = f_letter_big(Sp, k, b)
        e = cyc_mul(L, fp, cyc_inv(L, f))
        if out is None:
            out = e
        else:
            assert e == out
    return out


def poly_zero_mod_zero_one(coeffs, d):
    """True iff the 0/1 polynomial coeffs (low->high) is 0 mod Phi_d."""
    phi = cyclotomic_int(d)
    rem = _reduce_mod([int(c) for c in coeffs], phi)
    return all(v == 0 for v in rem)


def support_set(S, alpha):
    """{k : F(k) != 0} via the Phi_d-divisibility criterion (exact)."""
    L = len(S)
    polys = [[1 if letter == b else 0 for letter in S] for b in range(alpha)]
    by_order = {}
    for d in range(1, L + 1):
        if L % d == 0:
            by_order[d] = [poly_zero_mod_zero_one(polys[b], d) for b in range(alpha)]
    Z = set()
    for k in range(L):
        d = order_of(k, L)
        if not all(by_order[d]):
            Z.add(k)
    return Z


def count_pattern(S, offsets, pattern):
    L = len(S)
    return sum(
        1 for x in range(L)
        if all(S[(x + t) % L] == pattern[i] for i, t in enumerate(offsets))
    )


def triple_sig_bytes(S, alpha, distinct_only=True):
    L = len(S)
    out = bytearray()
    for t2 in range(L):
        for t3 in range(L):
            if distinct_only and len({0, t2, t3}) < 3:
                continue
            counts = bytearray(alpha ** 3)
            for x in range(L):
                idx = (S[x] * alpha + S[(x + t2) % L]) * alpha + S[(x + t3) % L]
                counts[idx] += 1
            out.extend(counts)
    return bytes(out)


def quad_sig_bytes(S, alpha):
    L = len(S)
    out = bytearray()
    for ts in product(range(L), repeat=3):
        if len({0, *ts}) < 4:
            continue
        counts = bytearray(alpha ** 4)
        for x in range(L):
            a, b, c, e = (S[x], S[(x + ts[0]) % L], S[(x + ts[1]) % L], S[(x + ts[2]) % L])
            counts[((a * alpha + b) * alpha + c) * alpha + e] += 1
        out.extend(counts)
    return bytes(out)


# --------------------------------------------------------------------------
# 0.  The inverse channel
# --------------------------------------------------------------------------

ALPHA_INV = Fraction(59, 56)


def check_inverse_channel():
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
    M = [[ALPHA_INV if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]

    def matmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    I = [[Fraction(1) if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    row_norm = max(sum(abs(M[a][b]) for b in range(4)) for a in range(4))
    ok = matmul(K, M) == I and matmul(M, K) == I and row_norm == Fraction(62, 56)
    check("M = K^-1 with M(a,a)=59/56, M(a,b)=-1/56; ||M||_inf = 62/56", ok)


# --------------------------------------------------------------------------
# 1.  Note 1: pair data = F(k)F(k)^*, support, Hamming, witnesses
# --------------------------------------------------------------------------

def check_pair_fourier_identity():
    # DFT kernel inversion, once per L (exact, in Z[zeta_L]).
    kernel_ok = True
    for L in range(2, 13):
        phi = cyclotomic_int(L)
        for delta in range(L):
            for delta2 in range(L):
                s = [0] * phi_deg(L)
                for k in range(L):
                    zp = intcyc_zeta_pow(L, k * (delta - delta2))
                    s = [x + y for x, y in zip(s, zp)]
                expect = [L] + [0] * (phi_deg(L) - 1)
                kernel_ok &= tuple(s) == tuple(expect if delta == delta2 else [0] * phi_deg(L))
    check("DFT kernel: (1/L) sum_k zeta^{k(d-d')} = delta_{d,d'} (L<=12)", kernel_ok)

    # Identity for all 4-letter words L<=5, in Z[zeta_L] (integer arithmetic).
    ok = True
    total = 0
    for L in range(2, 6):
        phi = cyclotomic_int(L)
        deg = phi_deg(L)
        zpows = [[intcyc_zeta_pow(L, k * x) for x in range(L)] for k in range(L)]
        for S in product(range(4), repeat=L):
            total += 1
            Q = pair_counts_flat(S, 4)
            for k in range(L):
                # F_a(k), conj(F_a(k)) as integer tuples
                F = []
                Fc = []
                for a in range(4):
                    va = [0] * deg
                    vc = [0] * deg
                    for x, letter in enumerate(S):
                        if letter == a:
                            va = [u + v for u, v in zip(va, zpows[k][x])]
                            vc = [u + v for u, v in zip(vc, zpows[(-k) % L][x])]
                    F.append(tuple(va))
                    Fc.append(tuple(vc))
                for a in range(4):
                    for b in range(4):
                        lhs = [0] * deg
                        for d in range(L):
                            c = Q[d * 16 + a * 4 + b]
                            if c:
                                zp = zpows[k][d]
                                lhs = [u + c * v for u, v in zip(lhs, zp)]
                        rhs = _mulmod_int(Fc[a], F[b], phi)
                        if tuple(lhs) != rhs:
                            ok = False
    check(f"sum_delta Q_delta(a,b) zeta^(k delta) = conj(F_a(k)) F_b(k), "
          f"all 4-letter words L<=5 ({total} words)", ok)


def check_support_and_hamming():
    sup_ok = True
    gen_ok = True
    ham_ok = True
    for L in range(2, 7):
        units = [g for g in range(L) if math.gcd(g, L) == 1]
        for S in product(range(3), repeat=L):
            Z = support_set(S, 3)
            if 0 not in Z:
                sup_ok = False
            for g in units:
                if { (g * k) % L for k in Z } != Z:
                    sup_ok = False
            # subgroup generated by Z
            gen = {0}
            changed = True
            while changed:
                changed = False
                for a in list(gen):
                    for b in Z:
                        if (a + b) % L not in gen:
                            gen.add((a + b) % L)
                            changed = True
            if is_primitive(S) != (gen == set(range(L))):
                gen_ok = False
            Q = pair_counts_flat(S, 3)
            prof = tuple(L - sum(Q[d * 9 + a * 3 + a] for a in range(3)) for d in range(L))
            if prof != hamming_profile(S):
                ham_ok = False
    check("support Galois-invariant, contains 0 (ternary L<=6)", sup_ok)
    check("primitive <=> support generates Z_L (ternary L<=6)", gen_ok)
    check("Hamming profile H_d = L - sum_a Q_d(a,a) (ternary L<=6)", ham_ok)


def check_L6_collision():
    S = (0, 0, 1, 1, 0, 1)
    Sp = (0, 0, 1, 0, 1, 1)
    ok = (pair_counts_flat(S, 2) == pair_counts_flat(Sp, 2)
          and is_primitive(S) and is_primitive(Sp)
          and canon(S) != canon(Sp)
          and hamming_profile(S) == (0, 4, 4, 2, 4, 4))
    check("L=6 collision: same pair data, primitive, not rotations, "
          "Hamming (0,4,4,2,4,4)", ok)

    # eps_k integral roots and exact Galois equivariance in Q(zeta_6).
    eps = {}
    int_ok = True
    for k in range(6):
        e, d = eps_sub(S, Sp, k, 2, all_letters=True)
        if e is None:
            continue
        eps[k] = e
        if not cyc_is_integral(e):
            int_ok = False
        bound = d if d % 2 == 0 else 2 * d
        if cyc_pow(d, e, bound) != cyc_one(d):
            int_ok = False
    gal_ok = True
    for k, e in eps.items():
        eb = eps_big(S, Sp, k, 2)
        for g in (1, 5):
            gk = (g * k) % 6
            if gk in eps:
                gal_ok &= eps_big(S, Sp, gk, 2) == cyc_sigma(6, eb, g)
    check("L=6 collision: every eps_k integral (root of unity) and "
          "eps_{gk} = sigma_g(eps_k) exactly", int_ok and gal_ok,
          f"eps_1 coeffs in Q(zeta_6): {tuple(str(c) for c in eps[1])}")

    sep = count_pattern(S, (0, 1, 3), (0, 0, 0)), count_pattern(Sp, (0, 1, 3), (0, 0, 0))
    check("L=6 collision triple-separated at offsets (1,3) pattern 000",
          sep == (0, 1), f"counts {sep}")


def check_A3C3():
    S = (0, 0, 0, 1, 1, 1)
    Z = support_set(S, 2)
    # symbolic phase exponents: eps_1 = t, eps_5 = t^-1, eps_3 = eps_0 = 1
    expo = {0: 0, 1: 1, 3: 0, 5: -1}
    pres_ok = Z == {0, 1, 3, 5}
    for a in range(6):
        for b in range(6):
            c = (a + b) % 6
            if a in Z and b in Z and c in Z:
                # some letter triple has all components nonzero?
                nonzero = False
                for c0 in range(2):
                    for c1 in range(2):
                        for c2 in range(2):
                            Fa = f_letter_big(S, a, c0)
                            Fb = f_letter_big(S, b, c1)
                            Fc = f_letter_big(S, c, c2)
                            if not (cyc_is_zero(Fa) or cyc_is_zero(Fb) or cyc_is_zero(Fc)):
                                nonzero = True
                if nonzero and expo[a] + expo[b] - expo[c] != 0:
                    pres_ok = False
    check("A^3C^3 (L=6): support {0,1,3,5}; eps_1=t, eps_5=t^-1, eps_3=1 "
          "preserves every non-vanishing bispectrum product", pres_ok)

    # pair rigidity by brute force over binary words (letter counts from Q_0
    # force any DNA pair-equivalent word to be binary with three 1s).
    target = pair_counts_flat(S, 2)
    cls = {canon(T) for T in product((0, 1), repeat=6) if pair_counts_flat(T, 2) == target}
    check("A^3C^3 is pair-rigid (brute force, binary words L=6)", cls == {canon(S)})


def check_two_defect():
    # Direct formula: Q_d(C,C) = 1 exactly at lags {spacing, L-spacing}.
    formula_ok = True
    for L in range(4, 31):
        for d in range(1, (L - 1) // 2 + 1):
            S = [0] * L
            S[0] = 1
            S[d] = 1
            got = [delta for delta in range(1, L) if pair_count(tuple(S), 2, delta, 1, 1) == 1]
            if got != sorted({d, L - d}):
                formula_ok = False
            if sum(1 for x in S if x == 1) != 2:
                formula_ok = False
    check("two-defect: Q_delta(C,C)=1 exactly at delta in {d,L-d} (L<=30, all d<L/2)",
          formula_ok)

    # Brute-force singleton pair classes for binary L<=10 (L=11,12 are in the
    # binary census below via group sizes for these specific words).
    ok = True
    for L in range(5, 11):
        groups = {}
        for T in product((0, 1), repeat=L):
            groups.setdefault(pair_counts_flat(T, 2), set()).add(canon(T))
        for d in range(1, (L - 1) // 2 + 1):
            S = [0] * L
            S[0] = 1
            S[d] = 1
            if groups[pair_counts_flat(tuple(S), 2)] != {canon(tuple(S))}:
                ok = False
    check("two-defect words have singleton pair class (brute force, binary L<=10)", ok)


def _phase_graph_components(S, alpha):
    L = len(S)
    Z = sorted(k for k in support_set(S, alpha) if k != 0)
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
            if c in Zs:
                for u, v in ((a, b), (a, c), (b, c)):
                    if u in parent and v in parent:
                        union(u, v)
            elif c == 0:
                union(a, b)
    for k in Z:
        if (-k) % L in Zs:
            union(k, (-k) % L)
    return len({find(k) for k in Z}) if Z else 0


def check_phase_graph_diagnostics():
    ok = True
    for L in (6, 8, 10, 12):
        for d in range(1, L // 2, 2):
            S = [0] * L
            S[0] = 1
            S[d] = 1
            ok &= _phase_graph_components(tuple(S), 2) == 1
    ok &= _phase_graph_components((0, 0, 0, 1, 1, 1), 2) == 2
    check("phase-graph diagnostic: two-defect (L=6..12 even, odd spacing) "
          "connected; A^3C^3 has 2 components", ok)

    census = {}
    for L in (5, 6, 7):
        disc = tot = 0
        for S in product(range(3), repeat=L):
            if not is_primitive(S):
                continue
            tot += 1
            if _phase_graph_components(S, 3) > 1:
                disc += 1
        census[L] = (disc, tot)
    check("phase-graph census (ternary primitive words), diagnostic only",
          census == {5: (0, 240), 6: (18, 696), 7: (0, 2184)},
          f"{census}")


def census_binary(L):
    """Pair-class census for binary words via masks.

    Signature (n1, Q11(delta)) determines all binary pair counts (row/column
    sums).  Returns dict signature -> set of canonical rotation codes."""
    n_masks = 1 << L
    full = n_masks - 1
    groups = {}
    for mask in range(n_masks):
        # canonical rotation code and primitivity in one rotation sweep
        is_prim = True
        can = mask
        m = mask
        for r in range(1, L):
            m = ((m >> 1) | ((m & 1) << (L - 1))) & full if r == 1 else \
                (((mask >> r) | (mask << (L - r))) & full)
            if m == mask:
                is_prim = False
            if m < can:
                can = m
        if not is_prim:
            continue
        pos = [i for i in range(L) if (mask >> i) & 1]
        q11 = [0] * L
        for i in pos:
            for j in pos:
                q11[(j - i) % L] += 1
        sig = (len(pos), tuple(q11))
        groups.setdefault(sig, set()).add(can)
    return groups


def check_binary_census():
    expected = {6: (8, 2), 7: (16, 2), 8: (23, 2), 9: (42, 2), 10: (66, 4),
                11: (124, 2), 12: (185, 4), 13: (372, 4), 14: (596, 4),
                15: (1134, 4), 16: (1847, 8)}
    ok = True
    detail = []
    stored = {}
    for L in range(6, 17):
        groups = census_binary(L)
        sizes = [len(v) for v in groups.values()]
        got = (len(groups), max(sizes))
        detail.append(f"L={L}: {got}")
        if got != expected[L]:
            ok = False
        if L <= 12:
            stored[L] = groups
    check("binary pair-class census L=6..16 (classes, max size) matches Note 1 table",
          ok, "; ".join(detail))
    return stored


# --------------------------------------------------------------------------
# 2.  Note 2: L=7 non-integrality, L=12 triple collision, Bernstein, listers
# --------------------------------------------------------------------------

def check_L7():
    S = (0, 0, 0, 1, 0, 1, 1)
    Sp = (0, 0, 0, 1, 1, 0, 1)
    ok = (pair_counts_flat(S, 2) == pair_counts_flat(Sp, 2)
          and is_primitive(S) and is_primitive(Sp) and canon(S) != canon(Sp))
    check("L=7 pair: identical pair data, primitive, not rotations", ok)

    e, d = eps_sub(S, Sp, 1, 2, all_letters=True)
    expect = (Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2),
              Fraction(0), Fraction(0), Fraction(1, 2))
    check("L=7 eps_1 = (1+z-z^2+z^5)/2 in Q(zeta_7) (exact coefficients)",
          d == 7 and e == expect, f"eps_1={e}")

    # Direct power check: roots of unity in Q(zeta_7) are mu_14 (standard
    # cyclotomic fact); no power 1..14 equals 1, so eps_1 is not a root.
    not_root = all(cyc_pow(7, e, m) != cyc_one(7) for m in range(1, 15))
    # Numeric modulus (diagnostic only; pair equality gives |eps|=1 exactly).
    import cmath
    num = sum(float(c) * cmath.exp(2j * math.pi * i / 7) for i, c in enumerate(e))
    check("L=7 eps_1 non-integral and no power <=14 is 1 (not a root of unity)",
          (not cyc_is_integral(e)) and not_root, f"|eps_1|={abs(num):.12f} (numeric)")


def _pair_groups_all_words(L, alpha):
    groups = {}
    for S in product(range(alpha), repeat=L):
        groups.setdefault(pair_counts_flat(S, alpha), []).append(S)
    return groups


def check_integrality_minimality():
    # Every pair class over the DNA alphabet, L<=6, has integral phases.
    ok = True
    bad = []
    for L in range(2, 7):
        groups = _pair_groups_all_words(L, 4)
        for sig, words in groups.items():
            if len(words) < 2:
                continue
            reps = sorted({canon(w) for w in words})
            base = reps[0]
            for other in reps[1:]:
                # compare the actual words base/other (rotation reps)
                if pair_counts_flat(base, 4) != pair_counts_flat(other, 4):
                    continue
                for k in range(L):
                    e, d = eps_sub(base, other, k, 4, all_letters=False)
                    if e is not None and not cyc_is_integral(e):
                        ok = False
                        bad.append((L, k))
    check("DNA integrality census: all pair classes integral for L<=6 "
          "(hence L=7 is the first non-integral length)", ok, f"bad={bad[:3]}")

    # Existence of a non-integral binary class for each L=8..14 (stop early).
    # Reuse the mask census (signature (n1,Q11) determines binary pair counts;
    # full pair-count equality is asserted for each candidate pair below).
    exists = {}
    for L in range(8, 15):
        groups = census_binary(L)
        found = False
        for cls in groups.values():
            if len(cls) < 2:
                continue
            elems = [tuple((code >> i) & 1 for i in range(L)) for code in sorted(cls)]
            for other in elems[1:]:
                assert pair_counts_flat(elems[0], 2) == pair_counts_flat(other, 2)
                for k in range(1, L):
                    e, d = eps_sub(elems[0], other, k, 2, all_letters=False)
                    if e is not None and not cyc_is_integral(e):
                        found = True
                        break
                if found:
                    break
            if found:
                break
        exists[L] = found
    check("non-integral binary pair classes exist for every L=8..14 (existence only)",
          all(exists.values()), f"{exists}")


def check_L12():
    S = (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1)
    Sp = (0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1)
    ok = (pair_counts_flat(S, 2) == pair_counts_flat(Sp, 2)
          and is_primitive(S) and is_primitive(Sp) and canon(S) != canon(Sp))
    check("L=12 pair: identical pair data, primitive, not rotations", ok)

    trip_all = triple_sig_bytes(S, 2, distinct_only=False) == triple_sig_bytes(Sp, 2, distinct_only=False)
    trip_dist = triple_sig_bytes(S, 2, distinct_only=True) == triple_sig_bytes(Sp, 2, distinct_only=True)
    check("L=12 pair: identical triple counts (all offsets, and distinct offsets)",
          trip_all and trip_dist)

    q = (count_pattern(S, (0, 1, 2, 4), (0, 0, 0, 0)),
         count_pattern(Sp, (0, 1, 2, 4), (0, 0, 0, 0)))
    check("L=12 pair separated by order-4 moment at offsets (1,2,4), pattern 0000",
          q == (1, 0), f"counts {q}")

    bad_k = []
    for k in (3, 9):
        e, d = eps_sub(S, Sp, k, 2, all_letters=False)
        if e is not None and not cyc_is_integral(e):
            # roots of unity in Q(zeta_4)=Q(i) are mu_4; check powers directly
            if all(cyc_pow(d, e, m) != cyc_one(d) for m in range(1, 5)):
                bad_k.append(k)
    check("L=12 triple-collision pair has non-integral, non-root phases at k=3,9",
          bad_k == [3, 9], f"k={bad_k}")


def check_triple_census(binary_groups):
    # Binary: first distinct-rotation-class triple collision at L=12, and
    # every such collision up to L=12 is separated at order 4.
    first = None
    quad_bad = []
    for L in range(6, 13):
        # binary_groups maps mask-signature -> canonical codes; rebuild word groups
        groups = {}
        for S in product((0, 1), repeat=L):
            if not is_primitive(S):
                continue
            groups.setdefault(pair_counts_flat(S, 2), set()).add(canon(S))
        for cls in groups.values():
            if len(cls) < 2:
                continue
            by3 = {}
            for S in cls:
                by3.setdefault(triple_sig_bytes(S, 2), []).append(S)
            for v in by3.values():
                if len(v) > 1:
                    if first is None:
                        first = L
                    by4 = {}
                    for S in v:
                        by4.setdefault(quad_sig_bytes(S, 2), []).append(S)
                    if any(len(w) > 1 for w in by4.values()):
                        quad_bad.append(L)
    check("binary census: first triple collision at L=12; all triple collisions "
          "L<=12 separated at order 4", first == 12 and not quad_bad,
          f"first={first}, quad_bad={quad_bad}")

    # DNA, L<=7: no distinct-rotation-class triple collision in any pair class
    # (grouping all words, not only primitive ones).
    dna_bad = []
    for L in range(2, 8):
        groups = _pair_groups_all_words(L, 4)
        bad = 0
        for words in groups.values():
            reps = {canon(w) for w in words}
            if len(reps) < 2:
                continue
            by3 = {}
            for S in reps:
                by3.setdefault(triple_sig_bytes(S, 4), []).append(S)
            bad += sum(1 for v in by3.values() if len(v) > 1)
        if bad:
            dna_bad.append(L)
    check("DNA census: no pair-class triple collision for L<=7", not dna_bad,
          f"bad lengths={dna_bad}")


def check_moment_variance():
    # Exact E/Var of T_r by enumerating rotation x noise outcomes, using
    # integer weights: per coordinate Prob numerator 57 (match) or 1 over 60.
    def mean_var(S, offsets, pattern):
        L = len(S)
        r = len(offsets)
        s1 = 0
        s2 = 0
        for rot in range(L):
            clean = [S[(rot + j) % L] for j in range(L)]
            for Y in product(range(4), repeat=L):
                w = 1
                for j in range(L):
                    w *= 57 if Y[j] == clean[j] else 1
                tnum = 0
                for x in range(L):
                    prod = 1
                    for i, t in enumerate(offsets):
                        prod *= 59 if Y[(x + t) % L] == pattern[i] else -1
                    tnum += prod
                s1 += w * tnum
                s2 += w * tnum * tnum
        # p_event = w / (L * 60^L);  T = tnum / (L * 56^r)
        den1 = L * (60 ** L) * L * (56 ** r)
        den2 = L * (60 ** L) * (L * (56 ** r)) ** 2
        mean = Fraction(s1, den1)
        var = Fraction(s2, den2) - mean * mean
        return mean, var

    cases = []
    for S in product((0, 1), repeat=3):
        cases.append((S, (0, 1, 2), (0, 0, 0)))
    for S in product((0, 1), repeat=4):
        cases.append((S, (0, 1, 2), (0, 0, 0)))
        cases.append((S, (0, 1, 2, 3), (0, 1, 0, 1)))
    ok = True
    for S, offsets, pattern in cases:
        mean, var = mean_var(S, offsets, pattern)
        L = len(S)
        r = len(offsets)
        bound = Fraction(r * r) * ALPHA_INV ** (2 * r) / L
        if mean != Fraction(count_pattern(S, offsets, pattern), L) or var > bound or var < 0:
            ok = False
    check(f"order-r moment: E[T_r]=D_r/L and Var<=r^2 alpha^(2r)/L "
          f"exactly on {len(cases)} small cases (L=3 r=3; L=4 r=3,4)", ok)


def check_bernstein_constants():
    a = ALPHA_INV
    def printed(r):
        return 4 * (r * r * a ** (2 * r) + a ** r / 6)
    def standard(r, centred_mult):
        # Bernstein: exponent n*eps^2/(2*sigma^2 + 2*M*eps/3),
        # sigma^2 = r^2 a^(2r)/L, eps = 1/(2L), M = centred bound.
        return 4 * (2 * r * r * a ** (2 * r) + centred_mult * a ** r / 3)
    rows = []
    ok = True
    for r in (3, 4):
        p = printed(r)
        safe = standard(r, 2)    # M = 2*alpha^r from |T|<=alpha^r, |E T|<=alpha^r
        sharp = standard(r, 1)   # M = alpha^r from the sharper range of T (see note)
        rows.append(f"r={r}: printed={float(p):.3f}, safe(M=2a^r)={float(safe):.3f}, "
                    f"sharp(M=a^r)={float(sharp):.3f}")
        ok &= p < sharp < safe
    c0 = 18 * a ** 6
    note1 = 4 * (2 * c0 + 2 * a ** 3 / 3)
    rows.append(f"Note-1 r=3 coefficient (C0=18a^6, M=2a^3): {float(note1):.3f}")
    check("Bernstein coefficients: Note-2 printed values are ~2x too small; "
          "Note-1 r=3 value is the safe standard-Bernstein value for its variance bound",
          ok, "; ".join(rows))


def check_integral_bound_arithmetic():
    ok = True
    for L in range(1, 501):
        divs = [d for d in range(1, L + 1) if L % d == 0]
        prod = 1
        for d in divs:
            prod *= d
        if prod * prod != L ** len(divs):
            ok = False
    check("prod_{d|L} d squared = L^{tau(L)} (so prod 2d = 2^tau L^{tau/2}), L<=500", ok)

    # The further simplification to 2^{O((log L)^2)} fails along primorials:
    # log2(prod 2d) / (log2 L)^2 grows.
    primorials = [2, 6, 30, 210, 2310, 30030, 510510, 9699690]
    ratios = []
    for L in primorials:
        divs = [d for d in range(1, L + 1) if L % d == 0] if L <= 2310 else None
        if divs is None:
            # tau of primorial of first k primes is 2^k
            k = {30030: 6, 510510: 7, 9699690: 8}[L]
            tau = 2 ** k
        else:
            tau = len(divs)
        log2bound = tau + (tau / 2) * math.log2(L)
        ratios.append(log2bound / (math.log2(L) ** 2))
    check("primorial ratios log2(prod 2d)/(log2 L)^2 grow (finite illustration "
          "that 2^{O((log L)^2)} cannot hold in general)",
          all(ratios[i] < ratios[i + 1] for i in range(2, len(ratios) - 1)),
          f"ratios={[round(x, 2) for x in ratios]}")


def pair_class_backtrack(Q, L, alpha):
    """Repaired lister: count cyclic pairs with both endpoints assigned."""
    counts = [0] * (L * alpha * alpha)
    word = []
    out = set()
    nodes = [0]

    def rec():
        nodes[0] += 1
        if len(word) == L:
            if tuple(counts) == Q:
                out.add(canon(tuple(word)))
            return
        pos = len(word)
        for letter in range(alpha):
            inc = [(0, letter, letter)]
            for y in range(pos):
                inc.append((pos - y, word[y], letter))
                inc.append(((y - pos) % L, letter, word[y]))
            if any(counts[d * alpha * alpha + a * alpha + b] + 1 > Q[d * alpha * alpha + a * alpha + b]
                   for d, a, b in inc):
                continue
            for d, a, b in inc:
                counts[d * alpha * alpha + a * alpha + b] += 1
            word.append(letter)
            rec()
            word.pop()
            for d, a, b in inc:
                counts[d * alpha * alpha + a * alpha + b] -= 1

    rec()
    return out, nodes[0]


def check_backtrack_repaired():
    ok = True
    for L in range(2, 8):
        groups = {}
        for S in product((0, 1), repeat=L):
            groups.setdefault(pair_counts_flat(S, 2), set()).add(canon(S))
        for Q, cls in groups.items():
            got, _ = pair_class_backtrack(Q, L, 2)
            if got != cls:
                ok = False
    # Literal linear-pair counting cannot have all inequalities equalities:
    # its lag-d total is L-d, not L.
    sums_differ = all(L - d != L for L in range(2, 9) for d in range(1, L))
    check("repaired cyclic backtracking lister matches brute-force pair classes "
          "(binary L<=7)", ok)
    check("literal linear-pair counting in Note 2 Sec.5.1 sums to L-d at lag d, "
          "not L (wrap pairs must be counted/checked)", sums_differ)

    # Singleton-letter reconstruction (Proposition 3.2 of Note 2).
    rec_ok = True
    for L in range(2, 7):
        for S in product(range(3), repeat=L):
            counts = [S.count(a) for a in range(3)]
            if 1 not in counts:
                continue
            a = counts.index(1)
            Q = pair_counts_flat(S, 3)
            seq = []
            for d in range(L):
                bs = [b for b in range(3) if Q[d * 9 + a * 3 + b] == 1]
                if len(bs) != 1:
                    rec_ok = False
                    break
                seq.append(bs[0])
            else:
                if canon(tuple(seq)) != canon(S):
                    rec_ok = False
    check("singleton-letter reconstruction from pair counts (ternary L<=6)", rec_ok)


# --------------------------------------------------------------------------
# 3.  Note 3: covariance identities, block words, CR quantity, estimator, z
# --------------------------------------------------------------------------

K_MAT = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
M_MAT = [[ALPHA_INV if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
LAM = Fraction(14, 15)


def gamma_matrix(S, alpha=4):
    """gamma_ab(d) for d=0..h-1, as list over d of alpha x alpha Fractions."""
    h = len(S)
    pi = [Fraction(S.count(a), h) for a in range(alpha)]
    joint = [[[Fraction(0)] * alpha for _ in range(alpha)] for _ in range(h)]
    for d in range(h):
        for x in range(h):
            joint[d][S[x]][S[(x + d) % h]] += Fraction(1, h)
    return [[[joint[d][a][b] - pi[a] * pi[b] for b in range(alpha)] for a in range(alpha)]
            for d in range(h)], pi


def clean_cov_matrix(S, L, alpha=4, gamma=None):
    h = len(S)
    if gamma is None:
        gamma, _ = gamma_matrix(S, alpha)
    out = [[Fraction(0)] * alpha for _ in range(alpha)]
    for d in range(-(L - 1), L):
        g = gamma[d % h]
        w = Fraction(L - abs(d), L * L)
        for a in range(alpha):
            for b in range(alpha):
                out[a][b] += w * g[a][b]
    return out


def direct_clean_cov(S, L, alpha):
    h = len(S)
    means = [Fraction(0)] * alpha
    seqs = []
    for x in range(h):
        window = [S[(x + j) % h] for j in range(L)]
        vec = [Fraction(window.count(a), L) for a in range(alpha)]
        seqs.append(vec)
        for a in range(alpha):
            means[a] += vec[a] / h
    out = [[Fraction(0)] * alpha for _ in range(alpha)]
    for vec in seqs:
        for a in range(alpha):
            for b in range(alpha):
                out[a][b] += (vec[a] - means[a]) * (vec[b] - means[b]) / h
    return out


def check_clean_covariance():
    ok = True
    cases = 0
    for h in range(2, 9):
        for S in product((0, 1), repeat=h):
            gamma, _ = gamma_matrix(S, alpha=2)
            if any(sum(gamma[d][a][a] for d in range(h)) != 0 for a in range(2)):
                ok = False
            for L in range(2, h + 1):
                lhs = direct_clean_cov(S, L, 2)
                rhs = clean_cov_matrix(S, L, alpha=2, gamma=gamma)
                cases += 1
                if lhs != rhs:
                    ok = False
    check(f"Lemma 2.1 clean covariance identity incl. cross terms (binary h<=8, "
          f"{cases} (word,L) cases) and Lemma 2.2 sum_d gamma=0", ok)


def noisy_cov_direct(S, L):
    """Cov(f_a,f_b) over (uniform start, noise) by exact enumeration.

    Integer weights: each coordinate contributes numerator 57 (observed =
    clean) or 1, over 60.  Returns 4x4 Fraction matrix."""
    h = len(S)
    s1 = [0] * 4
    s2 = [[0] * 4 for _ in range(4)]
    for rot in range(h):
        clean = [S[(rot + j) % h] for j in range(L)]
        for Y in product(range(4), repeat=L):
            w = 1
            cnt = [0] * 4
            for j in range(L):
                w *= 57 if Y[j] == clean[j] else 1
                cnt[Y[j]] += 1
            for a in range(4):
                s1[a] += w * cnt[a]
                for b in range(4):
                    s2[a][b] += w * cnt[a] * cnt[b]
    den = h * (60 ** L)
    out = [[Fraction(0)] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(4):
            out[a][b] = Fraction(s2[a][b], den * L * L) - Fraction(s1[a], den * L) * Fraction(s1[b], den * L)
    return out


def check_noisy_covariance():
    ok = True
    cases = 0
    words = []
    for h in range(2, 7):
        words += list(product((0, 1), repeat=h))
    for h in range(2, 4):
        words += list(product(range(4), repeat=h))
    for S in words:
        gamma, pi = gamma_matrix(S, alpha=4)
        kpi = [sum(K_MAT[a][s] * pi[s] for s in range(4)) for a in range(4)]
        sigma = [[(kpi[a] if a == b else Fraction(0)) - kpi[a] * kpi[b]
                  for b in range(4)] for a in range(4)]
        covg = clean_cov_matrix(S, 2, alpha=4, gamma=gamma)  # placeholder shape check below
        for L in range(2, min(len(S), 3) + 1):
            covg = clean_cov_matrix(S, L, alpha=4, gamma=gamma)
            lhs = noisy_cov_direct(S, L)
            rhs = [[LAM * LAM * covg[a][b] + (sigma[a][b] - LAM * LAM * gamma[0][a][b]) / L
                    for b in range(4)] for a in range(4)]
            cases += 1
            if lhs != rhs:
                ok = False
    check(f"Lemma 2.3 noisy covariance formula incl. cross terms ({cases} cases, "
          f"binary h<=6 and DNA h<=3, L<=3)", ok)

    # The proof's j=k line: unconditional single-position covariance is
    # Sigma_K, not Sigma_K - lambda^2 gamma(0).  Witness S=(0,0,1), a=b=0.
    S = (0, 0, 1)
    pi = [Fraction(S.count(a), 3) for a in range(4)]
    kpi = [sum(K_MAT[a][s] * pi[s] for s in range(4)) for a in range(4)]
    sigma_aa = kpi[0] * (1 - kpi[0])
    gamma0_aa = pi[0] * (1 - pi[0])
    cov_single = sigma_aa  # Bernoulli((K pi)_0) variance, by direct enumeration below
    # direct: Y_0 distribution is (K pi) over the 4 letters
    mean = sum(K_MAT[0][s] * pi[s] for s in range(4))
    var = sum(K_MAT[0][s] * pi[s] * (1 if Y == 0 else 0) for s in range(4) for Y in (0,))
    direct = Fraction(0)
    for y in range(4):
        p = sum(K_MAT[y][s] * pi[s] for s in range(4))
        direct += p * ((1 if y == 0 else 0) - mean) ** 2
    var = direct
    check("single-position covariance witness: Cov = Sigma_K (not Sigma_K - "
          "lambda^2 gamma(0)); final Lemma 2.3 formula survives after correct summation",
          var == sigma_aa and var != sigma_aa - LAM * LAM * gamma0_aa,
          f"Sigma={sigma_aa}, lambda^2 gamma0={LAM*LAM*gamma0_aa}")


def check_block_laws():
    # Lemma 3.1 window law.
    ok = True
    cases = 0
    for L in range(2, 6):
        for h in range(2 * L, 13):
            for a in range(L, h - L + 1):
                S = [0] * a + [1] * (h - a)
                cases += 1
                for pat, expect_num in [((0,) * L, a - L + 1), ((1,) * L, h - a - L + 1)]:
                    if count_pattern(tuple(S), tuple(range(L)), pat) != expect_num:
                        ok = False
                for j in range(1, L):
                    if count_pattern(tuple(S), tuple(range(L)), (0,) * j + (1,) * (L - j)) != 1:
                        ok = False
                    if count_pattern(tuple(S), tuple(range(L)), (1,) * j + (0,) * (L - j)) != 1:
                        ok = False
    check(f"Lemma 3.1 block window law ({cases} cases)", ok)

    # Block pair laws q_AC, q_AA at offset d=L-1 (and all d<L in range).
    alpha_p = Fraction(19, 20) ** 2
    beta_p = Fraction(1, 60) ** 2
    gamma_p = Fraction(19, 20) * Fraction(1, 60)
    c1 = alpha_p + beta_p - 2 * gamma_p
    ok = True
    pcases = 0
    for L in range(2, 7):
        for h in range(2 * L, 4 * L + 1):
            for a in range(L, h - L + 1):
                S = tuple([0] * a + [1] * (h - a))
                for d in range(1, L):
                    pcases += 1
                    # clean pair counts at offset d
                    clean = {}
                    for x in range(h):
                        key = (S[x], S[(x + d) % h])
                        clean[key] = clean.get(key, Fraction(0)) + Fraction(1, h)
                    def obs(y0, y1):
                        tot = Fraction(0)
                        for (s0, s1), p in clean.items():
                            tot += p * K_MAT[y0][s0] * K_MAT[y1][s1]
                        return tot
                    if obs(0, 1) != gamma_p + c1 * d / h:
                        ok = False
                    if obs(0, 0) != beta_p + (alpha_p - beta_p) * Fraction(a, h) \
                            + d * (2 * gamma_p - alpha_p - beta_p) / h:
                        ok = False
    check(f"block pair laws q_AC, q_AA at offset d ({pcases} exact cases)", ok)


def check_block_variance():
    ok = True
    for a in range(2, 31):
        h = 2 * a
        S = tuple([0] * a + [1] * a)
        gamma, _ = gamma_matrix(S, alpha=2)
        for L in range(2, a + 1):
            V = direct_clean_cov(S, L, 2)[0][0]
            formula = Fraction(1, 4) - Fraction(L * L - 1, 3 * L * h)
            if V != formula:
                ok = False
            # triangular sum = L^2 V; Gamma as defined in Lemma 2.1 (= L * Cov) is L*V
            tri = sum((L - abs(d)) * gamma[d % h][0][0] for d in range(-(L - 1), L))
            if tri != L * L * formula or tri / L != L * formula:
                ok = False
    check("V_A = 1/4 - (L^2-1)/(3Lh) for a=h/2 (h<=60); triangular sum = L^2 V_A "
          "while Lemma 2.1's Gamma_AA = L V_A (notation repair)", ok)

    # Closed form at the smallest allowed h=4L (the subtracted term decreases
    # in h); the equality itself was checked directly above for h<=60.
    low = all(Fraction(1, 4) - Fraction(L * L - 1, 3 * L * (4 * L)) >= Fraction(1, 6)
              for L in range(2, 501))
    check("V_A >= 1/6 when h >= 4L (closed form at h=4L, L<=500; algebra in note)", low)


def _cov_f_block(a_block, h, L):
    S = tuple([0] * a_block + [1] * (h - a_block))
    gamma, pi = gamma_matrix(S, alpha=4)
    kpi = [sum(K_MAT[x][s] * pi[s] for s in range(4)) for x in range(4)]
    sigma = [[(kpi[x] if x == y else Fraction(0)) - kpi[x] * kpi[y]
              for y in range(4)] for x in range(4)]
    covg = clean_cov_matrix(S, L, alpha=4, gamma=gamma)
    return [[LAM * LAM * covg[x][y] + (sigma[x][y] - LAM * LAM * gamma[0][x][y]) / L
             for y in range(4)] for x in range(4)]


def _mat_M_cov_Mt(covf):
    tmp = [[sum(M_MAT[x][b] * covf[b][c] for b in range(4)) for c in range(4)] for x in range(4)]
    return [[sum(tmp[x][c] * M_MAT[y][c] for c in range(4)) for y in range(4)] for x in range(4)]


def check_cr_quantity():
    # Actual slice used in shipped verifier: a=h/2, h=10L, B=h, t=3, n=B^4 t/L.
    ratios = []
    ident_ok = True
    for L in range(2, 21):
        h = 10 * L
        covf = _cov_f_block(h // 2, h, L)
        mm = _mat_M_cov_Mt(covf)[0][0]
        if mm != Fraction(15, 14) ** 2 * covf[0][0]:
            ident_ok = False
        B = h
        n = Fraction(B ** 4 * 3, L)
        ratios.append(math.sqrt(float(mm / n)) * B * B)
    first = next(L for L, r in zip(range(2, 21), ratios) if r > 0.5)
    mono = all(ratios[i] < ratios[i + 1] for i in range(len(ratios) - 1))
    check("linear-estimator quantity sqrt([M Cov(f) M^T]_AA/n)*B^2 on the h=10L, "
          "B=h, t=3 slice: exceeds 1/2 first at L=4 and increases (L<=20)",
          first == 4 and mono and ident_ok,
          f"ratios[:6]={[round(r, 3) for r in ratios[:6]]}")

    # Counterexample to the unqualified wording: L=4, h=8 (=2L), a=4, B=8.
    L, h = 4, 8
    covf = _cov_f_block(h // 2, h, L)
    mm = _mat_M_cov_Mt(covf)[0][0]
    B = h
    n = Fraction(B ** 4 * 3, L)
    ratio = math.sqrt(float(mm / n)) * B * B
    check("same quantity at L=4, h=2L is below 1/2 (unqualified 'from L=4' fails)",
          ratio < 0.5 and mm / n < Fraction(1, 4 * B ** 4),
          f"ratio={ratio:.3f}")


def check_toy_cr_counterexample():
    # Affine family on X in {0,2,3}: p(theta) = a + b*theta, E_theta X = theta.
    xs = [0, 2, 3]
    acoef = [Fraction(1), Fraction(0), Fraction(0)]
    bcoef = [Fraction(-5, 12), Fraction(1, 4), Fraction(1, 6)]
    theta0 = Fraction(1, 2)
    p0 = [acoef[i] + bcoef[i] * theta0 for i in range(3)]
    mean_ok = all(sum(xs[i] * (acoef[i] + bcoef[i] * th) for i in range(3)) == th
                  for th in (Fraction(0), Fraction(1, 4), Fraction(1, 2),
                             Fraction(3, 4), Fraction(1)))
    g = [Fraction(0), Fraction(12, 5), Fraction(12, 5)]
    unbiased = (sum(g[i] * acoef[i] for i in range(3)) == 0
                and sum(g[i] * bcoef[i] for i in range(3)) == 1)
    var_x = sum(p0[i] * xs[i] ** 2 for i in range(3)) - theta0 ** 2
    var_g = sum(p0[i] * g[i] ** 2 for i in range(3)) - theta0 ** 2
    fisher = sum(bcoef[i] ** 2 / p0[i] for i in range(3))
    check("toy affine mean-model: unbiased g(X) has Var=19/20 < Var(X)=1 at "
          "theta=1/2, so covariance alone is not a Cramer-Rao floor",
          mean_ok and unbiased and var_x == 1 and var_g == Fraction(19, 20)
          and fisher == Fraction(20, 19),
          f"Var(X)={var_x}, Var(g)={var_g}, I={fisher}")


def check_block_estimator_constants():
    # Rational analytic bounds (ln 2 < 7/10; U^2 <= 7L/192 for t>=3 at minimal n).
    c1 = Fraction(196, 225)
    amb = Fraction(203, 225)  # alpha-beta
    u2_coeff = Fraction(7, 192)  # U^2 <= u2_coeff * L
    # h-error: U*(2+1/B) < c1*(L-1), B>=L.
    # L=2: square both sides with factor (2+1/2)^2.
    l2 = u2_coeff * 2 * Fraction(5, 2) ** 2 < c1 * c1 * 1
    # L>=3: LHS^2 <= u2_coeff*L*(7/3)^2; RHS = c1^2 (L-1)^2 >= c1^2 (2L/3)^2.
    # Suffices (after dividing by L): u2_coeff*(7/3)^2 < c1^2 * (4/9) * L, L>=3.
    l3 = u2_coeff * Fraction(7, 3) ** 2 < c1 * c1 * Fraction(4, 9) * 3
    # a-error: 4U^2 < (alpha-beta)^2 L^2 suffices via 4*u2_coeff*L < amb^2*L^2 (L>=2).
    a_ok = 4 * u2_coeff < amb * amb * 2
    # u < D/2: 4U^2 < c1^2 L^2 (L-1)^2 suffices via 4*u2_coeff*L < c1^2*L^2 (L>=2).
    d_ok = 4 * u2_coeff < c1 * c1 * 2
    check("block-estimator analytic inequalities (rational): h-slice L=2, L>=3 chain, "
          "a-error, and u<D/2 all hold for every L>=2, B>=L, t>=3",
          l2 and l3 and a_ok and d_ok)

    # Finite sanity scan replicating the shipped ranges (not the proof).
    alpha_p = Fraction(19, 20) ** 2
    beta_p = Fraction(1, 60) ** 2
    gamma_p = Fraction(19, 20) * Fraction(1, 60)
    c1f = float(alpha_p + beta_p - 2 * gamma_p)
    worst_h = worst_a = 0.0
    ok = True
    for L in range(2, 2001):
        for t in (3, 4, 8, 20, 40):
            for B in (L, max(L, 4), 10 * L, 1000 * L):
                n = 16 * B ** 4 * t / L
                u = math.sqrt((t + 2) * math.log(2) / (2 * n))
                D = c1f * (L - 1) / B
                if not u < D / 2:
                    ok = False
                worst_h = max(worst_h, B * u / (D - u))
                worst_a = max(worst_a, B * u / float(alpha_p - beta_p))
    check("block-estimator finite sanity scan (shipped ranges): worst errors < 1/2",
          ok and worst_h < 0.5 and worst_a < 0.5,
          f"worst_h={worst_h:.3f}, worst_a={worst_a:.3f}")


def _z_value(c, h, hp, nonneg):
    """min ||c'h - c h'||_inf over c' in Z^4 (nonneg=False) or N^4 (True),
    sum c' = hp.  A floor/ceil rounding of h'c/h is feasible with each
    coordinate within <1 of the target, so a minimiser lies among the
    floor/ceil choices per coordinate (16 combos); those are >= 0."""
    if hp == 0:
        return 0
    options = []
    for ca in c:
        x = Fraction(hp * ca, h)
        lo = math.floor(x)
        hi = lo if x == lo else lo + 1
        options.append(sorted({lo, hi}))
    best = None
    for cp in product(*options):
        if sum(cp) != hp:
            continue
        if nonneg and any(v < 0 for v in cp):
            continue
        z = max(abs(cp[i] * h - c[i] * hp) for i in range(4))
        if best is None or z < best:
            best = z
    assert best is not None
    return best


def check_integer_step():
    eq_ok = True
    zero_ok = True
    gcd_ok = True
    per_ok = True
    cases = 0
    for h in range(2, 11):
        for c in product(range(h + 1), repeat=4):
            if sum(c) != h:
                continue
            g = 0
            for v in c:
                g = math.gcd(g, v)
            d = h // g
            for hp in range(1, 21):
                cases += 1
                zz = _z_value(c, h, hp, nonneg=False)
                zn = _z_value(c, h, hp, nonneg=True)
                if zz != zn:
                    eq_ok = False
                if (zn == 0) != (hp % d == 0):
                    zero_ok = False
                if zn > 0 and math.gcd(hp, h) > zn:
                    gcd_ok = False
                if zz != _z_value(c, h, hp % h, nonneg=False):
                    per_ok = False
    check(f"integer step (h<=10, h'<=20, {cases} cases): z_Z = z_N, "
          "z=0 iff d|h', gcd(h',h)<=z when z>0, z(h')=z(h' mod h) over Z^4",
          eq_ok and zero_ok and gcd_ok and per_ok)

    c = (33, 33, 17, 17)
    h = 100
    g = 0
    for v in c:
        g = math.gcd(g, v)
    d = h // g
    best = min(((hp, _z_value(c, h, hp, nonneg=True)) for hp in range(2, 201) if hp % d != 0),
               key=lambda p: p[1])
    check("example h=100, c=(33,33,17,17): best non-multiple has z=2",
          best == (6, 2), f"best={best}, d={d}")

    # The printed converse condition hh' >= 2B^2 is impossible for h,h'<=B.
    imposs = all(h * hp < 2 * B * B for B in (2, 3, 10, 100) for h in range(2, B + 1) for hp in range(2, B + 1))
    check("converse condition h*h' >= 2B^2 never holds when h,h'<=B (finite scan)",
          imposs)


# --------------------------------------------------------------------------

def main():
    check_inverse_channel()
    check_pair_fourier_identity()
    check_support_and_hamming()
    check_L6_collision()
    check_A3C3()
    check_two_defect()
    check_phase_graph_diagnostics()
    groups = check_binary_census()
    check_L7()
    check_integrality_minimality()
    check_L12()
    check_triple_census(groups)
    check_moment_variance()
    check_bernstein_constants()
    check_integral_bound_arithmetic()
    check_backtrack_repaired()
    check_clean_covariance()
    check_noisy_covariance()
    check_block_laws()
    check_block_variance()
    check_cr_quantity()
    check_toy_cr_counterexample()
    check_block_estimator_constants()
    check_integer_step()
    print()
    if FAILS:
        print(f"FAILED: {len(FAILS)} checks: {FAILS}")
        raise SystemExit(1)
    print("OK: all independent session-49 audit checks passed")


if __name__ == "__main__":
    main()
