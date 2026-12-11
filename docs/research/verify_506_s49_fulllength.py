#!/usr/bin/env python3
"""Bounded exact verification for the session-49 full-read h=L packet (#506).

The packet audits the session-48 bispectrum certificate and characterizes the
spectral degeneracy it excludes. This script re-derives, with exact rational
arithmetic and exhaustive small cases (standard library only):

  * the 5% inverse-channel identity K M = I, and the conditional mean of the
    two candidate inverse statistics: the correct z=(60 g(Y)-10)/56 has
    E[z|clean c]=g(c), while the reported z=(59 g(Y)-10)/56 has
    E[z|clean c]=(59/60) g(c)-1/336;
  * the exact population bispectrum E[u(k1) u(k2) conj(u(k1+k2))] by brute
    force over all noisy reads, compared with B(k1,k2)=F(k1)F(k2)conj(F(k1+k2))
    and with the closed-form contraction bias; the identity used in the
    session-48 report fails;
  * the cyclotomic zero criterion: for q=L/gcd(k,L) and class count vectors
    c_r, the one-hot Fourier vector F(k) vanishes exactly when the polynomial
    sum_r c_r x^r is divisible by Phi_q, componentwise;
  * containment of zero sets: F(k)=0 forces fhat_g(k)=0 for every scalar
    encoding g;
  * for gcd(k,L)=1 (in particular prime L) a nonconstant word has F(k)!=0;
  * two-defect benchmark examples with equal parity class multisets, which
    are primitive and lie in the zero set of every scalar encoding;
  * at h=L the own-length window spectrum fibre is automatic (multisets of
    rotations), so the benchmark promise adds nothing at the boundary;
  * the in-window pair-mass identity: a length-L window of a length-h circle
    contains exactly L-delta pairs at lag delta for h>=L, with the h=L value
    L (this is the length test);
  * the Bernstein arithmetic for exact pair-count recovery at n=C L(t+log L);
  * sharp-rate readout of the two-defect spacing from exact pair counts.

Run from the repository root:
    python3 docs/research/verify_506_s49_fulllength.py
Exits nonzero on any failed assertion.  These are finite checks, not proofs.
"""

from fractions import Fraction
from itertools import product
from math import gcd, log2
import cmath
import random

FAIL = []


def check(name, cond, detail=""):
    tag = "ok" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f": {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# --------------------------------------------------------------- arithmetic
def poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p = p[:-1]
    return p


def poly_divmod(a, b):
    a = poly_trim(list(a))
    b = poly_trim(list(b))
    assert b[-1] != 0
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


def divisible_componentwise(P, Phi):
    for ch in range(4):
        _, rem = poly_divmod([c[ch] for c in P], Phi)
        if any(x != 0 for x in rem):
            return False
    return True


def F_vector(S, L, k):
    """One-hot Fourier vector F(k) in C^4 (floating point only for the check)."""
    F = [0j] * 4
    for i, a in enumerate(S):
        F[a] += cmath.exp(2j * cmath.pi * ((k * i) % L) / L)
    return F


def fhat_scalar(S, L, k, g):
    return sum(g[S[i]] * cmath.exp(2j * cmath.pi * ((k * i) % L) / L) for i in range(L))


# ------------------------------------------------------------- 1. channel
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
KM = [[sum(K[a][y] * M[y][b] for y in range(4)) for b in range(4)] for a in range(4)]
check("K M = I", KM == [[Fraction(int(a == b)) for b in range(4)] for a in range(4)])

g = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]


def z_correct(a):
    return (60 * g[a] - 10) / 56


def z_reported(a):
    return (59 * g[a] - 10) / 56


for c in range(4):
    m_correct = sum(K[c][a] * z_correct(a) for a in range(4))
    m_reported = sum(K[c][a] * z_reported(a) for a in range(4))
    check(f"E[z_correct|clean {c}] = g(c)", m_correct == g[c])
    check(
        f"E[z_reported|clean {c}] = (59/60) g(c) - 1/336",
        m_reported == Fraction(59, 60) * g[c] - Fraction(1, 336),
        str(m_reported),
    )


# ------------------------------------------- 2. bispectrum is not unbiased
def ring_mul(a, b, L):
    c = [Fraction(0)] * L
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    c[(i + j) % L] += ai * bj
    return tuple(c)


def ring_conj(a, L):
    return tuple(a[(-i) % L] for i in range(L))


def enumerate_bispectrum(S, L, k1, k2, zfun):
    """Exact E over uniform start and noisy read of u(k1)u(k2)conj(u(k1+k2))."""
    total = None
    for s in range(L):
        for Y in product(range(4), repeat=L):
            pr = Fraction(1)
            for x in range(L):
                pr *= K[S[(x + s) % L]][Y[x]]
            z = [zfun(Y[i]) for i in range(L)]

            def u(k):
                e = [Fraction(0)] * L
                for i in range(L):
                    e[(k * i) % L] += z[i]
                return tuple(e)

            val = ring_mul(ring_mul(u(k1), u(k2), L), ring_conj(u(k1 + k2), L), L)
            val = tuple(v * pr for v in val)
            total = val if total is None else tuple(a + b for a, b in zip(total, val))
    return tuple(v / L for v in total)


def ring_eval(poly, L):
    return sum(complex(c) * cmath.exp(2j * cmath.pi * (k % L) / L) for k, c in enumerate(poly))


S0, L0 = [0, 1, 0, 2], 4
F0 = []
for k in range(L0):
    e = [Fraction(0)] * L0
    for i in range(L0):
        e[(k * i) % L0] += g[S0[i]]
    F0.append(tuple(e))

mu = [g[a] for a in S0]
m2 = [sum(K[c][a] * z_correct(a) ** 2 for a in range(4)) for c in S0]
m3 = [sum(K[c][a] * z_correct(a) ** 3 for a in range(4)) for c in S0]
V = [m2[i] - mu[i] ** 2 for i in range(L0)]
U3 = [m3[i] - 3 * mu[i] * m2[i] + 2 * mu[i] ** 3 for i in range(L0)]


def F_val(k):
    return sum(float(mu[i]) * cmath.exp(2j * cmath.pi * ((k * i) % L0) / L0) for i in range(L0))


def V_hat(k):
    return sum(float(V[i]) * cmath.exp(2j * cmath.pi * ((k * i) % L0) / L0) for i in range(L0))


bias_ok = True
bias_nonzero = False
for k1, k2 in [(1, 0), (1, 2), (2, 0), (3, 1)]:
    k3 = (k1 + k2) % L0
    E = enumerate_bispectrum(S0, L0, k1, k2, z_correct)
    B = ring_mul(ring_mul(F0[k1], F0[k2], L0), ring_conj(F0[k3], L0), L0)
    Ew, Bw = ring_eval(E, L0), ring_eval(B, L0)
    bias = sum(float(u) for u in U3) + V_hat(k3) * F_val(-k3) + V_hat(-k2) * F_val(k2) + V_hat(-k1) * F_val(k1)
    bias_ok &= abs((Ew - Bw) - bias) < 1e-9
    bias_nonzero |= abs(Ew - Bw) > 1e-3
check("closed-form bispectrum bias matches brute force (L=4)", bias_ok)
check("E[u1 u2 conj u3] != B(k1,k2): the session-48 identity fails", bias_nonzero,
      f"e.g. |E-B|={abs(ring_eval(enumerate_bispectrum(S0, L0, 1, 0, z_correct), L0) - ring_eval(ring_mul(ring_mul(F0[1], F0[0], L0), ring_conj(F0[1], L0), L0), L0)):.4f}")


# ------------------------------------------------------- 3. cyclotomic zeros
def class_counts(S, q):
    return [
        tuple(sum(1 for i, a in enumerate(S) if a == ch and i % q == r) for ch in range(4))
        for r in range(q)
    ]


def zero_criterion_cases(words, L):
    mism = 0
    zeros = 0
    for S in words:
        for k in range(1, L):
            q = L // gcd(k, L)
            Phi = cyclotomic(q)
            divis = divisible_componentwise(class_counts(S, q), Phi)
            Fz = all(abs(v) < 1e-7 for v in F_vector(S, L, k))
            zeros += int(Fz)
            mism += int(Fz != divis)
    return mism, zeros


random.seed(506)
for L in range(2, 7):
    mism, zeros = zero_criterion_cases(product(range(4), repeat=L), L)
    check(f"cyclotomic zero criterion, all 4-letter words L={L}", mism == 0, f"zeros={zeros}")
for L in (8, 9, 10):
    words = [tuple(random.randrange(4) for _ in range(L)) for _ in range(300)]
    mism, zeros = zero_criterion_cases(words, L)
    check(f"cyclotomic zero criterion, sampled L={L}", mism == 0, f"zeros={zeros}")

# containment: F(k)=0 implies fhat_g(k)=0 for scalar encodings
encodings = [[Fraction(1), Fraction(2), Fraction(3), Fraction(4)],
             [Fraction(0), Fraction(1), Fraction(-1), Fraction(5)],
             [Fraction(1), Fraction(1), Fraction(2), Fraction(2)]]
contain_ok = True
for L in range(2, 7):
    for S in product(range(4), repeat=L):
        for k in range(1, L):
            if all(abs(v) < 1e-7 for v in F_vector(S, L, k)):
                for gg in encodings:
                    if abs(fhat_scalar(S, L, k, gg)) > 1e-7:
                        contain_ok = False
check("F(k)=0 implies fhat_g(k)=0 for every scalar encoding (L<=6)", contain_ok)

# prime length: no zeros for nonconstant words (composite L can have zeros at
# gcd(k,L)=1, e.g. L=4, S=(0,1,0,1): F(1)=0 by Phi_4 | (e_0+e_1 x) Phi_4)
prime_ok = True
for L in (2, 3, 5, 7):
    for S in product(range(3), repeat=L):  # ternary to keep it small
        if L == 7 and random.random() > 0.2:
            continue  # sample the L=7 sweep
        if len(set(S)) == 1:
            continue
        for k in range(1, L):
            if all(abs(v) < 1e-7 for v in F_vector(S, L, k)):
                prime_ok = False
check("prime L: F(k)!=0 for every nonconstant word and k!=0", prime_ok)
# and the composite counterexample to the coprime-frequency statement
S41 = (0, 1, 0, 1)
check("composite L=4: F(1)=0 for the nonconstant word (0,1,0,1)",
      all(abs(v) < 1e-7 for v in F_vector(S41, 4, 1)))


# --------------------------------------- 4. two-defect benchmark examples
def is_primitive(S):
    L = len(S)
    return all(any(S[(i + p) % L] != S[i] for i in range(L)) for p in range(1, L))


two_defect_ok = True
gamma_zero_ok = True
for L in range(6, 11, 2):
    for d in range(1, L // 2, 2):  # odd spacing
        S = [0] * L
        S[0] = 1
        S[d] = 1
        two_defect_ok &= is_primitive(S)
        for k in range(1, L):
            if L // gcd(k, L) == 2:  # order 2 frequencies
                for gg in (g, [Fraction(0), Fraction(1), Fraction(1), Fraction(2)]):
                    gamma_zero_ok &= abs(fhat_scalar(S, L, k, gg)) < 1e-9
check("two-defect words with odd spacing are primitive (L=6..10)", two_defect_ok)
check("their parity classes have equal multisets: fhat_g(k)=0 at order-2 k for every tested g",
      gamma_zero_ok)


# ------------------- 5. own-length spectrum fibre is automatic at h = L
def windows(S, L):
    h = len(S)
    return tuple(tuple(S[(x + j) % h] for j in range(L)) for x in range(h))


fibre_ok = True
for L in range(2, 7):
    groups = {}
    for S in product(range(3), repeat=L):
        groups.setdefault(tuple(sorted(windows(S, L))), []).append(S)
    for members in groups.values():
        base = members[0]
        rots = {tuple(base[(i + r) % L] for i in range(L)) for r in range(L)}
        if set(members) != rots:
            fibre_ok = False
check("h=L: the own-length window-spectrum fibre is exactly the rotation class (ternary, L<=6)",
      fibre_ok)


# ------------------------------------------- 6. in-window pair-mass identity
def pair_mass(h, L, delta):
    counts = set()
    for start in range(h):
        window = {(start + x) % h for x in range(L)}
        c = sum(1 for x in window if (x + delta) % h in window)
        counts.add(c)
    return counts


# general formula: L-delta+max(0, delta-(h-L)); at delta=1 this is L for h=L
# and L-1 for every h>L (the length test).
mass_ok = True
for h in range(3, 13):
    for L in range(2, h + 1):
        for delta in range(0, L):
            got = pair_mass(h, L, delta)
            want = {L - delta + max(0, delta - (h - L))}
            mass_ok &= got == want
check("in-window pair mass formula", mass_ok)
test_ok = all(pair_mass(h, L, 1) == ({L} if h == L else {L - 1})
              for h in range(3, 13) for L in range(2, h + 1))
check("lag-1 mass: L iff h=L, L-1 iff h>L (length test)", test_ok)


# --------------------------------------- 7. Bernstein arithmetic for n
# per-read pair statistic: range 2L*(59/56)^2, variance proxy v=4L,
# error 1/2.  Bernstein exponent n*(1/4)/(2*(v + (1/2)*b/3)).
alpha = Fraction(59, 56)
arith_ok = True
for L in (2, 3, 8, 16, 64, 256, 1024):
    b = 2 * L * alpha * alpha
    v = 4 * L
    for t in (3, 10, 30):
        n = 64 * L * (t + int(log2(2 * L)) + 1)
        exponent = Fraction(n, 4) / (2 * (v + b / 6))
        need = t + (log2(32 * L))
        arith_ok &= float(exponent) >= need
check("Bernstein: n = 64 L (t+log2(2L)+1) makes all 16L pair entries exact", arith_ok)


# ------------------------------- 8. two-defect spacing readout from pairs
def clean_pair(S, delta, a, b):
    L = len(S)
    return sum(1 for x in range(L) if S[x] == a and S[(x + delta) % L] == b)


readout_ok = True
for L in range(5, 11):
    for d in range(1, (L + 1) // 2):
        if 2 * d == L:
            continue
        S = [0] * L
        S[0] = 1
        S[d] = 1
        cands = [delta for delta in range(1, L) if clean_pair(S, delta, 1, 1) == 1]
        want = {d, L - d}
        readout_ok &= set(cands) == want
check("two-defect spacing is the unique pair lag with one (C,C) pair", readout_ok)


# ------------------- 9. pair statistics are strictly coarser than rotation
def pair_signature(S):
    L = len(S)
    return tuple(
        tuple(sum(1 for x in range(L) if S[x] == a and S[(x + d) % L] == b) for a in (0, 1) for b in (0, 1))
        for d in range(L)
    )


groups = {}
for S in product((0, 1), repeat=6):
    groups.setdefault(pair_signature(S), set()).add(min(
        tuple(S[(i + r) % 6] for i in range(6)) for r in range(6)))
collisions = [v for v in groups.values() if len(v) > 1]
check("L=6 binary: some pair-statistics class contains two rotation classes",
      len(collisions) >= 1,
      str(sorted(collisions[0])) if collisions else "")


print()
if FAIL:
    print(f"FAILED: {len(FAIL)} checks: {FAIL}")
    raise SystemExit(1)
print("OK: all session-49 full-length checks passed")
