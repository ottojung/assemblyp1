#!/usr/bin/env python3
"""Independent auditor's finite checks for the session-49 full-read h=L note (#506).

This script is the auditor's own code.  It does not import the audited
verifier `verify_506_s49_fulllength.py`; the few shared conventions
(5% channel, letter encoding g(A)=1,...,g(T)=4, one-hot Fourier vectors)
are restated here from the audited note's Section 1.

Run from the repository root:
    python3 docs/research/verify_506_s49_flaudit.py

Everything is exact rational arithmetic except the L=5 bispectrum
cross-check and the numeric Fourier zero tests, which are labelled.
Exits nonzero on any failed assertion.  These are finite checks, not
proofs of the all-L statements.
"""
from fractions import Fraction as Fr
from itertools import product
from math import gcd, log2
import cmath

FAIL = []


def check(name, cond, detail=""):
    print(f"[{'ok' if cond else 'FAIL'}] {name}" + (f": {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- 5% channel
K = [[Fr(19, 20) if a == b else Fr(1, 60) for b in range(4)] for a in range(4)]
M = [[Fr(59, 56) if a == b else Fr(-1, 56) for b in range(4)] for a in range(4)]
g = [Fr(1), Fr(2), Fr(3), Fr(4)]
check("K M = I",
      [[sum(K[a][y] * M[y][b] for y in range(4)) for b in range(4)] for a in range(4)]
      == [[Fr(int(a == b)) for b in range(4)] for a in range(4)])
check("sum_a M(a,y) = 1 (the per-read pair total identity)", all(sum(M[a][y] for a in range(4)) == 1 for y in range(4)))

z_correct = lambda a: (60 * g[a] - 10) / 56
z_reported = lambda a: (59 * g[a] - 10) / 56
check("E[z_correct | clean c] = g(c) for all c",
      all(sum(K[c][a] * z_correct(a) for a in range(4)) == g[c] for c in range(4)))
check("E[z_reported | clean c] = (59/60) g(c) - 1/336 for all c",
      all(sum(K[c][a] * z_reported(a) for a in range(4)) == Fr(59, 60) * g[c] - Fr(1, 336)
          for c in range(4)))
# the session-48 report writes z = (59 g(Y) - 10)/56 "since sum_a g(a) = 10";
# the inverse-channel expansion is (59 g + (10-g))/56 - 10/56 = (60 g - 10)/56.
check("the report's normalisation differs from the inverse-channel expansion",
      z_reported(0) != z_correct(0))


# ------------------------------------------------------- exact bispectrum L=4
# Z[w] = Z[i] for L=4; exact Gaussian rationals.
class Gi:
    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        return Gi(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Gi(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Gi(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f"({self.a}+{self.b}i)"


def ipow(m, L):
    m %= L
    return {0: Gi(1), 1: Gi(0, 1), 2: Gi(-1), 3: Gi(0, -1)}[m]


def conji(z):
    return Gi(z.a, -z.b)


S4, L4 = [0, 1, 0, 2], 4
mu4 = [g[a] for a in S4]
m2_4 = [sum(K[c][a] * z_correct(a) ** 2 for a in range(4)) for c in S4]
m3_4 = [sum(K[c][a] * z_correct(a) ** 3 for a in range(4)) for c in S4]
V4 = [m2_4[i] - mu4[i] ** 2 for i in range(L4)]
U4 = [m3_4[i] - 3 * mu4[i] * m2_4[i] + 2 * mu4[i] ** 3 for i in range(L4)]


def F4(k, gv=g):
    return sum((Gi(gv[S4[i]]) * ipow(k * i, 4) for i in range(L4)), Gi(0))


def Vhat4(k):
    return sum((Gi(V4[i]) * ipow(k * i, 4) for i in range(L4)), Gi(0))


def moments4(zf):
    mu = [sum(K[c][a] * zf(a) for a in range(4)) for c in S4]
    m2 = [sum(K[c][a] * zf(a) ** 2 for a in range(4)) for c in S4]
    m3 = [sum(K[c][a] * zf(a) ** 3 for a in range(4)) for c in S4]
    return mu, m2, m3


def E4(k1, k2, zf):
    """Exact E[u(k1)u(k2)conj(u(k1+k2))] by expanding the triple sum."""
    k3 = (k1 + k2) % 4
    mu, m2, m3 = moments4(zf)
    tot = Gi(0)
    for i in range(L4):
        for j in range(L4):
            for l in range(L4):
                if i == j == l:
                    e3 = m3[i]
                elif i == j:
                    e3 = m2[i] * mu[l]
                elif i == l:
                    e3 = m2[i] * mu[j]
                elif j == l:
                    e3 = m2[j] * mu[i]
                else:
                    e3 = mu[i] * mu[j] * mu[l]
                tot = tot + Gi(e3) * ipow(k1 * i + k2 * j - k3 * l, 4)
    return tot


bias_ok = True
vals = {}
for (k1, k2) in [(1, 0), (1, 2), (2, 0), (3, 1)]:
    k3 = (k1 + k2) % 4
    E = E4(k1, k2, z_correct)
    B = F4(k1) * F4(k2) * conji(F4(k3))
    bias = Gi(sum(U4)) + Vhat4(k3) * conji(F4(k3)) + Vhat4((-k2) % 4) * F4(k2) + Vhat4((-k1) % 4) * F4(k1)
    bias_ok &= (E - B) == bias
    vals[(k1, k2)] = (E, B, E - B)
check("L=4 exact: E[u1 u2 conj u3] - B(k1,k2) equals the closed-form contraction bias", bias_ok)

E10, B10, D10 = vals[(1, 0)]
check("L=4 (k1,k2)=(1,0): B = 7", B10 == Gi(7))
check("L=4 (k1,k2)=(1,0): E - B = 6.4872... (the note's 13.49 versus 7)",
      abs(float(D10.a) - 6.487244897959183) < 1e-12 and D10.b == 0)
Erep = E4(1, 0, z_reported)
check("L=4 (k1,k2)=(1,0): the reported statistic gives 12.8040...",
      abs(float(Erep.a) - 12.804032368602195) < 1e-9 and Erep.b == 0)

# L=5 numeric cross-check of the same closed-form bias
S5, L5 = [0, 1, 0, 2, 1], 5
w5 = cmath.exp(2j * cmath.pi / 5)
mu5 = [complex(g[a]) for a in S5]
m2_5 = [complex(sum(K[c][a] * z_correct(a) ** 2 for a in range(4))) for c in S5]
m3_5 = [complex(sum(K[c][a] * z_correct(a) ** 3 for a in range(4))) for c in S5]
V5 = [m2_5[i] - mu5[i] ** 2 for i in range(5)]
U5 = [m3_5[i] - 3 * mu5[i] * m2_5[i] + 2 * mu5[i] ** 3 for i in range(5)]
F5 = lambda k: sum(mu5[i] * w5 ** ((k * i) % 5) for i in range(5))
Vh5 = lambda k: sum(V5[i] * w5 ** ((k * i) % 5) for i in range(5))


def E5(k1, k2):
    tot = 0j
    for s in range(5):
        for Y in product(range(4), repeat=5):
            pr = 1.0
            for x in range(5):
                pr *= float(K[S5[(x + s) % 5]][Y[x]])
            z = [float(z_correct(Y[i])) for i in range(5)]
            u = lambda k: sum(z[i] * cmath.exp(2j * cmath.pi * ((k * i) % 5) / 5) for i in range(5))
            tot += pr * u(k1) * u(k2) * u(k1 + k2).conjugate()
    return tot / 5


num_ok = True
for (k1, k2) in [(1, 0), (1, 2), (2, 3)]:
    k3 = (k1 + k2) % 5
    E = E5(k1, k2)
    B = F5(k1) * F5(k2) * F5(k3).conjugate()
    bias = sum(U5) + Vh5(k3) * F5(k3).conjugate() + Vh5(-k2 % 5) * F5(k2) + Vh5(-k1 % 5) * F5(k1)
    num_ok &= abs(E - B - bias) < 1e-9
check("L=5 numeric: the closed-form bias matches brute force", num_ok)


# ------------------------------------------------ cyclotomic zero criterion
def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def poly_div_exact(a, b):
    a, b = list(a), list(b)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    q = [0] * (len(a) - len(b) + 1)
    r = a[:]
    while len(r) >= len(b):
        c = r[-1] // b[-1]
        sh = len(r) - len(b)
        q[sh] = c
        for i, x in enumerate(b):
            r[i + sh] -= c * x
        while len(r) > 1 and r[-1] == 0:
            r.pop()
    assert all(x == 0 for x in r)
    return q


def mobius(n):
    if n == 1:
        return 1
    m, cnt, p = n, 0, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            cnt += 1
            if m % p == 0:
                return 0
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        cnt += 1
    return -1 if cnt % 2 else 1


def cyclotomic(q):
    num, den = [1], [1]
    for d in range(1, q + 1):
        if q % d:
            continue
        e = mobius(q // d)
        base = [-1] + [0] * (d - 1) + [1]
        for _ in range(abs(e)):
            if e > 0:
                num = poly_mul(num, base)
            else:
                den = poly_mul(den, base)
    return poly_div_exact(num, den)


def divisible(p, phi):
    r = list(p)
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    while len(r) >= len(phi):
        c = r[-1] // phi[-1]
        sh = len(r) - len(phi)
        for i, x in enumerate(phi):
            r[i + sh] -= c * x
        while len(r) > 1 and r[-1] == 0:
            r.pop()
    return all(x == 0 for x in r)


def Fvec(S, L, k):
    out = [0j] * 4
    for i, a in enumerate(S):
        out[a] += cmath.exp(2j * cmath.pi * ((k * i) % L) / L)
    return out


def criterion(S, L, k):
    q = L // gcd(k, L)
    phi = cyclotomic(q)
    cc = [tuple(sum(1 for i, a in enumerate(S) if a == ch and i % q == r) for ch in range(4))
          for r in range(q)]
    return all(divisible([c[ch] for c in cc], phi) for ch in range(4))


mism = 0
zeros = 0
for L in range(2, 7):
    for S in product(range(4), repeat=L):
        for k in range(1, L):
            z = all(abs(v) < 1e-9 for v in Fvec(S, L, k))
            zeros += z
            mism += (z != criterion(S, L, k))
check("cyclotomic criterion matches numeric F(k)=0, all 4-letter words L=2..6",
      mism == 0, f"zeros={zeros}")

bad_prime = 0
for L in (2, 3, 5, 7):
    for S in product(range(4), repeat=L):
        if len(set(S)) == 1:
            continue
        for k in range(1, L):
            if all(abs(v) < 1e-9 for v in Fvec(S, L, k)):
                bad_prime += 1
check("prime L in {2,3,5,7}: no nonconstant word has F(k)=0", bad_prime == 0)

two_ok = True
for L in range(6, 15, 2):
    for d in range(1, L // 2, 2):
        S = [0] * L
        S[0] = S[d] = 1
        prim = all(any(S[(i + p) % L] != S[i] for i in range(L)) for p in range(1, L))
        two_ok &= prim
        for k in range(1, L):
            if L // gcd(k, L) == 2:
                two_ok &= all(abs(v) < 1e-9 for v in Fvec(S, L, k))
check("two-defect words, even L=6..14 and odd spacing: primitive and order-2 zeros", two_ok)
check("composite L=4: F(1)=0 for (0,1,0,1)",
      all(abs(v) < 1e-9 for v in Fvec((0, 1, 0, 1), 4, 1)))


# ----------------------------------------- pair-statistics collision (L=6)
def pair_sig(S, alph=(0, 1)):
    L = len(S)
    return tuple(tuple(sum(1 for x in range(L) if S[x] == a and S[(x + d) % L] == b)
                       for a in alph for b in alph) for d in range(L))


def rots(S):
    L = len(S)
    return {tuple(S[(i + r) % L] for i in range(L)) for r in range(L)}


def primitive(S):
    L = len(S)
    return all(tuple(S[(i + p) % L] for i in range(L)) != tuple(S) for p in range(1, L))


W1, W2 = (0, 0, 1, 1, 0, 1), (0, 0, 1, 0, 1, 1)
check("L=6 binary: (0,0,1,1,0,1) and (0,0,1,0,1,1) have equal labelled pair counts",
      pair_sig(W1) == pair_sig(W2))
check("L=6 binary: the two words are primitive and in distinct rotation classes",
      primitive(W1) and primitive(W2) and not (rots(W1) & rots(W2)))

first_coll = None
for L in range(2, 15):
    groups = {}
    for S in product((0, 1), repeat=L):
        groups.setdefault(pair_sig(S), set()).add(min(rots(S)))
    coll = [v for v in groups.values() if len(v) > 1]
    if coll and first_coll is None:
        first_coll = L
check("binary exhaustive L=2..14: the first pair-statistics collision is at L=6", first_coll == 6)


# ------------------------------- h=L versus h>L: geometry and observability
mass_ok = True
for h in range(2, 25):
    for L in range(2, h + 1):
        for delta in range(L):
            for s in range(h):
                W = {(s + x) % h for x in range(L)}
                m = sum(1 for x in W if (x + delta) % h in W)
                mass_ok &= m == L - delta + max(0, delta - (h - L))
check("in-window pair mass m_delta(h) = L-delta+max(0,delta-(h-L)), h<=24", mass_ok)
check("lag-1 mass: m_1 = L iff h=L, else L-1",
      all((L - 1 + max(0, 1 - (h - L))) == (L if h == L else L - 1)
          for h in range(2, 25) for L in range(2, h + 1)))


def expect_circ_lin(S, h, L, delta, a, b):
    """Exact E over the uniform window start of the circular and linear X_delta."""
    circ = lin = Fr(0)
    for s in range(h):
        pos = [(s + x) % h for x in range(L)]
        for x in range(L):
            circ += Fr(int(S[pos[x]] == a and S[pos[(x + delta) % L]] == b))
        for x in range(L - delta):
            lin += Fr(int(S[pos[x]] == a and S[pos[x + delta]] == b))
    return circ / h, lin / h


def Q_delta(S, h, L, delta, a, b):
    m = L - delta + max(0, delta - (h - L))
    R = sum(1 for x in range(h) if S[x] == a and S[(x + delta) % h] == b)
    return Fr(m, h) * R


# h = L: the circular statistic is unbiased for Q
hl_ok = True
for (S, L) in [((0, 1, 0), 3), ((0, 1, 0, 2), 4), ((0, 1, 1, 0, 2), 5)]:
    for delta in range(1, L):
        for a in range(4):
            for b in range(4):
                c, _ = expect_circ_lin(S, L, L, delta, a, b)
                hl_ok &= c == Q_delta(S, L, L, delta, a, b)
check("h=L: the circular pair statistic is unbiased for Q_delta", hl_ok)

# h > L: circular is biased; concrete counterexample
S3, h3, L3, d3 = (0, 1, 2), 3, 2, 1
c, l = expect_circ_lin(S3, h3, L3, d3, 1, 0)
q = Q_delta(S3, h3, L3, d3, 1, 0)
check("h>L counterexample: S=(0,1,2), h=3, L=2, delta=1, (a,b)=(1,0): circular E=1/3 but Q=0",
      c == Fr(1, 3) and q == 0, f"circ={c} lin={l} Q={q}")

# h >= 2L-1: the linear statistic is unbiased
lin_ok = True
for (S, h, L) in [((0, 1, 2), 3, 2), ((0, 1, 2, 0, 1), 5, 3), ((0, 1, 2, 0, 1, 2), 6, 3)]:
    if h < 2 * L - 1:
        continue
    for delta in range(1, L):
        for a in range(4):
            for b in range(4):
                _, ln = expect_circ_lin(S, h, L, delta, a, b)
                lin_ok &= ln == Q_delta(S, h, L, delta, a, b)
check("h >= 2L-1: the linear pair statistic is unbiased for Q_delta", lin_ok)

# middle band L < h < 2L-1: the linear statistic is biased
S4m, h4m, L4m, d4m = (0, 1, 2, 0), 4, 3, 2
_, lm = expect_circ_lin(S4m, h4m, L4m, d4m, 0, 2)
qm = Q_delta(S4m, h4m, L4m, d4m, 0, 2)
check("middle band counterexample: h=4, L=3, delta=2, (a,b)=(0,2): linear E != Q_delta",
      lm != qm, f"linear={lm} Q={qm}")

# per-read totals: sum_ab X = L (circular) and L-delta (linear), for every h
check("sum_(a,b) M(a,y) M(b,y') = 1 for all y,y' (hence the per-read totals)",
      all(sum(M[a][y] * M[b][y2] for a in range(4) for b in range(4)) == 1
          for y in range(4) for y2 in range(4)))


# ------------------------------------------- Bernstein arithmetic (own bound)
# T_x = M(a,Y_x)M(b,Y_{x+d}), |T_x| <= alpha^2, Var X <= 5 L alpha^4,
# |X| <= L alpha^2; Bernstein with eps=1/2 and a union over 16L entries.
alpha = Fr(59, 56)
arith_ok = True
for L in (2, 3, 8, 16, 64, 256, 1024, 4096):
    v = 5 * L * alpha ** 4
    b = L * alpha ** 2
    for t in (3, 10, 30):
        n = 160 * L * (t + log2(2 * L))
        exponent = (n / 4) / float(2 * (v + b / 6))
        arith_ok &= exponent >= t + log2(16 * L)
check("Bernstein with v=5L alpha^4, b=L alpha^2: n = 160 L (t+log2(2L)) suffices", arith_ok)


print()
if FAIL:
    print(f"FAILED: {len(FAIL)} checks: {FAIL}")
    raise SystemExit(1)
print("OK: all auditor checks passed")
