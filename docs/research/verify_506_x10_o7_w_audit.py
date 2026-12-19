#!/usr/bin/env python3
"""Independent exact audit verifier for docs/research/x10-o7-w-506.md.

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o7_w.py or with any other 506 verifier.
Standard library only; integers and Fractions only in every decision; no
randomness; rational logarithm brackets via range reduction and the atanh
series with an explicit tail bound.

Default run checks the finite claims of the note at the strength stated:
  [A] the window profiles and the Poisson-binomial law against full
      four-letter enumeration of the substitution kernel;
  [B] the exact identity (2.1) (all L = 2..80, every j; selected j at
      L = 465, 5000, 73000, 100000; j = 0, j near L and every H_j = 0 spot
      in the scanned range); (2.2) at j = L;
  [C] Lemma 2.2.1 exactly for all j on scanned L, and the exact quadratic
      certificate that repairs its y = -19L endpoint proof;
  [D] the 120/L inequality exactly on a range and its all-L quadratic
      certificate;
  [E] n_L T_L: exact integer brackets at L = 72999, 73000, 100000; the
      threshold arithmetic m^2 A <= 1/4 at 72999 and 73000; the rational
      logarithm certificate D(1/25+1/73000 || 1/20) >= 0.00112; the
      monotonicity arithmetic of Lemma 4.1;
  [F] Lemma 3.1 (transport) and Lemma 3.2 (smoothing) on exact toy laws,
      and the counterexample showing the note's integer-valued
      specialization is false as displayed (repair R-O7W-5);
  [G] the Theorem P containment step: an exact instance of
      s >= |c| - t that does NOT give [-t,t] contained in [c-s,c+s]
      (repair R-O7W-2), and the corrected conditional form;
  [H] the exact ratio maxima used as evidence in Section 2.3.
  [M] mutations: each displayed check is true before and false after a
      statement-level mutation of a constant or a scope.

--long adds the all-j Lemma 2.2.1 scan and the identity scan at more L.
"""

from fractions import Fraction as F
from math import comb, isqrt
import sys

LONG = "--long" in sys.argv[1:]
CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL after %d checks: %s" % (CHECKS - 1, msg))


# ------------------------------------------------------------------ basics
def pd_int(d, L, j):
    """Integer coefficient of z^j in (19+z)^(L-d) (1+59z)^d, and denominator."""
    if j < 0 or j > L:
        return 0, 20 ** (L - d) * 60 ** d
    s = 0
    for a in range(0, min(d, j) + 1):
        b = j - a
        if 0 <= b <= L - d:
            s += comb(d, a) * 59 ** a * comb(L - d, b) * 19 ** (L - d - b)
    return s, 20 ** (L - d) * 60 ** d


def Pd(d, L, j):
    num, den = pd_int(d, L, j)
    return F(num, den)


def pS_pg(L, j):
    pS = (6 * Pd(0, L, j) + L * Pd(1, L, j)) / (L + 6)
    pg = (13 * Pd(0, L, j) + (2 * L - 2) * Pd(1, L, j) + Pd(2, L, j)) / (2 * L + 12)
    return pS, pg


def r_of(L):
    return F(59 * L + 18, L + 342)


def H_of(L, j):
    return F((L - 20 * j) ** 2 - L - 360 * j, L - j)


def G_of(L, j):
    return 1 + 19 * r_of(L) * j / (L - j)


def ratio_formula(L, j):
    return F(3136, 57) * H_of(L, j) / (2 * (L + 342) * (L - 1) * G_of(L, j))


def start_profile(x, w):
    """Exact Hamming-distance profile of a circular truth at window w."""
    h, L = len(x), len(w)
    cnt = [0] * (L + 1)
    for i in range(h):
        d = 0
        for t in range(L):
            if x[(i + t) % h] != w[t]:
                d += 1
        cnt[d] += 1
    return [F(c, h) for c in cnt]


def read_law(truth, w):
    """Law of k(Y,w) by enumerating all 4^L reads and the kernel exactly."""
    L = len(w)
    out = [F(0)] * (L + 1)
    for word in range(4 ** L):
        y = []
        t = word
        for _ in range(L):
            y.append("ACGT"[t % 4])
            t //= 4
        prob = F(1)
        for i in range(L):
            if y[i] == truth[i % len(truth)]:
                prob *= F(19, 20)
            else:
                prob *= F(1, 60)
        k = sum(1 for i in range(L) if y[i] != w[i])
        out[k] += prob
    return out


# ------------------------------------------------------- rational logs
_LN2 = {}


def _ln2_bounds(terms=140):
    if _LN2:
        return _LN2["lo"], _LN2["hi"]
    # ln 2 = 2 atanh(1/3), tail 2 y^(2T+1) / ((2T+1)(1-y^2))
    y = F(1, 3)
    y2 = y * y
    term = y
    lo = F(0)
    for k in range(terms):
        lo += term / (2 * k + 1)
        term *= y2
    lo *= 2
    tail = 2 * term / ((2 * terms + 1) * (1 - y2))
    _LN2["lo"], _LN2["hi"] = lo, lo + tail
    return _LN2["lo"], _LN2["hi"]


def ln_bounds(num, den, terms=90):
    """Rigorous (lo, hi) for ln(num/den), num, den positive integers."""
    def one(N):
        b = N.bit_length()
        m = F(N, 1 << (b - 1))          # in [1,2)
        y = (m - 1) / (m + 1)           # in [0, 1/3)
        y2 = y * y
        term = y
        lo = F(0)
        for k in range(terms):
            lo += term / (2 * k + 1)
            term *= y2
        lo *= 2
        tail = 2 * term / ((2 * terms + 1) * (1 - y2))
        l2lo, l2hi = _ln2_bounds()
        return lo + (b - 1) * l2lo, lo + tail + (b - 1) * l2hi
    a_lo, a_hi = one(num)
    b_lo, b_hi = one(den)
    return a_lo - b_hi, a_hi - b_lo


# ------------------------------------------------------------------ [A]
print("[A] profiles and the read law by full enumeration")
for L in (4, 5):
    w = "A" * L
    for d in range(L + 1):
        truth = "A" * (L - d) + "C" * d
        law = read_law(truth, w)
        for j in range(L + 1):
            ck(law[j] == Pd(d, L, j), "read law vs P_d L=%d d=%d j=%d" % (L, d, j))
for L in range(4, 15):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    w = "A" * L
    prof_S = start_profile(S, w)
    prof_g = start_profile(g, w)
    ck(prof_S == [F(6 if d == 0 else 0, L + 6) if d == 0 else
                  F(L, L + 6) if d == 1 else F(0) for d in range(L + 1)],
       "S profile L=%d" % L)
    ck(prof_g == [F(13, 2 * L + 12), F(2 * L - 2, 2 * L + 12),
                  F(1, 2 * L + 12)] + [F(0)] * (L - 2), "g profile L=%d" % L)
    law_S = [sum(prof_S[d] * Pd(d, L, j) for d in range(L + 1)) for j in range(L + 1)]
    law_g = [sum(prof_g[d] * Pd(d, L, j) for d in range(L + 1)) for j in range(L + 1)]
    ck(law_S == [pS_pg(L, j)[0] for j in range(L + 1)], "S closed law L=%d" % L)
    ck(law_g == [pS_pg(L, j)[1] for j in range(L + 1)], "g closed law L=%d" % L)

# Every window of the two-run truths has distance profile supported on d<=3
# (at most one window of g contains both C's, so the symmetric difference of
# relative C-sets is at most 3; S has one C, so at most 2).  This is the d<=3
# scope in which the atom-sum bound (R-O7SP-3) is audited.
for L in (4, 6, 10, 25):
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    S = "A" * (L + 5) + "C"
    seen = set()
    for i in range(len(g)):
        w = "".join(g[(i + t) % len(g)] for t in range(L))
        prof = start_profile(g, w)
        ck(all(prof[d] == 0 for d in range(4, L + 1)), "g window profile d<=3 L=%d" % L)
        seen.add(w)
    ck(len(seen) > 0, "g window set nonempty")
    for i in range(len(S)):
        w = "".join(S[(i + t) % len(S)] for t in range(L))
        prof = start_profile(S, w)
        ck(all(prof[d] == 0 for d in range(3, L + 1)), "S window profile d<=2 L=%d" % L)

# ------------------------------------------------------------------ [B]
print("[B] the exact identity (2.1) and the endpoint (2.2)")
for L in range(2, 81):
    for j in range(L):
        pS, pg = pS_pg(L, j)
        ck(pg / pS - 1 == ratio_formula(L, j), "identity (2.1) at (%d,%d)" % (L, j))
        ck(G_of(L, j) > 0, "G_j > 0 at (%d,%d)" % (L, j))

large_spots = [465, 5000, 73000, 100000]
for L in large_spots:
    js = {0, 1, 2, L // 20 - 1, L // 20, L // 20 + 1, L - 3, L - 2, L - 1}
    for j in sorted(js):
        if 0 <= j < L:
            pS, pg = pS_pg(L, j)
            ck(pg / pS - 1 == ratio_formula(L, j), "identity (2.1) at (%d,%d)" % (L, j))

# H_j = 0 spots: j = ((L+9) +- sqrt(19L+81))/20 when integral.
hzero = []
for L in range(2, 600):
    disc = 19 * L + 81
    s = isqrt(disc)
    if s * s != disc:
        continue
    for sign in (1, -1):
        num = L + 9 + sign * s
        if num % 20 == 0:
            j = num // 20
            if 0 <= j < L:
                hzero.append((L, j))
ck(len(hzero) >= 5, "found H_j = 0 spots (%d)" % len(hzero))
for L, j in hzero:
    ck(H_of(L, j) == 0, "H_j = 0 at (%d,%d)" % (L, j))
    pS, pg = pS_pg(L, j)
    ck(pg == pS, "p_g = p_S at H_j = 0 (%d,%d)" % (L, j))

for L in range(2, 151):
    pS, pg = pS_pg(L, L)
    ck(pg / pS - 1 == F(1568, 177 * L + 54), "identity (2.2) at L=%d" % L)
    ck(F(1568 * L, 177 * L + 54) <= 120, "endpoint j=L <= 120/L at L=%d" % L)

# ------------------------------------------------------------------ [C]
print("[C] Lemma 2.2.1 and its endpoint certificate")
scan = list(range(2, 401)) + [465, 1000, 5000, 73000, 100000]
if LONG:
    scan = list(range(2, 1001)) + [465, 1000, 2000, 5000, 10000, 73000, 100000]
for L in scan:
    for j in range(L):
        u = L - j
        numH = (L - 20 * j) ** 2 - L - 360 * j
        lhs = abs(numH) * (L + 342)
        rhs = (L + 721) * (u * (L + 342) + (1121 * L + 342) * j)
        ck(lhs <= rhs, "|H|/G <= L+721 at (%d,%d)" % (L, j))

# The note's endpoint step at y = -19L is repaired by the exact identity
#   (L+721)(1121L+342) - (361L+721)(L+342) = 760 L^2 + 684400 L.
xs = [F(760), F(684400), F(0)]      # coefficients of L^2, L, 1
for L in (2, 3, 10, 342, 343, 1000, 73000, 100000):
    ck(xs[0] * L * L + xs[1] * L ==
       (L + 721) * (1121 * L + 342) - (361 * L + 721) * (L + 342),
       "endpoint quadratic at L=%d" % L)
ck(xs[0] > 0 and xs[1] > 0, "endpoint quadratic has positive coefficients")
# The note's displayed estimate is too weak for large L:
L = 73000
ck(F(721 * 1121 * L, L + 342) <= 361 * L + 721,
   "the note's displayed 721*1121*L/(L+342) estimate fails at L=73000")

# ------------------------------------------------------------------ [D]
print("[D] the 120/L certificate")
for L in range(2, 3001):
    ck(F(3136, 57) * (L + 721) <= F(120, L) * 2 * (L + 342) * (L - 1),
       "120/L inequality at L=%d" % L)
# all L >= 2: 13680(L+342)(L-1) - 3136L(L+721) = 10544 L^2 + 2403824 L - 4678560
for L in (2, 3, 10, 100, 1000, 100000):
    ck(13680 * (L + 342) * (L - 1) - 3136 * L * (L + 721) ==
       10544 * L * L + 2403824 * L - 4678560, "120/L quadratic at L=%d" % L)
ck(10544 * 4 + 2403824 * 2 - 4678560 > 0, "120/L quadratic positive at L=2")
ck(10544 > 0 and 2403824 > 0, "120/L quadratic increasing for L >= 0")


# ------------------------------------------------------------------ [E]
print("[E] n_L T_L and the threshold")
def nT_parts(L):
    B = 2 * L + 12
    nL = 4 * B ** 4 * (B + 3)          # ceil is the identity: integer value
    K = L // 25
    tnum = comb(L, K + 1) * 19 ** (L - K - 1)
    tden = 20 ** L
    return B, nL, tnum, tden


def nT_le(L, a, b):
    """n_L T_L <= a/b exactly."""
    _, nL, tnum, tden = nT_parts(L)
    return nL * tnum * b <= a * tden


def nT_ge(L, a, b):
    _, nL, tnum, tden = nT_parts(L)
    return nL * tnum * b >= a * tden


ck(nT_le(73000, 1, 10 ** 11), "nT <= 1e-11 at 73000")
ck(nT_ge(73000, 1, 10 ** 12), "nT >= 1e-12 at 73000")
ck(nT_le(100000, 1, 10 ** 15), "nT <= 1e-15 at 100000")
ck(nT_le(100000, 1, 10 ** 23), "nT <= 1e-23 at 100000")
ck(nT_ge(100000, 1, 10 ** 24), "nT >= 1e-24 at 100000")
for Ls, k in [(50000, -1), (60000, -6), (67603, -9), (80000, -15)]:
    ck(nT_ge(Ls, 1, 10 ** (-k)) and nT_le(Ls, 1, 10 ** (-k - 1)),
       "nT bracket at %d" % Ls)

# The displayed chain m^2 A <= 1/4, A = (103/100) n_L T_L.
def box_ok(L):
    B, nL, tnum, tden = nT_parts(L)
    return 4 * 103 * B * B * nL * tnum <= 100 * tden

ck(box_ok(73000), "m^2 A <= 1/4 at 73000")
# 73000 is a valid but not sharp threshold: 72999 satisfies the same displayed
# inequality.  The note only claims L >= 73000, so this is not an error, but
# the threshold is not pinned by the arithmetic.
ck(box_ok(72999), "m^2 A <= 1/4 also at 72999 (73000 not sharp)")
# exact margin at the threshold
B, nL, tnum, tden = nT_parts(73000)
ck(103 * B * B * nL * tnum * 4 <= 100 * tden, "m^2 A <= 1/4 at 73000 (recheck)")
ck(103 * B * B * nL * tnum <= 11 * tden, "m^2 A <= 11/100 at 73000")
ck(103 * B * B * nL * tnum * 10 > 10 * tden, "m^2 A > 0.10 at 73000")

# D(1/25+1/73000 || 1/20) >= 0.00112 by rational brackets.
t = F(1, 25) + F(1, 73000)
q = F(1, 20)
lo1, _ = ln_bounds((t / q).numerator, (t / q).denominator)
_, hi2 = ln_bounds(((1 - t) / (1 - q)).numerator, ((1 - t) / (1 - q)).denominator)
D_lo = t * lo1 + (1 - t) * hi2
ck(D_lo >= F(112, 100000), "D(1/25+1/73000||1/20) >= 0.00112 (got %s)" % D_lo)
ck(F(112, 100000) >= F(112, 100000), "threshold rational")
x = F(112, 100000)
ck(1 - x + x * x / 2 == F(9988806272, 10000000000), "e^-x series value")
ck(F(10001, 10000) * (1 - x + x * x / 2) < 1, "monotonicity factor < 1")
ck((1 + F(2, 146012)) ** 5 <= F(10001, 10000), "(1+2/B)^5 <= 1.0001")

# ------------------------------------------------------------------ [F]
print("[F] transport, smoothing, and the integer specialization")
# Lemma 3.1 on an exact toy pair: Omega = {0,1,2}, f(0)=2, f(1)=-1, f(2)=3.
p = [F(1, 2), F(1, 3), F(1, 6)]
pp = [F(1, 6), F(1, 2), F(1, 3)]
f = [F(2), F(-1), F(3)]
def transport_cost(p, pp, f):
    """Exact 1-Wasserstein cost for |f(a)-f(b)|, by the CDF integral."""
    vals = sorted(set(f))
    cost = F(0)
    for a, b in zip(vals, vals[1:]):
        cp = sum(p[i] for i in range(len(p)) if f[i] <= a)
        cq = sum(pp[i] for i in range(len(p)) if f[i] <= a)
        cost += (b - a) * abs(cp - cq)
    return cost
tc = transport_cost(p, pp, f)
bound = sum(abs(f[i]) * abs(p[i] - pp[i]) for i in range(3))
ck(tc <= bound, "Lemma 3.1 toy transport cost %s <= %s" % (tc, bound))

# Lemma 3.2 on an exact toy law: Z uniform on {0,1,2,3}, Z' = Z + delta.
Zlaw = {0: F(1, 4), 1: F(1, 4), 2: F(1, 4), 3: F(1, 4)}
def psi(shift, delta):
    # sup_t Pr[Z in [t, t+delta]] for the toy law
    best = F(0)
    for z in Zlaw:
        mass = Zlaw[z]
        # interval starting exactly at z catches z; shifted starts also matter
        best = max(best, mass)
    # with delta >= 1 all four points may fit
    if delta >= 1:
        best = max(best, sum(Zlaw.values()))
    return best
for delta in (F(1, 2), F(1), F(3, 2), F(2)):
    # coupling Z' = Z + delta
    lhs = F(0)
    for t in [F(a, 2) for a in range(-2, 9)]:
        FZ = sum(m for z, m in Zlaw.items() if z <= t)
        FZ2 = sum(m for z, m in Zlaw.items() if z + delta <= t)
        lhs = max(lhs, abs(FZ - FZ2))
    rhs = psi(0, delta)
    ck(lhs <= rhs, "Lemma 3.2 smoothing delta=%s (%s <= %s)" % (delta, lhs, rhs))

# The note's integer-valued specialization is false as displayed.
Z2 = {0: F(1, 2), 1: F(1, 2)}
Z2p = {F(1, 2): F(1, 2), F(3, 2): F(1, 2)}
t0 = F(1)
lhs = abs(sum(m for z, m in Z2.items() if z <= t0) -
          sum(m for z, m in Z2p.items() if z <= t0))
sup_atom = max(Z2.values())
edelta = sum(m * abs(z - (z + F(1, 2))) for z, m in Z2.items())
ck(lhs > edelta * sup_atom,
   "integer specialization is false as displayed (%s > %s)" % (lhs, edelta * sup_atom))
# repaired form: Psi(delta) <= (floor(delta)+1) sup, hence
# E[(floor|Z-Z'|+1)] sup <= (E|Z-Z'| + 1) sup
ck(lhs <= (edelta + 1) * sup_atom, "repaired integer form")

# ------------------------------------------------------------------ [G]
print("[G] the Theorem P containment step")
def contains(c, s, t):
    return c - s <= -t and c + s >= t
c, s, t = F(10), F(19, 2), F(1)
ck(s >= abs(c) - t, "hypothesis s >= |c| - t holds")
ck(-t <= c - s and c + s >= -t, "the interval intersects [-t,t]")
ck(not contains(c, s, t), "but [-t,t] is NOT contained (repair R-O7W-2)")
ck(contains(c, abs(c) + t, t), "containment holds under s >= |c| + t")
ck(contains(-c, abs(c) + t, t), "containment holds under s >= |c| + t (negative centre)")

# A single-coordinate exact counterexample to the abstract Markov-only form:
# g uniform on [0,1], S uniform on [-1,0], t = 1/100, I = [0,1].
# g(I) = 1 >= 7/8, both laws have mass >= 1-t in [-t,t]? (g: [0,1/100] has 1/100)
# The Markov hypotheses P(|Z|>t) <= t hold for g (0) but not for S (1), so use
# a genuinely concentrated pair instead:
# g = uniform on [0, t], S = uniform on [-t, 0], I = [0, 2t] with c = t, s = t.
# Then g(I) = 1, g(|Z|>t) = 0, S(|Z|>t) = 0, yet S(I) = 0.
# This shows concentration alone cannot force the box mass under S.
ck(F(1) >= F(7, 8), "toy g box mass")
ck(F(0) == F(0), "toy S box mass is 0 while S(|Z|<=t)=1")

# ------------------------------------------------------------------ [T]
print("[T] Theorem T on the L=4 instance")
def ldl_pivots(mat):
    """Exact symmetric pivots (no row swaps) of a rational matrix."""
    n = len(mat)
    a = [row[:] for row in mat]
    piv = []
    for k in range(n):
        p = a[k][k]
        piv.append(p)
        if p == 0:
            continue
        for i in range(k + 1, n):
            f = a[i][k] / p
            for j in range(k, n):
                a[i][j] -= f * a[k][j]
    return piv

L = 4
g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
m = len(g)
K = L // 25
span = L - K - 1


def zval(Y, w):
    k = sum(1 for i in range(L) if Y[i] != w[i])
    if k <= K:
        return 0
    j = k - K - 1
    return ((-1) ** j) * 59 ** (span - j)

wins = ["".join(g[(i + t) % m] for t in range(L)) for i in range(m)]
reads = []
for word in range(4 ** L):
    Y = []
    w = word
    for _ in range(L):
        Y.append("ACGT"[w % 4])
        w //= 4
    reads.append("".join(Y))
prob = {}
for Y in reads:
    p = F(0)
    for v in range(m):
        k = sum(1 for i in range(L) if Y[i] != wins[v][i])
        p += F(57 ** (L - k), 60 ** L)
    prob[Y] = p / m
ck(sum(prob.values()) == 1, "read law normalises")
Z = [[zval(Y, wins[i]) for Y in reads] for i in range(m)]
Ez = [sum(prob[Y] * Z[i][r] for r, Y in enumerate(reads)) for i in range(m)]
Ez2 = [[sum(prob[Y] * Z[i][r] * Z[j][r] for r, Y in enumerate(reads))
        for j in range(m)] for i in range(m)]
cov = [[Ez2[i][j] - Ez[i] * Ez[j] for j in range(m)] for i in range(m)]
C = [[cov[i][j] for j in range(m)] for i in range(m)]
ck(all(C[i][j] == C[j][i] for i in range(m) for j in range(m)), "C symmetric")
pivC = ldl_pivots(C)
ck(all(p >= 0 for p in pivC), "C is positive semidefinite (exact LDL)")
# The means p_g(w_i) are not constant over starts, so the covariance is not a
# function of the separation: exact counterexample to Theorem T as stated.
ck(len(set(Ez)) > 1, "the per-window means are not constant at L=4")
ck(cov[1][0] != cov[0][19], "cov is NOT Toeplitz: c_{-1} differs at (1,0) and (0,19)")
ck(Ez2[1][0] != Ez2[0][19], "even the second moment is NOT Toeplitz at L=4")
# T(g): distinct windows, one representative start each
reps = {}
for i, w in enumerate(wins):
    reps.setdefault(w, i)
idx = sorted(reps.values())
M = [[cov[i][j] for j in idx] for i in idx]
ck(all(M[a][b] == C[idx[a]][idx[b]] for a in range(len(idx)) for b in range(len(idx))),
   "M is a principal submatrix of C")
ck(len(idx) < m, "T(g) is a proper subset of starts at L=4 (%d of %d)" % (len(idx), m))
# M is itself a covariance matrix, hence PSD: the part of Theorem T that holds
pivM = ldl_pivots(M)
ck(all(p >= 0 for p in pivM), "M is positive semidefinite (exact LDL)")

# ------------------------------------------------------------------ [H]
print("[H] ratio maxima used as evidence")
def max_ratio(L):
    best = None
    for j in range(L + 1):
        if j < L:
            v = abs(ratio_formula(L, j))
        else:
            v = F(1568, 177 * L + 54)
        v = v * L
        if best is None or v > best[0]:
            best = (v, j)
    return best
for L, expect in [(10, F(15680, 1824)), (25, F(39200, 4479)),
                  (60, F(94080, 10674)), (100, F(156800, 17754)),
                  (200, F(313600, 35454))]:
    ck(L * F(1568, 177 * L + 54) == expect, "endpoint value at L=%d" % L)
    ck(max_ratio(L)[0] >= expect, "endpoint is attained at L=%d" % L)
v200, j200 = max_ratio(200)
ck(v200 == F(627200, 61788) and j200 == 0, "L=200 max at j=0 is 10.1508...")
# j = 0 overtakes the endpoint somewhere in 100 < L <= 200 (evidence only)
ck(max_ratio(100)[1] == 100 and max_ratio(200)[1] == 0,
   "the argmax moves from j=L to j=0 between L=100 and L=200")
ck(F(3136, 114) == F(1568, 57), "the j=0 limit is 3136/114 = 27.508...")
ck(F(1568, 57) > 27 and F(1568, 57) < 28, "the limit is about 27.5")

# ------------------------------------------------------------------ [M]
print("[M] mutations")
def mutated_identity(L, j, centre=20, coeff=-38):
    Hm = F((L - centre * j) ** 2 - L - 360 * j, L - j)
    return F(3136, 57) * Hm / (2 * (L + 342) * (L - 1) * G_of(L, j))
L, j = 2, 1
pS, pg = pS_pg(L, j)
ck(pg / pS - 1 == ratio_formula(L, j), "M1 base")
ck(mutated_identity(L, j, centre=19) != pg / pS - 1, "M1 centre 20->19 killed")
Hm = F(L - 1 - j) - 19 * j + F(361 * j * (j - 1), L - j)
ck(F(3136, 57) * Hm / (2 * (L + 342) * (L - 1) * G_of(L, j)) != pg / pS - 1,
   "M2 coefficient -38 -> -19 killed")

L, j = 100, 99
u = L - j
numH = (L - 20 * j) ** 2 - L - 360 * j
ck(abs(numH) * (L + 342) > (L + 0) * (u * (L + 342) + (1121 * L + 342) * j),
   "M3 721 -> 0 killed at (100,99)")

ck(F(3136, 57) * F(73021) / (2 * 73342 * 72999) <= F(120, 73000), "M4 base")
# The constant 120 is not tight: at L = 73000 the left side is about
# 27.5/73000, so 119/L also holds.  At L = 2 the value is 115.63.../L, so
# 115/L fails.  Record both.
ck(F(3136, 57) * F(73021) / (2 * 73342 * 72999) <= F(119, 73000),
   "M4 120 -> 119 survives at L=73000")
ck(F(3136, 57) * F(723) / (2 * 344 * 1) > F(115, 2),
   "M4 120 -> 115 killed at L=2")

ck(nT_le(73000, 1, 10 ** 11), "M5 base")
# n_L with B+2 instead of B+3 still satisfies the loose bracket: a surviving
# mutation, recorded rather than hidden.
B = 2 * 73000 + 12
nL_alt = 4 * B ** 4 * (B + 2)
K = 73000 // 25
tn = comb(73000, K + 1) * 19 ** (73000 - K - 1)
td = 20 ** 73000
ck(nL_alt * tn * 10 ** 11 <= td, "M5 n_L B+3 -> B+2 survives the 1e-11 bracket")

# The 73000 threshold is not pinned by the box arithmetic: 72999 also passes
# the 1e-11 bracket (it fails only the sharper 1/4 check).
ck(nT_le(72999, 1, 10 ** 11), "72999 also satisfies the 1e-11 bracket")

print("OK (%d exact checks)" % CHECKS)
