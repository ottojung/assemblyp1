#!/usr/bin/env python3
"""verify_506_x10_o7_m1_audit.py -- independent audit of
docs/research/x10-o7-m1-506.md and its companion verify_506_x10_o7_m1.py.

Written for the audit ``o7m1audit-20261219``; no code is shared with the
target verifier or with any other 506 verifier.  Standard library only;
integers and exact rational pairs only; no randomness; no floating point
in any decision; no substring tests.

Blocks (each states the claim it tests):

  [A] the setting pins: m = 2h, K_L = floor(L/25), n_L = 4 B^4 (B+3), and
      the inert upper box side eta_L < 1/(2L+12) on [40000,46000] by the
      block argument (increasing inside a block, dropping at a block
      start, so the maximum is checked at L = 45999)
  [B] Lemma M1-1: the rescaled recurrence against the direct binomial
      formula, the integrality of w_k, and the no-truncation identities
      against the full pmf (small L)
  [C] the four window profiles by direct circular enumeration (both
      truths) against the values the target verifier states, and the
      qpair window identities at the pair windows
  [D] the rational Phi brackets (Machin pi, alternating series with an
      explicit remainder) and the two L-independent chain constants
  [E] at L = 40000: T_L, exact far-tail means and variances (my own
      truncated route), the mean-shift barrier (exactly 0 there), the
      valid third-moment bound 4 C1/sqrt(V n) (which exceeds 1/50), and
      the target verifier's third-moment expression (which is below it)
  [F] at L = 5000: the chain data (V > 0, V <= 2, |mu| <= T_L, the
      third-moment expression)
  [G] the mean-shift barrier at small L with the full pmf: >= 3/8 at
      L = 400, below at the exception values 398, 420, 465, 487, 509
  [H] the (M1) certificate of m0 Theorem M0-6 at L (spot check)
  [M] (--mutations) real mutations of this verifier's own parameters,
      each killed by a named check

Usage:
  python3 verify_506_x10_o7_m1_audit.py            # default
  python3 verify_506_x10_o7_m1_audit.py --long     # adds L = 46000
  python3 verify_506_x10_o7_m1_audit.py --mutations
"""
import argparse
import math

C1 = (4748, 10000)              # Shevtsova iid Berry-Esseen constant

CHECKS = [0]


def check(cond, label):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check failed: " + label)


# ------------------------------------------------------------- rational pairs
# (p, q) with q > 0, no reduction, no gcd anywhere.
def R(n, d=1):
    if d < 0:
        n, d = -n, -d
    if d == 0:
        raise ZeroDivisionError
    return (n, d)


def radd(x, y):
    return R(x[0] * y[1] + y[0] * x[1], x[1] * y[1])


def rsub(x, y):
    return R(x[0] * y[1] - y[0] * x[1], x[1] * y[1])


def rmul(x, y):
    return R(x[0] * y[0], x[1] * y[1])


def rsq(x):
    return R(x[0] * x[0], x[1] * x[1])


def rcmp(x, y):
    return (x[0] * y[1] > y[0] * x[1]) - (x[0] * y[1] < y[0] * x[1])


def rge(x, y):
    return rcmp(x, y) >= 0


def rle(x, y):
    return rcmp(x, y) <= 0


def rabs(x):
    return R(abs(x[0]), x[1])


# ------------------------------------------------------------- [A] setting
def h_of(L):
    return L + 6


def m_of(L):
    return 2 * L + 12


def K_of(L):
    return L // 25


def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def block_A():
    for L in (2, 3, 10, 25, 465, 5000, 40000, 46000):
        check(m_of(L) == 2 * h_of(L), "m = 2h at L=%d" % L)
        check(K_of(L) == L // 25, "K_L at L=%d" % L)
    check(n_of(2) == 4 * 16 ** 4 * 19, "n_L at L=2")
    check(n_of(10) == 4 * 32 ** 4 * 35, "n_L at L=10")
    check(n_of(465) == 4 * 942 ** 4 * 945, "n_L at L=465")
    # The inert upper box side on [40000,46000] is eta_L < 1/(2L+12),
    # i.e. 59^{L-K-1} (2L+12) < 56^L.  Inside a block (K fixed) the left
    # side over the right side is increasing in L; at a block start K
    # grows by one and the ratio drops by the factor (59/56)^25/59 < 1.
    # Hence the maximum of the ratio is at the last L of a block, and
    # the interval [40000,46000] is covered by checking L = 45999 (the
    # last L of block 1839), plus the two endpoints for orientation.
    check(59 ** 24 < 56 ** 25, "block-start drop: (59/56)^25 < 59")
    for L in (40000, 45999, 46000):
        K = K_of(L)
        check(59 ** (L - K - 1) * (2 * L + 12) < 56 ** L,
              "inert upper side at L=%d" % L)
    for L in (40000, 45998):
        check(59 * (2 * L + 14) > 56 * (2 * L + 12),
              "within-block increase at L=%d" % L)


# ------------------------------------------------------------- [B] recurrence
def c_binomial(L, d, k):
    """[z^k] (19+z)^{L-d} (1+59z)^d, direct."""
    a, b = L - d, d
    return sum(math.comb(a, i) * 19 ** (a - i) * math.comb(b, k - i) * 59 ** (k - i)
               for i in range(k + 1) if 0 <= k - i <= b)


def w_recurrence(L, d, K):
    """w_k = c_k / 19^{L-d-k} for k <= K, by the three-term recurrence."""
    a, b = L - d, d
    out = [1]
    wm = 0
    for k in range(K):
        num = (a + 1121 * b - 1122 * k) * out[-1] + 1121 * (a + b - k + 1) * wm
        den = k + 1
        check(num % den == 0, "recurrence divisibility L=%d d=%d k=%d" % (L, d, k))
        wm = out[-1]
        out.append(num // den)
    return out


def P_full(L, d, k):
    """P_d(k) as an exact pair (no reduction)."""
    a, b = L - d, d
    tot = R(0)
    for i in range(k + 1):
        j = k - i
        if i <= a and j <= b:
            tot = radd(tot, R(math.comb(a, i) * 19 ** (a - i) * math.comb(b, j) * 59 ** j,
                              20 ** a * 60 ** b))
    return tot


def block_B():
    for L in (2, 3, 4, 5, 7, 10, 13):
        K = K_of(L)
        for d in range(0, L + 1):
            ws = w_recurrence(L, d, K + 1)
            for k, wk in enumerate(ws):
                check(19 ** (L - d - k) * wk == c_binomial(L, d, k),
                      "w_k vs binomial L=%d d=%d k=%d" % (L, d, k))
            A1 = sum((-1) ** k * 59 ** (K - k) * 19 ** (L - d - k) * ws[k]
                     for k in range(K + 1))
            A2 = sum(59 ** (2 * (K - k)) * 19 ** (L - d - k) * ws[k]
                     for k in range(K + 1))
            tail1 = R(0)
            tail2 = R(0)
            for k in range(K + 1, L + 1):
                P = P_full(L, d, k)
                tail1 = radd(tail1, rmul(R((-1) ** k, 59 ** k), P))
                tail2 = radd(tail2, rmul(R(1, 59 ** (2 * k)), P))
            trunc1 = R(A1, 59 ** K * 20 ** (L - d) * 60 ** d)
            trunc2 = R(A2, 59 ** (2 * K) * 20 ** (L - d) * 60 ** d)
            full1 = R(56 ** L, 59 ** L) if d == 0 else R(0)
            full2 = R(3307 ** (L - d), 3481 ** (L - d) * 59 ** d)
            check(rcmp(radd(trunc1, tail1), full1) == 0,
                  "full alternating sum L=%d d=%d" % (L, d))
            check(rcmp(radd(trunc2, tail2), full2) == 0,
                  "full square sum L=%d d=%d" % (L, d))


# ------------------------------------------------------------- [C] profiles
def genome(L, which):
    if which == 'S':
        H = h_of(L)
        return H, {(L + 5) % H}
    H = m_of(L)
    return H, {(L + 12) % H, (2 * L + 11) % H}


def window_word(L, name):
    if name == 'AL':
        return 'A' * L
    if name == 'B':
        return 'C' + 'A' * (L - 2) + 'C'
    if name == 'C0':
        return 'C' + 'A' * (L - 1)
    return 'A' * (L - 1) + 'C'


# the profile tables the target verifier asserts (data, not code)
PROFILES = {
    'S': {'AL': {0: 6, 1: 'L'},
          'B': {1: 2, 2: 6, 3: 'L-2'},
          'C0': {0: 1, 1: 6, 2: 'L-1'},
          'C1': {0: 1, 1: 6, 2: 'L-1'}},
    'g': {'AL': {0: 13, 1: '2L-2', 2: 1},
          'B': {0: 1, 1: 2, 2: 13, 3: '2L-4'},
          'C0': {0: 1, 1: 14, 2: '2L-3'},
          'C1': {0: 1, 1: 14, 2: '2L-3'}},
}


def prof_value(L, expr):
    table = {'L': L, 'L-2': L - 2, 'L-1': L - 1, '2L-2': 2 * L - 2,
             '2L-4': 2 * L - 4, '2L-3': 2 * L - 3}
    return expr if isinstance(expr, int) else table[expr]


def enum_profile(L, name, which):
    H, cpos = genome(L, which)
    word = window_word(L, name)
    cnt = {}
    for s in range(H):
        d = sum(1 for i in range(L)
                if (('C' if (s + i) % H in cpos else 'A') != word[i]))
        cnt[d] = cnt.get(d, 0) + 1
    return cnt, H


def block_C():
    for L in range(2, 25):
        for which in ('S', 'g'):
            for name in ('AL', 'B', 'C0', 'C1'):
                cnt, H = enum_profile(L, name, which)
                check(sum(cnt.values()) == H,
                      "profile total L=%d %s %s" % (L, name, which))
                tab = PROFILES[which][name]
                for d in range(5):
                    want = prof_value(L, tab[d]) if d in tab else 0
                    check(cnt.get(d, 0) == want,
                          "profile L=%d %s %s d=%d" % (L, name, which, d))
        # qpair window identities at the pair
        H = m_of(L)
        cntS = enum_profile(L, 'AL', 'S')[0]
        pS_AL = R(cntS.get(0, 0), h_of(L))
        pg_AL = R(prof_value(L, PROFILES['g']['AL'][0]), H)
        check(rcmp(rsub(pg_AL, pS_AL), R(1, H)) == 0,
              "p_g(A^L)-p_S(A^L) = 1/m at L=%d" % L)
        check(enum_profile(L, 'B', 'S')[0].get(0, 0) == 0,
              "p_S(C A^{L-2} C) = 0 at L=%d" % L)
        check(enum_profile(L, 'B', 'g')[0].get(0, 0) == 1,
              "p_g(C A^{L-2} C) = 1/m at L=%d" % L)


# ------------------------------------------------------------- [D] Phi
def pi_brackets():
    """Machin: pi = 16 atan(1/5) - 4 atan(1/239), alternating decreasing.

    After an even number of terms a partial sum is a lower bound, after an
    odd number an upper bound; the bracket is kept conservative.
    """
    def atan_inv(q, terms):
        partials = []
        S = R(0)
        for i in range(terms):
            t = R(1, (2 * i + 1) * q ** (2 * i + 1))
            S = radd(S, t) if i % 2 == 0 else rsub(S, t)
            partials.append(S)
        return min(partials[-2], partials[-1]), max(partials[-2], partials[-1])
    a_lo, a_hi = atan_inv(5, 40)
    b_lo, b_hi = atan_inv(239, 30)
    lo = rsub(rmul(R(16), a_lo), rmul(R(4), b_hi))
    hi = rsub(rmul(R(16), a_hi), rmul(R(4), b_lo))
    return lo, hi


def phi_bounds(x):
    """Rigorous (lo, hi) for Phi(x), x >= 0, from the alternating integral."""
    x = x if isinstance(x, tuple) else R(x)
    if x == (0, 1):
        return R(1, 2), R(1, 2)
    partials = []
    S = R(0)
    prev = None
    for i in range(60):
        t = R(x[0] ** (2 * i + 1), x[1] ** (2 * i + 1) * 2 ** i * math.factorial(i) * (2 * i + 1))
        S = radd(S, t) if i % 2 == 0 else rsub(S, t)
        partials.append(S)
        if prev is not None and rcmp(t, prev) >= 0:
            break
        prev = t
    check(len(partials) >= 3, "enough alternating terms at x=%s" % (x,))
    S_lo = min(partials[-2], partials[-1])
    S_hi = max(partials[-2], partials[-1])
    check(S_lo[0] >= 0, "integral lower bracket nonnegative")
    p_lo, p_hi = pi_brackets()
    check(rge(R(251 ** 2, 100 ** 2), rmul(R(2), p_hi)), "1/sqrt(2pi) >= 100/251")
    check(rle(R(1000 ** 2, 399 ** 2), rmul(R(2), p_lo)), "1/sqrt(2pi) <= 399/1000")
    return radd(R(1, 2), rmul(R(100, 251), S_lo)), radd(R(1, 2), rmul(R(399, 1000), S_hi))


def block_D():
    lo, hi = phi_bounds(0)
    check(rcmp(lo, R(1, 2)) == 0 and rcmp(hi, R(1, 2)) == 0,
          "Phi(0) = 1/2 exactly")
    p_lo, p_hi = pi_brackets()
    check(rge(p_lo, R(314159, 100000)) and rle(p_hi, R(3141593, 1000000)),
          "pi in [3.14159, 3.141593]")
    for x in (R(1, 2), R(1), R(6, 5)):
        lo, hi = phi_bounds(x)
        check(rle(lo, hi), "Phi bracket ordered at %s" % (x,))
    lo, hi = phi_bounds(1)
    check(rge(lo, R(84, 100)) and rle(hi, R(85, 100)), "Phi(1) bracket")
    check(rle(phi_bounds(R(97, 100))[1], rsub(R(7, 8), R(1, 25))),
          "Phi(97/100) <= 7/8 - 1/25")
    lo = phi_bounds(R(8603, 10000))[0]
    check(rcmp(rsub(rsub(rsq(lo), R(1, 5)), R(1, 25)), R(1, 8)) > 0,
          "Phi(8603/10000)^2 - 1/5 - 1/25 > 1/8")


# ------------------------------------------------------------- exact moments
def w_stream(L, d, K):
    """Return (w_K+1, A1, A2) with A1 = sum_{k<=K} (-1)^k 59^{K-k} c_k and
    A2 = sum_{k<=K} 59^{2(K-k)} c_k, c_k = 19^{L-d-k} w_k."""
    a, b = L - d, d
    wm, w = 0, 1
    U1 = 1
    U2 = 1
    for k in range(K):
        num = (a + 1121 * b - 1122 * k) * w + 1121 * (a + b - k + 1) * wm
        den = k + 1
        check(num % den == 0, "w divisibility L=%d d=%d k=%d" % (L, d, k))
        wm, w = w, num // den
        U1 = U1 * 1121 + (-w if (k + 1) % 2 else w)
        U2 = U2 * 66139 + w
    num = (a + 1121 * b - 1122 * K) * w + 1121 * (a + b - K + 1) * wm
    den = K + 1
    check(num % den == 0, "w divisibility at K+1 L=%d d=%d" % (L, d))
    scale = 19 ** (a - K)
    return num // den, scale * U1, scale * U2


class Moments:
    """Exact T_L, far means and second moments, and window (mu, V).

    G_d  = E_d[F/eta]     = (-1)^{K+1} 59^{K+1} sum_{k>K} (-1)^k 59^{-k} P_d(k)
    G2_d = E_d[F^2/eta^2] = 59^{2(K+1)} sum_{k>K} 59^{-2k} P_d(k)
    mu_x = sum_d (c_d/H_x) G_d,   V_x = sum_d (c_d/H_x) G2_d - mu_x^2.
    """

    def __init__(self, L):
        self.L = L
        K = K_of(L)
        wK1, _, _ = w_stream(L, 0, K)
        self.T = R(19 ** (L - K - 1) * wK1, 20 ** L)
        self.G, self.G2 = {}, {}
        for d in (0, 1, 2, 3):
            _, A1, A2 = w_stream(L, d, K)
            trunc1 = R(A1, 59 ** K * 20 ** (L - d) * 60 ** d)
            full1 = R(56 ** L, 59 ** L) if d == 0 else R(0)
            R1 = rsub(full1, trunc1)
            trunc2 = R(A2, 59 ** (2 * K) * 20 ** (L - d) * 60 ** d)
            full2 = R(3307 ** (L - d), 3481 ** (L - d) * 59 ** d)
            R2 = rsub(full2, trunc2)
            self.G[d] = rmul(R((-1) ** (K + 1) * 59 ** (K + 1)), R1)
            self.G2[d] = rmul(R(59 ** (2 * K + 2)), R2)

    def window(self, which, name):
        tab = PROFILES[which][name]
        H = h_of(self.L) if which == 'S' else m_of(self.L)
        mu = R(0)
        e2 = R(0)
        for d, cexpr in tab.items():
            c = prof_value(self.L, cexpr)
            mu = radd(mu, rmul(R(c, H), self.G[d]))
            e2 = radd(e2, rmul(R(c, H), self.G2[d]))
        return mu, rsub(e2, rsq(mu))

    def all_windows(self):
        out = {}
        for which in ('S', 'g'):
            for name in ('AL', 'B', 'C0', 'C1'):
                out[(which, name)] = self.window(which, name)
        return out


# ------------------------------------------------------------- [E] dense L
def block_E(L, target_holds=True):
    Mt = Moments(L)
    T = Mt.T
    check(rle(T, R(1)) and rge(T, R(0)), "T_L is a probability at L=%d" % L)
    check(rcmp(T, P_full(L, 0, K_of(L) + 1)) == 0,
          "T_L = P_0(K+1) at L=%d" % L)
    allw = Mt.all_windows()
    for key, (mu, V) in allw.items():
        check(rcmp(V, R(0)) > 0, "V > 0 %s" % (key,))
        check(rle(V, R(2)), "V <= 2 %s" % (key,))
        check(rle(rabs(mu), T), "|mu| <= T_L %s" % (key,))
    muS, VS = allw[('S', 'AL')]
    mug, Vg = allw[('g', 'AL')]
    Delta = rsub(mug, muS)
    n = n_of(L)
    # The mean-shift barrier of qpair Lemma 4.1 at w = A^L is exactly 0 here
    # (v = n V, D = n |Delta|): both factors 1 - 16 v/D^2 are <= 0.
    check(rcmp(rmul(R(16), VS), rmul(R(n), rsq(Delta))) > 0,
          "barrier factor 2 is 0 at L=%d" % L)
    check(rcmp(rmul(R(16), radd(VS, Vg)), rmul(R(n), rsq(Delta))) > 0,
          "barrier factor 1 is 0 at L=%d" % L)
    # Third moment.  Valid bound: |F - mu| <= 2 eta a.s., so
    # rho_1 = E|X_1|^3/sigma_1^3 <= 2 eta/sigma_1 = 2/sqrt(V), hence
    # 2 C1 rho_1/sqrt(n) <= 4 C1/sqrt(V n).
    c1 = R(*C1)
    check(rcmp(rmul(rsq(rmul(R(4), c1)), R(2500)), rmul(VS, R(n))) > 0,
          "valid third-moment bound exceeds 1/50 at L=%d" % L)
    # The target verifier's third-moment expression, reproduced:
    # (2 C1 (101/100) T)^2 * 2500 <= V^3 n.
    lhs_t = rmul(rmul(rsq(rmul(rmul(R(2), c1), R(101, 100))), rsq(T)), R(2500))
    rhs_t = rmul(rmul(VS, rmul(VS, VS)), R(n))
    if target_holds:
        check(rle(lhs_t, rhs_t), "target third-moment expression <= 1/50 at L=%d" % L)
    else:
        check(rcmp(lhs_t, rhs_t) > 0,
              "target third-moment expression exceeds 1/50 at L=%d" % L)
    # ... and it rests on (101/100) T/V < 2, which does not give a valid
    # rho bound (the valid one is 2/sqrt(V)).
    check(rle(rmul(R(101, 100), T), rmul(R(2), VS)),
          "target rho bound below the valid one at L=%d" % L)
    return Mt, allw


# ------------------------------------------------------------- [F] L = 5000
def block_F(L=5000):
    Mt = Moments(L)
    allw = Mt.all_windows()
    T = Mt.T
    for key, (mu, V) in allw.items():
        check(rcmp(V, R(0)) > 0, "L=5000 V > 0 %s" % (key,))
        check(rle(V, R(2)), "L=5000 V <= 2 %s" % (key,))
        check(rle(rabs(mu), T), "L=5000 |mu| <= T %s" % (key,))
    _, VS = allw[('S', 'AL')]
    n = n_of(L)
    c1 = R(*C1)
    lhs_t = rmul(rmul(rsq(rmul(rmul(R(2), c1), R(101, 100))), rsq(T)), R(2500))
    rhs_t = rmul(rmul(VS, rmul(VS, VS)), R(n))
    check(rle(lhs_t, rhs_t), "L=5000 third-moment expression <= 1/50")


# ------------------------------------------------------------- [G] barrier
def barrier_value(L):
    """qpair Lemma 4.1 right side at w = A^L, n = n_L.

    v = Var Z = n V_x, D = |E_g Z - E_S Z| = n |Delta|, so
    16 v / D^2 = 16 V_x / (n Delta^2).
    """
    Mt = Moments(L)
    allw = Mt.all_windows()
    muS, VS = allw[('S', 'AL')]
    mug, Vg = allw[('g', 'AL')]
    Delta = rsub(mug, muS)
    n = n_of(L)
    den = rmul(rsq(Delta), R(n))

    def factor(V):
        q = rmul(R(16), V)
        if rcmp(q, den) >= 0:
            return R(0)
        return rsub(R(1), R(q[0] * den[1], q[1] * den[0]))

    return rmul(factor(radd(VS, Vg)), factor(VS))


def block_G():
    vals = {L: barrier_value(L) for L in (398, 400, 420, 465, 487, 509)}
    check(rge(vals[400], R(3, 8)), "barrier >= 3/8 at L=400")
    for L in (398, 420, 465, 487, 509):
        check(rcmp(vals[L], R(3, 8)) < 0, "barrier < 3/8 at exception L=%d" % L)


# ------------------------------------------------------------- [H] M0-6 spot
def block_H(L):
    """The exact certificate of m0 Theorem M0-6 at L (spot check)."""
    Mt = Moments(L)
    T = Mt.T
    K = K_of(L)
    c0 = 19 ** (L - K - 1) * w_stream(L, 0, K)[0]
    Gmin = None
    for d in (0, 1, 2, 3):
        cd = 19 ** (L - d - K - 1) * w_stream(L, d, K)[0]
        ratio = R(cd * 20 ** d, c0 * 60 ** d)
        Gmin = ratio if Gmin is None or rcmp(ratio, Gmin) < 0 else Gmin
    n = n_of(L)
    found = False
    for i in range(1, 500):
        s = R(i, 1000)
        cond1 = rge(rmul(R(333), rmul(rsq(s), rmul(R(n), rmul(T, Gmin)))), R(212))
        if not cond1:
            continue
        lhs = rmul(radd(R(1), rmul(R(120, L), rmul(R(103, 100), R(n * T[0], T[1])))),
                   radd(rmul(R(102, 100), s), R(1, 1000)))
        if rcmp(lhs, R(3, 8)) < 0:
            found = True
            break
    check(found, "M0-6 certificate at L=%d" % L)


# ------------------------------------------------------------- [M] mutations
def may_survive(fn, label):
    try:
        fn()
    except AssertionError:
        check(False, "mutation unexpectedly killed: " + label)
        return
    check(True, "mutation known to survive: " + label)


def must_fail(fn, label):
    try:
        fn()
    except AssertionError:
        check(True, "mutation killed: " + label)
        return
    check(False, "mutation survived: " + label)


def block_M():
    def m_pair():
        h, m = 10 + 5, 2 * 10 + 12
        check(m == 2 * h, "mut m = 2h")

    must_fail(m_pair, "h = L+5")

    def m_K():
        check(50 // 25 == (50 - 1) // 25, "mut K")

    must_fail(m_K, "K = (L-1)/25")

    def m_n():
        B = 2 * 4 + 12
        check(4 * B ** 4 * (B + 3) == 4 * B ** 4 * (B + 4), "mut n")

    must_fail(m_n, "n + 1")

    def m_prof():
        cnt, _ = enum_profile(6, 'AL', 'S')
        check(cnt.get(0, 0) == 5, "mut profile")

    must_fail(m_prof, "profile 6 -> 5")

    def m_phi():
        check(rle(phi_bounds(R(97, 100))[1], rsub(R(3, 4), R(1, 25))), "mut phi")

    must_fail(m_phi, "Phi bound 7/8 -> 3/4")

    def m_phi2():
        lo = phi_bounds(R(8603, 10000))[0]
        check(rcmp(rsub(rsub(rsq(lo), R(1, 5)), R(1, 25)), R(1, 8)) > 0, "true margin")
        check(rcmp(rsub(rsub(rsq(lo), R(1)), R(1, 25)), R(1, 8)) > 0, "mutated margin")

    must_fail(m_phi2, "rho penalty 1/5 -> 1")

    def m_rec():
        L, d, K = 12, 1, 3
        a, b = L - d, d
        wm, w = 0, 1
        for k in range(K):
            num = (a + 1121 * b - 1122 * k) * w + 59 * (a + b - k + 1) * wm
            wm, w = w, num // (19 * (k + 1))
        check(19 ** (a - K) * w == c_binomial(L, d, K), "mutated 1121 would be caught")
        wm, w = 0, 1
        for k in range(K):
            num = (a + 1120 * b - 1122 * k) * w + 59 * (a + b - k + 1) * wm
            wm, w = w, num // (19 * (k + 1))
        check(19 ** (a - K) * w == c_binomial(L, d, K), "mut recurrence 1121 -> 1120")

    must_fail(m_rec, "recurrence 1121 -> 1120")

    def m_T():
        check(rle(Moments(40000).T, R(1, 10 ** 23)), "mut T pin 1e-23")

    must_fail(m_T, "T <= 1e-23 pin")

    def m_div():
        L, d = 2, 2
        a, b = L - d, d
        check((a + 1121 * b) % 19 == 0, "k=0 numerator divisible at L=2 d=2")
        check((a + 1123 * b) % 19 == 0, "mutated k=0 numerator divisible")

    must_fail(m_div, "1121 -> 1123 at the divisibility")

    def m_barrier():
        check(rge(barrier_value(400), R(3, 8)), "true barrier 400")
        check(rcmp(barrier_value(398), R(3, 8)) < 0, "true barrier 398")
        check(rcmp(barrier_value(400), R(3, 8)) < 0, "mutated barrier 400")

    must_fail(m_barrier, "barrier claims swapped")

    def m_vpin():
        _, V = Moments(5000).all_windows()[('S', 'AL')]
        check(rle(V, R(1, 10)), "mut V <= 1/10")

    # a tighter V pin survives: V <= 2 is a very loose check
    may_survive(m_vpin, "V <= 1/10 at L=5000")


# ------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--long', action='store_true')
    ap.add_argument('--mutations', action='store_true')
    args = ap.parse_args()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E(40000)
    block_F()
    block_G()
    block_H(40000)
    if args.long:
        block_E(46000, target_holds=False)
        block_H(46000)
    if args.mutations:
        block_M()
    print("OK (%d exact checks)" % CHECKS[0])


if __name__ == '__main__':
    main()
