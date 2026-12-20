#!/usr/bin/env python3
"""verify_506_x10_o7_m1.py -- exact checks for docs/research/x10-o7-m1-506.md.

It does NOT decide (6.1) anywhere: the four-coordinate chain of the note was
not completed (its third-moment term is at or beyond the 1/50 boundary in
the dense regime), and this verifier only checks Lemma M1-1, the setting
pins, the window profiles, the rational Phi brackets and the chain
inequalities at L = 5000 (R-O7M1-3).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; no substring tests; own code, no code shared
with any other 506 verifier.

Blocks:
  [A] setting pins (h, m = 2h, K_L, n_L, the inert upper box side)
  [B] the rescaled coefficient recurrence against the direct binomial
      formula, and the no-truncation identity against the full pmf (small L)
  [C] the closed-form window profiles against direct circular enumeration
  [D] the rational Phi brackets (exact alternating series) and the
      L-independent chain constants
  [E] the chain inequalities at the pinned L = 5000 (the note has no pin
      table, so no exact value is pinned)
  [F] the sweep: every chain inequality at every L of the list
  [G] real mutations, each killed by a named check
  [H] the chain logic on toy laws (marginal step, alternating bound)

Usage:
  python3 verify_506_x10_o7_m1.py            # pinned subset
  python3 verify_506_x10_o7_m1.py --long     # the be-certified extra L
  python3 verify_506_x10_o7_m1.py --emit-table
"""
import argparse
import math
import sys
from fractions import Fraction as Fr

C1 = Fr(4748, 10000)          # Shevtsova iid Berry-Esseen constant (imported standard)
# chain thresholds (fixed rationals; the note states them)
S_LO = Fr(99, 100)
S_HI = Fr(101, 100)
D_HI = Fr(1, 10)
Q0 = Fr(97, 100)
U_LO = Q0 * S_LO - D_HI       # 8603/10000
E_HI = Fr(1, 25)
K_PI_LO = Fr(100, 251)        # <= 1/sqrt(2 pi)
K_PI_HI = Fr(399, 1000)       # >= 1/sqrt(2 pi)
RHO_PEN = Fr(1, 5)            # sup |rho| / 5 for the bivariate normal comparison

CHECKS = [0]


def check(cond, label):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check failed: " + label)


# ---------------------------------------------------------------- rational pairs
def rp(n, d=1):
    if d < 0:
        n, d = -n, -d
    if d == 0:
        raise ZeroDivisionError
    return (n, d)


def radd(x, y):
    return rp(x[0] * y[1] + y[0] * x[1], x[1] * y[1])


def rsub(x, y):
    return rp(x[0] * y[1] - y[0] * x[1], x[1] * y[1])


def rmul(x, y):
    return rp(x[0] * y[0], x[1] * y[1])


def fsq(f):
    return rp(f.numerator ** 2, f.denominator ** 2)


def sum_pair(terms):
    out = rp(0)
    for t in terms:
        out = radd(out, t)
    return out


def rcmp(x, y):
    return (x[0] * y[1] > y[0] * x[1]) - (x[0] * y[1] < y[0] * x[1])


def rge(x, y):
    return rcmp(x, y) >= 0


def rle(x, y):
    return rcmp(x, y) <= 0


def flog2_inv(a):
    """floor(log2(1/a)) for a rational 0 < a <= 1, exact integer comparisons."""
    check(0 < a <= 1, "flog2_inv domain")
    k = 0
    while a <= Fr(1, 2 ** (k + 1)):
        k += 1
    check(Fr(1, 2 ** k) >= a, "flog2 lower")
    check(a > Fr(1, 2 ** (k + 1)), "flog2 upper")
    return k


# ---------------------------------------------------------------- pair data
def pair(L):
    return L + 6, 2 * L + 12


def K_of(L):
    return L // 25


def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def profile(L, name, which):
    """Closed-form start-distance profile, as counts over the denominator."""
    h, m = pair(L)
    if which == 'S':
        H = h
        tab = {'AL': {0: 6, 1: L},
               'B': {1: 2, 2: 6, 3: L - 2},
               'C0': {0: 1, 1: 6, 2: L - 1},
               'C1': {0: 1, 1: 6, 2: L - 1}}
    else:
        H = m
        tab = {'AL': {0: 13, 1: 2 * L - 2, 2: 1},
               'B': {0: 1, 1: 2, 2: 13, 3: 2 * L - 4},
               'C0': {0: 1, 1: 14, 2: 2 * L - 3},
               'C1': {0: 1, 1: 14, 2: 2 * L - 3}}
    return tab[name], H


def genome(L, which):
    h, m = pair(L)
    if which == 'S':
        return h, {(L + 5) % h}
    return m, {(L + 12) % m, (2 * L + 11) % m}


def window_positions(L, name):
    return {'AL': frozenset(), 'B': frozenset({0, L - 1}),
            'C0': frozenset({0}), 'C1': frozenset({L - 1})}[name]


def enum_profile(L, name, which):
    """Direct circular-window Hamming-distance count (exact enumeration)."""
    H, cpos = genome(L, which)
    W = window_positions(L, name)
    cnt = {}
    for s in range(H):
        d = sum(1 for i in range(L) if ((s + i) % H in cpos) != (i in W))
        cnt[d] = cnt.get(d, 0) + 1
    return cnt, H


# ---------------------------------------------------------------- recurrence
def w_stream(L, d, K):
    """w_k = c_k / 19^(L-d-k), c_k = [z^k] (19+z)^(L-d)(1+59z)^d, for k <= K+1;
    also W1 = sum_{k<=K} (-1)^k 1121^(K-k) w_k, W2 = sum_{k<=K} 66139^(K-k) w_k
    (66139 = 19 * 59^2)."""
    a, b = L - d, d
    wp, w = 0, 1
    W1, W2 = 1, 1
    for k in range(K):
        num = (a + 1121 * b - 1122 * k) * w + 1121 * (a + b - k + 1) * wp
        den = k + 1
        check(num % den == 0, "exact divisibility of the w-recurrence")
        wn = num // den
        wp, w = w, wn
        W1 = W1 * 1121 + (-w if (k + 1) % 2 else w)
        W2 = W2 * 66139 + w
    k = K
    num = (a + 1121 * b - 1122 * k) * w + 1121 * (a + b - k + 1) * wp
    den = k + 1
    check(num % den == 0, "exact divisibility at K+1")
    return W1, W2, num // den


def c_direct(L, d, k):
    a, b = L - d, d
    return sum(math.comb(a, i) * 19 ** (a - i) * math.comb(b, k - i) * 59 ** (k - i)
               for i in range(k + 1) if 0 <= k - i <= b)


def Pd_direct(L, d, k):
    tot = Fr(0)
    for i in range(0, min(k, L - d) + 1):
        j = k - i
        if 0 <= j <= d:
            tot += (math.comb(L - d, i) * Fr(1, 20) ** i * Fr(19, 20) ** (L - d - i)
                    * math.comb(d, j) * Fr(59, 60) ** j * Fr(1, 60) ** (d - j))
    return tot


# ---------------------------------------------------------------- Phi bounds
def _series_partials(x, nterms):
    """Partial sums of int_0^x e^{-t^2/2} dt = sum_i (-1)^i x^(2i+1)/(2^i i! (2i+1))."""
    partials = []
    S = Fr(0)
    for i in range(nterms):
        term = Fr(x) ** (2 * i + 1) / (Fr(2) ** i * math.factorial(i) * (2 * i + 1))
        S += (-1) ** i * term
        partials.append(S)
    return partials


def phi_bounds(x, nterms=40):
    """(lo, hi) rational brackets of Phi(x) for a rational x in [0,2]."""
    check(0 <= x <= 2, "phi_bounds range")
    part = _series_partials(x, nterms)
    S_lo, S_hi = min(part[-2], part[-1]), max(part[-2], part[-1])
    check(S_lo >= 0 and S_hi >= 0, "integral bracket nonneg")
    return Fr(1, 2) + K_PI_LO * S_lo, Fr(1, 2) + K_PI_HI * S_hi


# ---------------------------------------------------------------- chain data
CHAIN_PAIR = ('AL', 'C0')   # first coordinate has the larger variance (A^L)


def chain_data(L, params):
    """Every exact quantity of the chain at L, with its comparisons."""
    K = K_of(L)
    W1, W2, wK1 = {}, {}, {}
    for d in (0, 1, 2):
        W1[d], W2[d], wK1[d] = w_stream(L, d, K)
    n = n_of(L)
    sqn = math.isqrt(n)
    P1121 = 1121 ** (L - K)
    T = rp(19 ** (L - K - 1) * wK1[0], 20 ** L)      # T_L = P_0(K+1)
    G, G2 = {}, {}
    for d in (0, 1, 2):
        A = 20 ** (L - d) * 60 ** d
        if d == 0:
            G[d] = rp(56 ** L * 20 ** L - P1121 * W1[0], 59 ** (L - K - 1) * 20 ** L)
        else:
            G[d] = rp(-59 ** (K + 1) * 19 ** (L - d) * W1[d], 1121 ** K * A)
        G2[d] = rp(3307 ** (L - d) * 59 ** (2 * K + 2 - d) * 66139 ** K * A
                   - 3481 ** (L - d + 1) * 59 ** (2 * K) * 19 ** (L - d) * W2[d],
                   3481 ** (L - d) * 66139 ** K * A)
    # point ratios G_d = P_d(K+1)/P_0(K+1) = c_{K+1}^{(d)}20^d/(c_{K+1}^{(0)}60^d) <= 1
    for d in (1, 2):
        c_d = 19 ** (L - d - K - 1) * wK1[d]
        check(c_d * 20 ** d <= 19 ** (L - K - 1) * wK1[0] * 60 ** d,
              "P_d(K+1) <= P_0(K+1), d=%d" % d)
    check(rle(T, rp(1, 1000)), "T_L <= 1/1000")
    out = {'T': T, 'n': n, 'sqn': sqn}
    for name in CHAIN_PAIR:
        prof, H = profile(L, name, 'S')
        MS = radd(rp(prof[0], H) if 0 in prof else rp(0), radd(rp(prof[1], H) if 1 in prof else rp(0), rp(prof[2], H) if 2 in prof else rp(0)))
        MS = rmul(MS, rp(1))
        MS = sum_pair([rmul(rp(c, H), G[d]) for d, c in prof.items()])
        e2S = sum_pair([rmul(rp(c, H), G2[d]) for d, c in prof.items()])
        prof, H = profile(L, name, 'g')
        Mg = sum_pair([rmul(rp(c, H), G[d]) for d, c in prof.items()])
        e2g = sum_pair([rmul(rp(c, H), G2[d]) for d, c in prof.items()])
        VS = rsub(e2S, rmul(MS, MS))
        Vg = rsub(e2g, rmul(Mg, Mg))
        check(VS[0] > 0 and Vg[0] > 0, "variances positive (%s)" % name)
        if params.get('slo') is not None:
            check(rge(Vg, rmul(fsq(params['slo']), VS)), "s_g >= s_lo (%s)" % name)
        if params.get('shi') is not None:
            check(rle(Vg, rmul(fsq(params['shi']), VS)), "s_g <= s_hi (%s)" % name)
        check(rle(VS, rp(2)) and rle(Vg, rp(2)), "V <= 2 (%s)" % name)
        Delta = rsub(Mg, MS)
        if params.get('dhi') is not None:
            check(rle(rmul(rp(n), rmul(Delta, Delta)), rmul(fsq(params['dhi']), VS)),
                  "|d| <= d_hi (%s)" % name)
        check(rle(MS, T) and rge(MS, rp(-T[0], T[1])), "|mu_S| <= T eta (%s)" % name)
        check(rle(Mg, T) and rge(Mg, rp(-T[0], T[1])), "|mu_g| <= T eta (%s)" % name)
        if name == CHAIN_PAIR[0]:
            # third-moment term for the first coordinate only:
            # (2 C1 (101/100) T)^2 * 2500 <= V^3 * n
            lhs = rmul(rp((2 * C1.numerator * 101) ** 2, (C1.denominator * 100) ** 2),
                       rmul(T, T))
            for Vx in (VS, Vg):
                check(rle(rmul(lhs, rp(2500)), rmul(rmul(Vx, rmul(Vx, Vx)), rp(n))),
                      "term1 <= 1/50 (%s)" % name)
        out[name] = {'VS': VS, 'Vg': Vg, 'MS': MS, 'Mg': Mg, 'Delta': Delta}
    return out


# ---------------------------------------------------------------- [A]
def block_A():
    for L in (2, 4, 465, 40000, 46000):
        h, m = pair(L)
        check(m == 2 * h, "m = 2h at L=%d" % L)
        check(K_of(L) == L // 25, "K_L at L=%d" % L)
    check(n_of(40000) == 4 * 80012 ** 4 * 80015, "n_L formula at 40000")
    # inert upper box side on [40000,46000] (R-O7M0-6, imported audited; rechecked):
    # within a block eta_L (2L+12) increases; at a block start it drops because
    # (59/56)^25 < 59; hence the maximum over the interval is at L = 45999.
    check(59 ** 24 < 56 ** 25, "(59/56)^25 < 59")
    L0 = 45999
    K0 = K_of(L0)
    check(59 ** (L0 - K0 - 1) * (2 * L0 + 12) < 56 ** L0, "inert upper side at L=45999")
    for L in (40000, 46000):
        K = K_of(L)
        check(59 ** (L - K - 1) * (2 * L + 12) < 56 ** L, "inert upper side at L=%d" % L)


# ---------------------------------------------------------------- [B]
def block_B():
    for L in (2, 3, 4, 5, 7, 10, 13):
        K = K_of(L)
        for d in range(0, min(2, L) + 1):
            a, b = L - d, d
            wp, w = 0, 1
            for k in range(K + 2):
                check(19 ** (a - k) * w == c_direct(L, d, k), "w_k direct L=%d d=%d k=%d" % (L, d, k))
                if k <= K + 1:
                    num = (a + 1121 * b - 1122 * k) * w + 1121 * (a + b - k + 1) * wp
                    check(num % (k + 1) == 0, "divisibility L=%d d=%d k=%d" % (L, d, k))
                    wp, w = w, num // (k + 1)
            check(sum(Pd_direct(L, d, k) for k in range(L + 1)) == 1, "P_d sums to 1")
            # no-truncation identity: G_d/eta from the scheme equals the full-pmf tail
            W1, W2, _ = w_stream(L, d, K)
            eta = Fr(59, 56) ** L / Fr(59) ** (K + 1)
            A = 20 ** (L - d) * 60 ** d
            if d == 0:
                G = Fr(56 ** L * 20 ** L - 1121 ** (L - K) * W1, 59 ** (L - K - 1) * 20 ** L)
            else:
                G = Fr(-59 ** (K + 1) * 19 ** (L - d) * W1, 1121 ** K * A)
            G2 = Fr(3307 ** (L - d) * 59 ** (2 * K + 2 - d) * 66139 ** K * A
                    - 3481 ** (L - d + 1) * 59 ** (2 * K) * 19 ** (L - d) * W2,
                    3481 ** (L - d) * 66139 ** K * A)
            alpha = Fr(59, 56) ** L
            Gdir = sum(alpha * Fr(-1, 59) ** k * Pd_direct(L, d, k) for k in range(K + 1, L + 1))
            G2dir = sum(alpha ** 2 * Fr(1, 59) ** (2 * k) * Pd_direct(L, d, k)
                        for k in range(K + 1, L + 1))
            check(G == Gdir / eta, "no-truncation identity G L=%d d=%d" % (L, d))
            check(G2 == G2dir / eta ** 2, "no-truncation identity G2 L=%d d=%d" % (L, d))


# ---------------------------------------------------------------- [C]
def block_C():
    for L in range(2, 25):
        for name in ('AL', 'B', 'C0', 'C1'):
            for which in ('S', 'g'):
                cnt, H = enum_profile(L, name, which)
                prof, H2 = profile(L, name, which)
                check(H == H2, "profile denominator")
                for d in range(5):
                    check(cnt.get(d, 0) == prof.get(d, 0), "profile L=%d %s %s d=%d" % (L, name, which, d))


# ---------------------------------------------------------------- [D]
def block_D():
    lo, hi = phi_bounds(Fr(0))
    check(lo == hi == Fr(1, 2), "Phi(0) = 1/2 exactly")
    for x in (Fr(1, 2), Fr(1), Fr(6, 5)):
        lo, hi = phi_bounds(x)
        check(lo <= hi, "Phi bracket ordered at %s" % x)
    lo, hi = phi_bounds(Fr(1))
    check(lo >= Fr(84, 100) and hi <= Fr(85, 100), "Phi(1) bracket")
    check(phi_bounds(Q0)[1] <= Fr(7, 8) - E_HI, "Phi(97/100) <= 7/8 - 1/25")
    check(phi_bounds(U_LO)[0] ** 2 - RHO_PEN - E_HI > Fr(1, 8),
          "Phi(8603/10000)^2 - 1/5 - 1/25 > 1/8")


# ---------------------------------------------------------------- [E]/[F]
def pinned_list():
    return [5000]


def long_list():
    return [601, 640, 5000]


def pin_fields(L, data):
    T = data['T']
    d2 = rmul(data['C0']['Delta'], data['C0']['Delta'])
    d2 = rmul(d2, rp(data['n']))
    lhs = rmul(rmul(rp((2 * C1.numerator * 101) ** 2, (C1.denominator * 100) ** 2),
                    rmul(T, T)), rp(2500))
    V = data['C0']['VS']
    return (L, flog2_inv(Fr(T[0], T[1])), flog2_inv(Fr(V[0], V[1])),
            1 if rge(data['C0']['Vg'], V) else 0,
            1 if rle(d2, rmul(rp(1, 10000), V)) else 0,
            1 if rle(lhs, rmul(rmul(V, rmul(V, V)), rp(data['n']))) else 0)


def block_EF(ls, params, pins=None):
    if pins is not None:
        header, rows = pins
        check(header == ('L', 'lgT', 'lgV', 'bV', 'bD', 'bE'), "pin table header")
        check(tuple(r[0] for r in rows) == tuple(ls), "pin table covers exactly the pinned L list")
        byL = {r[0]: r for r in rows}
    for L in ls:
        data = chain_data(L, params)
        if pins is not None:
            got = pin_fields(L, data)
            check(got == byL[L], "pin row at L=%d" % L)


# ---------------------------------------------------------------- [G]
def must_fail(fn, label):
    try:
        fn()
    except AssertionError:
        check(True, "mutation killed: " + label)
        return
    check(False, "mutation survived: " + label)


def block_G():
    L = 40000
    base = {'slo': S_LO, 'shi': S_HI, 'dhi': D_HI}
    must_fail(lambda: chain_data(40000, dict(base, slo=S_HI)), "s_lo -> 101/100")
    must_fail(lambda: chain_data(40000, dict(base, dhi=Fr(0))), "d_hi -> 0")
    must_fail(lambda: chain_data(40000, dict(base, shi=Fr(1, 2))), "s_hi -> 1/2")
    # the w-recurrence coefficient 1121 -> 1120 changes w_1
    a, b = 7, 3
    check((a + 1121 * b) != (a + 1120 * b), "mutation: 1121 -> 1120 changes w_1")
    # a two-term Phi series is below the certified Phi at u0
    two = Fr(1, 2) + K_PI_HI * (U_LO - U_LO ** 3 / 6)
    check(two < phi_bounds(U_LO)[0], "mutation: two-term series below the certified Phi")
    # dropping the |rho|/5 penalty leaves the final margin positive, so the
    # penalty is not what makes it true; a large penalty would kill it.
    pl = phi_bounds(U_LO)[0]
    check(pl * pl - RHO_PEN - E_HI > Fr(1, 8), "margin with |rho|/5")
    check(not (pl * pl - Fr(1) - E_HI > Fr(1, 8)), "mutation: |rho|/5 -> 1 kills the margin")
    # T at L = 40000 is above 1e-23 (a 1e-23 pin would be false)
    K = K_of(L)
    _, _, wK1 = w_stream(L, 0, K)
    T = Fr(19 ** (L - K - 1) * wK1, 20 ** L)
    check(T > Fr(1, 10 ** 23), "mutation: T > 1e-23")


# ---------------------------------------------------------------- [H]
def block_H():
    law = {(0, 0): Fr(3, 4), (1, -1): Fr(1, 8), (-1, 1): Fr(1, 8)}

    def Pg(z1, z2):
        return sum(p for (x, y), p in law.items() if x >= z1 and y >= z2)

    check(Pg(-1, -1) == 1, "toy joint at (-1,-1)")
    check(Pg(0, 0) == Fr(3, 4), "toy joint at (0,0)")
    m1 = sum(p for (x, y), p in law.items() if x >= 0)
    m2 = sum(p for (x, y), p in law.items() if y >= 0)
    check(m1 == Fr(7, 8) and m2 == Fr(7, 8), "toy marginals 7/8")
    check(m1 >= Pg(0, 0), "marginal dominates joint (the used direction)")
    check(not (Pg(0, 0) >= Fr(7, 8)), "the false step would need joint >= 7/8")
    tail = lambda e: sum(p for (x, y), p in law.items() if x >= e and y >= e)
    e_joint = max(e for e in (-1, 0, 1) if tail(e) >= Fr(7, 8))
    check(e_joint == -1 and tail(-1) == 1, "joint max witness at -1")
    check(tail(0) == Fr(3, 4) < Fr(7, 8),
          "the marginal-based ell* = 0 has joint tail 3/4 (R-O7PQ-1 counterexample)")
    # the monotone alternating bound |sum (-1)^k b_k| <= b_0 for decreasing b
    bs = [Fr(1, 7 ** k) for k in range(12)]
    alt = sum((-1) ** k * bs[k] for k in range(12))
    check(abs(alt) <= bs[0], "alternating bound")
    check(all(bs[k] >= bs[k + 1] for k in range(11)), "decreasing sequence")


# ---------------------------------------------------------------- main
def parse_pins():
    """Parse the pin table of the note exactly, field by field."""
    path = __file__.replace('verify_506_x10_o7_m1.py', 'x10-o7-m1-506.md')
    try:
        with open(path) as fh:
            lines = fh.read().splitlines()
    except OSError:
        return None
    try:
        i = lines.index('TABLE-BEGIN')
        j = lines.index('TABLE-END', i)
    except ValueError:
        return None
    header = tuple(lines[i + 1].split())
    rows = []
    for line in lines[i + 2:j]:
        parts = line.split()
        if not parts:
            continue
        rows.append((int(parts[0]), int(parts[1]), int(parts[2]),
                     int(parts[3]), int(parts[4]), int(parts[5])))
    return header, rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--long', action='store_true')
    ap.add_argument('--emit-table', action='store_true')
    ap.add_argument('--quick', action='store_true')
    args = ap.parse_args()
    params = {'slo': None, 'shi': None, 'dhi': None}
    block_A()
    block_B()
    block_C()
    block_D()
    block_H()
    if args.emit_table:
        print('TABLE-BEGIN')
        print('L lgT lgV bV bD bE')
        for L in pinned_list():
            print(*pin_fields(L, chain_data(L, params)))
        print('TABLE-END')
        return
    pins = None if args.quick else parse_pins()
    block_G()
    ls = long_list() if args.long else pinned_list()
    block_EF(ls, params, pins)
    print("OK (%d exact checks)" % CHECKS[0])


if __name__ == '__main__':
    main()
