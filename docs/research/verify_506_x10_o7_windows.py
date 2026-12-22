#!/usr/bin/env python3
"""Exact verifier for x10-o7-windows-506.md (#506, milestone 2, leaf O7, E27).

The two-run pair S_L = A^{L+5}C (h = L+6), g_L = A^{L+12} C A^{L-2} C
(m = 2L+12 = 2h), channel K(a,a) = 19/20, K(a,b) = 1/60,
K_L = floor(L/25), eta_L = (59/56)^L 59^{-(K_L+1)}, B_L = 2L+12,
n_L = 4 B_L^4 (B_L+3).  F_w(Y) = (59/56)^L (-1/59)^{k(Y,w)} 1[k(Y,w) > K_L],
A(w) = (1/n) sum_i F_w(Y_i), the L-2 exchangeable middle windows
w_j = A^j C A^{L-1-j} (1 <= j <= L-2), M = min_j A(w_j) and
ell*_w = u_g(w,7/8) = max{ell : Pr_g[A(w) >= ell] >= 7/8}.

Blocks:
  [A] setting pins (lengths, n_L, eta pin, inert upper side, aggregates)
  [B] exhaustive read enumeration at L = 4..7: the per-read min identity and
      the exact aggregated moment engine against brute force
  [C] the coefficient recurrence against direct expansion (incl. r0 = 0)
  [D] single-window moments at a middle window, pinned against the audited
      orthant table at L = 20000
  [E] certified min-moment intervals at L = 465 and L = 20000 (both truths)
  [F] the Bernstein refutation of the min-over-L comparison
  [G] real semantic mutations, each killed by a named check

Arithmetic: integers and fractions.Fraction only; no randomness; no floating
point in any decision.  Every block count is asserted and every failed check
is fatal.  Default runtime is a few minutes; `--quick` skips L = 20000.
"""
import sys
from fractions import Fraction as Fr
from itertools import product, combinations
from collections import Counter
from math import comb, isqrt

# --------------------------------------------------------------------------
# harness
# --------------------------------------------------------------------------
BLOCK = ["?"]
COUNT = Counter()
BLOCK_COUNTS = {"A": 23, "B": 14, "C": 12, "D": 11, "E": 17, "F": 14, "G": 10}
BLOCK_COUNTS_QUICK = {"A": 13, "B": 14, "C": 12, "D": 4, "E": 8, "F": 7, "G": 10}
MUT = [False]


def check(cond, what):
    if not cond:
        raise SystemExit("FAIL [%s] %s" % (BLOCK[0], what))
    COUNT[BLOCK[0]] += 1


def checkeq(got, want, what):
    check(got == want, "%s (got %r, want %r)" % (what, got, want))


# --------------------------------------------------------------------------
# exact engine: three letter classes A, C, O (= G or T)
# --------------------------------------------------------------------------
LETTERS = "ACO"


def cls(c):
    return c if c in "AC" else "O"


def pletter(y, xl):
    """P(Y = y | clean letter xl), y in {A, C, O}."""
    if y == "O":
        return Fr(29, 30) if xl not in "AC" else Fr(1, 30)
    return Fr(19, 20) if y == xl else Fr(1, 60)


def start_aggregates(x, L):
    """(t0, t1, nA, nC, nO) -> multiplicity over the |x| starts.

    t0 = x[start], t1 = x[start+L-1], n_* counts in the interior 1..L-2."""
    h = len(x)
    letters = [cls(c) for c in x]
    cnt = Counter(letters[j % h] for j in range(1, L - 1))
    agg = {}
    for st in range(h):
        key = (letters[st], letters[(st + L - 1) % h],
               cnt.get("A", 0), cnt.get("C", 0), cnt.get("O", 0))
        agg[key] = agg.get(key, 0) + 1
        cnt[letters[(st + 1) % h]] -= 1
        cnt[letters[(st + L - 1) % h]] += 1
    return agg


def pos_factor(t, mask):
    """60 * sum over allowed y of P(y|t) z^{1[y != A]} = A z + B (integers)."""
    A = B = 0
    for y in LETTERS:
        if y in mask:
            continue
        f = pletter(y, t) * 60
        assert f.denominator == 1
        if y == "A":
            B += int(f)
        else:
            A += int(f)
    return A, B


def mul_linear(poly, A, B):
    """(poly) * (A z + B)."""
    out = [0] * (len(poly) + 1)
    for i, c in enumerate(poly):
        out[i] += c * B
        out[i + 1] += c * A
    return out


class CoeffStream:
    """Integer coefficients of prod_t (A_t z + B_t)^{p_t}, streamed, truncated.

    From R P' = P W with R = prod (A z + B) (one factor per entry) and
    W = sum_t p_t A_t prod_{t' != t} (A_{t'} z + B_{t'})."""

    def __init__(self, facs, Kmax):
        self.Kmax = Kmax
        self.facs = list(facs)
        # deduplicate by the linear factor: (A z + B) appears p times in total
        mult = {}
        for A, B, p in self.facs:
            mult[(A, B)] = mult.get((A, B), 0) + p
        types = sorted(mult)
        R = [1]
        for A, B in types:
            R = [R[0] * B] + [R[i] * A + R[i + 1] * B if i + 1 < len(R) else R[i] * A
                             for i in range(len(R))] if False else mul_linear(R, A, B)
        W = [0] * max(1, len(R) - 1)
        for A, B in types:
            term = [mult[(A, B)] * A]
            for A2, B2 in types:
                if (A2, B2) == (A, B):
                    continue
                term = mul_linear(term, A2, B2)
            for i, c in enumerate(term):
                W[i] += c
        self.R, self.W = R, W
        self.r0 = R[0]
        q0 = 1
        for A, B in types:
            q0 *= B ** mult[(A, B)]
        self.q0 = q0
        self.precomputed = None
        if self.r0 == 0:
            d0 = sum(p for A, B, p in self.facs if B == 0)
            if d0 > Kmax:
                self.precomputed = [0] * (Kmax + 1)
            else:
                q = [1]
                for A, B, p in self.facs:
                    nq = [0] * (min(Kmax, len(q) - 1 + p) + 1)
                    for i, qq in enumerate(q):
                        for j in range(p + 1):
                            if i + j > Kmax:
                                break
                            nq[i + j] += qq * comb(p, j) * A ** j * B ** (p - j)
                    q = nq + [0] * (Kmax + 1 - len(nq))
                self.precomputed = q[:Kmax + 1]

    def coefficients(self):
        if self.precomputed is not None:
            return self.precomputed
        q = [self.q0]
        R, W, r0 = self.R, self.W, self.r0
        for k in range(self.Kmax):
            num = 0
            for i, c in enumerate(W):
                if k - i >= 0:
                    num += c * q[k - i]
            for i in range(1, len(R)):
                if k + 1 - i >= 0:
                    num -= R[i] * (k + 1 - i) * q[k + 1 - i]
            den = r0 * (k + 1)
            if num % den:
                raise SystemExit("FAIL [C] inexact recurrence division at k=%d" % k)
            q.append(num // den)
        return q


def coefficient_sum(x, L, mask, Kmax):
    """k -> integer numerator over 60^L of sum over reads of 1[mask], k = 0..Kmax."""
    agg = start_aggregates(x, L)
    streams = []
    for (t0, t1, nA, nC, nO), mult in agg.items():
        facs = []
        for t in (t0, t1):
            b = Fr(19, 20) if t == "A" else Fr(1, 60)
            facs.append((int((1 - b) * 60), int(b * 60), 1))
        for t, nn in (("A", nA), ("C", nC), ("O", nO)):
            if nn:
                A, B = pos_factor(t, mask)
                facs.append((A, B, nn))
        streams.append((mult, CoeffStream(facs, Kmax).coefficients()))
    return [sum(mult * q[k] for mult, q in streams) for k in range(Kmax + 1)]


# --------------------------------------------------------------------------
# the min statistic
# --------------------------------------------------------------------------
def fval(k, K, eta):
    """f(k) = (59/56)^L (-1/59)^k for k > K, else 0, with eta = (59/56)^L 59^{-(K+1)}."""
    if k <= K:
        return Fr(0)
    return eta * (-1) ** k * Fr(59) ** (K + 1 - k)


def mval(k, D, K, eta):
    """min over attainable shifts d in D of f(k+d)."""
    return min(fval(k + d, K, eta) for d in D)


def delta_set(a, c, o):
    return (({1} if a else set()) | ({-1} if c else set())
            | ({0} if o else set()))


def mask_coeffs(a, c, o):
    """1[D exact] = sum over masks of coef * 1[interior letters avoid mask]."""
    present, absent = set(), set()
    for l, f in (("A", a), ("C", c), ("O", o)):
        (present if f else absent).add(l)
    out = {}
    pl = sorted(present)
    for bits in product((0, 1), repeat=len(pl)):
        m = set(absent)
        coef = 1
        for p, bt in zip(pl, bits):
            if bt:
                m.add(p)
                coef = -coef
        m = frozenset(m)
        out[m] = out.get(m, 0) + coef
    return out


COMBOS = [(a, c, o) for a in (0, 1) for c in (0, 1) for o in (0, 1) if a or c or o]
MASKS = [frozenset(m) for r in range(4) for m in combinations(LETTERS, r)]


def tail_sign_shift(k, D, K):
    """For k >= K+3: m(k,D) = s * eta * 59^{-e}, e = k-K-1+d. Returns (s, d)."""
    best = None
    for d in D:
        v = fval(k + d, K, Fr(1))
        if best is None or v < best[0]:
            best = (v, d)
    v, d = best
    s = 1 if v > 0 else -1
    e = k - K - 1 + d
    assert e >= 0 and v == s * Fr(1, 59) ** e
    return s, d


def exact_mean_k(x, L):
    """Exact E[k(Y,A^L)] over a uniform start and the read channel."""
    h = len(x)
    letters = [cls(c) for c in x]
    per = [Fr(1, 20) if t == "A" else Fr(59, 60) for t in letters]
    cur = sum(per[j % h] for j in range(L))
    tot = cur
    for st in range(1, h):
        cur += per[(st + L - 1) % h] - per[(st - 1) % h]
        tot += cur
    return tot / h


def exp_upper(v):
    """Rational upper bound of e^v for v <= 0: e^{-a} <= (1+a/N)^{-N}, N > 0."""
    a = -v
    if a <= 0:
        return Fr(1)
    N = 1
    while a > N:
        N *= 2
    return Fr(1, 1) / (1 + a / N) ** N


def chernoff_tail(mu, t, L):
    """Upper bound on Pr[k >= t+1] for a sum of independent indicators, mean mu.

    Multiplicative Chernoff (imported standard): for y = t/mu >= 1,
    Pr[k >= t] <= exp(-mu (y ln y - y + 1)) <= exp(-mu (y-1)^2/(y+1)),
    using ln y >= 2(y-1)/(y+1)."""
    y = max(Fr(t), mu) / mu
    return exp_upper(-mu * (y - 1) ** 2 / (y + 1))


def min_moments(x, L, K, eta, Kcut):
    """Certified (E1lo,E1hi,E2lo,E2hi,tail) for E[m], E[m^2].

    Exact integer sum for k <= Kcut; rigorous Chernoff tail beyond."""
    dset = {D: delta_set(*D) for D in COMBOS}
    bnd = {D: {k: mval(k, dset[D], K, eta) for k in (K, K + 1, K + 2)} for D in COMBOS}
    Emax = Kcut - K
    S1 = {D: 0 for D in COMBOS}
    S2 = {D: 0 for D in COMBOS}
    b1 = {D: Fr(0) for D in COMBOS}
    b2 = {D: Fr(0) for D in COMBOS}
    mcoef = {D: {mask: mask_coeffs(*D).get(mask, 0) for mask in MASKS} for D in COMBOS}
    for mask in MASKS:
        coeffs = coefficient_sum(x, L, mask, Kcut)
        for D in COMBOS:
            mc = mcoef[D][mask]
            if mc == 0:
                continue
            for k in (K, K + 1, K + 2):
                if coeffs[k]:
                    b1[D] += mc * bnd[D][k] * Fr(coeffs[k], 60 ** L)
                    b2[D] += mc * bnd[D][k] ** 2 * Fr(coeffs[k], 60 ** L)
        base1 = 1                  # 59^{Kcut-k}
        base2 = 1                  # 59^{2(Kcut-k)}
        for k in range(Kcut, K + 2, -1):
            ck = coeffs[k]
            if ck:
                U = ck * base1
                U2 = ck * base2
                for D in COMBOS:
                    mc = mcoef[D][mask]
                    if mc == 0:
                        continue
                    s, d = tail_sign_shift(k, dset[D], K)
                    S1[D] += mc * s * 59 ** (1 - d) * U
                    S2[D] += mc * 59 ** (2 * (1 - d)) * U2
            base1 *= 59
            base2 *= 59 * 59
        del coeffs
    E1 = sum(b1.values()) + eta / 60 ** L * sum(Fr(S1[D], 59 ** Emax) for D in COMBOS)
    E2 = sum(b2.values()) + eta * eta / 60 ** L * sum(Fr(S2[D], 59 ** (2 * Emax)) for D in COMBOS)
    h = len(x)
    E1 /= h
    E2 /= h
    mu = exact_mean_k(x, L)
    tail = chernoff_tail(mu, Kcut, L)
    return E1 - eta * tail, E1 + eta * tail, E2 - eta * eta * tail, E2 + eta * eta * tail, tail


def min_moments_small(x, L, K, eta, drop_O=False, flip=False, fmut=None,
                      single_pos=False):
    """Full-k exact E[m], E[m^2] for the exhaustive small-L checks."""
    h = len(x)
    dset = {}
    for D in COMBOS:
        s = delta_set(*D)
        if drop_O:
            s = s - {0}
        if not s:
            s = {1}
        if single_pos:
            s = {min(s)}
        dset[D] = s
    ffun = fmut if fmut is not None else fval
    seqs = {mask: coefficient_sum(x, L, mask, L) for mask in MASKS}
    E1 = Fr(0)
    E2 = Fr(0)
    for D in COMBOS:
        mc = mask_coeffs(*D)
        for k in range(L + 1):
            pk = sum(coef * seqs[mask][k] for mask, coef in mc.items() if coef)
            if pk == 0:
                continue
            mv = min(ffun(k + d, K, eta) for d in dset[D])
            if flip:
                mv = -mv
            E1 += mv * Fr(pk, 60 ** L)
            E2 += mv * mv * Fr(pk, 60 ** L)
    return E1 / h, E2 / h


# --------------------------------------------------------------------------
# single-window moments (the middle window w_1 = A C A^{L-2})
# --------------------------------------------------------------------------
def window_moments(x, L, Kcut, special_as_A=False):
    """Exact (E[F_w], E[F_w^2]) at w = A C A^{L-2}."""
    h = len(x)
    letters = [cls(c) for c in x]
    j = 1
    cnt = Counter(letters[i % h] for i in range(L))
    agg = {}
    for st in range(h):
        key = (letters[st], letters[(st + L - 1) % h], letters[(st + j) % h],
               cnt.get("A", 0), cnt.get("C", 0), cnt.get("O", 0))
        agg[key] = agg.get(key, 0) + 1
        cnt[letters[(st + L) % h]] += 1
        cnt[letters[st]] -= 1
    K = L // 25
    assert Kcut > K, "cutoff must exceed K_L for a nontrivial truncation"
    eta = Fr(59, 56) ** L * Fr(1, 59) ** (K + 1)
    E = Fr(0)
    E2 = Fr(0)
    for (t0, t1, tsep, nA, nC, nO), mult in agg.items():
        facs = []
        for t in (t0, t1):
            b = Fr(19, 20) if t == "A" else Fr(1, 60)
            facs.append((int((1 - b) * 60), int(b * 60), 1))
        rest = {"A": nA, "C": nC, "O": nO}
        rest[t0] -= 1
        rest[t1] -= 1
        rest[tsep] -= 1
        for t, nn in rest.items():
            if nn:
                b = Fr(19, 20) if t == "A" else Fr(1, 60)
                facs.append((int((1 - b) * 60), int(b * 60), nn))
        bb = Fr(19, 20) if (tsep == "C" and not special_as_A) else Fr(1, 60)
        facs.append((int((1 - bb) * 60), int(bb * 60), 1))
        q = CoeffStream(facs, Kcut).coefficients()
        # accumulate integers: f(k)/eta = s 59^{-e}, e = k-K-1, cleared by 59^{Kcut-K+1}
        base = 59
        T1 = T2 = 0
        for k in range(Kcut, -1, -1):
            if q[k]:
                s = 1 if fval(k, K, Fr(1)) > 0 else -1
                if k > K:
                    T1 += s * q[k] * base
                    T2 += q[k] * base * base
            base *= 59
        E += mult * eta * Fr(T1, 59 ** (Kcut - K) * 60 ** L * h)
        E2 += mult * eta * eta * Fr(T2, 59 ** (2 * (Kcut - K)) * 60 ** L * h)
    return E, E2


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------
def erf_term_bracket(a, kmax):
    """(lo,hi) for int_0^a e^{-t^2/2} dt (a >= 0) by the alternating series."""
    def term(k):
        return Fr(a) ** (2 * k + 1) / (Fr(2) ** k * fact(k) * (2 * k + 1))
    s = Fr(0)
    lo = hi = None
    for k in range(kmax):
        t = term(k)
        s = s + (-t if k % 2 else t)
        if k % 2:
            lo = s
        else:
            hi = s
    return lo, hi


def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


def inv_sqrt_2pi_bracket():
    """(lo,hi) for 1/sqrt(2 pi) from pi in (333/106, 355/113)."""
    lo = sqrt_bracket(Fr(113, 710))[0]
    hi = sqrt_bracket(Fr(106, 666))[1]
    return lo, hi


def phi_bracket(a):
    """(lo,hi) for Phi(a) = P(N(0,1) <= a), a >= 0, via the alternating erf series."""
    ilo, ihi = inv_sqrt_2pi_bracket()
    elo, ehi = erf_term_bracket(a, 24)
    return Fr(1, 2) + ilo * elo, Fr(1, 2) + ihi * ehi


def sqrt_bracket(V):
    """Rational (lo,hi) with lo <= sqrt(V) <= hi, V >= 0."""
    p, q = V.numerator, V.denominator
    r = isqrt(p * q)
    return Fr(r, q), Fr(r + 1, q)


def eta_of(L):
    K = L // 25
    return Fr(59, 56) ** L * Fr(1, 59) ** (K + 1)


def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def dec(s):
    return Fr(s)


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def main():
    quick = "--quick" in sys.argv
    show = "--show" in sys.argv
    LENS = (465,) if quick else (465, 20000)
    S = {L: "A" * (L + 5) + "C" for L in (465, 20000)}
    g = {L: "A" * (L + 12) + "C" + "A" * (L - 2) + "C" for L in (465, 20000)}

    # ================================================================== [A]
    BLOCK[0] = "A"
    for L in LENS:
        h, m = L + 6, 2 * L + 12
        checkeq(len(S[L]), h, "|S| = L+6")
        checkeq(len(g[L]), m, "|g| = 2L+12 = 2h")
        checkeq(m, 2 * h, "m = 2h")
        checkeq(n_of(L), 4 * (2 * L + 12) ** 4 * (2 * L + 15), "n_L")
        aggS = start_aggregates(S[L], L)
        aggg = start_aggregates(g[L], L)
        checkeq(sum(aggS.values()), h, "S aggregates cover h starts")
        checkeq(sum(aggg.values()), m, "g aggregates cover m starts")
        checkeq(len(aggS), 4, "S distinct aggregates")
        checkeq(len(aggg), 5, "g distinct aggregates")
        check(eta_of(L) < Fr(1, 2 * L + 12), "eta_L < 1/B_L (inert upper side)")
        check(eta_of(L) > 0, "eta positive")
    lo = Fr(671786, 10 ** 5) * Fr(10) ** (-966)
    hi = Fr(671787, 10 ** 5) * Fr(10) ** (-966)
    check(lo <= eta_of(20000) <= hi, "eta pin at 20000")
    checkeq(n_of(20000), 410245525631200707804160, "n_L pin at 20000")
    check(not (lo <= eta_of(19999) <= hi), "eta at 19999 outside the 20000 pin")
    if show:
        print("A done")

    # ================================================================== [B]
    BLOCK[0] = "B"
    for L in (4, 5, 6, 7):
        x = "A" * (L + 5) + "C"
        K = L // 25
        eta = eta_of(L)
        E1, E2 = min_moments_small(x, L, K, eta)
        h = len(x)
        b1 = Fr(0)
        b2 = Fr(0)
        for Y in product("ACGT", repeat=L):
            p = Fr(0)
            for st in range(h):
                pr = Fr(1)
                for i in range(L):
                    pr *= Fr(19, 20) if Y[i] == x[(st + i) % h] else Fr(1, 60)
                p += pr
            p /= h
            k = sum(1 for i in range(L) if Y[i] != "A")
            a = any(cls(Y[i]) == "A" for i in range(1, L - 1))
            c = any(cls(Y[i]) == "C" for i in range(1, L - 1))
            o = any(cls(Y[i]) == "O" for i in range(1, L - 1))
            D = delta_set(a, c, o)
            mv = min(fval(k + d, K, eta) for d in D) if D else Fr(0)
            b1 += p * mv
            b2 += p * mv * mv
        checkeq(E1, b1, "L=%d exhaustive E[m] (S)" % L)
        checkeq(E2, b2, "L=%d exhaustive E[m^2] (S)" % L)
        if L <= 6:
            gg = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
            E1g, E2g = min_moments_small(gg, L, K, eta)
            hg = len(gg)
            b1g = Fr(0)
            b2g = Fr(0)
            for Y in product("ACGT", repeat=L):
                p = Fr(0)
                for st in range(hg):
                    pr = Fr(1)
                    for i in range(L):
                        pr *= Fr(19, 20) if Y[i] == gg[(st + i) % hg] else Fr(1, 60)
                    p += pr
                p /= hg
                k = sum(1 for i in range(L) if Y[i] != "A")
                Ds = delta_set(any(cls(Y[i]) == "A" for i in range(1, L - 1)),
                               any(cls(Y[i]) == "C" for i in range(1, L - 1)),
                               any(cls(Y[i]) == "O" for i in range(1, L - 1)))
                mv = min(fval(k + d, K, eta) for d in Ds) if Ds else Fr(0)
                b1g += p * mv
                b2g += p * mv * mv
            checkeq(E1g, b1g, "L=%d exhaustive E[m] (g)" % L)
            checkeq(E2g, b2g, "L=%d exhaustive E[m^2] (g)" % L)

    # ================================================================== [C]
    BLOCK[0] = "C"
    intfacs = [(7, 36, 3), (40, 45, 4), (3, 2, 2)]
    q = CoeffStream(intfacs, 12).coefficients()
    ref = [1]
    for A, B, p in intfacs:
        for _ in range(p):
            new = [0] * (len(ref) + 1)
            for i, c in enumerate(ref):
                new[i] += c * B
                new[i + 1] += c * A
            ref = new
    for k in range(min(13, len(ref))):
        checkeq(q[k], ref[k], "recurrence = direct at k=%d" % k)
    zero_facs = [(1, 57, 1), (1, 57, 1), (0, 2, 3)]
    qz = CoeffStream(zero_facs, 4).coefficients()
    refz = [1]
    for A, B, p in zero_facs:
        for _ in range(p):
            new = [0] * (len(refz) + 1)
            for i, c in enumerate(refz):
                new[i] += c * B
                new[i + 1] += c * A
            refz = new
    checkeq(qz[0], refz[0], "r0=0 constant term")
    checkeq(qz[3], refz[3], "r0=0 coefficient 3")

    # ================================================================== [D]
    BLOCK[0] = "D"
    WIN = {}
    for L in LENS:
        E, E2 = window_moments(S[L], L, 200 if L == 465 else 2000)
        Eg, E2g = window_moments(g[L], L, 200 if L == 465 else 2000)
        WIN[L] = (E, E2, Eg, E2g)
        check(E < 0, "middle mean negative S L=%d" % L)
        check(Eg < 0, "middle mean negative g L=%d" % L)
        check(E2 - E * E > 0, "middle variance positive S L=%d" % L)
        check(E2g - Eg * Eg > 0, "middle variance positive g L=%d" % L)
        if L == 20000:
            eta = eta_of(L)
            check(Fr(-1879520, 10 ** 6) * Fr(10) ** (-12) <= E / eta <=
                  Fr(-1879510, 10 ** 6) * Fr(10) ** (-12), "mu middle S pin (audited orthant table)")
            check(Fr(-1879520, 10 ** 6) * Fr(10) ** (-12) <= Eg / eta <=
                  Fr(-1879510, 10 ** 6) * Fr(10) ** (-12), "mu middle g pin")
            loS, hiS = sqrt_bracket(E2 - E * E)
            check(Fr(1385802, 10 ** 6) * Fr(10) ** (-6) <= loS / eta and
                  hiS / eta <= Fr(1385803, 10 ** 6) * Fr(10) ** (-6), "sd middle S pin")
    if show:
        Lz = LENS[-1]
        print("D: L=%d mu_S/eta=%.6e sd_S/eta=%.6e" % (Lz, float(WIN[Lz][0] / eta_of(Lz)),
              float(sqrt_bracket(WIN[Lz][1] - WIN[Lz][0] ** 2)[0] / eta_of(Lz))))

    # ================================================================== [E]
    BLOCK[0] = "E"
    DATA = {}
    for L in LENS:
        K = L // 25
        eta = eta_of(L)
        Kcut = 200 if L == 465 else 2000
        for nm, x in (("S", S[L]), ("g", g[L])):
            E1lo, E1hi, E2lo, E2hi, tail = min_moments(x, L, K, eta, Kcut)
            check(tail < Fr(1, 10 ** 20), "Chernoff tail tiny L=%d %s" % (L, nm))
            check(E1hi < 0, "mean upper bracket negative L=%d %s" % (L, nm))
            check(E2lo > 0, "second moment positive L=%d %s" % (L, nm))
            DATA[(L, nm)] = dict(E1lo=E1lo, E1hi=E1hi, E2lo=E2lo, E2hi=E2hi)
            if L == 465:
                if nm == "S":
                    check(Fr(-1486836, 10 ** 7) <= E1hi / eta <= Fr(-1486834, 10 ** 7),
                          "E[m]/eta pin 465 S")
                else:
                    check(Fr(-1486834, 10 ** 7) <= E1hi / eta <= Fr(-1486832, 10 ** 7),
                          "E[m]/eta pin 465 g")
            elif nm == "S":
                check(Fr(-7296379, 10 ** 6) * Fr(10) ** (-12) <= E1hi / eta <=
                      Fr(-7296377, 10 ** 6) * Fr(10) ** (-12), "E[m]/eta pin 20000 S")
            else:
                check(Fr(-7296388, 10 ** 6) * Fr(10) ** (-12) <= E1hi / eta <=
                      Fr(-7296386, 10 ** 6) * Fr(10) ** (-12), "E[m]/eta pin 20000 g")
            if L == 20000 and nm == "S":
                check(Fr(7293914, 10 ** 6) * Fr(10) ** (-12) <= E2lo / eta ** 2 <=
                      Fr(7293916, 10 ** 6) * Fr(10) ** (-12), "E[m^2]/eta^2 pin 20000 S")
            if show:
                print("E: L=%d %s E[m]/eta [%.6e, %.6e] E[m^2]/eta^2 [%.6e, %.6e]"
                      % (L, nm, float(E1lo / eta), float(E1hi / eta),
                         float(E2lo / eta ** 2), float(E2hi / eta ** 2)))

    # ================================================================== [F]
    BLOCK[0] = "F"
    EXP = {}
    for L in LENS:
        eta = eta_of(L)
        n = n_of(L)
        isq = isqrt(n)
        Eg, E2g = WIN[L][2], WIN[L][3]
        sd_lo, sd_hi = sqrt_bracket(E2g - Eg * Eg)
        t_lo = Eg - Fr(6, 5) * sd_hi / isq
        mu_hi = DATA[(L, "S")]["E1hi"]
        var_hi = DATA[(L, "S")]["E2hi"]
        gap_lo = t_lo - mu_hi
        check(gap_lo > 0, "Bernstein gap positive L=%d" % L)
        # Theorem QT at z = 6/5: Phi_lower(6/5) - eps_g >= 7/8  =>  t <= ell*
        eps_g = 2 * eta / (sd_lo * isq)
        check(phi_bracket(Fr(6, 5))[0] - eps_g >= Fr(7, 8), "QT hypothesis at z=6/5 L=%d" % L)
        # reverse BE: Phi_upper(z_U) + eps_g < 7/8  =>  U >= ell*
        zU = Fr(11, 10) * Fr(isq + 1, isq)
        check(phi_bracket(zU)[1] + eps_g < Fr(7, 8), "reverse BE at z_U L=%d" % L)
        check(phi_bracket(Fr(0))[0] <= Fr(1, 2) <= phi_bracket(Fr(0))[1], "Phi(0) = 1/2 L=%d" % L)
        num = n * gap_lo * gap_lo
        den = 2 * var_hi + 2 * (2 * eta) * gap_lo / 3
        check(num > 10 ** 6 * den, "Bernstein exponent > 10^6 L=%d" % L)
        check(num > 3 * den, "exp(-exponent) < 1/8 L=%d" % L)
        EXP[L] = num / den
        if L == 465:
            check(EXP[L] > Fr(8) * 10 ** 13, "exponent >= 8e13 at 465")
        else:
            check(EXP[L] > Fr(5) * 10 ** 11, "exponent >= 5e11 at 20000")
        if show:
            print("F: L=%d gap/eta %.6e exponent lower %.6e" %
                  (L, float(gap_lo / eta), float(num / den)))

    # ================================================================== [G]
    BLOCK[0] = "G"
    x4, K4, eta4 = "A" * 9 + "C", 0, eta_of(4)
    E1a, _ = min_moments_small(x4, 4, K4, eta4)
    E1b, _ = min_moments_small(x4, 4, K4, eta4, drop_O=True)
    check(E1a != E1b, "m1 dropping O from the delta set changes E[m]")
    E1c, _ = min_moments_small(x4, 4, K4, eta4, flip=True)
    check(E1c != E1a, "m2 sign flip of f changes E[m]")
    eta_alt = Fr(59, 56) ** 20000 * Fr(1, 59) ** 800
    check(not (Fr(671786, 10 ** 5) * Fr(10) ** (-966) <= eta_alt <=
               Fr(671787, 10 ** 5) * Fr(10) ** (-966)), "m3 eta with exponent K outside pin")
    L = LENS[-1]
    n = n_of(L)
    eta = eta_of(L)
    Eg, E2g = WIN[L][2], WIN[L][3]
    sd_lo, sd_hi = sqrt_bracket(E2g - Eg * Eg)
    gap = Eg - Fr(6, 5) * sd_hi / isqrt(n) - DATA[(L, "S")]["E1hi"]
    check(n * gap * gap > 10 ** 6 * (DATA[(L, "S")]["E2hi"] + 2 * eta * gap / 3),
          "m4 exponent survives without the factor 2 (a recorded weakening)")
    mu_single = WIN[L][0]
    gap_alt = Eg - Fr(6, 5) * sd_hi / isqrt(n) - mu_single
    check(not (gap_alt > 0), "m5 a single middle window (not the min) kills the gap")
    def fval_noparity(k, K, eta):
        return Fr(0) if k <= K else eta * Fr(59) ** (K + 1 - k)
    E1np, _ = min_moments_small(x4, 4, K4, eta4, fmut=fval_noparity)
    check(E1np != E1a, "m7 f without the parity sign changes E[m]")
    E1sp, _ = min_moments_small(x4, 4, K4, eta4, single_pos=True)
    check(E1sp != E1a, "m8 delta set from one position only changes E[m]")
    Ew, _ = window_moments(x4, 4, 4)
    Ewbad, _ = window_moments(x4, 4, 4, special_as_A=True)
    check(Ew != Ewbad, "m9 middle window with the C position read as A changes E[F]")
    mu = exact_mean_k(S[L], L)
    check(chernoff_tail(mu, 2000 - 200, L) < Fr(1, 10 ** 20), "m6 tail at 1800 still tiny")
    check(chernoff_tail(mu, 60, L) > Fr(1, 10 ** 20), "m6 tail at 60 not certified (cutoff needed)")

    # ================================================================== report
    BLOCK[0] = "?"
    if "--counts" in sys.argv:
        print(dict(COUNT))
    pinned = BLOCK_COUNTS_QUICK if quick else BLOCK_COUNTS
    for b in sorted(pinned):
        if COUNT[b] != pinned[b]:
            raise SystemExit("FAIL block %s count %d != pinned %d" % (b, COUNT[b], pinned[b]))
    if set(COUNT) - set(pinned):
        raise SystemExit("FAIL unexpected blocks %r" % (set(COUNT) - set(pinned),))
    print("OK (%d exact checks)" % sum(COUNT.values()))


if __name__ == "__main__":
    main()
