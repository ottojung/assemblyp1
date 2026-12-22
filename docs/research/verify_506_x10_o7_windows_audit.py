#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-windows-506.md (#506, milestone 2, leaf O7, E27).

Written from scratch for the audit `o7windowsaudit-20261222`; it shares no code
with verify_506_x10_o7_windows.py or with any other 506 verifier.  Standard
library only; integers and fractions.Fraction only; no randomness; no floating
point in any decision.

It recomputes the note's exact quantities by a different method: instead of
truncating the coefficient sequence of the per-start generating polynomial, it
splits every moment at k = K_L + 3, sums the geometric tail in closed form from
the polynomial evaluated at z = +-1/59 (first moment) and z = +-1/59^2 (second
moment), and needs only the coefficients of degree <= K_L + 2.  The method is
validated against exhaustive read enumeration and against full-degree
coefficient sums at small L.

Blocks:
  [A] setting pins (lengths, n_L, eta bracket, inert upper side, window multiset)
  [B] exhaustive read enumeration at L = 4..6 for both truths: the direct
      middle-window minimum equals the delta-set reduction, and the exact
      engine reproduces E[m], E[m^2]
  [C] the engine's own identities: coefficient recurrence against direct
      expansion, tail formula against full-degree sums for every mask and every
      delta set
  [D] exact single-window moments at w_1 for both truths and both lengths,
      with the orthant-table pins
  [E] exchangeability of the middle windows (exact means for every j; the
      read-law symmetry that proves it, checked exactly)
  [F] exact min moments E[m], E[m^2] at L = 465 and L = 20000 for both truths
  [G] the Bernstein arithmetic and the refutation of the containment
      {M >= t} subset {avg m >= t} used by Theorem W3
  [H] mutations of the packet verifier, with the outcome of each pinned

Every block count is asserted, every failed check is fatal.
"""

import os
import subprocess
import sys
import tempfile
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from itertools import combinations, product
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "verify_506_x10_o7_windows.py")
QUICK = "--quick" in sys.argv
SHOW = "--show" in sys.argv
LONG = "--long" in sys.argv

BLOCK = ["?"]
COUNT = Counter()
BLOCK_COUNTS = {"A": 27, "B": 24, "C": 144, "D": 12, "E": 40, "F": 24, "G": 12, "H": 18}
BLOCK_COUNTS_QUICK = {"A": 15, "B": 24, "C": 144, "D": 4, "E": 40, "F": 12, "G": 7, "H": 18}

LETTERS = "ACO"
COMBOS = [(a, c, o) for a in (0, 1) for c in (0, 1) for o in (0, 1) if a or c or o]
MASKS = [frozenset(m) for r in range(4) for m in combinations(LETTERS, r)]


def check(cond, what):
    if not cond:
        raise SystemExit("FAIL [%s] %s" % (BLOCK[0], what))
    COUNT[BLOCK[0]] += 1


def checkeq(got, want, what):
    check(got == want, "%s (got %r, want %r)" % (what, got, want))


def dec(value, digits=12):
    """Decimal display of a Fraction (never used in a decision)."""
    with localcontext() as ctx:
        ctx.prec = digits
        ctx.Emax = 10 ** 7
        ctx.Emin = -10 ** 7
        return Decimal(value.numerator) / Decimal(value.denominator)


def rounds_to(value, shown, ulp):
    """True iff value rounds to the displayed rational at the displayed ulp."""
    return abs(value - shown) <= ulp / 2


# ---------------------------------------------------------------------------
# the read channel and the exact per-start polynomial
# ---------------------------------------------------------------------------
def pchan(y, t):
    """P(Y = y | clean letter t), y in {A,C,O}, t in {A,C}."""
    if y == "O":
        return Fr(1, 30)
    return Fr(19, 20) if y == t else Fr(1, 60)


def poly_prefix(facs, Kmax):
    """Coefficients up to Kmax of prod (A z + B)^p, facs entries (A,B,p).

    Uses the exact first-order recurrence for the logarithmic derivative of
    the product; every division is asserted exact.  Factors that are pure
    constants or pure powers of z are split off first.
    """
    mult = {}
    for A, B, p in facs:
        mult[(A, B)] = mult.get((A, B), 0) + p
    shift = 0
    const = 1
    core = {}
    for (A, B), p in mult.items():
        if A == 0:
            const *= B ** p
        elif B == 0:
            shift += p
            const *= A ** p
        else:
            core[(A, B)] = p
    if not core:
        q = [0] * (Kmax + 1)
        if shift <= Kmax:
            q[shift] = const
        return q
    types = sorted(core)
    R = [1]
    for A, B in types:
        out = [0] * (len(R) + 1)
        for i, c in enumerate(R):
            out[i] += c * B
            out[i + 1] += c * A
        R = out
    W = [0] * max(1, len(R) - 1)
    for A, B in types:
        term = [core[(A, B)] * A]
        for A2, B2 in types:
            if (A2, B2) == (A, B):
                continue
            out = [0] * (len(term) + 1)
            for i, c in enumerate(term):
                out[i] += c * B2
                out[i + 1] += c * A2
            term = out
        for i, c in enumerate(term):
            W[i] += c
    r0 = R[0]
    q = [1]
    for (A, B), p in core.items():
        q[0] *= B ** p
    for k in range(Kmax):
        num = 0
        for i, c in enumerate(W):
            if k - i >= 0:
                num += c * q[k - i]
        for i in range(1, len(R)):
            if k + 1 - i >= 0:
                num -= R[i] * (k + 1 - i) * q[k + 1 - i]
        den = r0 * (k + 1)
        assert num % den == 0
        q.append(num // den)
    if shift:
        q = [0] * shift + q
    return [const * c for c in q][: Kmax + 1]


def poly_eval(facs, u):
    """Exact prod (A u + B)^p."""
    v = Fr(1)
    for A, B, p in facs:
        v *= (Fr(A) * u + Fr(B)) ** p
    return v


def window_start_keys(x, w):
    """Aggregate the |x| starts of the circular truth x by exact type counts.

    key = (first truth letter, last truth letter, interior counts of
    (truth letter, window letter) pairs).  Interior = positions 1..L-2.
    The truth x is circular and contains only A and C, so the counts follow
    from the positions of the C letters, in O(1) per start.
    """
    h = len(x)
    L = len(w)
    cpos = [i for i in range(h) if x[i] == "C"]
    wc = [i for i in range(L) if w[i] == "C"]
    agg = {}
    for st in range(h):
        cs = set(r for r in ((c - st) % h for c in cpos) if 1 <= r <= L - 2)
        ws = set(r for r in wc if 1 <= r <= L - 2)
        nCC = len(cs & ws)
        nCA = len(cs - ws)
        nAC = len(ws - cs)
        nAA = (L - 2) - len(cs) - nAC
        key = (x[st % h], x[(st + L - 1) % h], nAA, nAC, nCA, nCC)
        agg[key] = agg.get(key, 0) + 1
    return agg


def factors_for(key, mask, w):
    """Integer factors (A, B, p) of (A z + B) for one start key."""
    t0, t1 = key[0], key[1]
    interior = key[2:]
    facs = []
    for (t, v), p in zip((("A", "A"), ("A", "C"), ("C", "A"), ("C", "C")), interior):
        if not p:
            continue
        allowed = [y for y in LETTERS if y not in mask]
        A = B = 0
        for y in allowed:
            f = pchan(y, t) * 60
            assert f.denominator == 1
            if y == v:
                B += int(f)
            else:
                A += int(f)
        facs.append((A, B, p))
    for t, v in ((t0, w[0]), (t1, w[-1])):
        A = B = 0
        for y in LETTERS:
            f = pchan(y, t) * 60
            assert f.denominator == 1
            if y == v:
                B += int(f)
            else:
                A += int(f)
        facs.append((A, B, 1))
    return facs


# ---------------------------------------------------------------------------
# exact moment engine
# ---------------------------------------------------------------------------
def fscaled(k, K, upow=1):
    """(F_w/eta)^upow at k mismatches, upow in {1,2} (exact, no eta)."""
    if k <= K:
        return Fr(0)
    if upow == 1:
        return Fr(-1) ** k * Fr(59) ** (K + 1 - k)
    return Fr(59) ** (2 * (K + 1 - k))


def m_scaled(k, D, K, upow=1):
    return min(fscaled(k + d, K, upow) for d in D)


def parity_choice(D):
    """For each parity p of k: (sign, d) with m_scaled = sign * 59^(K+1-k-d)."""
    out = {}
    for p in (0, 1):
        neg = [d for d in D if d % 2 != p]
        if neg:
            out[p] = (-1, min(neg))
        else:
            out[p] = (1, max(D))
    return out


def tail_sum(pref, Zp, Zm, K, D, upow):
    """sum_{k>=K+3} pref[k] * m_scaled(k,D)^upow from two polynomial values."""
    u = Fr(1, 59) ** upow
    pre_p = sum(Fr(pref[k]) * u ** k for k in range(K + 3))
    pre_m = sum(Fr(pref[k]) * (-u) ** k for k in range(K + 3))
    Tp = Zp - pre_p
    Tm = Zm - pre_m
    sd = parity_choice(D)
    tot = Fr(0)
    for p in (0, 1):
        U = (Tp + (-1) ** p * Tm) / 2
        s, d = sd[p]
        if upow == 1:
            tot += s * Fr(59) ** (K + 1 - d) * U
        else:
            tot += Fr(59) ** (2 * (K + 1 - d)) * U
    return tot


def eta_of(L):
    K = L // 25
    return Fr(59, 56) ** L * Fr(1, 59) ** (K + 1)


def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def pair_truths(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def middle_windows(L):
    return ["A" * j + "C" + "A" * (L - 1 - j) for j in range(1, L - 1)]


def delta_set(a, c, o):
    return (({1} if a else set()) | ({-1} if c else set()) | ({0} if o else set()))


def mask_coeffs(a, c, o):
    present, absent = set(), set()
    for letter, flag in (("A", a), ("C", c), ("O", o)):
        (present if flag else absent).add(letter)
    out = {}
    pl = sorted(present)
    for bits in product((0, 1), repeat=len(pl)):
        m = set(absent)
        coef = 1
        for letter, bit in zip(pl, bits):
            if bit:
                m.add(letter)
                coef = -coef
        out[frozenset(m)] = out.get(frozenset(m), 0) + coef
    return out


def start_keys_prefix(x, w, mask, Kmax):
    """(prefix coefficients, P(+u1), P(-u1), P(+u2), P(-u2)) summed over starts."""
    agg = window_start_keys(x, w)
    pref = [0] * (Kmax + 1)
    Zp1 = Zm1 = Zp2 = Zm2 = Fr(0)
    for key, mult in agg.items():
        facs = factors_for(key, mask, w)
        q = poly_prefix(facs, Kmax)
        for k in range(Kmax + 1):
            pref[k] += mult * q[k]
        Zp1 += mult * poly_eval(facs, Fr(1, 59))
        Zm1 += mult * poly_eval(facs, Fr(-1, 59))
        Zp2 += mult * poly_eval(facs, Fr(1, 59 ** 2))
        Zm2 += mult * poly_eval(facs, Fr(-1, 59 ** 2))
    return pref, Zp1, Zm1, Zp2, Zm2


def window_moments_exact(x, w, K):
    """Exact (E[F_w], E[F_w^2])."""
    h = len(x)
    L = len(w)
    pref, Zp1, Zm1, Zp2, Zm2 = start_keys_prefix(x, w, frozenset(), K + 2)
    S1 = S2 = Fr(0)
    for upow, Zp, Zm in ((1, Zp1, Zm1), (2, Zp2, Zm2)):
        tail = tail_sum(pref, Zp, Zm, K, {0}, upow)
        pre = sum(Fr(pref[k]) * fscaled(k, K, upow) for k in range(K + 3))
        if upow == 1:
            S1 = pre + tail
        else:
            S2 = pre + tail
    eta = eta_of(L)
    return eta * S1 / (60 ** L * h), eta * eta * S2 / (60 ** L * h)


def min_moments_exact(x, L, K):
    """Exact (E[m], E[m^2]) for m(Y) = min_j F_{w_j}(Y), 1 <= j <= L-2."""
    h = len(x)
    data = {}
    for mask in MASKS:
        data[mask] = start_keys_prefix(x, "A" * L, mask, K + 2)
    S1 = S2 = Fr(0)
    for a, c, o in COMBOS:
        D = delta_set(a, c, o)
        sd = parity_choice(D)
        for mask, coef in mask_coeffs(a, c, o).items():
            if not coef:
                continue
            pref, Zp1, Zm1, Zp2, Zm2 = data[mask]
            t1 = tail_sum(pref, Zp1, Zm1, K, D, 1)
            t2 = tail_sum(pref, Zp2, Zm2, K, D, 2)
            pre1 = sum(Fr(pref[k]) * m_scaled(k, D, K) for k in range(K + 3))
            pre2 = sum(Fr(pref[k]) * m_scaled(k, D, K) ** 2 for k in range(K + 3))
            S1 += coef * (pre1 + t1)
            S2 += coef * (pre2 + t2)
    eta = eta_of(L)
    return eta * S1 / (60 ** L * h), eta * eta * S2 / (60 ** L * h)


# ---------------------------------------------------------------------------
# rational bounds for Phi
# ---------------------------------------------------------------------------
def sqrt_bracket(V):
    p, q = V.numerator, V.denominator
    r = isqrt(p * q)
    return Fr(r, q), Fr(r + 1, q)


def inv_sqrt_2pi_bracket():
    """(lo, hi) of 1/sqrt(2 pi) from pi in (333/106, 355/113), correct sides."""
    lo = sqrt_bracket(Fr(113, 710))[0]
    hi = sqrt_bracket(Fr(106, 666))[1]
    return lo, hi


def erf_int_bracket(a, kmax=60):
    """Rigorous (lo, hi) of int_0^a e^{-t^2/2} dt for 0 <= a <= 2."""
    def term(k):
        num = Fr(a) ** (2 * k + 1)
        den = Fr(2) ** k
        for i in range(1, k + 1):
            den *= i
        den *= 2 * k + 1
        return num / den
    s = Fr(0)
    last = None
    for k in range(kmax):
        t = term(k)
        s = s + (-t if k % 2 else t)
        last = t
    nxt = term(kmax)
    return s - nxt, s + nxt


def phi_bracket(a):
    """Rigorous (lo, hi) of Phi(a) for a >= 0."""
    ilo, ihi = inv_sqrt_2pi_bracket()
    elo, ehi = erf_int_bracket(a)
    return Fr(1, 2) + ilo * elo, Fr(1, 2) + ihi * ehi


# ---------------------------------------------------------------------------
# read-law helpers
# ---------------------------------------------------------------------------
def read_law(x, L):
    """Exact dict word -> probability for the circular truth x."""
    h = len(x)
    out = {}
    for Y in product("ACGT", repeat=L):
        p = Fr(0)
        for st in range(h):
            pr = Fr(1)
            for i in range(L):
                pr *= Fr(19, 20) if Y[i] == x[(st + i) % h] else Fr(1, 60)
            p += pr
        out[Y] = p / h
    return out


def brute_min_moments(x, L):
    """Exact (E[m], E[m^2]) and the direct per-read min, by full enumeration."""
    law = read_law(x, L)
    K = L // 25
    eta = eta_of(L)
    wins = middle_windows(L)
    E1 = E2 = Fr(0)
    for Y, p in law.items():
        k0 = sum(1 for i in range(L) if Y[i] != "A")
        direct = min(
            fscaled(k0 + (1 if Y[j] == "A" else 0) - (1 if Y[j] == "C" else 0), K)
            for j in range(1, L - 1)
        )
        a = any(Y[i] == "A" for i in range(1, L - 1))
        c = any(Y[i] == "C" for i in range(1, L - 1))
        o = any(Y[i] in "GT" for i in range(1, L - 1))
        D = delta_set(a, c, o)
        reduced = min(fscaled(k0 + d, K) for d in D) if D else Fr(0)
        if direct != reduced:
            return None
        E1 += p * eta * direct
        E2 += p * (eta * direct) ** 2
    return E1, E2, wins


# ---------------------------------------------------------------------------
# mutations of the packet verifier
# ---------------------------------------------------------------------------
MUTATIONS = [
    # (name, exact old text, exact new text, expected quick outcome, why)
    ("mval min->max",
     "    return min(fval(k + d, K, eta) for d in D)",
     "    return max(fval(k + d, K, eta) for d in D)",
     "killed", "the boundary terms of the min engine change; [E] fails"),
    ("tail sign flipped",
     "    s = 1 if v > 0 else -1",
     "    s = -1 if v > 0 else 1",
     "killed", "an inexact-division assertion fires"),
    ("delta set drops O",
     "            | ({0} if o else set()))",
     "            | (set()))",
     "killed", "[B] enumeration changes; [G] m1 also collapses"),
    ("f exponent K+1-k -> K-k",
     "    return eta * (-1) ** k * Fr(59) ** (K + 1 - k)",
     "    return eta * (-1) ** k * Fr(59) ** (K - k)",
     "killed", "an inexact-division assertion fires"),
    ("single-window base 59 -> 1",
     "        base = 59",
     "        base = 1",
     "survived", "quick mode has no pin at 465 for [D]; killed in full mode by the 20000 pin"),
    ("sd_hi -> sd_lo in t_lo",
     "        t_lo = Eg - Fr(6, 5) * sd_hi / isq",
     "        t_lo = Eg - Fr(6, 5) * sd_lo / isq",
     "survived", "t_lo is no longer a lower bound of t, but it is larger, so every inequality still passes"),
    ("sign of the 6/5 threshold",
     "        t_lo = Eg - Fr(6, 5) * sd_hi / isq",
     "        t_lo = Eg + Fr(6, 5) * sd_hi / isq",
     "survived", "the QT check is not tied to the z used in t_lo"),
    ("mu_hi E1hi -> E1lo",
     '        mu_hi = DATA[(L, "S")]["E1hi"]',
     '        mu_hi = DATA[(L, "S")]["E1lo"]',
     "survived", "E1lo is not an upper bound of mu; the gap only grows"),
    ("var_hi E2hi -> E2lo",
     '        var_hi = DATA[(L, "S")]["E2hi"]',
     '        var_hi = DATA[(L, "S")]["E2lo"]',
     "survived", "E2lo is not an upper bound of the variance; the denominator only shrinks"),
    ("n_L B^4 -> B^3",
     "    return 4 * B ** 4 * (B + 3)",
     "    return 4 * B ** 3 * (B + 3)",
     "killed", "[A] n_L check and the exponent pins fail"),
    ("eta exponent K+1 -> K",
     "    return Fr(59, 56) ** L * Fr(1, 59) ** (K + 1)",
     "    return Fr(59, 56) ** L * Fr(1, 59) ** K",
     "killed", "[A] eta pin at 20000 fails (unconditional)"),
    ("chernoff tail -> 0",
     "    return exp_upper(-mu * (y - 1) ** 2 / (y + 1))",
     "    return Fr(0)",
     "killed", "[G] m6 (the cutoff is load-bearing) fails"),
    ("chernoff tail drops mu",
     "    return exp_upper(-mu * (y - 1) ** 2 / (y + 1))",
     "    return exp_upper(-(y - 1) ** 2 / (y + 1))",
     "killed", "[E] tail check fails"),
    ("tighten middle mean pin",
     "Fr(-1879520, 10 ** 6) * Fr(10) ** (-12) <= E / eta",
     "Fr(-1879514, 10 ** 6) * Fr(10) ** (-12) <= E / eta",
     "survived", "the pin is only checked at 20000, skipped in quick mode"),
    ("Phi lower bracket -> 1",
     "    return Fr(1, 2) + ilo * elo, Fr(1, 2) + ihi * ehi",
     "    return Fr(1), Fr(1, 2) + ihi * ehi",
     "killed", "[F] Phi(0) = 1/2 fails"),
    ("tighten 465 exponent pin",
     '            check(EXP[L] > Fr(8) * 10 ** 13, "exponent >= 8e13 at 465")',
     '            check(EXP[L] > Fr(83) * 10 ** 13, "exponent >= 8e13 at 465")',
     "killed", "the exact exponent is 8.2062...e13 < 8.3e13"),
    ("isq -> isq+1",
     "        isq = isqrt(n)",
     "        isq = isqrt(n) + 1",
     "survived", "still a valid but weaker square-root upper bound"),
    ("QT check at z=1/2",
     '        check(phi_bracket(Fr(6, 5))[0] - eps_g >= Fr(7, 8), "QT hypothesis at z=6/5 L=%d" % L)',
     '        check(phi_bracket(Fr(1, 2))[0] - eps_g >= Fr(7, 8), "QT hypothesis at z=6/5 L=%d" % L)',
     "killed", "Phi(1/2) < 7/8, so the weakened hypothesis fails"),
]


def run_mutation(old, new, quick=True):
    src = open(TARGET, encoding="utf-8").read()
    if src.count(old) != 1:
        raise SystemExit("mutation anchor not unique: %r" % (old,))
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "mutant.py")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(src.replace(old, new))
        cmd = [sys.executable, path] + (["--quick"] if quick else [])
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1800)
    return (proc.returncode == 0,
            proc.stdout.strip().splitlines()[-1:],
            proc.stderr.strip().splitlines()[-1:])


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    LENS = (465,) if QUICK else (465, 20000)

    # ================================================================== [A]
    BLOCK[0] = "A"
    for L in LENS:
        S, g = pair_truths(L)
        h, m = len(S), len(g)
        checkeq(h, L + 6, "|S| = L+6")
        checkeq(m, 2 * L + 12, "|g| = 2L+12")
        checkeq(m, 2 * h, "m = 2h")
        checkeq(n_of(L), 4 * (2 * L + 12) ** 4 * (2 * L + 15), "n_L formula")
        check(eta_of(L) * (2 * L + 12) < 1, "eta_L < 1/B_L (m0pair Lemma 1)")
        check(eta_of(L) > 0, "eta positive")
        # the window multiset of the truth g
        wm = Counter()
        for st in range(m):
            wm["".join(g[(st + i) % m] for i in range(L))] += 1
        checkeq(len(wm), L + 2, "T(g) has L+2 distinct windows")
        checkeq(max(wm.values()), 13, "A^L multiplicity 13")
        checkeq(sum(1 for v in wm.values() if v == 2), L - 2, "L-2 middle windows of multiplicity 2")
        checkeq(sum(1 for v in wm.values() if v == 1), 3, "three windows of multiplicity 1")
        checkeq(sum(wm.values()), m, "window multiplicities sum to |g|")
        checkeq(min(wm[w] for w in wm) * Fr(1, m), min(Fr(wm[w], m) for w in wm), "p_g = multiplicity/m")
    checkeq(n_of(20000), 410245525631200707804160, "n_L pin at 20000")
    lo = Fr(671786, 10 ** 5) * Fr(10) ** (-966)
    hi = Fr(671787, 10 ** 5) * Fr(10) ** (-966)
    check(lo <= eta_of(20000) <= hi, "eta_L 6-digit bracket at 20000")
    check(not (lo <= eta_of(19999) <= hi), "eta_L at 19999 outside the 20000 bracket")
    if SHOW:
        print("A: eta_465 =", dec(eta_of(465), 12), " eta_20000 =", dec(eta_of(20000), 12))

    # ================================================================== [B]
    BLOCK[0] = "B"
    for L in (4, 5, 6):
        K = L // 25
        for name, x in zip(("S", "g"), pair_truths(L)):
            res = brute_min_moments(x, L)
            check(res is not None, "L=%d %s direct min = delta-set min on every read" % (L, name))
            if res is None:
                continue
            b1, b2, _ = res
            e1, e2 = min_moments_exact(x, L, K)
            checkeq(e1, b1, "L=%d %s E[m] engine = enumeration" % (L, name))
            checkeq(e2, b2, "L=%d %s E[m^2] engine = enumeration" % (L, name))
            # pointwise: the average of the minima is below the minimum of the averages
            law = read_law(x, L)
            wins = middle_windows(L)
            ok = True
            for Y1 in list(law)[:12]:
                for Y2 in list(law)[:12]:
                    f = [[Fr(0)] * len(wins) for _ in (0, 1)]
                    for r, Y in enumerate((Y1, Y2)):
                        k0 = sum(1 for i in range(L) if Y[i] != "A")
                        for jj, j in enumerate(range(1, L - 1)):
                            f[r][jj] = Fr(59) ** (K + 1 - (k0 + (1 if Y[j] == "A" else 0) - (1 if Y[j] == "C" else 0))) if k0 + (1 if Y[j] == "A" else 0) - (1 if Y[j] == "C" else 0) > K else Fr(0)
                    avg_min = (min(f[0]) + min(f[1])) / 2
                    min_avg = min((f[0][jj] + f[1][jj]) / 2 for jj in range(len(wins)))
                    if not avg_min <= min_avg:
                        ok = False
            check(ok, "L=%d %s avg of minima <= min of averages on sampled pairs" % (L, name))

    # ================================================================== [C]
    BLOCK[0] = "C"
    for facs in ([(7, 36, 3), (40, 45, 4), (3, 2, 2)],
                 [(1, 57, 2), (0, 2, 3)],
                 [(3, 0, 2), (59, 1, 1)],
                 [(0, 5, 2), (7, 0, 3)]):
        q = poly_prefix(facs, 12)
        ref = [1]
        for A, B, p in facs:
            for _ in range(p):
                out = [0] * (len(ref) + 1)
                for i, c in enumerate(ref):
                    out[i] += c * B
                    out[i + 1] += c * A
                ref = out
        check(all(q[k] == (ref[k] if k < len(ref) else 0) for k in range(13)),
              "coefficient recurrence = direct expansion (%r)" % (facs,))
    for L in (4, 5):
        K = L // 25
        x = pair_truths(L)[0]
        for mask in MASKS:
            pref, Zp1, Zm1, Zp2, Zm2 = start_keys_prefix(x, "A" * L, mask, L)
            for D in [delta_set(*c) for c in COMBOS]:
                full1 = sum(Fr(pref[k]) * m_scaled(k, D, K) for k in range(L + 1))
                full2 = sum(Fr(pref[k]) * m_scaled(k, D, K) ** 2 for k in range(L + 1))
                my1 = sum(Fr(pref[k]) * m_scaled(k, D, K) for k in range(K + 3)) + tail_sum(pref, Zp1, Zm1, K, D, 1)
                my2 = sum(Fr(pref[k]) * m_scaled(k, D, K) ** 2 for k in range(K + 3)) + tail_sum(pref, Zp2, Zm2, K, D, 2)
                check(full1 == my1 and full2 == my2,
                      "tail formula = full sum L=%d mask=%r D=%r" % (L, sorted(mask), sorted(D)))
    for D in [delta_set(*c) for c in COMBOS]:
        sd = parity_choice(D)
        for k in (max(D) + 40, max(D) + 41):
            for p in (0, 1):
                kk = k if k % 2 == p else k + 1
                s, d = sd[p]
                check(m_scaled(kk, D, 0) == s * Fr(59) ** (1 - kk - d),
                      "parity choice D=%r p=%d" % (sorted(D), p))

    # ================================================================== [D]
    BLOCK[0] = "D"
    WIN = {}
    for L in LENS:
        K = L // 25
        S, g = pair_truths(L)
        w = "A" + "C" + "A" * (L - 2)
        for name, x in (("S", S), ("g", g)):
            E, E2 = window_moments_exact(x, w, K)
            WIN[(L, name)] = (E, E2)
            check(E < 0, "middle mean negative L=%d %s" % (L, name))
            check(E2 - E * E > 0, "middle variance positive L=%d %s" % (L, name))
            sd_lo, sd_hi = sqrt_bracket(E2 - E * E)
            if L == 20000:
                check(Fr(-1879520, 10 ** 6) * Fr(10) ** (-12) <= E / eta_of(L) <= Fr(-1879510, 10 ** 6) * Fr(10) ** (-12),
                      "middle mean pin (orthant table) %s" % name)
                check(Fr(1385802, 10 ** 6) * Fr(10) ** (-6) <= sd_lo / eta_of(L) and
                      sd_hi / eta_of(L) <= Fr(1385803, 10 ** 6) * Fr(10) ** (-6),
                      "middle sd pin (orthant table) %s" % name)
            if SHOW:
                print("D: L=%d %s mu/eta = %s sd/eta = %s" % (L, name, dec(E / eta_of(L)), dec(sd_lo / eta_of(L))))

    # ================================================================== [E]
    BLOCK[0] = "E"
    for L in range(3, 16):
        K = L // 25
        for name, x in zip(("S", "g"), pair_truths(L)):
            vals = [window_moments_exact(x, "A" * j + "C" + "A" * (L - 1 - j), K)[0]
                    for j in range(1, L - 1)]
            check(all(v == vals[0] for v in vals),
                  "L=%d %s middle phi equal (finite, not the note's proof)" % (L, name))
    for name, x in zip(("S", "g"), pair_truths(4)):
        law = read_law(x, 4)
        rot_ok = all(law[Y[1:] + Y[:1]] == law[Y] for Y in law)
        check(rot_ok == (name == "S"),
              "%s read law under a cyclic read rotation at L=4 is %s" % (name, rot_ok))
    for x in ("AACACA", "ACACAC"):
        law = read_law(x, 5)
        dists = []
        for j in range(1, 4):
            w = "A" * j + "C" + "A" * (4 - j)
            c = Counter()
            for Y, p in law.items():
                c[sum(1 for i in range(5) if Y[i] != w[i])] += p
            dists.append(c)
        check(not all(d == dists[0] for d in dists),
              "generic truth %s: middle laws are not equal" % x)
    for name, x in zip(("S", "g"), pair_truths(6)):
        h = len(x)
        rev = x[::-1]
        sym = any(rev == x[r:] + x[:r] for r in range(h))
        check(sym, "%s is reversal-symmetric up to rotation" % name)
    # the correct proof: the window multiset is invariant under the middle
    # permutations (every window of g is A^(L-2) in the middle), so the read
    # law is, so the middle windows are exchangeable
    for L in (4, 5, 6):
        for name, x in zip(("S", "g"), pair_truths(L)):
            mult = Counter("".join(x[(st + i) % len(x)] for i in range(L)) for st in range(len(x)))
            swap = list(range(L))
            swap[1], swap[2] = swap[2], swap[1]
            inv = all(mult[tuple(sorted(("".join(w[i] for i in perm)) for w in []))] if False else
                      Counter("".join(w[perm[i]] for i in range(L)) for w in mult.elements()) == mult
                      for perm in (swap,))
            check(inv, "L=%d %s window multiset invariant under a middle transposition" % (L, name))
    for name, x in zip(("S", "g"), pair_truths(4)):
        law = read_law(x, 4)
        swap = [0, 2, 1, 3]
        check(all(law[tuple(Y[swap[i]] for i in range(4))] == law[Y] for Y in law),
              "%s read law invariant under the middle transposition at L=4" % name)

    # ================================================================== [F]
    BLOCK[0] = "F"
    MOM = {}
    for L in LENS:
        K = L // 25
        eta = eta_of(L)
        for name, x in zip(("S", "g"), pair_truths(L)):
            E1, E2 = min_moments_exact(x, L, K)
            MOM[(L, name)] = (E1, E2)
            check(E1 < 0, "E[m] negative L=%d %s" % (L, name))
            check(E2 > 0, "E[m^2] positive L=%d %s" % (L, name))
            check(E2 - E1 * E1 > 0, "Var[m] positive L=%d %s" % (L, name))
            check(E1 <= WIN[(L, name)][0], "E[min] <= E[single window] L=%d %s" % (L, name))
            if L == 465:
                if name == "S":
                    check(rounds_to(E1 / eta, Fr(-1486835, 10 ** 7), Fr(1, 10 ** 7)), "E[m]/eta rounds to -1.486835e-1 at 465 S")
                    check(rounds_to(E2 / eta ** 2, Fr(1486402, 10 ** 7), Fr(1, 10 ** 7)), "E[m^2]/eta^2 rounds to 1.486402e-1 at 465 S")
                else:
                    check(rounds_to(E1 / eta, Fr(-1486833, 10 ** 7), Fr(1, 10 ** 7)), "E[m]/eta rounds to -1.486833e-1 at 465 g")
                    check(rounds_to(E2 / eta ** 2, Fr(1486399, 10 ** 7), Fr(1, 10 ** 7)), "E[m^2]/eta^2 rounds to 1.486399e-1 at 465 g")
            else:
                if name == "S":
                    check(rounds_to(E1 / eta, Fr(-7296378, 10 ** 18), Fr(1, 10 ** 18)), "E[m]/eta rounds to -7.296378e-12 at 20000 S")
                    check(rounds_to(E2 / eta ** 2, Fr(7293915, 10 ** 18), Fr(1, 10 ** 18)), "E[m^2]/eta^2 rounds to 7.293915e-12 at 20000 S")
                else:
                    check(rounds_to(E1 / eta, Fr(-7296387, 10 ** 18), Fr(1, 10 ** 18)), "E[m]/eta rounds to -7.296387e-12 at 20000 g")
                    check(rounds_to(E2 / eta ** 2, Fr(7293923, 10 ** 18), Fr(1, 10 ** 18)), "E[m^2]/eta^2 rounds to 7.293923e-12 at 20000 g")
            if SHOW:
                sd = sqrt_bracket(E2 - E1 * E1)[0]
                print("F: L=%d %s E1/eta = %s E2/eta^2 = %s sd/eta = %s" %
                      (L, name, dec(E1 / eta), dec(E2 / eta ** 2), dec(sd / eta)))

    # ================================================================== [G]
    BLOCK[0] = "G"
    for L in LENS:
        eta = eta_of(L)
        n = n_of(L)
        isq = isqrt(n)
        Eg, E2g = WIN[(L, "g")]
        sd_lo, sd_hi = sqrt_bracket(E2g - Eg * Eg)
        mu, E2 = MOM[(L, "S")]
        t_lo = Eg - Fr(6, 5) * sd_hi / isq
        gap = t_lo - mu
        check(gap > 0, "Bernstein gap positive L=%d" % L)
        eps = 2 * eta / (sd_lo * isq)
        check(phi_bracket(Fr(6, 5))[0] - eps >= Fr(7, 8), "Theorem QT hypothesis at z=6/5 L=%d" % L)
        den = 2 * E2 + 2 * (2 * eta) * gap / 3
        num = n * gap * gap
        check(num > den, "exponent positive L=%d" % L)
        if L == 465:
            check(num / den >= Fr(82062, 10 ** 4) * Fr(10) ** 13, "exponent >= 8.2062e13 at 465")
        else:
            check(num / den >= Fr(55192, 10 ** 4) * Fr(10) ** 11, "exponent >= 5.5192e11 at 20000")
        sd_m = sqrt_bracket(E2 - mu * mu)[0] / isq
        ratio = gap / sd_m
        if L == 465:
            check(rounds_to(ratio, Fr(17) * 10 ** 6, 10 ** 6), "gap about 1.7e7 standard deviations at 465")
        else:
            check(rounds_to(ratio, Fr(13) * 10 ** 5, 10 ** 5), "gap about 1.3e6 standard deviations at 20000")
        if SHOW:
            print("G: L=%d gap/eta = %s exp lower = %s ratio = %s" % (L, dec(gap / eta), dec(num / den), dec(ratio)))
    # the containment of Theorem W3 is reversed: avg of minima <= min of averages
    L = 4
    K = 0
    law = read_law(pair_truths(L)[0], L)
    found = None
    words = list(law)
    for Y1 in words:
        for Y2 in words:
            f = []
            for Y in (Y1, Y2):
                k0 = sum(1 for i in range(L) if Y[i] != "A")
                f.append([fscaled(k0 + (1 if Y[j] == "A" else 0) - (1 if Y[j] == "C" else 0), K) for j in range(1, L - 1)])
            avg_min = (min(f[0]) + min(f[1])) / 2
            min_avg = min((f[0][jj] + f[1][jj]) / 2 for jj in range(len(f[0])))
            if avg_min < min_avg:
                found = (Y1, Y2, avg_min, min_avg)
                break
        if found:
            break
    check(found is not None, "explicit pair with avg of minima < min of averages")
    if found:
        Y1, Y2, avg_min, min_avg = found
        t = (avg_min + min_avg) / 2
        check(min_avg >= t and not (avg_min >= t),
              "at t the event {min of averages >= t} holds but {average of minima >= t} fails")
    if SHOW and found:
        print("G: counterexample reads", found[0], found[1], "avg_min", dec(found[2]), "min_avg", dec(found[3]))

    # ================================================================== [H]
    BLOCK[0] = "H"
    FULL_SCOPE = ("single-window base 59 -> 1", "tighten middle mean pin")
    for name, old, new, expected, why in MUTATIONS:
        passed, out, err = run_mutation(old, new, quick=True)
        got = "survived" if passed else "killed"
        check(got == expected, "mutation %s: %s (expected %s)" % (name, got, expected))
        if LONG and name in FULL_SCOPE:
            passed, out, err = run_mutation(old, new, quick=False)
            check(not passed, "mutation %s killed at the full scope" % name)

    # ================================================================ report
    BLOCK[0] = "?"
    pinned = dict(BLOCK_COUNTS_QUICK if QUICK else BLOCK_COUNTS)
    if LONG:
        pinned["H"] = pinned.get("H", 0) + 2
    if not pinned:
        print("COUNTS", dict(sorted(COUNT.items())))
        return
    for b in sorted(pinned):
        if COUNT[b] != pinned[b]:
            raise SystemExit("FAIL block %s count %d != pinned %d" % (b, COUNT[b], pinned[b]))
    if set(COUNT) - set(pinned):
        raise SystemExit("FAIL unexpected blocks %r" % (set(COUNT) - set(pinned),))
    print("OK (%d exact checks)" % sum(COUNT.values()))


if __name__ == "__main__":
    main()
