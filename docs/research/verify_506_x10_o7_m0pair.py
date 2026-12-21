#!/usr/bin/env python3
"""Finite verifier for x10-o7-m0pair-506.md (#506, milestone 2, leaf O7, E27).

It checks, with exact integers and fractions only (no randomness, no floating
point in any decision, own code, no code shared with any other 506 verifier):

  [A] the setting pins: the pair lengths, the window-count profiles and their
      sums, and the inert upper box side eta_L < min_w p_g(w) at pinned
      block ends (with the exact end-to-end ratio);
  [B] the three-term coefficient recurrence for c_k = [z^k](19+z)^(L-d)
      (1+59z)^d against the direct binomial formula, exact divisibility, for
      L = 2..40 and d <= min(3,L);
  [C] the exact L = 4 pins: G_d, G2_d and (mu_x, Var_x) at every window type;
  [D] the single-coordinate certificate (Berry-Esseen lower tail + exact mgf
      Chernoff) at pinned L = 601, 640, with every intermediate pinned;
  [E] the contiguous sweep of the certificate (--long: L = 641..2000;
      default: L = 641..700);
  [F] pinned certificates at L = 5000 (default) and 10000, 15000 (--long),
      and (--long) the pinned obstruction at L = 20000 where no window type
      certifies;
  [G] real mutations of the certificate, killed or recorded as surviving
      at named instances;
  [H] the semantics of the extension lemma on explicit toy laws, including
      the counterexample when the pointwise lower bound is dropped;
  [I] the exact n-fold joint law of the window vector at small L and n, by
      full read enumeration: the box/orthant identity and the fact that the
      coordinatewise maximal vector need not be a joint witness.

Every block failure is fatal; every count is asserted.  The mathematical
statements and their epistemic classes are in x10-o7-m0pair-506.md.
"""

import sys
from fractions import Fraction as Fr
from itertools import product
from math import isqrt

CHECKS = 0
BLOCKS = {}


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit("FAIL: " + message)


def block_done(name, count):
    BLOCKS[name] = count


# --------------------------------------------------------------- setting ---

def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def eta_of(L):
    return Fr(59, 56) ** L / 59 ** (L // 25 + 1)


# exact integer test eta_L * (2L+12) < 1, i.e. 59^(L-K-1)(2L+12) < 56^L
def eta_times_B_below_one(L):
    K = L // 25
    return 59 ** (L - K - 1) * (2 * L + 12) < 56 ** L


PROFILES = ("AL", "w1", "w0", "B")

# the profiles as functions of L (the last d entry is L-1, L-2 or 2L-4)
def profiles_of(L, name):
    if name == "AL":
        gg = (13, 2 * L - 2, 1, 0)
        ss = (6, L, 0, 0)
    elif name == "w1":
        gg = (2, 13, 2 * L - 4, 1)
        ss = (1, 6, L - 1, 0)
    elif name == "w0":
        gg = (1, 14, 2 * L - 3, 0)
        ss = (1, 6, L - 1, 0)
    else:
        gg = (1, 2, 13, 2 * L - 4)
        ss = (0, 2, 6, L - 2)
    return gg, ss


# ------------------------------------------------------------- arithmetic ---

def sqrt_brackets(v, bits=64):
    """Rigorous [lower, upper] brackets of sqrt(v) for a positive Fraction."""
    p, q = v.numerator, v.denominator
    scale = 10 ** bits
    s = isqrt(p * q * scale * scale)
    lo = Fr(s, q * scale)
    hi = Fr(s + 1, q * scale)
    check(lo * lo <= v <= hi * hi, "sqrt bracket direction")
    return lo, hi


def phi_lower(z):
    """Rational lower bound of Phi(z) for 0 <= z <= 2 (note Lemma Phi-lower)."""
    return Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


PHI65 = phi_lower(Fr(6, 5))


# ------------------------------------------- exact per-read moments --------

def coeffs_up_to_K(L, d):
    """c_k = [z^k] (19+z)^(L-d) (1+59z)^d for k <= K_L, by the recurrence.

    (k+1) 19 c_{k+1} = (L + 1120 d - 1122 k) c_k + 59 (L-k+1) c_{k-1}.
    """
    K = L // 25
    cs = [19 ** (L - d)]
    prev = 0
    for k in range(K):
        num = (L + 1120 * d - 1122 * k) * cs[k] + 59 * (L - k + 1) * prev
        den = 19 * (k + 1)
        check(num % den == 0, "coefficient recurrence divisibility")
        prev, _ = cs[k], cs.append(num // den)
    return cs


def moments(L, want_windows=("w1", "B", "w0", "AL")):
    """Exact (G_d, G2_d) and the per-window (mu_x, e2_x, Var_x)."""
    K = L // 25
    alpha = Fr(59, 56) ** L
    A2 = Fr(19, 20) + Fr(1, 20) / 59 ** 2
    B2 = Fr(1, 60) + Fr(59, 60) / 59 ** 2
    G = [None] * 4
    G2 = [None] * 4
    for d in range(4):
        if d > L:
            G[d] = G2[d] = Fr(0)
            continue
        cs = coeffs_up_to_K(L, d)
        den = 20 ** (L - d) * 60 ** d
        num1 = sum((-1) ** k * cs[k] * 59 ** (K - k) for k in range(K + 1))
        num2 = sum(cs[k] * 59 ** (2 * (K - k)) for k in range(K + 1))
        S1 = Fr(num1, 59 ** K * den)
        S2 = Fr(num2, 59 ** (2 * K) * den)
        E1 = Fr(56, 59) ** L if d == 0 else Fr(0)
        E2 = A2 ** (L - d) * B2 ** d
        G[d] = alpha * (E1 - S1)
        G2[d] = alpha * alpha * (E2 - S2)
    out = {"G": G, "G2": G2}
    h, m = L + 6, 2 * L + 12
    for name in want_windows:
        gg, ss = profiles_of(L, name)
        check(sum(gg) == m and sum(ss) == h, "profile sums")
        mu_g = sum(Fr(gg[d], m) * G[d] for d in range(4))
        mu_S = sum(Fr(ss[d], h) * G[d] for d in range(4))
        e2_S = sum(Fr(ss[d], h) * G2[d] for d in range(4))
        e2_g = sum(Fr(gg[d], m) * G2[d] for d in range(4))
        out[name] = (mu_g, mu_S, e2_S, e2_g - mu_g * mu_g)
    return out


# ------------------------------------------------------------ certificate ---

def certificate(L, name, mom=None, *, z=Fr(6, 5), n_factor=4, fmax_power=1,
                force=None):
    """The single-coordinate certificate of x10-o7-be-506.md Theorem CERT.

    Returns a dict with d_lo (a lower bound on the true mean margin), eps (an
    upper bound on the Berry-Esseen error) and E (the exact Chernoff
    exponent when d_lo > 0).  `force` switches are used only by block [G].
    """
    if mom is None:
        mom = moments(L, (name,))
    mu_g, mu_S, e2_S, var_g = mom[name]
    n = n_factor * (2 * L + 12) ** 4 * (2 * L + 12 + 3)
    sqn = isqrt(n)
    K = L // 25
    fmax = Fr(59, 56) ** L / 59 ** (K + fmax_power)
    sig_lo, sig_up = sqrt_brackets(var_g)
    eps = 2 * fmax / (sig_lo * sqn)
    mu_ref = mu_g if force == "mu_g" else mu_S
    d_lo = mu_g - z * sig_up / sqn - mu_ref
    out = {"d_lo": d_lo, "eps": eps, "n": n}
    if d_lo <= 0:
        return out
    y = d_lo * fmax / (e2_S + d_lo * fmax)
    check(y < 1, "certificate y < 1")
    if force == "no_n":
        E = d_lo * d_lo * (1 - y) / (2 * e2_S)
    else:
        E = n * d_lo * d_lo * (1 - y) / (2 * e2_S)
    out["E"] = E
    out["y"] = y
    return out


def certified(L, mom=None):
    """(name, certificate) of the first certified window, or (None, None)."""
    if mom is None:
        mom = moments(L)
    for name in ("w1", "B", "w0", "AL"):
        r = certificate(L, name, mom)
        if "E" in r and r["E"] >= Fr(21, 10) and PHI65 - r["eps"] >= Fr(7, 8):
            return name, r
    return None, None


# ---------------------------------------------------------------- blocks ---

def block_A():
    c = 0
    for L in (2, 4, 25, 601, 640, 1000, 2000, 20000):
        h, m = L + 6, 2 * L + 12
        check(m == 2 * h, "[A] m = 2h")
        for name in PROFILES:
            gg, ss = profiles_of(L, name)
            check(sum(gg) == m and sum(ss) == h, "[A] profile sums")
            c += 1
    # inert upper side: eta_L < min_w p_g(w) = 1/(2L+12)
    for L in (25, 26, 50, 100, 601, 640, 1000, 2000, 10000, 20000):
        check(eta_times_B_below_one(L), "[A] eta_L * B_L < 1 at L=%d" % L)
    # within a block eta_L (2L+12) increases, so its maximum is at the block
    # end L = 25q - 1; the end-to-end ratio is
    # (59/56)^25/59 * (50q+10)/(50q-40), which decreases in q and is < 1 for
    # q >= 2 once it is at q = 2, so the pinned q = 2 end covers every q >= 2
    check(not eta_times_B_below_one(24), "[A] fails at the block end L=24")
    check(eta_times_B_below_one(49), "[A] holds at the block end L=49")
    check(59 ** 24 * 110 < 56 ** 25 * 60, "[A] end-to-end ratio below one")
    for q in (2, 3, 10, 25, 80, 800):
        check(eta_times_B_below_one(25 * q - 1), "[A] block end q=%d" % q)
    c += 12 + 6 + 2
    block_done("A", c)


def block_B():
    from math import comb
    c = 0
    for L in range(2, 41):
        K = L // 25
        for d in range(min(3, L) + 1):
            cs = coeffs_up_to_K(L, d)
            for k in range(K + 1):
                num = 0
                for i in range(max(0, k - d), min(k, L - d) + 1):
                    num += comb(L - d, i) * 19 ** (L - d - i) * comb(d, k - i) * 59 ** (k - i)
                check(cs[k] == num, "[B] recurrence vs binomial L=%d d=%d k=%d" % (L, d, k))
                c += 1
    block_done("B", c)


G_PINS = [
    Fr(-5627242881, 1573519360000),
    Fr(-83112979099, 4720558080000),
    Fr(-4374367321, 14161674240000),
    Fr(-230229859, 42485022720000),
]
G2_PINS = [
    Fr(165327338206137, 2210681407406080000),
    Fr(2445159573960323, 6632044222218240000),
    Fr(5287729481633, 406043523809280000),
    Fr(20616481496843, 59688397999964160000),
]
MU_PINS = {
    "w1": Fr(-2520203076967, 212425113600000),
    "B": Fr(-454872606631, 212425113600000),
    "w0": Fr(-890815536173, 70808371200000),
    "AL": Fr(-107939770409, 14161674240000),
}
VAR_G_PINS = {
    "w1": Fr(4918311838940505194880911, 45124428887972904960000000000),
    "B": Fr(2010591148524174449229839, 45124428887972904960000000000),
    "w0": Fr(535497468114990466914071, 5013825431996989440000000000),
    "AL": Fr(20411101865638313412719, 200553017279879577600000000),
}


def block_C():
    c = 0
    L = 4
    mom = moments(L)
    for d in range(4):
        check(mom["G"][d] == G_PINS[d], "[C] G_%d at L=4" % d)
        check(mom["G2"][d] == G2_PINS[d], "[C] G2_%d at L=4" % d)
        c += 2
    for name in PROFILES:
        mu_g, mu_S, e2_S, var_g = mom[name]
        check(mu_g == MU_PINS[name], "[C] mu_g %s" % name)
        check(var_g == VAR_G_PINS[name], "[C] Var_g %s" % name)
        check(e2_S - mu_S * mu_S > 0, "[C] Var_S positive %s" % name)
        c += 3
    check(n_of(4) == 14720000, "[C] n_4")
    check(eta_of(4) == Fr(205379, 9834496), "[C] eta_4")
    check(PHI65 == Fr(9706129, 10981250), "[C] phi_lower(6/5)")
    c += 3
    block_done("C", c)


CERT_PINS = {
    # L: (window, floor(E), ceil(eps * 10^12))
    601: ("w0", 805, 107062),
    640: ("w1", 94831, 102093),
}


def block_D():
    c = 0
    pins = {}
    for L in (601, 640):
        mom = moments(L)
        name, r = certified(L, mom)
        check(name is not None, "[D] certified at L=%d" % L)
        check(r["E"] >= Fr(21, 10), "[D] E >= 21/10 at L=%d" % L)
        check(PHI65 - r["eps"] >= Fr(7, 8), "[D] Phi - eps >= 7/8 at L=%d" % L)
        check(r["d_lo"] > 0, "[D] d > 0 at L=%d" % L)
        eps_ceil = -((-r["eps"].numerator * 10 ** 12) // r["eps"].denominator)
        pins[L] = (name, r["E"].numerator // r["E"].denominator, eps_ceil)
        c += 4
    for L in (601, 640):
        check(pins[L] == CERT_PINS[L], "[D] exact pin at L=%d: %s" % (L, (pins[L],)))
        c += 1
    block_done("D", c)


def sweep(lo, hi):
    c = 0
    fails = []
    for L in range(lo, hi + 1):
        name, r = certified(L)
        if name is None:
            fails.append(L)
        c += 1
    check(not fails, "[E] certificate at every L in [%d,%d], fails %s" % (lo, hi, fails))
    block_done("E", c)
    return c


def block_F(long_run):
    c = 0
    for L in (5000, 10000, 15000):
        if L > 5000 and not long_run:
            continue
        mom = moments(L)
        name, r = certified(L, mom)
        check(name is not None, "[F] certified at L=%d" % L)
        check(r["E"] >= Fr(21, 10) and PHI65 - r["eps"] >= Fr(7, 8), "[F] conditions L=%d" % L)
        c += 1
    if long_run:
        # the obstruction at L = 20000: no window type certifies
        L = 20000
        mom = moments(L)
        for name in ("w1", "B", "w0", "AL"):
            r = certificate(L, name, mom)
            check("E" not in r or r["E"] < Fr(21, 10), "[F] no certificate at L=20000 %s" % name)
            c += 1
        for name in ("w1", "B", "AL"):
            check(certificate(L, name, mom)["d_lo"] <= 0, "[F] d <= 0 at L=20000 %s" % name)
            c += 1
        r0 = certificate(L, "w0", mom)
        check(r0["d_lo"] > 0 and r0["E"] < Fr(1, 100), "[F] pinned tiny E at L=20000 w0")
        c += 1
    block_done("F", c)


def phi_upper(z):
    """Rational upper bound of Phi(z) for 0 <= z <= 2 (be Lemma Phi-upper)."""
    s = sum(Fr(-1, 2) ** i * z ** (2 * i + 1) / (__import__("math").factorial(i) * (2 * i + 1))
            for i in range(9))
    return Fr(1, 2) + Fr(399, 1000) * s


def block_G():
    c = 0
    L = 601
    mom = moments(L)
    real = certificate(L, "w0", mom)
    check(real["E"] >= Fr(21, 10), "[G] real instance")

    # m1: z = 1.15 with its own (correct) Phi bound: the Phi check fails
    mutated = certificate(L, "w0", mom, z=Fr(115, 100))
    check(mutated["d_lo"] > real["d_lo"], "[G] m1 makes d larger")
    check(phi_upper(Fr(115, 100)) - mutated["eps"] < Fr(7, 8), "[G] m1 killed by Phi")
    check(PHI65 - mutated["eps"] >= Fr(7, 8), "[G] m1 would pass with the wrong Phi")
    c += 3

    # m2: mu_S replaced by mu_g: d <= 0
    mutated = certificate(L, "w0", mom, force="mu_g")
    check(mutated["d_lo"] <= 0, "[G] m2 (mu_g for mu_S) killed")
    c += 1

    # m3: fmax one power too large: eps 59x too large, caught by the [D] pin
    mutated = certificate(L, "w0", mom, fmax_power=0)
    check(mutated["eps"] == 59 * real["eps"], "[G] m3 (fmax) changes eps")
    c += 1

    # m4: forgetting the n factor in the exponent: E below the threshold
    mutated = certificate(L, "w0", mom, force="no_n")
    check(mutated["E"] < Fr(21, 10), "[G] m4 (no n) killed")
    c += 1

    # m5: dropping the factor 4 in n SURVIVES at the pins (recorded, not hidden)
    mutated = certificate(L, "w0", mom, n_factor=1)
    check(mutated["E"] >= Fr(21, 10), "[G] m5 (n/4) survives at L=601")
    check(mutated["E"] != real["E"], "[G] m5 changes E")
    c += 2

    # m6: dropping (1-y) is optimistic and SURVIVES at the pins (recorded)
    y = real["y"]
    optimistic = real["E"] / (1 - y)
    check(optimistic > real["E"], "[G] m6 (drop 1-y) survives")
    c += 1
    block_done("G", c)


def block_H():
    """The extension lemma on explicit toy laws, and its failure mode."""
    c = 0
    eta = Fr(1)
    # toy: two coordinates, X = (X0, X1), X1 in [-eta, eta] always.
    law_g = {(-1, 0): Fr(1, 8), (1, 0): Fr(6, 8), (2, -1): Fr(1, 8)}
    law_S = {(-2, 0): Fr(7, 8), (1, 0): Fr(1, 8)}
    t = Fr(1)
    pg = sum(p for (a, b), p in law_g.items() if a >= t)
    ps = sum(p for (a, b), p in law_S.items() if a >= t)
    check(pg >= Fr(7, 8), "[H] toy g marginal")
    check(ps <= Fr(1, 8), "[H] toy S marginal")
    # ell = (t, -eta): the joint is the marginal because b >= -eta always
    jg = sum(p for (a, b), p in law_g.items() if a >= t and b >= -eta)
    jS = sum(p for (a, b), p in law_S.items() if a >= t and b >= -eta)
    check(jg == pg and jS == ps, "[H] extension is exact")
    c += 4
    # dropping the pointwise lower bound: the second coordinate can be -2
    bad_g = {(1, -2): Fr(1, 4), (1, 0): Fr(3, 4)}
    jg_bad = sum(p for (a, b), p in bad_g.items() if a >= t and b >= -eta)
    check(sum(p for (a, b), p in bad_g.items() if a >= t) == 1, "[H] bad marginal is 1")
    check(jg_bad == Fr(3, 4), "[H] lower bound is needed")
    c += 2
    # the coordinatewise maximal vector does not have to be a joint witness
    law = {(0, 0): Fr(3, 4), (1, -1): Fr(1, 8), (-1, 1): Fr(1, 8)}
    marg = []
    for i in (0, 1):
        vals = sorted({v[i] for v in law})
        best = max(x for x in vals if sum(p for v, p in law.items() if v[i] >= x) >= Fr(7, 8))
        marg.append(best)
    check(tuple(marg) == (0, 0), "[H] marginal quantiles are (0,0)")
    check(sum(p for v, p in law.items() if v[0] >= 0 and v[1] >= 0) == Fr(3, 4),
          "[H] joint at the marginal quantiles is 3/4 < 7/8")
    check(sum(p for v, p in law.items() if v[0] >= -1 and v[1] >= -1) == Fr(1, 1),
          "[H] joint at (-1,-1) is one")
    c += 3
    block_done("H", c)


def read_law(L, x):
    """Exact one-read law as {(Y, F-vector): probability}, Y a tuple."""
    h = len(x)
    law = {}
    for s in range(h):
        u = tuple(x[(s + i) % h] for i in range(L))
        for Y in product("ACGT", repeat=L):
            p = Fr(1, h)
            for a, b in zip(u, Y):
                p *= Fr(19, 20) if a == b else Fr(1, 60)
            if p:
                law[Y] = law.get(Y, Fr(0)) + p
    return law


def fvec(L, Y, windows):
    K = L // 25
    out = []
    for w in windows:
        k = sum(1 for a, b in zip(Y, w) if a != b)
        if k > K:
            out.append(Fr(59, 56) ** L * Fr(-1, 59) ** k)
        else:
            out.append(Fr(0))
    return tuple(out)


def joint_law_n(L, x, windows, n):
    one = {}
    for Y, p in read_law(L, x).items():
        v = fvec(L, Y, windows)
        one[v] = one.get(v, Fr(0)) + p
    cur = {tuple([Fr(0)] * len(windows)): Fr(1)}
    for _ in range(n):
        nxt = {}
        for a, pa in cur.items():
            for b, pb in one.items():
                s = tuple(a[i] + b[i] for i in range(len(windows)))
                nxt[s] = nxt.get(s, Fr(0)) + pa * pb
        cur = nxt
    return {tuple(v[i] / n for i in range(len(windows))): p for v, p in cur.items()}


def block_I():
    c = 0
    star_strict = 0
    for L, n_max in ((2, 3), (3, 2), (4, 2)):
        g_word = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        S_word = "A" * (L + 5) + "C"
        m, h = len(g_word), len(S_word)
        counts_g = {}
        for s in range(m):
            w = tuple(g_word[(s + i) % m] for i in range(L))
            counts_g[w] = counts_g.get(w, 0) + 1
        windows = sorted(counts_g)
        check(len(windows) == L + 2, "[I] |T(g)| = L+2")
        p_g = {w: Fr(counts_g[w], m) for w in windows}
        eta = eta_of(L)
        check(eta < min(p_g.values()), "[I] inert upper side")
        lawg = joint_law_n(L, g_word, windows, n_max)
        lawS = joint_law_n(L, S_word, windows, n_max)
        # marginal 7/8-quantiles under g
        marg = []
        for i in range(len(windows)):
            vals = sorted({v[i] for v in lawg})
            q = max(x for x in vals
                    if sum(p for v, p in lawg.items() if v[i] >= x) >= Fr(7, 8))
            marg.append(q)
        # the box/orthant identity at ell = (t at w*, -3 eta elsewhere)
        for i in range(len(windows)):
            t = marg[i]
            ell = tuple(t if j == i else -3 * eta for j in range(len(windows)))
            tau = tuple(p_g[windows[j]] - ell[j] for j in range(len(windows)))
            check(all(x >= 0 for x in tau), "[I] tau >= 0")
            check(all(2 * p_g[windows[j]] - ell[j] >= eta for j in range(len(windows))),
                  "[I] upper side inert")
            for name, law in (("g", lawg), ("S", lawS)):
                orth = sum(p for v, p in law.items()
                           if all(v[j] >= ell[j] for j in range(len(windows))))
                box = sum(p for v, p in law.items()
                          if all(ell[j] <= v[j] <= 2 * p_g[windows[j]] - ell[j]
                                 for j in range(len(windows))))
                check(orth == box, "[I] box equals orthant (%s, w=%d, L=%d)" % (name, i, L))
                c += 1
            jg = sum(p for v, p in lawg.items()
                     if all(v[j] >= ell[j] for j in range(len(windows))))
            mg = sum(p for v, p in lawg.items() if v[i] >= t)
            check(jg == mg, "[I] joint equals marginal at ell")
            c += 1
        # the coordinatewise maximal vector: joint mass can be below 7/8
        jg_star = sum(p for v, p in lawg.items()
                      if all(v[j] >= marg[j] for j in range(len(windows))))
        check(jg_star <= Fr(1), "[I] joint at ell* is a probability")
        check(all(sum(p for v, p in lawg.items() if v[j] >= marg[j]) >= Fr(7, 8)
                  for j in range(len(windows))), "[I] every marginal at ell*")
        if jg_star < Fr(7, 8):
            star_strict += 1
        c += 2
    check(star_strict >= 1, "[I] a coordinatewise maximal vector is not a joint witness")
    block_done("I", c)


def main():
    long_run = "--long" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    if long_run:
        sweep(641, 2000)
    else:
        sweep(641, 700)
    block_F(long_run)
    block_G()
    block_H()
    block_I()
    expected_blocks = {
        "A": 52, "B": 219, "C": 23, "D": 10,
        "E": 1360 if long_run else 60,
        "F": 11 if long_run else 1,
        "G": 9, "H": 9, "I": 51,
    }
    expected_checks = 303093 if long_run else 8343
    check(BLOCKS == expected_blocks, "block counts %s" % (BLOCKS,))
    final = CHECKS + 1
    check(final == expected_checks, "total check count %d" % final)
    print("block counts:", BLOCKS)
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
