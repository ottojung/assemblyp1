#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-m0pair-506.md (#506, milestone 2, O7/E27).

Written from scratch for the audit `o7m0pairaudit-20261221`; no code is
shared with the packet verifier [verify_506_x10_o7_m0pair.py] or with any
other 506 verifier.  Standard library only; exact integers and `Fraction`s
only; no randomness; no floating point in any decision; no substring tests
(the one text read is an exact token parse of the two pinned table rows of
the note).

What it checks:

  [A] the setting built from the truth words themselves (window families and
      start-distance profiles for both truths), and the inert upper side
      eta_L (2L+12) < 1 on every L in [25,2000] plus the exact proof
      inequalities of Lemma 1 (including the failure at L = 24);
  [B] P_d from its definition: normalisation and exact mean at every
      L = 2..40 and d <= min(3,L), and the closed forms G_d, G2_d against a
      full enumeration of all 4^L reads at L = 3, 4;
  [C] the L = 4 moments from the full read law of both truths, and the exact
      rational chain of Lemma Phi-lower at z = 6/5;
  [D] the two pinned certificate rows of the note (exact parse of the note's
      table), floor(E) and ceil(10^12 eps), with the three CERT conditions;
  [E] the sweep L = 4..600: exactly L = 465 fails (the audited range is
      reproduced independently);
  [F] the sweep L = 601..2000: every L certifies;
  [G] the pins L = 5000 (default) and L = 10000, 15000 and the obstruction at
      L = 20000 (--long);
  [H] Theorem A on toy laws (the box conversion, the need for the pointwise
      lower bound, and the R-O7PQ-1 example), by exhaustive small enumeration;
  [I] the exact n-fold joint law of the window vector at L = 2, 3, 4 by full
      read enumeration: the box/orthant identity at the constructed vector
      and the failure of the coordinatewise maximal vector;
  [J] (--mutations) fifteen further mutations of the packet verifier, each
      killed or recorded as surviving.

Usage: python3 verify_506_x10_o7_m0pair_audit.py [--long] [--mutations]
"""

import resource
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr
from itertools import product
from math import comb, factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o7-m0pair-506.md"
PACKET = HERE / "verify_506_x10_o7_m0pair.py"

CHECKS = 0
BLOCKS = {}


def ck(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit("FAIL: " + message)


def block_done(name, count):
    BLOCKS[name] = count


# --------------------------------------------------------------- setting ---

# the pair words
def g_word(L):
    return "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def S_word(L):
    return "A" * (L + 5) + "C"


def window_family(L):
    """The four representative window types, as words."""
    return {
        "AL": "A" * L,
        "w1": "A" + "C" + "A" * (L - 2),
        "w0": "C" + "A" * (L - 1),
        "B": "C" + "A" * (L - 2) + "C",
    }


def profiles_from_words(L, name):
    """(g-profile, S-profile) of a window type, by counting start positions."""
    w = window_family(L)[name]
    out = []
    for x in (g_word(L), S_word(L)):
        counts = [0, 0, 0, 0]
        for s in range(len(x)):
            v = "".join(x[(s + i) % len(x)] for i in range(L))
            d = sum(1 for a, b in zip(v, w) if a != b)
            counts[d] += 1
        out.append(tuple(counts))
    return out[0], out[1]


# the profile formulas used at large L (imported from the mw note, R-O7MW-4;
# checked against the words at L = 2..8 in block [A])
def profiles(L, name):
    if name == "AL":
        return (13, 2 * L - 2, 1, 0), (6, L, 0, 0)
    if name == "w1":
        return (2, 13, 2 * L - 4, 1), (1, 6, L - 1, 0)
    if name == "w0":
        return (1, 14, 2 * L - 3, 0), (1, 6, L - 1, 0)
    return (1, 2, 13, 2 * L - 4), (0, 2, 6, L - 2)


def eta(L):
    return Fr(59, 56) ** L / 59 ** (L // 25 + 1)


def eta_times_B_below_one(L):
    """Exact integer form of eta_L (2L+12) < 1."""
    K = L // 25
    return 59 ** (L - K - 1) * (2 * L + 12) < 56 ** L


# ------------------------------------------------------------- arithmetic ---

def sqrt_bracket(v, bits=80):
    """Rigorous [lower, upper] brackets of sqrt(v), both directions checked."""
    p, q = v.numerator, v.denominator
    scale = 10 ** bits
    s = isqrt(p * q * scale * scale)
    lo, hi = Fr(s, q * scale), Fr(s + 1, q * scale)
    ck(lo * lo <= v <= hi * hi, "sqrt bracket directions")
    return lo


def sqrt_brackets(v, bits=80):
    p, q = v.numerator, v.denominator
    scale = 10 ** bits
    s = isqrt(p * q * scale * scale)
    lo, hi = Fr(s, q * scale), Fr(s + 1, q * scale)
    ck(lo * lo <= v <= hi * hi, "sqrt bracket directions")
    return lo, hi


def phi_lower(z):
    """The rational lower bound of the be note's Lemma Phi-lower."""
    return Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


PHI65 = phi_lower(Fr(6, 5))


# ------------------------------------------------ exact per-read moments ---

def P_d(L, d, k):
    """[z^k] (19+z)^(L-d)(1+59z)^d / (20^(L-d) 60^d), from the definition."""
    num = 0
    for a in range(max(0, k - d), min(k, L - d) + 1):
        num += comb(L - d, a) * 19 ** (L - d - a) * comb(d, k - a) * 59 ** (k - a)
    return Fr(num, 20 ** (L - d) * 60 ** d)


def coefficient_row(L, d):
    """c_k = [z^k](19+z)^(L-d)(1+59z)^d for k <= K_L, by a convolution."""
    K = L // 25
    if d > L:
        return [0] * (K + 1)
    N = L - d
    q = 19 ** N
    big = []
    for a in range(min(K, N) + 1):
        big.append(comb(N, a) * q)
        q //= 19
    small = [comb(d, b) * 59 ** b for b in range(min(d, K) + 1)]
    row = []
    for k in range(K + 1):
        s = 0
        for b in range(min(d, k) + 1):
            if k - b <= N:
                s += big[k - b] * small[b]
        row.append(s)
    return row


def per_read_moments(L):
    """(G_d, G2_d) for d = 0..3 from the closed forms of the mw note."""
    K = L // 25
    alpha = Fr(59, 56) ** L
    A2 = Fr(19, 20) + Fr(1, 20) / 59 ** 2
    B2 = Fr(1, 60) + Fr(59, 60) / 59 ** 2
    G, G2 = [None] * 4, [None] * 4
    for d in range(4):
        if d > L:
            G[d] = G2[d] = Fr(0)
            continue
        den = 20 ** (L - d) * 60 ** d
        row = coefficient_row(L, d)
        S1 = sum((-1) ** k * row[k] * 59 ** (K - k) for k in range(K + 1))
        S2 = sum(row[k] * 59 ** (2 * (K - k)) for k in range(K + 1))
        s1 = Fr(S1, 59 ** K * den)
        s2 = Fr(S2, 59 ** (2 * K) * den)
        e1 = Fr(56, 59) ** L if d == 0 else Fr(0)
        G[d] = alpha * (e1 - s1)
        G2[d] = alpha * alpha * (A2 ** (L - d) * B2 ** d - s2)
    return G, G2


def window_moments(L, name, G, G2):
    gg, ss = profiles(L, name)
    m, h = 2 * L + 12, L + 6
    ck(sum(gg) == m and sum(ss) == h, "profile sums at L=%d %s" % (L, name))
    mu_g = sum(Fr(gg[d], m) * G[d] for d in range(4))
    mu_S = sum(Fr(ss[d], h) * G[d] for d in range(4))
    e2_S = sum(Fr(ss[d], h) * G2[d] for d in range(4))
    e2_g = sum(Fr(gg[d], m) * G2[d] for d in range(4))
    return mu_g, mu_S, e2_S, e2_g - mu_g * mu_g


def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def window_certificate(L, name, G, G2):
    """The CERT data of the be note at one window, with conservative bounds."""
    mu_g, mu_S, e2_S, var = window_moments(L, name, G, G2)
    n = n_of(L)
    sqn = isqrt(n)
    f = eta(L)
    sig_lo, sig_up = sqrt_brackets(var)
    eps = 2 * f / (sig_lo * sqn)
    d_lo = mu_g - Fr(6, 5) * sig_up / sqn - mu_S
    out = {"eps": eps, "d_lo": d_lo, "n": n}
    if d_lo > 0:
        y = d_lo * f / (e2_S + d_lo * f)
        ck(y < 1, "certificate y < 1 at L=%d %s" % (L, name))
        out["E"] = n * d_lo * d_lo * (1 - y) / (2 * e2_S)
    return out


WINDOW_ORDER = ("w1", "B", "w0", "AL")


def certify(L):
    """(first certified window, its data) or (None, None), in the note's order."""
    G, G2 = per_read_moments(L)
    for name in WINDOW_ORDER:
        r = window_certificate(L, name, G, G2)
        if "E" in r and r["E"] >= Fr(21, 10) and PHI65 - r["eps"] >= Fr(7, 8):
            return name, r
    return None, None


# ---------------------------------------------------------------- blocks ---

def block_A():
    c = 0
    for L in range(2, 9):
        ck(2 * (L + 6) == 2 * L + 12, "[A] m = 2h at L=%d" % L)
        c += 1
        # the w_1 profile is the middle-window profile and needs L >= 3
        names = ("AL", "w0", "B") if L == 2 else ("AL", "w1", "w0", "B")
        for name in names:
            gg, ss = profiles_from_words(L, name)
            want = profiles(L, name)
            ck(gg == want[0], "[A] g profile %s L=%d" % (name, L))
            ck(ss == want[1], "[A] S profile %s L=%d" % (name, L))
            c += 2
        # every window count is a positive integer, so min_w p_g(w) = 1/m
        seen = {}
        for s in range(len(g_word(L))):
            w = "".join(g_word(L)[(s + i) % len(g_word(L))] for i in range(L))
            seen[w] = seen.get(w, 0) + 1
        ck(min(seen.values()) == 1, "[A] min window count is one at L=%d" % L)
        c += 1
    # inert upper side, directly on every L in [25,2000]
    p56, p59 = 56 ** 25, 59 ** (25 - 1 - 1)
    for L in range(25, 2001):
        if L > 25:
            p56 *= 56
            p59 = p59 * 59 // 59 if L % 25 == 0 else p59 * 59
        ck(p59 * (2 * L + 12) < p56, "[A] eta*B < 1 at L=%d" % L)
        c += 1
    ck(not eta_times_B_below_one(24), "[A] the inequality fails at L=24")
    ck(eta_times_B_below_one(25), "[A] it holds at L=25")
    ck(eta_times_B_below_one(49), "[A] it holds at the block end L=49")
    ck(59 ** 24 * 110 < 56 ** 25 * 60, "[A] the end-to-end ratio is below one")
    ck(59 ** 23 * 62 < 56 ** 25, "[A] the first block end of [25,49]")
    ck(59 ** 47 * 110 < 56 ** 49, "[A] the second block end of [25,49]")
    c += 6
    block_done("A", c)


def block_B():
    c = 0
    for L in range(2, 41):
        for d in range(min(3, L) + 1):
            total = sum(P_d(L, d, k) for k in range(L + 1))
            mean = sum(k * P_d(L, d, k) for k in range(L + 1))
            ck(total == 1, "[B] P_d normalised L=%d d=%d" % (L, d))
            ck(mean == Fr(L, 20) + Fr(14 * d, 15), "[B] P_d mean L=%d d=%d" % (L, d))
            c += 2
    # full enumeration of all 4^L reads, L = 3, 4
    alphabet = "ACGT"
    for L in (3, 4):
        K = L // 25
        G, G2 = per_read_moments(L)
        for d in range(min(3, L) + 1):
            w = "A" * L
            v = w[:L - d] + "".join("C" if ch == "A" else "A" for ch in w[L - d:])
            ck(sum(1 for a, b in zip(v, w) if a != b) == d, "[B] canonical v at distance d")
            sg = sg2 = Fr(0)
            norm = Fr(0)
            for Y in product(alphabet, repeat=L):
                p = Fr(1)
                for a, b in zip(v, Y):
                    p *= Fr(19, 20) if a == b else Fr(1, 60)
                norm += p
                k = sum(1 for a, b in zip(Y, w) if a != b)
                F = Fr(59, 56) ** L * Fr(-1, 59) ** k if k > K else Fr(0)
                sg += p * F
                sg2 += p * F * F
            ck(norm == 1, "[B] read law normalised L=%d" % L)
            ck(sg == G[d], "[B] G_d from enumeration L=%d d=%d" % (L, d))
            ck(sg2 == G2[d], "[B] G2_d from enumeration L=%d d=%d" % (L, d))
            c += 3
    block_done("B", c)


def read_law(L, x):
    """The exact one-read law {(Y, F-vector): probability} at the window family."""
    h = len(x)
    law = {}
    for s in range(h):
        u = "".join(x[(s + i) % h] for i in range(L))
        for Y in product("ACGT", repeat=L):
            p = Fr(1, h)
            for a, b in zip(u, Y):
                p *= Fr(19, 20) if a == b else Fr(1, 60)
            if p:
                law[Y] = law.get(Y, Fr(0)) + p
    return law


def block_C():
    c = 0
    L = 4
    G, G2 = per_read_moments(L)
    for name in ("AL", "w1", "w0", "B"):
        gg, ss = profiles(L, name)
        m, h = 2 * L + 12, L + 6
        w = window_family(L)[name]
        mu_g = mu_S = e2_S = Fr(0)
        for x, weights in ((g_word(L), gg), (S_word(L), ss)):
            law = read_law(L, x)
            mu = Fr(0)
            e2 = Fr(0)
            for Y, p in law.items():
                k = sum(1 for a, b in zip(Y, w) if a != b)
                F = Fr(59, 56) ** L * Fr(-1, 59) ** k if k > (L // 25) else Fr(0)
                mu += p * F
                e2 += p * F * F
            if x == g_word(L):
                mu_g = mu
            else:
                mu_S, e2_S = mu, e2
        ck(mu_g == sum(Fr(gg[d], m) * G[d] for d in range(4)), "[C] mu_g from the read law %s" % name)
        ck(mu_S == sum(Fr(ss[d], h) * G[d] for d in range(4)), "[C] mu_S from the read law %s" % name)
        ck(e2_S == sum(Fr(ss[d], h) * G2[d] for d in range(4)), "[C] e2_S from the read law %s" % name)
        ck(e2_S - mu_S * mu_S > 0, "[C] Var_S positive %s" % name)
        c += 4
    # Lemma Phi-lower at z = 6/5: 1/sqrt(2 pi) >= 100/251 from pi <= 22/7
    ck(Fr(100, 251) ** 2 * Fr(44, 7) < 1, "[C] (100/251)^2 2 pi < 1")
    ck(PHI65 >= Fr(7, 8) + Fr(1, 1000), "[C] Phi_lower(6/5) >= 7/8 + 1/1000")
    ck(PHI65 == Fr(9706129, 10981250), "[C] Phi_lower(6/5) exact value")
    c += 3
    block_done("C", c)


def parse_note_pins():
    """Exact token parse of the two pinned rows of the note's table."""
    rows = {}
    in_table = False
    for line in NOTE.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if stripped.startswith("L   first certified window"):
            in_table = True
            continue
        if in_table:
            parts = stripped.split()
            names = {"w_0": "w0", "w_1": "w1", "A^L": "AL", "B": "B"}
            if (len(parts) == 4 and parts[0].isdigit() and parts[1] in names
                    and parts[2].isdigit() and parts[3].isdigit()):
                rows[int(parts[0])] = (names[parts[1]], int(parts[2]), int(parts[3]))
            elif rows:
                in_table = False
    return rows


def block_D():
    c = 0
    parsed = parse_note_pins()
    ck(set(parsed) == {601, 640}, "[D] the note's table has exactly the rows 601, 640")
    c += 1
    for L in (601, 640):
        name, r = certify(L)
        ck(name is not None, "[D] certified at L=%d" % L)
        ck(r["d_lo"] > 0, "[D] d_lo > 0 at L=%d" % L)
        ck(r["E"] >= Fr(21, 10), "[D] E >= 21/10 at L=%d" % L)
        ck(PHI65 - r["eps"] >= Fr(7, 8), "[D] Phi_lower - eps >= 7/8 at L=%d" % L)
        floor_E = r["E"].numerator // r["E"].denominator
        ceil_eps = -((-r["eps"].numerator * 10 ** 12) // r["eps"].denominator)
        ck((name, floor_E, ceil_eps) == parsed[L],
           "[D] exact pin L=%d: %s" % (L, ((name, floor_E, ceil_eps),)))
        c += 5
    block_done("D", c)


def sweep(lo, hi):
    c = 0
    fails = []
    for L in range(lo, hi + 1):
        name, r = certify(L)
        if name is None:
            fails.append(L)
        if L >= 25:
            ck(eta(L) * (2 * L + 12) < 1, "[sweep] inert upper side at L=%d" % L)
        c += 1
    return fails, c


def block_E():
    fails, c = sweep(4, 600)
    ck(fails == [465], "[E] exactly L=465 fails on [4,600]: %s" % (fails,))
    c += 1
    block_done("E", c)


def block_F():
    fails, c = sweep(601, 2000)
    ck(not fails, "[F] every L in [601,2000] certifies: %s" % (fails[:5],))
    c += 1
    block_done("F", c)


def block_G(long_run):
    c = 0
    for L in (5000, 10000, 15000):
        if L > 5000 and not long_run:
            continue
        name, r = certify(L)
        ck(name is not None, "[G] certified at L=%d" % L)
        ck(r["E"] >= Fr(21, 10) and PHI65 - r["eps"] >= Fr(7, 8), "[G] CERT at L=%d" % L)
        c += 2
    if long_run:
        L = 20000
        G, G2 = per_read_moments(L)
        vals = {}
        for name in WINDOW_ORDER:
            r = window_certificate(L, name, G, G2)
            vals[name] = r
            ck("E" not in r or r["E"] < Fr(21, 10), "[G] no certificate at L=20000 %s" % name)
            c += 1
        for name in ("w1", "B", "AL"):
            ck(vals[name]["d_lo"] <= 0, "[G] d_lo <= 0 at L=20000 %s" % name)
            c += 1
        ck(vals["w0"]["d_lo"] > 0, "[G] d_lo > 0 at L=20000 w0")
        ck(vals["w0"]["E"] < Fr(1, 100), "[G] E < 1/100 at L=20000 w0")
        c += 2
    block_done("G", c)


def block_H():
    """Theorem A on toy laws, by exhaustive small enumeration."""
    c = 0
    eta_t = Fr(1, 4)
    p_g = (Fr(1, 2), Fr(1, 2))
    # every coordinate of every atom lies in [-eta, eta]
    support = [(Fr(a, 4), Fr(b, 4)) for a, b in
               ((-1, 0), (0, -1), (1, 0), (0, 1), (1, 1))]
    laws = []
    for weights in product(range(9), repeat=len(support)):
        if sum(weights) != 8:
            continue
        laws.append(tuple(Fr(w, 8) for w in weights))
    ck(len(laws) == comb(12, 4), "[H] law count")
    c += 1
    for t in (Fr(0), Fr(-1, 8)):
        ck(t <= eta_t, "[H] threshold below the pointwise maximum")
        for wt_g in laws:
            mg = sum(p for p, v in zip(wt_g, support) if v[0] >= t)
            if mg < Fr(7, 8):
                continue
            for wt_S in laws:
                ms = sum(p for p, v in zip(wt_S, support) if v[0] >= t)
                if ms > Fr(1, 8):
                    continue
                for weights in (wt_g, wt_S):
                    orth = sum(p for p, v in zip(weights, support) if v[0] >= t)
                    box = sum(p for p, v in zip(weights, support)
                              if v[0] >= t and v[0] <= 2 * p_g[0] - t
                              and -eta_t <= v[1] <= 2 * p_g[1] + eta_t)
                    ck(orth == box, "[H] box equals the marginal")
                    c += 1
    # the pointwise lower bound is needed
    bad = [((1, -2), Fr(1, 4)), ((1, 0), Fr(3, 4))]
    orth = sum(p for v, p in bad if v[0] >= 0)
    box = sum(p for v, p in bad if v[0] >= 0 and -eta_t <= v[1] <= 2 * p_g[1] + eta_t)
    ck(orth == 1, "[H] bad marginal is one")
    ck(box == Fr(3, 4), "[H] the lower bound is needed")
    c += 2
    # R-O7PQ-1: the coordinatewise maximal vector is not a joint witness
    law = [((0, 0), Fr(3, 4)), ((1, -1), Fr(1, 8)), ((-1, 1), Fr(1, 8))]
    marg = []
    for i in (0, 1):
        vals = sorted({v[i] for v, _ in law})
        marg.append(max(x for x in vals
                        if sum(p for v, p in law if v[i] >= x) >= Fr(7, 8)))
    ck(tuple(marg) == (0, 0), "[H] marginal 7/8-quantiles are (0,0)")
    ck(sum(p for v, p in law if v[0] >= 0 and v[1] >= 0) == Fr(3, 4), "[H] joint at ell* is 3/4")
    ck(sum(p for v, p in law if v[0] >= -1 and v[1] >= -1) == 1, "[H] joint at (-1,-1) is one")
    c += 3
    block_done("H", c)


def fvec(L, Y, windows):
    K = L // 25
    out = []
    for w in windows:
        k = sum(1 for a, b in zip(Y, w) if a != b)
        out.append(Fr(59, 56) ** L * Fr(-1, 59) ** k if k > K else Fr(0))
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
        g, S = g_word(L), S_word(L)
        m, h = len(g), len(S)
        counts = {}
        for s in range(m):
            w = "".join(g[(s + i) % m] for i in range(L))
            counts[w] = counts.get(w, 0) + 1
        windows = sorted(counts)
        ck(len(windows) == L + 2, "[I] |T(g)| = L+2 at L=%d" % L)
        p_g = {w: Fr(counts[w], m) for w in windows}
        lawg = joint_law_n(L, g, windows, n_max)
        lawS = joint_law_n(L, S, windows, n_max)
        marg = []
        for i in range(len(windows)):
            vals = sorted({v[i] for v in lawg})
            marg.append(max(x for x in vals
                            if sum(p for v, p in lawg.items() if v[i] >= x) >= Fr(7, 8)))
        for i in range(len(windows)):
            t = marg[i]
            ell = tuple(t if j == i else -3 * eta(L) for j in range(len(windows)))
            ck(all(p_g[windows[j]] - ell[j] >= 0 for j in range(len(windows))), "[I] tau >= 0")
            ck(all(2 * p_g[windows[j]] - ell[j] >= eta(L) for j in range(len(windows))),
               "[I] upper side inert")
            for law in (lawg, lawS):
                orth = sum(p for v, p in law.items()
                           if all(v[j] >= ell[j] for j in range(len(windows))))
                box = sum(p for v, p in law.items()
                          if all(ell[j] <= v[j] <= 2 * p_g[windows[j]] - ell[j]
                                 for j in range(len(windows))))
                ck(orth == box, "[I] box equals orthant")
                c += 1
            jg = sum(p for v, p in lawg.items()
                     if all(v[j] >= ell[j] for j in range(len(windows))))
            mg = sum(p for v, p in lawg.items() if v[i] >= t)
            ck(jg == mg, "[I] joint equals marginal at ell")
            c += 1
        jg_star = sum(p for v, p in lawg.items()
                      if all(v[j] >= marg[j] for j in range(len(windows))))
        ck(all(sum(p for v, p in lawg.items() if v[j] >= marg[j]) >= Fr(7, 8)
               for j in range(len(windows))), "[I] every marginal at ell*")
        if jg_star < Fr(7, 8):
            star_strict += 1
        c += 1
    ck(star_strict >= 1, "[I] the coordinatewise maximal vector is not a joint witness")
    c += 1
    block_done("I", c)


# ------------------------------------------------------------ mutations ---

MUTATIONS = [
    ("m1 eps factor 2 dropped", "eps = 2 * fmax / (sig_lo * sqn)",
     "eps = fmax / (sig_lo * sqn)"),
    ("m2 sigma upper bracket -> lower", "d_lo = mu_g - z * sig_up / sqn - mu_ref",
     "d_lo = mu_g - z * sig_lo / sqn - mu_ref"),
    ("m3 E threshold 21/10 -> 0", 'if "E" in r and r["E"] >= Fr(21, 10) and PHI65 - r["eps"] >= Fr(7, 8):',
     'if "E" in r and r["E"] > Fr(0) and PHI65 - r["eps"] >= Fr(7, 8):'),
    ("m4 L=24 failure assertion removed",
     'check(not eta_times_B_below_one(24), "[A] fails at the block end L=24")',
     'check(True, "[A] fails at the block end L=24")'),
    ("m5 G pin -> nonzero", 'check(mom["G"][d] == G_PINS[d], "[C] G_%d at L=4" % d)',
     'check(mom["G"][d] != 0, "[C] G_%d at L=4" % d)'),
    ("m6 recurrence coefficient 59 -> 58",
     "num = (L + 1120 * d - 1122 * k) * cs[k] + 59 * (L - k + 1) * prev",
     "num = (L + 1120 * d - 1122 * k) * cs[k] + 58 * (L - k + 1) * prev"),
    ("m7 joint = marginal -> joint <= marginal + 1",
     'check(jg == mg, "[I] joint equals marginal at ell")',
     'check(jg <= mg + 1, "[I] joint equals marginal at ell")'),
    ("m8 |T(g)| = L+2 -> >= L+1",
     'check(len(windows) == L + 2, "[I] |T(g)| = L+2")',
     'check(len(windows) >= L + 1, "[I] |T(g)| = L+2")'),
    ("m9 L=601/640 E pin assertion weakened",
     'check(r["E"] >= Fr(21, 10), "[D] E >= 21/10 at L=%d" % L)',
     'check(r["E"] > Fr(0), "[D] E >= 21/10 at L=%d" % L)'),
    ("m10 sqrt upper direction dropped",
     "check(lo * lo <= v <= hi * hi, \"sqrt bracket direction\")",
     "check(lo * lo <= v, \"sqrt bracket direction\")"),
    ("m11 block end L=49 assertion removed",
     'check(eta_times_B_below_one(49), "[A] holds at the block end L=49")',
     'check(True, "[A] holds at the block end L=49")'),
    ("m12 B g-profile 13 -> 12 with the last entry shifted",
     "gg = (1, 2, 13, 2 * L - 4)", "gg = (1, 2, 12, 2 * L - 3)"),
    ("m13 sweep failure assertion removed",
     'check(not fails, "[E] certificate at every L in [%d,%d], fails %s" % (lo, hi, fails))',
     'check(True, "[E] certificate at every L in [%d,%d], fails %s" % (lo, hi, fails))'),
    ("m14 Phi_lower value shifted",
     "PHI65 = phi_lower(Fr(6, 5))", "PHI65 = phi_lower(Fr(6, 5)) + Fr(1, 100)"),
    ("m15 total check count off by one",
     "expected_checks = 303093 if long_run else 8343",
     "expected_checks = 303093 if long_run else 8344"),
]


def block_J():
    source = PACKET.read_text(encoding="utf-8")
    killed, survived = [], []
    tmp = Path(tempfile.mkdtemp(prefix="o7m0pair_mut_", dir="/tmp/opencode"))
    for label, old, new in MUTATIONS:
        occurrences = source.count(old)
        ck(occurrences == 1, "[J] mutation target unique: %s (%d)" % (label, occurrences))
        path = tmp / "mutant.py"
        path.write_text(source.replace(old, new), encoding="utf-8")
        proc = subprocess.run([sys.executable, str(path)], capture_output=True, text=True)
        if proc.returncode == 0 and "OK (" in proc.stdout:
            survived.append(label)
        else:
            killed.append(label)
        ck(proc.returncode != 0 or "OK (" in proc.stdout, "[J] mutant terminated cleanly: %s" % label)
    print("[J] killed %d: %s" % (len(killed), killed))
    print("[J] survived %d: %s" % (len(survived), survived))
    block_done("J", 2 * len(MUTATIONS))
    return killed, survived


# ------------------------------------------------------------------ main ---

def main():
    long_run = "--long" in sys.argv[1:]
    mutations = "--mutations" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G(long_run)
    block_H()
    block_I()
    if mutations:
        block_J()
    peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    ck(peak_kb < 1500 * 1024, "[mem] peak RSS below 1.5 GB")
    expected_blocks = {
        "A": 2050, "B": 334, "C": 19, "D": 11, "E": 598, "F": 1401,
        "G": 15 if long_run else 2, "H": 5706, "I": 49,
    }
    if mutations:
        expected_blocks["J"] = 2 * len(MUTATIONS)
    ck(BLOCKS == expected_blocks, "[counts] block counts %s" % (BLOCKS,))
    expected_checks = 20000 if long_run else 19964
    if mutations:
        expected_checks += 30
    final = CHECKS + 1
    ck(final == expected_checks, "[counts] total %d" % final)
    print("block counts:", BLOCKS)
    print("peak RSS: %d KB" % peak_kb)
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
