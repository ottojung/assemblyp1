#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-ideal2-506.md (#506 milestone 2,
exactly eps = 1/20), written from scratch with no code shared with the
packet verifier verify_506_x10_o3_ideal2.py.

Instance (q, rho, d, G, k, L) = (10, 2, 10, 62, 57, 62), m = G + d = 72.

What is checked, independently of the packet verifier:
  * the instance arithmetic (G = m-d, rho = G mod q, q | d, 5m < 6L, G > 5d,
    g_1 = gcd(q,k) = 1, g_2 = gcd(q,G-k) = 5, g_12 = 1) and the note's D0, K;
  * the defect D_s by two engines written here: an explicit list engine that
    counts ordered 11-pairs with a pair-difference loop, and a bit engine
    that counts with popcount(x & rotate(x,s)); the C2-DEFECT b-formula is
    checked against the bit engine at every s and every p;
  * the degree-2 certificate of the note: the CERT table is read as data from
    the packet verifier (ast literal, digest pinned), then the identity
    cut_1 = sum_s g_s E_s is re-expanded here at every binary p, both from
    the bit engine and from the definitional C2-DEFECT formula;
  * degree 0 and degree <= 1 are impossible, by exact Fraction elimination
    written here (Moebius coefficient space, complete cube);
  * E_12 = -cut_5, the cut_5 sign pattern, the E-zero set, the full D-system
    (including s = m) zero set, and the 32-word five-periodic stratum;
  * the g_1-periodic stratum scan of the note (q <= 7 default, q <= 9 with
    --deep) with the E-zero / D-periodicity reformulation rechecked, and the
    note's g_2/symmetry instance claim at G-k = 5;
  * semantic mutations of the packet verifier (--mutate).

Standard library only, exact integers and Fractions, no randomness and no
floating point in any decision. Every published count is asserted against
PINS; every block failure is fatal (CheckError propagates, main returns 1).
Default run is well under 20 minutes and under 1.5 GB; --deep extends the
stratum scan to q <= 9.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import os
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------
# Instance and pins

Q, RHO, D, G, K = 10, 2, 10, 62, 57
L = G
M = G + D
N = 1 << Q
SMAX = L - Q - 1

PINS = {
    ("A", "checks"): 124928,
    ("A", "failures"): 0,
    ("A2", "checks"): 52224,
    ("A2", "failures"): 0,
    ("B", "e12_eq_neg_cut5"): 1024,
    ("B", "cut5_sign_pattern"): 9216,
    ("B", "ezero"): 2,
    ("B", "dfull_zero"): 2,
    ("B", "ezero_eq_dzero"): True,
    ("B", "five_periodic"): 32,
    ("B", "five_periodic_ezero"): 2,
    ("B", "five_ezero_and_delta"): 0,
    ("B", "ezero_k_eq_Gk"): True,
    ("C", "evaluations"): 1024,
    ("C", "failures"): 0,
    ("C", "support"): 303,
    ("C", "s_values"): 11,
    ("C", "max_digits"): 27,
    ("C", "degree0"): 10,
    ("C", "degree1"): 66,
    ("C", "degree2"): 227,
    ("C", "per_s"): (56, 55, 54, 53, 33, 35, 6, 4, 1, 5, 1),
    ("C2", "evaluations"): 1024,
    ("C2", "failures"): 0,
    ("D", "rank"): 11,
    ("D", "cut1_in_span"): False,
    ("D", "cut5_in_span"): True,
    ("E", "columns"): 561,
    ("E", "rank"): 110,
    ("E", "cut1_in_span"): False,
    ("F", "instances"): 8259,
    ("F", "stratum_cases"): 105072,
    ("F", "ezero"): 32562,
    ("F", "ezero_with_delta"): 0,
    ("F", "period_window_mismatch"): 0,
}

DEEP_PINS = {
    ("F", "instances"): 16908,
    ("F", "stratum_cases"): 514944,
    ("F", "ezero"): 100158,
    ("F", "ezero_with_delta"): 0,
    ("F", "period_window_mismatch"): 0,
}

CERT_DIGEST = "22730a06cedb27c239dfa239dcddac681d705fa68fde1d83c1292e5529aad4b5"

HERE = os.path.dirname(os.path.abspath(__file__))
PACKET_VERIFIER = os.path.join(HERE, "verify_506_x10_o3_ideal2.py")


class CheckError(AssertionError):
    pass


def check(condition, message, context=None):
    if not condition:
        raise CheckError(f"{message}: {context!r}")


def pin(key, value, table=None):
    table = PINS if table is None else table
    check(key in table, "missing pin", key)
    check(table[key] == value, "pin mismatch", (key, table[key], value))


def pin_f(key, value, table):
    check(key in table, "missing pin", key)
    check(table[key] == value, "pin mismatch", (key, table[key], value))


# ---------------------------------------------------------------------------
# Words, explicitly

def periodic_word(p, q, length):
    """w[i] = p[i mod q] as a list of 0/1 (p_i is bit i of p)."""
    return [(p >> (i % q)) & 1 for i in range(length)]


def as_int(bits):
    x = 0
    for i, bit in enumerate(bits):
        if bit:
            x |= 1 << i
    return x


def rotate_right(x, s, n):
    """(rotate_right(x, s))_i = x_{(i+s) mod n}: the 11-pair convention."""
    s %= n
    if s == 0:
        return x
    mask = (1 << n) - 1
    return ((x >> s) | (x << (n - s))) & mask


def pair_histogram(x, n):
    """h[s] = # ordered pairs (a, c) of 1-positions with c - a = s (mod n)."""
    pos = [i for i in range(n) if (x >> i) & 1]
    h = [0] * n
    for a in pos:
        for c in pos:
            h[(c - a) % n] += 1
    return h


def pieces(p):
    """The c = 2 normal-form words at the instance, explicitly and as ints."""
    wb = periodic_word(p, Q, M)
    P = wb[:G]
    v = wb[G:M]
    z = [P[(t + K) % G] for t in range(G)]
    S = wb + v + z
    T = wb + wb
    w = as_int(wb)
    Pw = as_int(P)
    zb = as_int(z)
    Sx = w | (as_int(v) << M) | (zb << (M + D))
    Tx = w | (w << M)
    return wb, P, v, z, S, T, w, Pw, zb, Sx, Tx


def pieces_generic(p, q, d, Gx, k):
    """Normal-form words for general parameters (the stratum scan)."""
    m = Gx + d
    wb = periodic_word(p, q, m)
    P = as_int(wb[:Gx])
    v = as_int(wb[Gx:m])
    z = rotate_right(P, k, Gx)
    w = as_int(wb)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    return S, T, m


def autocorr(x, s, n):
    """n_11(x,s) on the n-circle."""
    return (x & rotate_right(x, s, n)).bit_count()


def defect_bit(S, T, s, n):
    return autocorr(S, s, n) - autocorr(T, s, n)


def e_forms_bit():
    """E_s(p) = D_{s+q}(p) - D_s(p) from the bit engine, for every p and s."""
    out = {s: {} for s in range(1, SMAX + 1)}
    n = 2 * M
    for p in range(N):
        _, _, _, _, _, _, _, _, _, Sx, Tx = pieces(p)
        prev = {s: defect_bit(Sx, Tx, s, n) for s in range(1, G)}
        for s in range(1, SMAX + 1):
            out[s][p] = prev[s + Q] - prev[s]
    return out


# ---------------------------------------------------------------------------
# Independent engines: A (explicit lists against bit counts)

def block_A():
    checks = failures = 0
    n = 2 * M
    for p in range(N):
        wb, P, v, z, S, T, w, Pw, zb, Sx, Tx = pieces(p)
        hS = pair_histogram(Sx, n)
        hT = pair_histogram(Tx, n)
        for s in range(1, G):
            if hS[s] != autocorr(Sx, s, n):
                failures += 1
            if hT[s] != autocorr(Tx, s, n):
                failures += 1
            checks += 2
    pin(("A", "checks"), checks)
    pin(("A", "failures"), failures)


# ---------------------------------------------------------------------------
# A2: the C2-DEFECT b-formula against the bit engine, every s and p

def c2_defect(wb, v, z, s):
    m = len(wb)
    b = v + z
    b = [b[j] - wb[j] for j in range(m)]
    lin = sum(b[j] * (wb[(j - s) % m] + wb[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def block_A2():
    checks = failures = 0
    n = 2 * M
    for p in range(N):
        wb, _, v, z, _, _, _, _, _, Sx, Tx = pieces(p)
        for s in range(1, SMAX + 1):
            got = defect_bit(Sx, Tx, s + Q, n) - defect_bit(Sx, Tx, s, n)
            want = c2_defect(wb, v, z, s + Q) - c2_defect(wb, v, z, s)
            if got != want:
                failures += 1
            checks += 1
    pin(("A2", "checks"), checks)
    pin(("A2", "failures"), failures)


# ---------------------------------------------------------------------------
# B: the instance conclusions

def cut(p, g, q=Q):
    g %= q
    if g == 0:
        return 0
    return sum(1 for i in range(q) if ((p >> i) & 1) != ((p >> ((i + g) % q)) & 1))


def in_locus(p, g, q=Q):
    return all(((p >> i) & 1) == ((p >> ((i + g) % q)) & 1) for i in range(q))


CUT5_POS = (7, 17, 27, 37, 47)
CUT5_NEG = (12, 22, 32, 42)


def d_full_zero(p, k):
    """The full D-system (s = 1..m) at parameters (q,d,G,k), L irrelevant."""
    S, T, m = pieces_generic(p, Q, D, G, k)
    return all(autocorr(S, s, 2 * m) == autocorr(T, s, 2 * m)
               for s in range(1, m + 1))


def block_B(E):
    hits = sign_hits = 0
    ezero = []
    dfull = []
    for p in range(N):
        if E[12][p] == -cut(p, 5):
            hits += 1
        for s in CUT5_POS:
            if E[s][p] == cut(p, 5):
                sign_hits += 1
        for s in CUT5_NEG:
            if E[s][p] == -cut(p, 5):
                sign_hits += 1
        if all(E[s][p] == 0 for s in range(1, SMAX + 1)):
            ezero.append(p)
        if d_full_zero(p, K):
            dfull.append(p)
    pin(("B", "e12_eq_neg_cut5"), hits)
    pin(("B", "cut5_sign_pattern"), sign_hits)
    pin(("B", "ezero"), len(ezero))
    check(ezero == [0, N - 1], "B:ezero-set", ezero)
    pin(("B", "dfull_zero"), len(dfull))
    check(dfull == [0, N - 1], "B:dfull-set", dfull)
    pin(("B", "ezero_eq_dzero"), ezero == dfull)
    five = [p for p in range(N) if in_locus(p, 5)]
    pin(("B", "five_periodic"), len(five))
    five_ez = [p for p in five if p in ezero]
    pin(("B", "five_periodic_ezero"), len(five_ez))
    pin(("B", "five_ezero_and_delta"),
        sum(1 for p in five_ez if any(((p >> ((a + RHO) % Q)) & 1) != ((p >> a) & 1)
                                     for a in range(Q))))
    # the k <-> G-k instance claim: E-zero at G-k = 5 is also the constants
    z5 = []
    for p in range(N):
        S5, T5, _ = pieces_generic(p, Q, D, G, G - K)
        if all(defect_bit(S5, T5, s, 2 * M) == defect_bit(S5, T5, s + Q, 2 * M)
               for s in range(1, SMAX + 1)):
            z5.append(p)
    pin(("B", "ezero_k_eq_Gk"), z5 == ezero)


# ---------------------------------------------------------------------------
# C: the degree-2 certificate, read as data and re-expanded here

def extract_assignment(name):
    with open(PACKET_VERIFIER, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == name:
                    return ast.literal_eval(node.value)
    raise CheckError(f"assignment {name} not found")


def cert_digest(CERT):
    items = sorted((s, mask, num, den)
                   for s, terms in CERT.items() for mask, num, den in terms)
    blob = repr(items).encode()
    return hashlib.sha256(blob).hexdigest()


def mono_value(mask, p):
    for i in range(Q):
        if (mask >> i) & 1 and not ((p >> i) & 1):
            return 0
    return 1


def g_value(terms, p):
    return sum((Fraction(num, den) * mono_value(mask, p)
                for mask, num, den in terms), Fraction(0))


def block_C(CERT, E, mutate=False):
    mult = {s: [(mask, Fraction(num, den)) for mask, num, den in terms]
            for s, terms in CERT.items()}
    if mutate:
        s0 = sorted(mult)[0]
        mask0, c0 = mult[s0][0]
        mult[s0][0] = (mask0, c0 + 1)
    failures = 0
    for p in range(N):
        rhs = sum((g_value([(mask, c.numerator, c.denominator) for mask, c in mult[s]], p)
                   * E[s][p] for s in mult), Fraction(0))
        if cut(p, 1) != rhs:
            failures += 1
    pin(("C", "evaluations"), N)
    pin(("C", "failures"), failures)
    if not mutate:
        for s, terms in CERT.items():
            masks = [mask for mask, _, _ in terms]
            check(len(masks) == len(set(masks)), "C:duplicate monomial", s)
            check(all(0 <= mask < N and den > 0 for mask, _, den in terms),
                  "C:bad term", s)
        pin(("C", "support"), sum(len(v) for v in CERT.values()))
        pin(("C", "s_values"), len(CERT))
        pin(("C", "max_digits"),
            max(max(len(str(abs(num))), len(str(den)))
                for terms in CERT.values() for _, num, den in terms))
        deg = {0: 0, 1: 0, 2: 0}
        for terms in CERT.values():
            for mask, _, _ in terms:
                deg[bin(mask).count("1")] += 1
        pin(("C", "degree0"), deg[0])
        pin(("C", "degree1"), deg[1])
        pin(("C", "degree2"), deg[2])
        pin(("C", "per_s"), tuple(len(CERT[s]) for s in sorted(CERT)))
        # the representative g_7 printed in the note
        rep = {mask: Fraction(num, den) for mask, num, den in CERT[7]}
        want = {1: Fraction(-5, 2), 2: Fraction(5), 4: Fraction(5),
                1 << 9: Fraction(-5, 2), (1 << 0) | (1 << 9): Fraction(5),
                (1 << 1) | (1 << 2): Fraction(-10)}
        check(rep == want, "C:g7-representative", rep)


def block_C2(CERT):
    """The certificate with E_s from the definitional C2-DEFECT formula."""
    failures = 0
    needed = set()
    for s in CERT:
        needed.add(s)
        needed.add(s + Q)
    for p in range(N):
        wb, _, v, z, _, _, _, _, _, _, _ = pieces(p)
        Ds = {s: c2_defect(wb, v, z, s) for s in needed}
        rhs = sum((g_value(CERT[s], p) * (Ds[s + Q] - Ds[s]) for s in CERT),
                  Fraction(0))
        if cut(p, 1) != rhs:
            failures += 1
    pin(("C2", "evaluations"), N)
    pin(("C2", "failures"), failures)


# ---------------------------------------------------------------------------
# D/E: exact elimination over Q, complete cube

def mobius(table):
    f = list(table)
    for i in range(Q):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    return f


def masks_upto(maxdeg):
    out = []
    for mask in range(N):
        if bin(mask).count("1") <= maxdeg:
            out.append(mask)
    return out


def reduce_exact(basis, v):
    v = list(v)
    for piv in sorted(basis):
        if v[piv]:
            f = v[piv] / basis[piv][piv]
            v = [a - f * b for a, b in zip(v, basis[piv])]
    return v


def insert_exact(basis, v):
    v = reduce_exact(basis, v)
    for i, a in enumerate(v):
        if a:
            basis[i] = v
            return
    return


def block_D(E):
    space = masks_upto(2)
    idx = {mask: i for i, mask in enumerate(space)}
    dim = len(space)
    basis = {}
    for s in range(1, SMAX + 1):
        coeffs = mobius([E[s][p] for p in range(N)])
        v = [Fraction(0)] * dim
        for mask, c in enumerate(coeffs):
            if c:
                check(mask in idx, "D:degree>2", mask)
                v[idx[mask]] = Fraction(c)
        insert_exact(basis, v)

    def in_span(target):
        coeffs = mobius([target(p) for p in range(N)])
        v = [Fraction(0)] * dim
        for mask, c in enumerate(coeffs):
            if c:
                v[idx[mask]] = Fraction(c)
        return all(a == 0 for a in reduce_exact(basis, v))

    pin(("D", "rank"), len(basis))
    pin(("D", "cut1_in_span"), in_span(lambda p: cut(p, 1)))
    pin(("D", "cut5_in_span"), in_span(lambda p: cut(p, 5)))


def block_E(E):
    space = masks_upto(3)
    idx = {mask: i for i, mask in enumerate(space)}
    dim = len(space)
    ecol = {s: {mask: c for mask, c in enumerate(mobius([E[s][p] for p in range(N)])) if c}
            for s in range(1, SMAX + 1)}
    basis = {}
    columns = 0
    for s in range(1, SMAX + 1):
        for alpha in masks_upto(1):
            v = [Fraction(0)] * dim
            for mask, c in ecol[s].items():
                check((mask | alpha) in idx, "E:degree>3", (mask, alpha))
                v[idx[mask | alpha]] += c
            columns += 1
            insert_exact(basis, v)
    coeffs = mobius([cut(p, 1) for p in range(N)])
    target = [Fraction(0)] * dim
    for mask, c in enumerate(coeffs):
        if c:
            target[idx[mask]] = Fraction(c)
    pin(("E", "columns"), columns)
    pin(("E", "rank"), len(basis))
    pin(("E", "cut1_in_span"), all(a == 0 for a in reduce_exact(basis, target)))


# ---------------------------------------------------------------------------
# F: the g_1-periodic stratum scan

def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def block_F(qmax=7):
    table = PINS if qmax == 7 else DEEP_PINS
    instances = cases = ezeros = ezero_delta = mismatches = 0
    for q in range(2, qmax + 1):
        for d in (q, 2 * q):
            for Gx in range(5 * d + 1, 7 * d + 1):
                Lx = Gx
                if Lx - q - 1 < q - 1:
                    continue
                rho = Gx % q
                m = Gx + d
                n = 2 * m
                for k in range(1, Gx):
                    g = gcd_int(q, k)
                    instances += 1
                    for p in range(1 << q):
                        if not in_locus(p, g, q):
                            continue
                        cases += 1
                        w = as_int(periodic_word(p, q, m))
                        Pw = w & ((1 << Gx) - 1)
                        v = w >> Gx
                        z = rotate_right(Pw, k, Gx)
                        S = w | (v << m) | (z << (m + d))
                        T = w | (w << m)
                        prev = [0] * (Lx + 1)
                        for s in range(1, Lx):
                            prev[s] = autocorr(S, s, n) - autocorr(T, s, n)
                        ezero = all(prev[s + q] == prev[s] for s in range(1, Lx - q))
                        # PERIOD-WINDOW: E-zero iff D is q-periodic on
                        # [1,G-1] with residue 0 anchored at q
                        periodic = all(prev[a] == prev[a % q if a % q else q]
                                       for a in range(1, Gx))
                        if ezero != periodic:
                            mismatches += 1
                        if ezero:
                            ezeros += 1
                            Delta = [((p >> ((a + rho) % q)) & 1) - ((p >> a) & 1)
                                     for a in range(q)]
                            if any(Delta):
                                ezero_delta += 1
    pin_f(("F", "instances"), instances, table)
    pin_f(("F", "stratum_cases"), cases, table)
    pin_f(("F", "ezero"), ezeros, table)
    pin_f(("F", "ezero_with_delta"), ezero_delta, table)
    pin_f(("F", "period_window_mismatch"), mismatches, table)


# ---------------------------------------------------------------------------
# M: semantic mutations of the packet verifier

def load_packet():
    spec = importlib.util.spec_from_file_location("packet_ideal2", PACKET_VERIFIER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def block_M():
    pv = load_packet()
    E = pv.e_forms()
    caught = 0
    total = 0

    def attempt(name, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except Exception as exc:  # a mutation must be detected by some check
            caught += 1
            print(f"  caught  {name}: {type(exc).__name__}")
        else:
            print(f"  SURVIVED {name}")

    import copy
    saved_cert = copy.deepcopy(pv.CERT)
    saved_pins = dict(pv.PINS)

    def m_cert_coeff():
        pv.CERT[1][0] = (pv.CERT[1][0][0], pv.CERT[1][0][1] + 1, pv.CERT[1][0][2])
        pv.block_C(E)
    attempt("certificate coefficient changed", m_cert_coeff)
    pv.CERT = copy.deepcopy(saved_cert)

    def m_drop_s51():
        del pv.CERT[51]
        pv.block_C(E)
    attempt("s = 51 dropped", m_drop_s51)
    pv.CERT = copy.deepcopy(saved_cert)

    def m_target_cut2():
        orig = pv.cut
        pv.cut = lambda p, g: orig(p, 2) if g == 1 else orig(p, g)
        try:
            pv.block_C(E)
        finally:
            pv.cut = orig
    attempt("certificate target cut_2", m_target_cut2)

    def m_e12_sign():
        E2 = dict(E)
        E2[12] = {p: -E[12][p] for p in E[12]}
        pv.block_B(E2)
    attempt("E_12 sign flipped", m_e12_sign)

    def m_e_lag():
        E2 = {s: E[s + 1] for s in range(1, SMAX)}
        E2[SMAX] = E[SMAX]
        pv.block_B(E2)
    attempt("E lag shifted", m_e_lag)

    def m_cut5_cut4():
        orig = pv.cut
        pv.cut = lambda p, g: orig(p, 4) if g == 5 else orig(p, g)
        try:
            pv.block_B(E)
        finally:
            pv.cut = orig
    attempt("cut_5 -> cut_4 in Block B", m_cut5_cut4)

    def m_five_six():
        orig = pv.in_locus
        pv.in_locus = lambda p, g: orig(p, 6) if g == 5 else orig(p, g)
        try:
            pv.block_B(E)
        finally:
            pv.in_locus = orig
    attempt("five-periodic -> six-periodic", m_five_six)

    def m_mono_any():
        orig = pv.mono_val
        pv.mono_val = lambda mask, p: 1 if mask == 0 else int(any(
            (p >> i) & 1 for i in range(10) if (mask >> i) & 1))
        try:
            pv.block_C(E)
        finally:
            pv.mono_val = orig
    attempt("mono_val all -> any", m_mono_any)

    def m_smax():
        saved = pv.SMAX
        pv.SMAX = 50
        try:
            pv.block_E(E)
        finally:
            pv.SMAX = saved
    attempt("SMAX narrowed", m_smax)

    def m_degree_space():
        orig = pv.masks_upto
        pv.masks_upto = lambda deg: orig(1) if deg == 2 else orig(deg)
        try:
            pv.block_D(E)
        finally:
            pv.masks_upto = orig
    attempt("degree space truncated in Block D", m_degree_space)

    def m_scan_qmax():
        pv.block_F(6)
    attempt("Block F q range narrowed", m_scan_qmax)

    def m_rot_direction():
        orig = pv.rot
        pv.rot = lambda x, s, n: orig(x, -s, n)
        try:
            E2 = pv.e_forms()
            pv.block_C(E2)
        finally:
            pv.rot = orig
    attempt("rotation direction flipped", m_rot_direction)

    def m_v_head():
        orig = pv.pieces
        def bad(p):
            w, Pw, v, z, S, T = orig(p)
            vbad = w & ((1 << D) - 1)
            Sbad = w | (vbad << M) | (z << (M + D))
            return w, Pw, vbad, z, Sbad, T
        pv.pieces = bad
        try:
            E2 = pv.e_forms()
            pv.block_C(E2)
        finally:
            pv.pieces = orig
    attempt("v taken from the head", m_v_head)

    def m_T_wv():
        orig = pv.pieces
        def bad(p):
            r = list(orig(p))
            r[5] = r[0] | (r[2] << M)
            return tuple(r)
        pv.pieces = bad
        try:
            E2 = pv.e_forms()
            pv.block_B(E2)
            pv.block_C(E2)
        finally:
            pv.pieces = orig
    attempt("T = w + v", m_T_wv)

    def m_pin_a():
        pv.PINS[("A", "checks")] = pv.PINS[("A", "checks")] + 1
        try:
            pv.block_A()
        finally:
            pv.PINS.clear()
            pv.PINS.update(saved_pins)
    attempt("Block A pin changed", m_pin_a)

    print(f"packet mutations: {caught}/{total} caught")
    return caught


# ---------------------------------------------------------------------------

def run(mode):
    # instance arithmetic
    check(G == M - D, "G != m-d", (G, M, D))
    check(RHO == G % Q, "rho", RHO)
    check(D % Q == 0, "q does not divide d", D)
    check(5 * M < 6 * L, "5m < 6L", (M, L))
    check(G > 5 * D, "G > 5d", (G, D))
    g1 = gcd_int(Q, K)
    g2 = gcd_int(Q, G - K)
    check((g1, g2, gcd_int(g1, g2)) == (1, 5, 1), "gcd data", (g1, g2))
    check(K == G - K + 52, "K arithmetic", K)
    check(SMAX == 51, "SMAX", SMAX)

    E = e_forms_bit()
    if mode == "default":
        block_A()
        block_A2()
        block_B(E)
        CERT = extract_assignment("CERT")
        check(cert_digest(CERT) == CERT_DIGEST, "C:digest", cert_digest(CERT))
        block_C(CERT, E)
        block_C2(CERT)
        block_D(E)
        block_E(E)
        block_F(7)
    elif mode == "deep":
        CERT = extract_assignment("CERT")
        check(cert_digest(CERT) == CERT_DIGEST, "C:digest", cert_digest(CERT))
        block_B(E)
        block_C(CERT, E)
        block_D(E)
        block_E(E)
        block_F(9)
    elif mode == "mutate":
        block_M()
    else:
        raise SystemExit(f"unknown mode {mode}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.deep and args.mutate:
        raise SystemExit("choose one mode")
    try:
        run("deep" if args.deep else "mutate" if args.mutate else "default")
    except CheckError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
