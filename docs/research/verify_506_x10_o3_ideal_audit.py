#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-ideal-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for the audit; no code is shared with the packet verifier
verify_506_x10_o3_ideal.py.  The certificate table CERT and the dual table
DUAL1 are DATA under audit, extracted from the packet verifier with ast (the
packet's checking code is never imported or executed here).

The verifier rebuilds the instance (q,rho,d,G,k) = (12,1,12,85,6) from the
definitions of the c = 2 chain, with an independent word-list engine (no bit
tricks), then checks:

  A   the definitional engine against the C2-DEFECT b-formula (all s on a
      subset of words, the certificate lags on every word)
  B   E => D at the instance: E_13 = -cut_6, the E-zero set, the six-periodic
      stratum
  C   the degree-2 certificate cut_1 = sum_s g_s E_s at every binary p, both
      through the engine and through the b-formula, plus every published
      support/height statistic
  D   degree 0: exact Fraction elimination in the multilinear basis, rank and
      non-membership of cut_1 and of D_m
  E   degree 1: the integer dual annihilates all 936 columns and gives 2 on
      cut_1
  K   the boundary-form bookkeeping (dropping s = 68..72)
  M   mutations, including statement-level ones

Every count is asserted against PINS; every block failure is fatal.
"""

from __future__ import annotations

import argparse
import ast
import os
import sys
from fractions import Fraction
from itertools import combinations

# ---------------------------------------------------------------------------
# Instance

Q, RHO, D, G, K = 12, 1, 12, 85, 6
L = G
M = G + D            # 97
N = 1 << Q           # 4096
SMAX = L - Q - 1     # 72
PACKET_VERIFIER = "verify_506_x10_o3_ideal.py"

PINS = {
    # A
    ("A", "full_checks"): 5376,          # 64 words x all 84 lags, engine vs b
    ("A", "full_failures"): 0,
    ("A", "cert_checks"): 106496,         # 4096 words x 13 certificate lags
    ("A", "cert_failures"): 0,
    # B
    ("B", "e13_eq_neg_cut6"): 4096,
    ("B", "ezero"): 2,
    ("B", "six_periodic"): 64,
    ("B", "six_periodic_ezero"): 2,
    # C
    ("C", "evaluations"): 4096,
    ("C", "failures"): 0,
    ("C", "evaluations_b"): 4096,
    ("C", "failures_b"): 0,
    ("C", "support"): 666,
    ("C", "s_values"): 13,
    ("C", "max_digits"): 12,
    ("C", "deg0"): 13,
    ("C", "deg1"): 133,
    ("C", "deg2"): 520,
    ("C", "g1_const"): (735815855, 11710584),
    # D
    ("D", "rank"): 13,
    ("D", "cut1_in_span"): False,
    ("D", "Dm_in_span"): False,
    # E
    ("E", "columns"): 936,
    ("E", "dual_support"): 9,
    ("E", "annihilations"): 936,
    ("E", "value"): 2,
    # R
    ("R", 2147483647): 698,
    ("R", 2147483629): 698,
    ("R", 32003): 698,
    # K (only the s = 72 count is stated in the note; the others are checked
    # for essentiality, i.e. nonzero)
    ("K", "drop72"): 3262,
}

PER_S = {1: 79, 2: 78, 3: 77, 4: 72, 5: 75, 6: 74, 7: 72, 9: 31,
         68: 25, 69: 26, 70: 31, 71: 9, 72: 17}


class AuditError(AssertionError):
    pass


def check(condition, message, context=None):
    if not condition:
        raise AuditError(f"{message}: {context!r}")


def pin(key, value):
    check(key in PINS, "missing pin", key)
    check(PINS[key] == value, "pin mismatch", (key, PINS[key], value))


# ---------------------------------------------------------------------------
# Data under audit: the certificate table and the dual, extracted with ast

def extract(name):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), PACKET_VERIFIER)
    with open(path) as fh:
        tree = ast.parse(fh.read())
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == name:
                    return ast.literal_eval(node.value)
    raise AuditError(f"{name} not found in {PACKET_VERIFIER}")


# ---------------------------------------------------------------------------
# Independent word-list engine (no bitmask pair trick)

def seed_word(p, length):
    """The q-periodic word p^infinity truncated to length."""
    return [(p >> (j % Q)) & 1 for j in range(length)]


def rot_left(bits, s):
    """(rot_s x)_i = x_{(i+s) mod n} (convention z_t = P_{(t+k) mod G})."""
    n = len(bits)
    return [bits[(i + s) % n] for i in range(n)]


def molecule(p, k=K, v_source="tail"):
    w = seed_word(p, M)
    P = w[:G]
    v = w[G:M] if v_source == "tail" else w[:D]
    z = rot_left(P, k)
    S = w + v + z
    T = w + w
    return w, P, v, z, S, T


def pair_counts(x):
    """counts[s] = # ordered pairs (a, a+s) both set, indices on the circle."""
    n = len(x)
    counts = [0] * n
    positions = [i for i, b in enumerate(x) if b]
    for a in positions:
        for c in positions:
            counts[c - a if c >= a else c - a + n] += 1
    return counts


def defect_from_engine(p):
    _, _, _, _, S, T = molecule(p)
    cs, ct = pair_counts(S), pair_counts(T)
    return [cs[s] - ct[s] for s in range(2 * M)]


def b_vector(p):
    w, _, v, z, _S, _T = molecule(p)
    vz = v + z
    return [vz[j] - w[j] for j in range(M)]


def defect_from_b(p, s, w=None, b=None):
    """C2-DEFECT: D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}."""
    if w is None:
        w, _, _, _, _, _ = molecule(p)
    if b is None:
        b = b_vector(p)
    lin = sum(b[j] * (w[(j - s) % M] + w[(j + s) % M]) for j in range(M))
    quad = sum(b[j] * b[j + s] for j in range(M - s))
    return lin + quad


def cut(p, g):
    g %= Q
    if g == 0:
        return 0
    return sum(1 for i in range(Q) if ((p >> i) & 1) != ((p >> ((i + g) % Q)) & 1))


# ---------------------------------------------------------------------------
# A: engine against the b-formula

def block_A():
    full_checks = full_failures = 0
    for p in range(64):
        w, _, _, _, _, _ = molecule(p)
        b = b_vector(p)
        ds = defect_from_engine(p)
        for s in range(1, G):
            full_checks += 1
            if ds[s] != defect_from_b(p, s, w, b):
                full_failures += 1
    pin(("A", "full_checks"), full_checks)
    pin(("A", "full_failures"), full_failures)

    cert_checks = cert_failures = 0
    for p in range(N):
        w, _, _, _, _, _ = molecule(p)
        b = b_vector(p)
        ds = defect_from_engine(p)
        for s in sorted(PER_S):
            for lag in (s, s + Q):
                cert_checks += 1
                if ds[lag] != defect_from_b(p, lag, w, b):
                    cert_failures += 1
    pin(("A", "cert_checks"), cert_checks)
    pin(("A", "cert_failures"), cert_failures)


# ---------------------------------------------------------------------------
# B: E => D at the instance

def e_forms_all(p):
    ds = defect_from_engine(p)
    return {s: ds[s + Q] - ds[s] for s in range(1, SMAX + 1)}, ds


def block_B():
    hits = 0
    ezero = []
    six = []
    six_ezero = []
    for p in range(N):
        E, _ = e_forms_all(p)
        if E[13] == -cut(p, 6):
            hits += 1
        if all(E[s] == 0 for s in range(1, SMAX + 1)):
            ezero.append(p)
        if all(((p >> i) & 1) == ((p >> ((i + 6) % Q)) & 1) for i in range(Q)):
            six.append(p)
            if all(E[s] == 0 for s in range(1, SMAX + 1)):
                six_ezero.append(p)
    pin(("B", "e13_eq_neg_cut6"), hits)
    pin(("B", "ezero"), len(ezero))
    check(ezero == [0, N - 1], "B:ezero-set", ezero)
    pin(("B", "six_periodic"), len(six))
    pin(("B", "six_periodic_ezero"), len(six_ezero))
    check(six_ezero == [0, N - 1], "B:six-ezero-set", six_ezero)


# ---------------------------------------------------------------------------
# C: the degree-2 certificate

def cert_integer_form(CERT):
    """Scale every coefficient to an integer over one common denominator."""
    den = 1
    for terms in CERT.values():
        for _, _, dd in terms:
            den = den * dd // _gcd(den, dd)
    scaled = {s: [(mask, num * (den // dd)) for mask, num, dd in terms]
              for s, terms in CERT.items()}
    return den, scaled


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def mono_value(mask, bits):
    v = 1
    while mask:
        low = mask & -mask
        i = low.bit_length() - 1
        if not bits[i]:
            return 0
        mask ^= low
    return v


def g_integer_value(terms, bits):
    return sum(c * mono_value(mask, bits) for mask, c in terms)


def block_C(CERT, E_map, den, scaled, d_from_b=None):
    failures = 0
    failures_b = 0
    for p in range(N):
        bits = [(p >> i) & 1 for i in range(Q)]
        rhs = sum(g_integer_value(scaled[s], bits) * E_map[p][s] for s in scaled)
        if cut(p, 1) * den != rhs:
            failures += 1
        if d_from_b is not None:
            rhs_b = 0
            for s in scaled:
                e_b = d_from_b[p][s + Q] - d_from_b[p][s]
                rhs_b += g_integer_value(scaled[s], bits) * e_b
            if cut(p, 1) * den != rhs_b:
                failures_b += 1
    pin(("C", "evaluations"), N)
    pin(("C", "failures"), failures)
    if d_from_b is not None:
        pin(("C", "evaluations_b"), N)
        pin(("C", "failures_b"), failures_b)


def block_C_stats(CERT):
    support = sum(len(v) for v in CERT.values())
    pin(("C", "support"), support)
    pin(("C", "s_values"), len(CERT))
    pin(("C", "max_digits"),
        max(max(len(str(abs(n))), len(str(d))) for v in CERT.values() for _, n, d in v))
    for s, terms in CERT.items():
        check(PER_S.get(s) == len(terms), "C:per-s", (s, PER_S.get(s), len(terms)))
    by_deg = {0: 0, 1: 0, 2: 0}
    for terms in CERT.values():
        for mask, _, _ in terms:
            by_deg[mask.bit_count()] += 1
    pin(("C", "deg0"), by_deg[0])
    pin(("C", "deg1"), by_deg[1])
    pin(("C", "deg2"), by_deg[2])
    check(all(mask < N for terms in CERT.values() for mask, _, _ in terms),
          "C:mask-range", None)
    const = [t for t in CERT[1] if t[0] == 0]
    check(len(const) == 1, "C:g1-const-count", const)
    pin(("C", "g1_const"), (const[0][1], const[0][2]))


# ---------------------------------------------------------------------------
# Multilinear (Moebius) representation helpers

def mobius(values):
    f = list(values)
    for i in range(Q):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    return f


def support_by_degree(f):
    out = {}
    for mask, c in enumerate(f):
        if c:
            out[mask] = c
    return out


# ---------------------------------------------------------------------------
# D: degree 0

def degree_space():
    masks = []
    for deg in range(3):
        for comb in combinations(range(Q), deg):
            mask = 0
            for i in comb:
                mask |= 1 << i
            masks.append(mask)
    return masks


def reduce_in_basis(v, basis):
    v = list(v)
    for piv in sorted(basis):
        if v[piv]:
            f = v[piv] / basis[piv][piv]
            v = [a - f * b for a, b in zip(v, basis[piv])]
    return v


def span_test(columns, target, dim, idx):
    basis = {}
    for v in columns:
        v = reduce_in_basis(v, basis)
        for i, a in enumerate(v):
            if a:
                basis[i] = v
                break
    red = reduce_in_basis(target, basis)
    return len(basis), all(a == 0 for a in red)


def block_D(E_functions, cut1_function, Dm_function):
    masks = degree_space()
    idx = {b: i for i, b in enumerate(masks)}
    dim = len(masks)

    def coeff_vec(values):
        vec = [Fraction(0)] * dim
        for mask, c in support_by_degree(mobius(values)).items():
            check(mask in idx, "D:degree>2", mask)
            vec[idx[mask]] = Fraction(c)
        return vec

    columns = [coeff_vec(E_functions[s]) for s in range(1, SMAX + 1)]
    rank, cut1_in = span_test(columns, coeff_vec(cut1_function), dim, idx)
    _, dm_in = span_test(columns, coeff_vec(Dm_function), dim, idx)
    pin(("D", "rank"), rank)
    pin(("D", "cut1_in_span"), cut1_in)
    pin(("D", "Dm_in_span"), dm_in)


# ---------------------------------------------------------------------------
# E: degree 1 dual

DUAL1_DISPLAY = {
    # -2 p_9 + 2 p_11 - p_6 p_7 + 2 p_6 p_9 - p_6 p_11 + p_7 p_8 - p_8 p_9
    # + p_9 p_10 - p_10 p_11
    512: -2, 2048: 2, 192: -1, 576: 2, 2112: -1,
    384: 1, 768: -1, 1536: 1, 3072: -1,
}


def block_E(DUAL1, E_functions, cut1_function):
    check(DUAL1 == DUAL1_DISPLAY, "E:dual-display", DUAL1)
    columns = 0
    annihilations = 0
    ys = DUAL1
    for s in range(1, SMAX + 1):
        supp = support_by_degree(mobius(E_functions[s]))
        for alpha in [0] + [1 << i for i in range(Q)]:
            columns += 1
            val = 0
            for mu, c in supp.items():
                val += c * ys.get(mu | alpha, 0)
            if val == 0:
                annihilations += 1
    cut1_supp = support_by_degree(mobius(cut1_function))
    value = sum(c * ys.get(mu, 0) for mu, c in cut1_supp.items())
    pin(("E", "columns"), columns)
    pin(("E", "dual_support"), len(DUAL1))
    pin(("E", "annihilations"), annihilations)
    pin(("E", "value"), value)


# ---------------------------------------------------------------------------
# R: modular rank of the degree-<=2 search columns (a note statistic)

def rank_mod_prime(E_functions, prime):
    alphas = [0] + [1 << i for i in range(Q)]
    alphas += [(1 << i) | (1 << j) for i in range(Q) for j in range(i + 1, Q)]
    basis = {}
    rank = 0
    for s in range(1, SMAX + 1):
        supp = support_by_degree(mobius(E_functions[s]))
        for alpha in alphas:
            v = {}
            for mu, c in supp.items():
                nu = mu | alpha
                v[nu] = (v.get(nu, 0) + c) % prime
            v = {key: x for key, x in v.items() if x}
            while v:
                pivots = [key for key in v if key in basis]
                if pivots:
                    piv = min(pivots)
                    f = v[piv] * pow(basis[piv][piv], prime - 2, prime) % prime
                    for nu, c in basis[piv].items():
                        nv = (v.get(nu, 0) - f * c) % prime
                        if nv:
                            v[nu] = nv
                        elif nu in v:
                            del v[nu]
                else:
                    basis[min(v)] = v
                    rank += 1
                    break
    return rank


def block_R(E_functions):
    for prime in (2 ** 31 - 1, 2 ** 31 - 19, 32003):
        pin(("R", prime), rank_mod_prime(E_functions, prime))


# ---------------------------------------------------------------------------
# K: boundary forms

def block_K(CERT, E_map, den, scaled):
    counts = {}
    for drop in (68, 69, 70, 71, 72):
        bad = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * E_map[p][s]
                      for s in scaled if s != drop)
            if cut(p, 1) * den != rhs:
                bad += 1
        counts[drop] = bad
        if drop == 72:
            pin(("K", "drop72"), bad)
        else:
            check(bad > 0, f"K:drop{drop}-essential", bad)
    return counts


# ---------------------------------------------------------------------------
# Main computation shared by default and mutate modes

def compute_core(mut=None):
    """Return the objects every block needs; mut is a dict of mutations."""
    mut = mut or {}
    k = mut.get("k", K)
    v_source = mut.get("v_source", "tail")
    t_word = mut.get("t_word", "self")
    e_shift = mut.get("e_shift", Q)
    e_sign = mut.get("e_sign", 1)

    E_map = {}
    for p in range(N):
        w, _, _, _, S, T = molecule(p, k=k, v_source=v_source)
        if t_word == "rot":
            T = w + rot_left(w, 1)
        cs, ct = pair_counts(S), pair_counts(T)
        ds = [cs[s] - ct[s] for s in range(2 * M)]
        E_map[p] = {s: e_sign * (ds[s + e_shift] - ds[s]) for s in range(1, SMAX + 1)}
    return E_map


def run_default(include_rank=False):
    CERT = extract("CERT")
    DUAL1 = extract("DUAL1")

    block_A()

    E_map = compute_core()
    block_B()  # recomputes the E map independently (definitional only)

    den, scaled = cert_integer_form(CERT)
    block_C_stats(CERT)

    # certificate through the engine, and through the b-formula on every word
    E_cert = {p: {s: E_map[p][s] for s in CERT} for p in range(N)}
    block_C(CERT, E_cert, den, scaled)

    D_from_b = {}
    needed = sorted(set(CERT) | {s + Q for s in CERT})
    for p in range(N):
        w, _, _, _, _, _ = molecule(p)
        b = b_vector(p)
        D_from_b[p] = {s: defect_from_b(p, s, w, b) for s in needed}
    block_C(CERT, E_cert, den, scaled, d_from_b=D_from_b)

    # degree-0 and degree-1 algebra
    E_functions = {s: [E_map[p][s] for p in range(N)] for s in range(1, SMAX + 1)}
    cut1_function = [cut(p, 1) for p in range(N)]
    Dm_function = [-sum(x * x for x in b_vector(p)) for p in range(N)]
    block_D(E_functions, cut1_function, Dm_function)
    block_E(DUAL1, E_functions, cut1_function)
    if include_rank:
        block_R(E_functions)

    block_K(CERT, E_cert, den, scaled)


# ---------------------------------------------------------------------------
# M: mutations, including statement-level ones

def block_M():
    CERT = extract("CERT")
    DUAL1 = extract("DUAL1")
    den, scaled = cert_integer_form(CERT)
    E_map = compute_core()
    E_cert = {p: {s: E_map[p][s] for s in CERT} for p in range(N)}
    caught, survived = [], []

    def attempt(name, fn):
        try:
            fn()
        except AuditError:
            caught.append(name)
        else:
            survived.append(name)

    def cert_coefficient_changed():
        bad = dict(scaled)
        s0 = sorted(bad)[0]
        mask, c0 = bad[s0][0]
        bad[s0] = [(mask, c0 + den)] + bad[s0][1:]
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(bad[s], bits) * E_map[p][s] for s in bad)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:cert-coefficient", failures)

    def cert_target_cut2():
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * E_map[p][s] for s in scaled)
            if cut(p, 2) * den != rhs:
                failures += 1
        check(failures == 0, "M:cut2", failures)

    def cert_drop72():
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * E_map[p][s]
                      for s in scaled if s != 72)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:drop72", failures)

    def e_shift_eleven():
        Em = compute_core(mut={"e_shift": Q - 1})
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * Em[p][s] for s in scaled)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:e-shift", failures)

    def e_sign_flipped():
        Em = compute_core(mut={"e_sign": -1})
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * Em[p][s] for s in scaled)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:e-sign", failures)

    def rotation_direction():
        Em = compute_core(mut={"k": -K})
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * Em[p][s] for s in scaled)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:rotation", failures)

    def v_from_head():
        Em = compute_core(mut={"v_source": "head"})
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * Em[p][s] for s in scaled)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:v-head", failures)

    def t_rotated():
        Em = compute_core(mut={"t_word": "rot"})
        failures = 0
        for p in range(N):
            bits = [(p >> i) & 1 for i in range(Q)]
            rhs = sum(g_integer_value(scaled[s], bits) * Em[p][s] for s in scaled)
            if cut(p, 1) * den != rhs:
                failures += 1
        check(failures == 0, "M:T", failures)

    def dual_coefficient_changed():
        bad = dict(DUAL1)
        bad[512] += 1
        annihilations = 0
        for s in range(1, SMAX + 1):
            supp = support_by_degree(mobius(E_cert_forms[s]))
            for alpha in [0] + [1 << i for i in range(Q)]:
                val = sum(c * bad.get(mu | alpha, 0) for mu, c in supp.items())
                if val == 0:
                    annihilations += 1
        check(annihilations == 936, "M:dual-coefficient", annihilations)

    def dual_term_dropped():
        bad = dict(DUAL1)
        del bad[512]
        annihilations = 0
        for s in range(1, SMAX + 1):
            supp = support_by_degree(mobius(E_cert_forms[s]))
            for alpha in [0] + [1 << i for i in range(Q)]:
                val = sum(c * bad.get(mu | alpha, 0) for mu, c in supp.items())
                if val == 0:
                    annihilations += 1
        check(annihilations == 936, "M:dual-support", annihilations)

    def six_periodic_predicate():
        count = sum(1 for p in range(N)
                    if all(((p >> i) & 1) == ((p >> ((i + 5) % Q)) & 1) for i in range(Q)))
        check(count == 64, "M:six", count)

    def e13_neg_cut7():
        hits = 0
        for p in range(N):
            if E_map[p][13] == -cut(p, 7):
                hits += 1
        check(hits == N, "M:e13-cut7", hits)

    def e13_pos_cut6():
        hits = 0
        for p in range(N):
            if E_map[p][13] == cut(p, 6):
                hits += 1
        check(hits == N, "M:e13-sign", hits)

    def ezero_truncated():
        bad = []
        for p in range(N):
            if all(E_map[p][s] == 0 for s in range(1, 13)):
                bad.append(p)
        check(bad == [0, N - 1], "M:ezero-truncated", len(bad))

    def rank_pin_changed():
        pin(("D", "rank"), 12)

    def cut1_span_flipped():
        pin(("D", "cut1_in_span"), True)

    def dual_value_changed():
        pin(("E", "value"), 0)

    E_cert_forms = {s: [E_map[p][s] for p in range(N)] for s in range(1, SMAX + 1)}

    attempt("certificate coefficient (statement)", cert_coefficient_changed)
    attempt("target cut_2 (statement)", cert_target_cut2)
    attempt("drop s = 72 (statement)", cert_drop72)
    attempt("E shift q-1 (statement)", e_shift_eleven)
    attempt("E sign (statement)", e_sign_flipped)
    attempt("rotation direction (statement)", rotation_direction)
    attempt("v from head (statement)", v_from_head)
    attempt("T = w + rot(w) (statement)", t_rotated)
    attempt("dual coefficient (statement)", dual_coefficient_changed)
    attempt("dual term dropped", dual_term_dropped)
    attempt("six-periodic predicate", six_periodic_predicate)
    attempt("E_13 = -cut_7", e13_neg_cut7)
    attempt("E_13 = +cut_6", e13_pos_cut6)
    attempt("E-zero range truncated", ezero_truncated)
    attempt("rank pin", rank_pin_changed)
    attempt("cut_1 in span pin", cut1_span_flipped)
    attempt("dual value pin", dual_value_changed)

    print(f"mutations: {len(caught)}/{len(caught) + len(survived)} caught")
    check(not survived, "M:survivors", survived)


# ---------------------------------------------------------------------------
# main

def run(mode, include_rank=False):
    if mode == "default":
        run_default(include_rank=include_rank)
    elif mode == "mutate":
        block_M()
    else:
        raise SystemExit(f"unknown mode {mode}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--rank", action="store_true",
                    help="also recompute the modular rank 698 of the search columns")
    args = ap.parse_args()
    try:
        run("mutate" if args.mutate else "default", include_rank=args.rank)
    except AuditError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
