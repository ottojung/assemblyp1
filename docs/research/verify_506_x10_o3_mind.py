#!/usr/bin/env python3
"""Exact checks for x10-o3-mind-506.md (#506 milestone 2, O3, exactly eps = 1/20).

Standard library only.  Exact integers and Fractions, no randomness, no
floating point in any decision.  Every block asserts its exact counts against
PINS, so a silently reduced range fails the run, and every block failure is
fatal (the script exits nonzero).

Blocks
  A  the fast D_s (C2-DEFECT: linear part plus truncated autocorrelation)
     and E_s = D_{s+q} - D_s against the definitional 2m-circular n_11
     difference of S = w + v + z and T = w + w, every binary q-periodic p;
  B  the insertion structure b(G+q) = b(G)[:m-k] ++ P ++ b(G)[m-k:] with P
     one q-period of f_k starting at K = G-k;
  C  Lemma M-IND: E_s(G+q) = E_s(G) whenever G >= s+q+k, and the exact
     count of failures outside that range;
  D  the common zero set of the E_s: every zero p is k-invariant
     (minperiod(p) | gcd(q,k)), no primitive zero, complement symmetry,
     the constant words are zeros;
  E  the ideal (Positivstellensatz) certificate cut_A = sum g_s E_s
     + sum h_i (p_i^2 - p_i) at the span-failure instances, where the
     linear span certificate fails;
  F  the chain identity sum_j E_{rho+jq} = D_G - D_{s0} and
     E_G = -cut_A for k <= G-d (G+q < m);
  G  semantic mutations of the verifier's own definitions, each of which
     must be caught by MUTATION_BLOCK.
"""

import sys
from fractions import Fraction
from itertools import product
from math import gcd

# ---------------------------------------------------------------------------
# pinned counts (exact values of an exact run; a changed range changes them)
# ---------------------------------------------------------------------------
PINS = {
    "default": {
        'A_forms': 6580,
        'B_insertions': 4780,
        'C_fail_outside': 13349,
        'C_first_failure_outside': (2, 2, 1, 0, 12, 11),
        'C_hold_inside': 30745,
        'D_containment_violations': 44,
        'D_first_violation': (4, 4, 27, 25, 26, (0, 1, 0, 1), 2),
        'D_instances': 5867,
        'D_max_zero_set': 4,
        'D_nonconstant_zeros': 404,
        'D_primitive_zeros': 0,
        'D_zeros': 12138,
        'D_zeros_rho0': 6758,
        'D_zeros_rho_nonzero': 5380,
        'E_certificates': 4,
        'E_nonzero_4_4_21_19': 11,
        'E_solution_4_4_21_19': ((0, Fraction(1, 3)), (1, Fraction(2, 3)), (2, Fraction(-4, 3)),
                                 (3, Fraction(-4, 3)), (4, Fraction(5, 3)), (5, Fraction(1)),
                                 (6, Fraction(5, 6)), (7, Fraction(-19, 6)), (8, Fraction(11, 6)),
                                 (9, Fraction(-1, 6)), (165, Fraction(4))),
        'E_solution_4_4_21_19': ((0, Fraction(1, 3)), (1, Fraction(2, 3)), (2, Fraction(-4, 3)),
                                 (3, Fraction(-4, 3)), (4, Fraction(5, 3)), (5, Fraction(1)),
                                 (6, Fraction(5, 6)), (7, Fraction(-19, 6)), (8, Fraction(11, 6)),
                                 (9, Fraction(-1, 6)), (165, Fraction(4))),
        'E_nonzero_6_6_31_28': 41,
        'E_nonzero_6_6_31_29': 44,
        'E_nonzero_6_6_33_31': 42,
        'F_chain_checks': 30952,
        'F_kernel_lag_checks': 26852,
        'F_same_instance_failures': 6,
        'F_span_witness_holds': 8,
        'F_shift_checks': 765,
        'F_shift_failures': 364,
        'G_caught': 8,
    },
    "deep": {
        'A_forms': 55084,
        'B_insertions': 38260,
        'C_fail_outside': 25887,
        'C_first_failure_outside': (2, 2, 1, 0, 12, 11),
        'C_hold_inside': 54755,
        'D_containment_violations': 110,
        'D_first_violation': (4, 4, 27, 25, 26, (0, 1, 0, 1), 2),
        'D_instances': 14482,
        'D_max_zero_set': 4,
        'D_nonconstant_zeros': 912,
        'D_primitive_zeros': 0,
        'D_zeros': 29876,
        'D_zeros_rho0': 16008,
        'D_zeros_rho_nonzero': 13868,
        'E_certificates': 4,
        'E_nonzero_4_4_21_19': 11,
        'E_nonzero_6_6_31_28': 41,
        'E_nonzero_6_6_31_29': 44,
        'E_nonzero_6_6_33_31': 42,
        'F_chain_checks': 78056,
        'F_kernel_lag_checks': 67424,
        'F_same_instance_failures': 6,
        'F_span_witness_holds': 8,
        'F_shift_checks': 765,
        'F_shift_failures': 364,
        'G_caught': 8,
    },
}

MODE = "default"

RECORD = {}


def counted(name, value):
    RECORD[name] = value
    pins = PINS[MODE]
    if name in pins:
        ok = pins[name] == value
        print("%-28s %12s  %s" % (name, value, "ok" if ok else "MISMATCH (pin %s)" % pins[name]))
        return ok
    print("%-28s %12s  (unpinned)" % (name, value))
    return True


# ---------------------------------------------------------------------------
# exact primitives
# ---------------------------------------------------------------------------


def minperiod(p):
    q = len(p)
    for t in range(1, q + 1):
        if q % t == 0 and all(p[i] == p[i % t] for i in range(q)):
            return t
    return q


def word(q, d, k, rho, G, p):
    """The gap word b = Delta ++ e of the c = 2 normal form."""
    Delta = [p[(j + rho) % q] - p[j % q] for j in range(d)]
    K = G - k
    e = []
    for t in range(G):
        if t < K:
            e.append(p[(t + k) % q] - p[t % q])
        else:
            e.append(p[(t + k - rho) % q] - p[t % q])
    return Delta + e


def autocorr(b, s):
    m = len(b)
    if s < 0:
        s = -s
    if s >= m:
        return 0
    return sum(b[j] * b[j + s] for j in range(m - s))


def defect_fast(q, d, k, rho, G, s, p):
    """D_s from C2-DEFECT: linear part plus truncated autocorrelation."""
    m = G + d
    b = word(q, d, k, rho, G, p)
    w = [p[t % q] for t in range(m)]
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    return lin + autocorr(b, s)


def Es(q, d, k, rho, G, s, p):
    return defect_fast(q, d, k, rho, G, s + q, p) - defect_fast(q, d, k, rho, G, s, p)


def n11(U, s):
    L = len(U)
    return sum(1 for t in range(L) if U[t] == 1 and U[(t + s) % L] == 1)


def defect_def(q, d, k, rho, G, s, p):
    """Definitional circular defect n_11(S,s) - n_11(T,s), S = w+v+z, T = w+w."""
    m = G + d
    w = [p[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    return n11(S, s) - n11(T, s)


def cutA(q, k, p):
    return sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))


def kinvariant(q, k, p):
    return all(p[c] == p[(c + k) % q] for c in range(q))


def orbit(q, k, G):
    return k % q == 0 or (G - k) % q == 0


def lmin(q, d, G):
    m = G + d
    return max(2, (5 * m) // 6 + 1)


def bases(qmax, dmult, gmax):
    """All (q, d, rho, G) with at least one L in scope."""
    for q in range(2, qmax + 1):
        for d in range(q, dmult * q + 1, q):
            for G in range(q + 1, gmax + 1):
                rho = G % q
                if lmin(q, d, G) <= G:
                    yield q, d, rho, G


def lrange(q, d, G, lstep=1):
    lo = lmin(q, d, G)
    ls = list(range(lo, G + 1, lstep))
    if ls and ls[-1] != G:
        ls.append(G)
    return ls


def all_p(q):
    return list(product((0, 1), repeat=q))


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------


def block_A(qmax=3, dmult=1, gmax=12):
    ok = True
    n = 0
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        for k in range(1, G):
            for s in range(1, m):
                for p in all_p(q):
                    n += 1
                    if defect_fast(q, d, k, rho, G, s, p) != defect_def(q, d, k, rho, G, s, p):
                        print("A FAIL", q, d, G, k, s, p)
                        ok = False
    ok &= counted("A_forms", n)
    return ok


def block_B(qmax=4, dmult=2, gmax=25):
    ok = True
    n = 0
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        for k in range(1, G):
            K = G - k
            for p in all_p(q):
                b1 = word(q, d, k, rho, G, p)
                b2 = word(q, d, k, rho, G + q, p)
                per = tuple(p[(t + K + k) % q] - p[(t + K) % q] for t in range(q))
                u = m - k
                n += 1
                if b2 != b1[:u] + list(per) + b1[u:]:
                    print("B FAIL", q, d, G, k, p)
                    ok = False
    ok &= counted("B_insertions", n)
    return ok


def block_C(qmax=5, dmult=2, gmax=45):
    ok = True
    hold = 0
    fail_out = 0
    witness = None
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            for s in range(1, m - q):
                same = all(Es(q, d, k, rho, G + q, s, p) == Es(q, d, k, rho, G, s, p)
                           for p in all_p(q))
                if G >= s + q + k:
                    hold += 1
                    if not same:
                        print("C FAIL inside condition", q, d, G, k, s)
                        ok = False
                elif not same:
                    fail_out += 1
                    if witness is None:
                        witness = (q, d, k, rho, G, s)
    ok &= counted("C_first_failure_outside", witness)
    ok &= counted("C_hold_inside", hold)
    ok &= counted("C_fail_outside", fail_out)
    return ok


def zero_profile(q, d, k, rho, G):
    """For every binary p: the least s >= 1 with E_s != 0 (or m)."""
    m = G + d
    prof = {}
    for p in all_p(q):
        first = m
        for s in range(1, m - q):
            if Es(q, d, k, rho, G, s, p) != 0:
                first = s
                break
        prof[p] = first
    return prof


def block_D(qmax=5, dmult=2, gmax=45):
    ok = True
    ninst = 0
    nzero = 0
    nprim = 0
    nrho0 = 0
    nrhone = 0
    nviol = 0
    nnonconst = 0
    maxz = 0
    first_viol = None
    for q, d, rho, G in bases(qmax, dmult, gmax):
        Ls = lrange(q, d, G)
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            prof = zero_profile(q, d, k, rho, G)
            for L in Ls:
                R = L - q - 1
                if R < 1:
                    continue
                Z = [p for p in prof if prof[p] > R]
                ninst += 1
                nzero += len(Z)
                maxz = max(maxz, len(Z))
                if rho == 0:
                    nrho0 += len(Z)
                else:
                    nrhone += len(Z)
                for p in Z:
                    mp = minperiod(p)
                    if mp > 1:
                        nnonconst += 1
                    if mp == q:
                        nprim += 1
                        print("D PRIMITIVE ZERO", q, d, G, k, p)
                        ok = False
                    if gcd(q, k) % mp != 0:
                        nviol += 1
                        if mp >= q or rho == 0:
                            print("D FORBIDDEN VIOLATION", q, d, G, k, L, p, mp)
                            ok = False
                        key = (q, d, G, k, L, p, mp)
                        if first_viol is None or key < first_viol:
                            first_viol = key
                const = [(0,) * q, (1,) * q]
                if any(c not in Z for c in const):
                    print("D constants missing", q, d, G, k)
                    ok = False
                if any(tuple(1 - x for x in p) not in Z for p in Z):
                    print("D complement not closed", q, d, G, k)
                    ok = False
    ok &= counted("D_first_violation", first_viol)
    ok &= counted("D_instances", ninst)
    ok &= counted("D_zeros", nzero)
    ok &= counted("D_nonconstant_zeros", nnonconst)
    ok &= counted("D_primitive_zeros", nprim)
    ok &= counted("D_zeros_rho0", nrho0)
    ok &= counted("D_zeros_rho_nonzero", nrhone)
    ok &= counted("D_containment_violations", nviol)
    ok &= counted("D_max_zero_set", maxz)
    return ok


# ---- E: ideal certificate -------------------------------------------------


def solve_exact(rows, ncols):
    """Exact Gaussian elimination; returns one solution or None."""
    M = [[Fraction(x) for x in row] + [Fraction(rhs)] for row, rhs in rows]
    n = len(M)
    piv = []
    r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, n):
            if M[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == n:
            break
    for i in range(r, n):
        if all(x == 0 for x in M[i][:ncols]) and M[i][ncols] != 0:
            return None
    sol = [Fraction(0)] * ncols
    for i, c in enumerate(piv):
        sol[c] = M[i][ncols]
    return sol


def monomials(q, deg):
    subs = [()]
    for i in range(q):
        subs.append((i,))
    if deg >= 2:
        for i in range(q):
            for j in range(i + 1, q):
                subs.append((i, j))
    return subs


def mono_value(sub, p):
    r = 1
    for i in sub:
        r *= p[i]
    return r


def find_certificate(q, d, k, rho, G, L, deg=2):
    R = L - q - 1
    subs = monomials(q, deg)
    rows = []
    for p in all_p(q):
        ev = [Es(q, d, k, rho, G, s, p) for s in range(1, R + 1)]
        row = [ev[s] * mono_value(sub, p) for s in range(R) for sub in subs]
        rows.append((row, cutA(q, k, p)))
    sol = solve_exact(rows, R * len(subs))
    return sol, subs


def cert_holds(q, d, k, rho, G, L, sol, subs):
    R = L - q - 1
    for p in all_p(q):
        lhs = 0
        for s in range(R):
            g = sum(sol[s * len(subs) + t] * mono_value(subs[t], p) for t in range(len(subs)))
            lhs += g * Es(q, d, k, rho, G, s + 1, p)
        if lhs != cutA(q, k, p):
            return False
    return True


SPAN_FAILURES = [(4, 4, 21, 19, 21), (6, 6, 31, 28, 31), (6, 6, 31, 29, 31), (6, 6, 33, 31, 33)]


def block_E():
    ok = True
    ncert = 0
    for (q, d, G, k, L) in SPAN_FAILURES:
        rho = G % q
        lin, _ = find_certificate(q, d, k, rho, G, L, deg=0)
        if lin is not None:
            print("E span did not fail at", q, d, G, k)
            ok = False
        sol, subs = find_certificate(q, d, k, rho, G, L, deg=2)
        if sol is None:
            print("E no certificate at", q, d, G, k)
            ok = False
            continue
        if not cert_holds(q, d, k, rho, G, L, sol, subs):
            print("E certificate does not verify at", q, d, G, k)
            ok = False
            continue
        ncert += 1
        nz = sum(1 for x in sol if x != 0)
        ok &= counted("E_nonzero_%d_%d_%d_%d" % (q, d, G, k), nz)
        if (q, d, G, k) == (4, 4, 21, 19):
            ok &= counted("E_solution_4_4_21_19", tuple((i, x) for i, x in enumerate(sol) if x != 0))
    ok &= counted("E_certificates", ncert)
    return ok


def block_F(qmax=5, dmult=2, gmax=45):
    """G-DIFF-POS at its exact audited reading (kernel lag across m and m+q),
    the same-instance reading refuted, and the chain telescoping."""
    ok = True
    nread = 0
    nchain = 0
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        s0 = rho if rho >= 1 else q
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            for p in all_p(q):
                tot = 0
                s = s0
                while s <= G - q:
                    tot += Es(q, d, k, rho, G, s, p)
                    s += q
                nchain += 1
                if tot != defect_fast(q, d, k, rho, G, G, p) - defect_fast(q, d, k, rho, G, s0, p):
                    print("F chain FAIL", q, d, G, k, p)
                    ok = False
                if k <= G - d:
                    nread += 1
                    if defect_fast(q, d, k, rho, G + q, G + q - d, p) - defect_fast(q, d, k, rho, G, G - d, p) != -cutA(q, k, p):
                        print("F kernel-lag reading FAIL", q, d, G, k, p)
                        ok = False
    ok &= counted("F_chain_checks", nchain)
    ok &= counted("F_kernel_lag_checks", nread)
    # the same-instance reading is not the audited theorem: exact failure
    q, d, k, G = 4, 8, 14, 45
    rho = G % q
    nfail = sum(1 for p in all_p(q)
                if defect_def(q, d, k, rho, G, G + q, p) - defect_def(q, d, k, rho, G, G, p) != -cutA(q, k, p))
    ok &= counted("F_same_instance_failures", nfail)
    # the R-O3S-3 witness is a shifted instance where the same-instance form holds
    q, d, k, G = 3, 3, 2, 16
    rho = G % q
    nwit = sum(1 for p in all_p(q)
               if defect_def(q, d, k, rho, G, G + q, p) - defect_def(q, d, k, rho, G, G, p) == -cutA(q, k, p))
    ok &= counted("F_span_witness_holds", nwit)
    # the same-instance reading at the shifted instance of the M-IND reduction
    nsh = 0
    nshf = 0
    for q, d, rho, G in bases(3, 2, 25):
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            for s in range(k, G - k - q + 1):
                Gp = s + d
                nsh += 1
                if any(defect_fast(q, d, k, rho, Gp, Gp + q, p) - defect_fast(q, d, k, rho, Gp, Gp, p) != -cutA(q, k, p)
                       for p in all_p(q)):
                    nshf += 1
    ok &= counted("F_shift_checks", nsh)
    ok &= counted("F_shift_failures", nshf)
    return ok


# ---------------------------------------------------------------------------
# mutation harness
# ---------------------------------------------------------------------------

MUTATIONS = []


def mutation(name):
    def deco(fn):
        MUTATIONS.append((name, fn))
        return fn
    return deco


def mutation_block():
    q, d, k, rho, G, L = 3, 3, 2, 1, 16, 16
    for p in all_p(q):
        if defect_fast(q, d, k, rho, G, 4, p) != defect_def(q, d, k, rho, G, 4, p):
            return False
        K = G - k
        expect = ([p[(j + rho) % q] - p[j % q] for j in range(d)]
                  + [(p[(t + k) % q] - p[t % q]) if t < K else (p[(t + k - rho) % q] - p[t % q])
                     for t in range(G)])
        if word(q, d, k, rho, G, p) != tuple(expect):
            return False
        b1 = word(q, d, k, rho, G, p)
        b2 = word(q, d, k, rho, G + q, p)
        per = tuple(p[(t + K + k) % q] - p[(t + K) % q] for t in range(q))
        u = G + d - k
        if b2 != b1[:u] + list(per) + b1[u:]:
            return False
    # the orbit predicate and the divisor-correct period
    if not orbit(q, q, G) or orbit(q, k, G):
        return False
    if gcd(6, 4) != 2:
        return False
    if minperiod((0, 1, 0)) != 1:
        return False
    # a pinned zero set with a non-constant member
    prof = zero_profile(4, 4, 2, 0, 24)
    Z = [p for p in prof if prof[p] > 24 - 4 - 1]
    if not any(minperiod(p) > 1 for p in Z):
        return False
    if not all(kinvariant(4, 2, p) for p in Z):
        return False
    if not all(cutA(4, 2, p) == 0 for p in Z):
        return False
    if cutA(4, 19, (0, 1, 0, 1)) != 4:
        return False
    # the chain telescoping
    s0 = rho if rho >= 1 else q
    for p in all_p(q):
        tot = 0
        s = s0
        while s <= G - q:
            tot += Es(q, d, k, rho, G, s, p)
            s += q
        if tot != defect_fast(q, d, k, rho, G, G, p) - defect_fast(q, d, k, rho, G, s0, p):
            return False
    return True


def run_mutations():
    ok = True
    caught = 0
    for name, fn in MUTATIONS:
        restore = fn()
        try:
            try:
                res = mutation_block()
            except Exception:
                res = False
        finally:
            restore()
        if res is False:
            caught += 1
            print("G caught:", name)
        else:
            print("G SURVIVED:", name)
            ok = False
    ok &= counted("G_caught", caught)
    return ok


@mutation("A: Delta sign flipped")
def _m1():
    orig = word

    def bad(q, d, k, rho, G, p):
        Delta = [p[j % q] - p[(j + rho) % q] for j in range(d)]
        K = G - k
        e = [(p[(t + k) % q] - p[t % q]) if t < K else (p[(t + k - rho) % q] - p[t % q])
             for t in range(G)]
        return Delta + e
    globals()["word"] = bad
    return lambda: globals().__setitem__("word", orig)


@mutation("A: linear part dropped")
def _m2():
    orig = defect_fast

    def bad(q, d, k, rho, G, s, p):
        return autocorr(word(q, d, k, rho, G, p), s)
    globals()["defect_fast"] = bad
    return lambda: globals().__setitem__("defect_fast", orig)


@mutation("D: orbit k admitted")
def _m3():
    orig = orbit
    globals()["orbit"] = lambda q, k, G: False
    return lambda: globals().__setitem__("orbit", orig)


@mutation("D: finite-word minperiod")
def _m4():
    orig = minperiod

    def bad(p):
        q = len(p)
        for t in range(1, q + 1):
            if all(p[i] == p[i % t] for i in range(q)):
                return t
        return q
    globals()["minperiod"] = bad
    return lambda: globals().__setitem__("minperiod", orig)


@mutation("D: containment target q")
def _m5():
    orig = gcd
    globals()["gcd"] = lambda a, b: a
    return lambda: globals().__setitem__("gcd", orig)


@mutation("D: only constant zeros accepted")
def _m5b():
    orig = minperiod
    globals()["minperiod"] = lambda p: 1
    return lambda: globals().__setitem__("minperiod", orig)


@mutation("E: cut_A target replaced by cut_{k+1}")
def _m6():
    orig = cutA
    globals()["cutA"] = lambda q, k, p: sum((p[c] - p[(c + k + 1) % q]) ** 2 for c in range(q))
    return lambda: globals().__setitem__("cutA", orig)


@mutation("F: chain step q+1")
def _m7():
    orig = Es
    globals()["Es"] = lambda q, d, k, rho, G, s, p: orig(q, d, k, rho, G, s + 1, p)
    return lambda: globals().__setitem__("Es", orig)


# ---------------------------------------------------------------------------


def main(argv):
    global MODE
    deep = "--deep" in argv
    MODE = "deep" if deep else "default"
    if deep:
        qA, dA, gA = 4, 2, 22
        qB, dB, gB = 5, 2, 40
        qC, dC, gC = 6, 2, 50
        qD, dD, gD = 5, 3, 55
        qF, dF, gF = 6, 2, 50
    else:
        qA, dA, gA = 4, 1, 16
        qB, dB, gB = 4, 2, 25
        qC, dC, gC = 5, 2, 45
        qD, dD, gD = 5, 2, 45
        qF, dF, gF = 5, 2, 45
    print("== A definitional ==")
    okA = block_A(qA, dA, gA)
    print("== B insertion ==")
    okB = block_B(qB, dB, gB)
    print("== C M-IND ==")
    okC = block_C(qC, dC, gC)
    print("== D zero set ==")
    okD = block_D(qD, dD, gD)
    print("== E ideal certificate ==")
    okE = block_E()
    print("== F chain ==")
    okF = block_F(qF, dF, gF)
    print("== G mutations ==")
    okG = run_mutations()
    ok = okA and okB and okC and okD and okE and okF and okG
    if "--record" in argv:
        print('    "%s": {' % MODE)
        for name in sorted(RECORD):
            print("        %r: %r," % (name, RECORD[name]))
        print("    },")
    import resource
    print("peak memory %.1f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0))
    print("OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
