#!/usr/bin/env python3
"""Independent audit of x10-o3-mind-506.md (#506 milestone 2, O3, eps = 1/20).

Written from scratch for the audit: no code is shared with the packet
verifier verify_506_x10_o3_mind.py.  Standard library only; exact integers
and Fractions; no randomness and no floating point in any decision.

Method.  Every finite statement is recomputed by a second, structurally
different route:

  * the defect is evaluated definitionally from the 2m-circular pair counts
    n_11(S,s) - n_11(T,s) with S = w + v + rot_k(P), T = w + w, and also from
    the audited C2-DEFECT expansion;
  * the E_s are represented as exact multilinear polynomials in
    p_0..p_{q-1} modulo p_i^2 - p_i (so "for every binary p" is decided by
    coefficient equality, not by sampling);
  * the certificate systems are solved by an independent exact RREF.

Blocks
  S  the symbolic forms against the definitional defect;
  K  Theorem G-DIFF-POS at the audited kernel-lag reading (item 1);
  I  the same-instance reading refuted, and the shifted-instance scan
     (item 2, with the repair R-O3M-1);
  M  the M-IND scan and its range bookkeeping (item 3);
  N  Lemma INSERT (item 4);
  T  the note's verdict table and scope text (items 5 and 8);
  Z  the common zero set (items 6-8);
  C  the ideal certificates (items 10-12);
  V  the packet verifier's structure and mutation sensitivity (item 9);
  P  the O3 gap-map entry (item 10).

Every count is asserted against a pinned table (--record prints the table of
a run), and every block failure is fatal.
"""

import ast
import contextlib
import importlib.util
import io
import re
import sys
import time
import types
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent

T0 = time.time()

PINS = {
    "default": {
        "S_symbolic_evaluations": 6580,
        "S_defect_evaluations": 6580,
        "K_kernel_lag_checks": 26852,
        "K_chain_checks": 30952,
        "I_same_instance_failures": 6,
        "I_shift_checks_packet": 765,
        "I_shift_failures_packet": 364,
        "I_shift_valid_checks": 121,
        "I_shift_valid_failures": 55,
        "I_shift_slice_checks": 55,
        "I_shift_slice_failures": 55,
        "I_shift_s4d_checks": 13,
        "I_shift_s4d_failures": 4,
        "I_shift_slice_s4d_checks": 4,
        "I_shift_slice_s4d_failures": 4,
        "I_witness_holds": 8,
        "M_hold_inside": 30745,
        "M_fail_outside": 13349,
        "M_first_failure_outside": (2, 2, 1, 0, 12, 11),
        "N_insertions": 4780,
        "T_verdict_rows": 16,
        "Z_instances": 5867,
        "Z_zeros": 12138,
        "Z_nonconstant_zeros": 404,
        "Z_primitive_zeros": 0,
        "Z_zeros_rho0": 6758,
        "Z_zeros_rho_nonzero": 5380,
        "Z_containment_violations": 44,
        "Z_rho0_violations": 0,
        "Z_max_zero_set": 4,
        "Z_first_violation": (4, 4, 27, 25, 26, (0, 1, 0, 1), 2),
        "Z_cut_a_kernel_checks": 1364,
        "C_certificates": 4,
        "C_nonzero_4_4_21_19": 11,
        "C_nonzero_6_6_31_28": 41,
        "C_nonzero_6_6_31_29": 44,
        "C_nonzero_6_6_33_31": 42,
        "C_polynomial_residual_terms": 0,
        "V_counted_names": 23,
        "V_block_results": 7,
        "V_mutations_caught": 10,
        "V_mutations_run": 10,
        "P_audit_status_quotes": 1,
    },
    "deep": {
        "S_symbolic_evaluations": 55084,
        "S_defect_evaluations": 6580,
        "K_kernel_lag_checks": 67424,
        "K_chain_checks": 78056,
        "I_same_instance_failures": 6,
        "I_shift_checks_packet": 765,
        "I_shift_failures_packet": 364,
        "I_shift_valid_checks": 121,
        "I_shift_valid_failures": 55,
        "I_shift_slice_checks": 55,
        "I_shift_slice_failures": 55,
        "I_shift_s4d_checks": 13,
        "I_shift_s4d_failures": 4,
        "I_shift_slice_s4d_checks": 4,
        "I_shift_slice_s4d_failures": 4,
        "I_witness_holds": 8,
        "M_hold_inside": 54755,
        "M_fail_outside": 25887,
        "M_first_failure_outside": (2, 2, 1, 0, 12, 11),
        "N_insertions": 38260,
        "T_verdict_rows": 16,
        "Z_instances": 14482,
        "Z_zeros": 29876,
        "Z_nonconstant_zeros": 912,
        "Z_primitive_zeros": 0,
        "Z_zeros_rho0": 16008,
        "Z_zeros_rho_nonzero": 13868,
        "Z_containment_violations": 110,
        "Z_rho0_violations": 0,
        "Z_max_zero_set": 4,
        "Z_first_violation": (4, 4, 27, 25, 26, (0, 1, 0, 1), 2),
        "Z_cut_a_kernel_checks": 1364,
        "C_certificates": 4,
        "C_nonzero_4_4_21_19": 11,
        "C_nonzero_6_6_31_28": 41,
        "C_nonzero_6_6_31_29": 44,
        "C_nonzero_6_6_33_31": 42,
        "C_polynomial_residual_terms": 0,
        "V_counted_names": 23,
        "V_block_results": 7,
        "V_mutations_caught": 10,
        "V_mutations_run": 10,
        "P_audit_status_quotes": 1,
    },
}

MODE = "default"
RECORD = {}
FAILURES = []


def counted(name, value):
    RECORD[name] = value
    if MODE in PINS and name in PINS[MODE]:
        ok = PINS[MODE][name] == value
        print("%-30s %14s  %s" % (name, value, "ok" if ok else "MISMATCH (pin %s)" % (PINS[MODE][name],)))
        return ok
    print("%-30s %14s  (unpinned)" % (name, value))
    return True


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print("FAIL:", msg)
    return cond


# ---------------------------------------------------------------------------
# exact primitives (independent implementations)
# ---------------------------------------------------------------------------


def minperiod(p):
    q = len(p)
    for t in range(1, q + 1):
        if q % t == 0 and all(p[i] == p[i % t] for i in range(q)):
            return t
    return q


def all_p(q):
    return list(product((0, 1), repeat=q))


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
    for q in range(2, qmax + 1):
        for d in range(q, dmult * q + 1, q):
            for G in range(q + 1, gmax + 1):
                if lmin(q, d, G) <= G:
                    yield q, d, G % q, G


def lrange(q, d, G):
    lo = lmin(q, d, G)
    return list(range(lo, G + 1))


def gap_word(q, d, k, rho, G, p):
    """b = Delta ++ e of the c = 2 normal form (Lemma E-FIX)."""
    K = G - k
    b = [p[(j + rho) % q] - p[j % q] for j in range(d)]
    for t in range(G):
        if t < K:
            b.append(p[(t + k) % q] - p[t % q])
        else:
            b.append(p[(t + k - rho) % q] - p[t % q])
    return b


def n11(U, s):
    L = len(U)
    return sum(1 for t in range(L) if U[t] == 1 and U[(t + s) % L] == 1)


def defect_direct(q, d, k, rho, G, s, p):
    """n_11(S,s) - n_11(T,s), S = w + v + rot_k(P), T = w + w."""
    m = G + d
    w = [p[t % q] for t in range(m)]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + w[G:m] + z
    T = w + w
    return n11(S, s) - n11(T, s)


def defect_form(q, d, k, rho, G, s, p):
    """C2-DEFECT: linear part plus truncated autocorrelation (valid 1 <= s < m)."""
    m = G + d
    b = gap_word(q, d, k, rho, G, p)
    w = [p[t % q] for t in range(m)]
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def Es_eval(q, d, k, rho, G, s, p):
    return defect_form(q, d, k, rho, G, s + q, p) - defect_form(q, d, k, rho, G, s, p)


# ---------------------------------------------------------------------------
# exact multilinear polynomials in p_0..p_{q-1}, p_i^2 = p_i
# monomials are increasing tuples of variable indices
# ---------------------------------------------------------------------------


def poly_add(a, b, scale=1):
    out = dict(a)
    for mono, c in b.items():
        out[mono] = out.get(mono, 0) + scale * c
        if out[mono] == 0:
            del out[mono]
    return out


def poly_mul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            key = tuple(sorted(set(ma) | set(mb)))
            out[key] = out.get(key, 0) + ca * cb
            if out[key] == 0:
                del out[key]
    return out


def poly_eval(f, p):
    tot = 0
    for mono, c in f.items():
        v = 1
        for i in mono:
            v *= p[i]
        tot += c * v
    return tot


def linear_form(i, j, ci=1, cj=-1):
    out = {}
    for idx, c in ((i, ci), (j, cj)):
        out[(idx,)] = out.get((idx,), 0) + c
        if out[(idx,)] == 0:
            del out[(idx,)]
    return out


def D_forms(q, d, k, rho, G, smax):
    """Symbolic D_s for 1 <= s <= smax, from the C2-DEFECT expansion."""
    m = G + d
    b = [linear_form((j + rho) % q, j % q) for j in range(d)]
    b += [linear_form((t + k) % q, t % q) if t < G - k else linear_form((t + k - rho) % q, t % q)
          for t in range(G)]
    w = [{(j % q,): 1} for j in range(m)]
    out = [None] * (smax + 1)
    for s in range(1, smax + 1):
        f = {}
        for j in range(m):
            if not b[j]:
                continue
            f = poly_add(f, poly_mul(b[j], poly_add(w[(j - s) % m], w[(j + s) % m])))
            if j + s < m:
                f = poly_add(f, poly_mul(b[j], b[j + s]))
        out[s] = f
    return out


def E_forms(q, d, k, rho, G, R):
    """Symbolic E_s = D_{s+q} - D_s for 1 <= s <= R (requires R + q <= m)."""
    Ds = D_forms(q, d, k, rho, G, R + q)
    return [None] + [poly_add(Ds[s + q], Ds[s], -1) for s in range(1, R + 1)]


def E_forms_eval(q, d, k, rho, G, R, p):
    return [None] + [Es_eval(q, d, k, rho, G, s, p) for s in range(1, R + 1)]


# ---------------------------------------------------------------------------
# exact RREF
# ---------------------------------------------------------------------------


def rref_solve(rows, ncols):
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


# ---------------------------------------------------------------------------
# S: the symbolic forms against the definitional defect
# ---------------------------------------------------------------------------


def block_S(qmax=4, dmult=1, gmax=16):
    ok = True
    n = 0
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        for k in range(1, G):
            Ds = D_forms(q, d, k, rho, G, m - 1)
            for s in range(1, m):
                for p in all_p(q):
                    n += 1
                    if poly_eval(Ds[s], p) != defect_direct(q, d, k, rho, G, s, p):
                        ok = check(False, "S form mismatch %r" % ((q, d, G, k, s, p),))
    # the fast form itself against the definitional defect, on a small range
    nf = 0
    for q, d, rho, G in bases(3, 1, 16):
        m = G + d
        for k in range(1, G):
            for s in range(1, m):
                for p in all_p(q):
                    nf += 1
                    if defect_form(q, d, k, rho, G, s, p) != defect_direct(q, d, k, rho, G, s, p):
                        ok = check(False, "S defect mismatch %r" % ((q, d, G, k, s, p),))
    ok &= counted("S_symbolic_evaluations", n)
    ok &= counted("S_defect_evaluations", nf)
    return ok


# ---------------------------------------------------------------------------
# K: item 1, G-DIFF-POS at the audited kernel-lag reading
# ---------------------------------------------------------------------------


def block_K(qmax=5, dmult=2, gmax=45):
    ok = True
    n = 0
    nchain = 0
    for q, d, rho, G in bases(qmax, dmult, gmax):
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            s0 = rho if rho >= 1 else q
            for p in all_p(q):
                tot = sum(Es_eval(q, d, k, rho, G, s, p) for s in range(s0, G - q + 1, q))
                nchain += 1
                if tot != defect_form(q, d, k, rho, G, G, p) - defect_form(q, d, k, rho, G, s0, p):
                    ok = check(False, "K chain mismatch %r" % ((q, d, G, k, p),))
            if k > G - d:
                continue
            for p in all_p(q):
                n += 1
                lhs = (defect_form(q, d, k, rho, G + q, G + q - d, p)
                       - defect_form(q, d, k, rho, G, G - d, p))
                if lhs != -cutA(q, k, p):
                    ok = check(False, "K kernel-lag mismatch %r" % ((q, d, G, k, p),))
    ok &= counted("K_kernel_lag_checks", n)
    ok &= counted("K_chain_checks", nchain)
    return ok


# ---------------------------------------------------------------------------
# I: item 2, the same-instance reading
# ---------------------------------------------------------------------------


def block_I():
    ok = True
    # (a) the exact certificate at (q,d,G,k,L) = (4,8,45,14,45)
    q, d, G, k, L = 4, 8, 45, 14, 45
    m = G + d
    rho = G % q
    ok &= check(m > 6 * d, "I witness m > 6d")
    ok &= check(5 * m < 6 * L, "I witness 5m < 6L")
    ok &= check(G == L and G >= L, "I witness G = L")
    ok &= check(k <= G - d, "I witness k <= G-d")
    ok &= check(not orbit(q, k, G), "I witness non-orbit")
    ok &= check(rho > 0, "I witness rho > 0")
    # s = G is outside the E-system range 1 <= s <= L-q-1: this is a D-identity
    ok &= check(G > L - q - 1, "I witness s = G outside the E-system range")
    nfail = 0
    for p in all_p(q):
        lhs = defect_direct(q, d, k, rho, G, G + q, p) - defect_direct(q, d, k, rho, G, G, p)
        if lhs != -cutA(q, k, p):
            nfail += 1
            if p == (0, 1, 0, 1):
                ok &= check(lhs == -4 and cutA(q, k, p) == 0, "I p=0101 gives -4 != 0")
    ok &= counted("I_same_instance_failures", nfail)

    # (b) the shifted-instance scan, exactly as the packet verifier runs it
    n = nf = 0
    for q, d, rho, G in bases(3, 2, 25):
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            for s in range(k, G - k - q + 1):
                Gp = s + d
                n += 1
                if any(defect_form(q, d, k, rho, Gp, Gp + q, p) - defect_form(q, d, k, rho, Gp, Gp, p)
                       != -cutA(q, k, p) for p in all_p(q)):
                    nf += 1
    ok &= counted("I_shift_checks_packet", n)
    ok &= counted("I_shift_failures_packet", nf)

    # (c) R-O3M-1: the same scan with each shifted instance's own rho and
    # with a valid lag Gp + q < m' (equivalently d > q)
    nv = nfv = 0
    ns = nfs = 0
    n4 = nf4 = 0
    n4s = nf4s = 0
    for q, d, rho, G in bases(3, 2, 25):
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            for s in range(k, G - k - q + 1):
                Gp = s + d
                m = Gp + d
                if Gp + q >= m:
                    continue
                rp = Gp % q
                nv += 1
                bad = any(defect_direct(q, d, k, rp, Gp, Gp + q, p) - defect_direct(q, d, k, rp, Gp, Gp, p)
                          != -cutA(q, k, p) for p in all_p(q))
                if bad:
                    nfv += 1
                if s % q == G % q:
                    ns += 1
                    if bad:
                        nfs += 1
                    if s > 4 * d:
                        n4s += 1
                        if bad:
                            nf4s += 1
                if s > 4 * d:
                    n4 += 1
                    if bad:
                        nf4 += 1
    ok &= counted("I_shift_valid_checks", nv)
    ok &= counted("I_shift_valid_failures", nfv)
    ok &= counted("I_shift_slice_checks", ns)
    ok &= counted("I_shift_slice_failures", nfs)
    ok &= counted("I_shift_s4d_checks", n4)
    ok &= counted("I_shift_s4d_failures", nf4)
    ok &= counted("I_shift_slice_s4d_checks", n4s)
    ok &= counted("I_shift_slice_s4d_failures", nf4s)

    # (d) the R-O3S-3 explanatory witness: at d = q the lag s + q = m is the
    # boundary, outside the E-system range; it is a D-identity, not an E_s.
    q, d, k, G = 3, 3, 2, 16
    rho = G % q
    nwit = sum(1 for p in all_p(q)
               if defect_direct(q, d, k, rho, G, G + q, p) - defect_direct(q, d, k, rho, G, G, p)
               == -cutA(q, k, p))
    ok &= counted("I_witness_holds", nwit)
    ok &= check(G + q == G + d, "I witness lag is not the boundary m")
    return ok


# ---------------------------------------------------------------------------
# M: item 3, the M-IND scan
# ---------------------------------------------------------------------------


def block_M(qmax=5, dmult=2, gmax=45):
    ok = True
    hold = 0
    fail_out = 0
    hidden = 0
    witness = None
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        R = m - q - 1
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            E1 = E_forms(q, d, k, rho, G, R)
            E2 = E_forms(q, d, k, rho, G + q, R)
            for s in range(1, R + 1):
                same = E1[s] == E2[s]
                if G >= s + q + k:
                    hold += 1
                    if s > G - q - 1:
                        hidden += 1
                    if not same:
                        ok = check(False, "M in-scope mismatch %r" % ((q, d, G, k, s),))
                elif not same:
                    fail_out += 1
                    if witness is None:
                        witness = (q, d, k, rho, G, s)
    ok &= check(hidden == 0, "M in-scope check outside the E-system range")
    ok &= counted("M_hold_inside", hold)
    ok &= counted("M_fail_outside", fail_out)
    ok &= counted("M_first_failure_outside", witness)
    return ok


# ---------------------------------------------------------------------------
# N: item 4, Lemma INSERT
# ---------------------------------------------------------------------------


def block_N(qmax=4, dmult=2, gmax=25):
    ok = True
    n = 0
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        for k in range(1, G):
            K = G - k
            for p in all_p(q):
                b1 = gap_word(q, d, k, rho, G, p)
                b2 = gap_word(q, d, k, rho, G + q, p)
                per = [p[(t + K + k) % q] - p[(t + K) % q] for t in range(q)]
                u = m - k
                n += 1
                if b2 != b1[:u] + per + b1[u:]:
                    ok = check(False, "N insertion mismatch %r" % ((q, d, G, k, p),))
    ok &= counted("N_insertions", n)
    return ok


# ---------------------------------------------------------------------------
# T: items 5 and 8, the no-closure and scope text of the note
# ---------------------------------------------------------------------------


def note_text():
    return (HERE / "x10-o3-mind-506.md").read_text()


def norm(text):
    return re.sub(r"\s+", " ", text).strip()


def verdict_rows(text):
    rows = {}
    for line in text.splitlines():
        m = re.match(r"^\|\s*(\d+)\s*\|\s*(.*?)\s*\|\s*(.*?)\s*\|\s*$", line)
        if m:
            rows[int(m.group(1))] = (m.group(2), m.group(3))
    return rows


def block_T():
    ok = True
    text = note_text()
    rows = verdict_rows(text)
    ok &= counted("T_verdict_rows", len(rows))
    expect = {
        1: ("PROVED",),
        2: ("REFUTED",),
        3: ("OPEN",),
        4: ("PROVED",),
        5: ("NOT CLOSED",),
        6: ("PROVED",),
        7: ("FALSE",),
        8: ("FALSE",),
        9: ("NONE",),
        10: ("PROVED",),
        11: ("COMPUTED exact", "impossible"),
        12: ("OPEN",),
        13: ("OPEN",),
        14: ("PROVED",),
        15: ("NOT STARTED",),
        16: ("O3 OPEN",),
    }
    for index, toks in expect.items():
        cell = rows.get(index, ("", ""))[1]
        for tok in toks:
            ok &= check(tok in cell, "T row %d lacks %r: %r" % (index, tok, cell))
        if index in (3, 12, 13):
            ok &= check(not cell.startswith("**PROVED"), "T row %d upgraded: %r" % (index, cell))
    flat = norm(text)
    for phrase in [
        "O3 stays OPEN; no leaf upgraded; milestone 2 not complete",
        "`c = 3` is not started",
        "exactly `eps = 1/20`",
        "R-O3S-3 stays in force",
    ]:
        ok &= check(norm(phrase) in flat, "T note lacks %r" % phrase)
    # no claim removed by an earlier audit may be reintroduced
    for wrong in [
        "D(25) = -9",
        "the general span statement is still open",
        "outside the window, at `s = G (mod q)`, the identity fails",
        "E_s = c cut_A for all s",
        "M-IND is proved",
        "E-FORCE is proved for rho != 0",
    ]:
        ok &= check(norm(wrong) not in flat, "T note reintroduces %r" % wrong)
    # no Lean axiom/sorry/admit can be introduced by a docs-only packet; check the note
    for bad in ["sorry", "admit", " axiom "]:
        ok &= check(norm(bad) not in " " + flat + " ", "T note contains %r" % bad)
    return ok


# ---------------------------------------------------------------------------
# Z: items 6-8, the common zero set
# ---------------------------------------------------------------------------


def block_Z(qmax=5, dmult=2, gmax=45):
    ok = True
    ninst = nzero = nprim = nrho0 = nrhone = nviol = nnonconst = 0
    nrho0viol = 0
    maxz = 0
    first_viol = None
    for q, d, rho, G in bases(qmax, dmult, gmax):
        m = G + d
        Rmax = G - q - 1
        if Rmax < 1:
            continue
        Ps = all_p(q)
        nprim_candidates = sum(1 for p in Ps if minperiod(p) == q)
        if nprim_candidates == 0:
            ok = check(False, "Z primitive scan vacuous %r" % ((q, d, G),))
        for k in range(1, G):
            if orbit(q, k, G):
                continue
            Ef = E_forms(q, d, k, rho, G, Rmax)
            prof = {}
            for p in Ps:
                first = m
                for s in range(1, Rmax + 1):
                    if poly_eval(Ef[s], p) != 0:
                        first = s
                        break
                prof[p] = first
            for L in lrange(q, d, G):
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
                    if gcd(q, k) % mp != 0:
                        nviol += 1
                        if rho == 0:
                            nrho0viol += 1
                        key = (q, d, G, k, L, p, mp)
                        if first_viol is None or key < first_viol:
                            first_viol = key
                if (0,) * q not in Z or (1,) * q not in Z:
                    ok = check(False, "Z constants missing %r" % ((q, d, G, k),))
                if any(tuple(1 - x for x in p) not in Z for p in Z):
                    ok = check(False, "Z complement not closed %r" % ((q, d, G, k),))
    ok &= check(nrho0viol == 0, "Z rho = 0 containment violated")
    ok &= counted("Z_instances", ninst)
    ok &= counted("Z_zeros", nzero)
    ok &= counted("Z_nonconstant_zeros", nnonconst)
    ok &= counted("Z_primitive_zeros", nprim)
    ok &= counted("Z_zeros_rho0", nrho0)
    ok &= counted("Z_zeros_rho_nonzero", nrhone)
    ok &= counted("Z_containment_violations", nviol)
    ok &= counted("Z_rho0_violations", nrho0viol)
    ok &= counted("Z_max_zero_set", maxz)
    ok &= counted("Z_first_violation", first_viol)

    # the exact counterexample, definitionally
    q, d, G, k, L, p = 4, 4, 27, 25, 26, (0, 1, 0, 1)
    rho = G % q
    R = L - q - 1
    ok &= check(all(defect_direct(q, d, k, rho, G, s + q, p) - defect_direct(q, d, k, rho, G, s, p) == 0
                    for s in range(1, R + 1)), "Z counterexample not all zero definitionally")
    ok &= check(cutA(q, k, p) == 4, "Z counterexample cut_A")
    ok &= check(gcd(q, k) == 1 and minperiod(p) == 2, "Z counterexample period data")
    ok &= check(not kinvariant(q, k, p), "Z counterexample is k-invariant")

    # CUT-A-KERNEL consistency (it is about cut_A = 0, not about zeros)
    nk = 0
    for q2 in range(2, 7):
        for k2 in range(0, 11):
            for p2 in all_p(q2):
                nk += 1
                if (cutA(q2, k2, p2) == 0) != kinvariant(q2, k2, p2):
                    ok = check(False, "Z CUT-A-KERNEL mismatch %r" % ((q2, k2, p2),))
    ok &= counted("Z_cut_a_kernel_checks", nk)
    return ok


# ---------------------------------------------------------------------------
# C: items 10-12, the ideal certificates
# ---------------------------------------------------------------------------

SPAN_FAILURES = [(4, 4, 21, 19, 21), (6, 6, 31, 28, 31), (6, 6, 31, 29, 31), (6, 6, 33, 31, 33)]


def monomials(q, deg):
    subs = [()]
    subs += [(i,) for i in range(q)]
    if deg >= 2:
        subs += [(i, j) for i in range(q) for j in range(i + 1, q)]
    return subs


def monomial_value(sub, p):
    r = 1
    for i in sub:
        r *= p[i]
    return r


def solve_certificate(q, d, k, rho, G, L, deg):
    R = L - q - 1
    subs = monomials(q, deg)
    rows = []
    for p in all_p(q):
        ev = [Es_eval(q, d, k, rho, G, s, p) for s in range(1, R + 1)]
        rows.append(([ev[s] * monomial_value(sub, p) for s in range(R) for sub in subs], cutA(q, k, p)))
    sol = rref_solve(rows, R * len(subs))
    return sol, subs


def block_C():
    ok = True
    ncert = 0
    for q, d, G, k, L in SPAN_FAILURES:
        rho = G % q
        lin, _ = solve_certificate(q, d, k, rho, G, L, 0)
        ok &= check(lin is None, "C linear certificate exists %r" % ((q, d, G, k),))
        sol, subs = solve_certificate(q, d, k, rho, G, L, 2)
        if sol is None:
            ok = check(False, "C no degree-2 certificate %r" % ((q, d, G, k),))
            continue
        # verify the certificate on the whole binary cube
        valid = True
        for p in all_p(q):
            lhs = 0
            for s in range(L - q - 1):
                g = sum(sol[s * len(subs) + t] * monomial_value(subs[t], p) for t in range(len(subs)))
                lhs += g * Es_eval(q, d, k, rho, G, s + 1, p)
            if lhs != cutA(q, k, p):
                valid = False
        ok &= check(valid, "C certificate invalid %r" % ((q, d, G, k),))
        ncert += 1
        nz = sum(1 for x in sol if x != 0)
        ok &= counted("C_nonzero_%d_%d_%d_%d" % (q, d, G, k), nz)
        if (q, d, G, k) == (4, 4, 21, 19):
            ok &= counted("C_solution_4_4_21_19", tuple((i, x) for i, x in enumerate(sol) if x != 0))
            # the displayed identity is exact as a polynomial identity here
            g1 = {subs[i]: x for i, x in enumerate(sol) if x != 0 and i < len(subs)}
            diff = poly_mul(g1, E_forms(q, d, k, rho, G, L - q - 1)[1])
            diff = poly_add(diff, {mo: 4 * c for mo, c in E_forms(q, d, k, rho, G, L - q - 1)[16].items()})
            for c in range(q):
                t = poly_add({(c,): 1}, {((c + k) % q,): 1}, -1)
                diff = poly_add(diff, poly_mul(t, t), -1)
            ok &= counted("C_polynomial_residual_terms", len(diff))
    ok &= counted("C_certificates", ncert)

    # impossibility at the counterexample instance, any degree: at p = 0101
    # every E_s vanishes and cut_A = 4, so evaluating a certificate gives 0 = 4.
    q, d, G, k, L = 4, 4, 27, 25, 26
    rho = G % q
    p = (0, 1, 0, 1)
    ok &= check(all(Es_eval(q, d, k, rho, G, s, p) == 0 for s in range(1, L - q)),
                "C impossibility: some E_s nonzero at 0101")
    ok &= check(cutA(q, k, p) == 4, "C impossibility: cut_A != 4")
    return ok


# ---------------------------------------------------------------------------
# V: item 9, the packet verifier's structure and mutation sensitivity
# ---------------------------------------------------------------------------

TARGET = HERE / "verify_506_x10_o3_mind.py"


def load_target(source, name):
    mod = types.ModuleType(name)
    mod.__dict__["__name__"] = name
    exec(compile(source, str(TARGET), "exec"), mod.__dict__)
    return mod


def run_target_block(mod, block, args):
    mod.RECORD = {}
    mod.PINS = {"default": {}}
    mod.MODE = "default"
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            res = getattr(mod, block)(*args)
    except Exception as exc:  # a mutation may make the block crash
        return ("EXC", type(exc).__name__), None
    return res, dict(mod.RECORD)


VERIFIER_MUTATIONS = [
    ("M-IND condition >= -> >",
     "if G >= s + q + k:", "if G > s + q + k:", "block_C", (3, 2, 20)),
    ("M-IND s range shortened",
     "            for s in range(1, m - q):\n                same = all(",
     "            for s in range(1, m - q - 1):\n                same = all(", "block_C", (3, 2, 20)),
    ("rho = 0 branch swapped",
     "                if rho == 0:\n                    nrho0 += len(Z)",
     "                if rho != 0:\n                    nrho0 += len(Z)", "block_D", (4, 2, 20)),
    ("INSERT offset off by one",
     "                u = m - k", "                u = m - k + 1", "block_B", (3, 2, 20)),
    ("kernel lag replaced by G+q",
     "defect_fast(q, d, k, rho, G + q, G + q - d, p) - defect_fast(q, d, k, rho, G, G - d, p)",
     "defect_fast(q, d, k, rho, G + q, G + q, p) - defect_fast(q, d, k, rho, G, G - d, p)",
     "block_F", (3, 2, 20)),
    ("kernel k loop drops its last value",
     "        for k in range(1, G):\n            if orbit(q, k, G):\n                continue\n            for p in all_p(q):\n                tot = 0",
     "        for k in range(1, G - 1):\n            if orbit(q, k, G):\n                continue\n            for p in all_p(q):\n                tot = 0",
     "block_F", (3, 2, 20)),
    ("primitive test mp == q -> mp >= 1",
     "                    if mp == q:", "                    if mp >= 1:", "block_D", (4, 2, 20)),
    ("inserted period shifted by one",
     "                per = tuple(p[(t + K + k) % q] - p[(t + K) % q] for t in range(q))",
     "                per = tuple(p[(t + K + k + 1) % q] - p[(t + K) % q] for t in range(q))",
     "block_B", (3, 2, 20)),
    ("L-range lower end raised",
     "    lo = lmin(q, d, G)", "    lo = lmin(q, d, G) + 1", "block_D", (4, 2, 20)),
    ("A block s range shortened",
     "            for s in range(1, m):", "            for s in range(1, m - 1):", "block_A", (3, 1, 16)),
]


def block_V():
    ok = True
    src = TARGET.read_text()
    tree = ast.parse(src)

    # every counted() call is pinned (in default; the deep gap is a finding)
    names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "counted":
            if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                names.add(node.args[0].value)
    ok &= counted("V_counted_names", len(names))
    base = load_target(src, "target_base")
    ok &= check(names <= set(base.PINS["default"]), "V unpinned counted names in default: %r"
                % (names - set(base.PINS["default"]),))
    ok &= check(names - set(base.PINS["deep"]) == {"E_solution_4_4_21_19"},
                "V unpinned counted names in deep: %r" % (names - set(base.PINS["deep"]),))

    # every block result is part of main's final conjunction
    main_fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    assigned = set()
    conj = set()
    for node in ast.walk(main_fn):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Call) \
                and isinstance(node.targets[0], ast.Name) and re.match(r"^ok[A-Z]$", node.targets[0].id):
            assigned.add(node.targets[0].id)
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name) \
                and node.targets[0].id == "ok" and isinstance(node.value, ast.BoolOp):
            conj = {v.id for v in node.value.values if isinstance(v, ast.Name)}
    ok &= counted("V_block_results", len(assigned))
    ok &= check(assigned == conj, "V blocks not all in the final conjunction: %r vs %r" % (assigned, conj))
    ok &= check("return 0 if ok else 1" in src, "V main does not return nonzero on failure")

    # mutation sensitivity on small ranges
    caught = survived = 0
    for label, old, new, block, args in VERIFIER_MUTATIONS:
        if src.count(old) != 1:
            ok = check(False, "V mutation anchor not unique: %r" % label)
            continue
        mut = load_target(src.replace(old, new, 1), "target_mut")
        r_base, rec_base = run_target_block(base, block, args)
        r_mut, rec_mut = run_target_block(mut, block, args)
        if (not r_base) or rec_base is None:
            ok = check(False, "V base block fails: %r" % label)
            continue
        if (r_mut != r_base) or (rec_mut != rec_base):
            caught += 1
        else:
            survived += 1
            print("V SURVIVED:", label)
    ok &= counted("V_mutations_caught", caught)
    ok &= counted("V_mutations_run", caught + survived)
    return ok


# ---------------------------------------------------------------------------
# P: item 10, the O3 gap-map entry
# ---------------------------------------------------------------------------


def gap_map_text():
    return (HERE / "m2-gap-map-506.md").read_text()


def block_P():
    ok = True
    text = gap_map_text()
    flat = norm(text)
    ok &= check("[x10-o3-mind-506.md](x10-o3-mind-506.md)" in text, "P mind note not linked")
    ok &= check("[x10-o3-mind-506-review.md](x10-o3-mind-506-review.md)" in text,
                "P review not linked")
    ok &= check("[verify_506_x10_o3_mind_audit.py](verify_506_x10_o3_mind_audit.py)" in text,
                "P audit verifier not linked")
    ok &= check("O3-mind packet" in flat and "UNAUDITED" in flat, "P packet entry not labelled")
    ok &= check("O3 stays OPEN; no leaf upgraded; milestone 2 not complete" in flat,
                "P O3 status")
    # the O3 tree entry keeps the OPEN label
    ok &= check("ENTRY E16\nNODE: X9' near-full branch R1\nLABEL: OPEN" in text,
                "P E16 label changed")
    # the audit status quote must occur verbatim in the review note
    review_path = HERE / "x10-o3-mind-506-review.md"
    if not review_path.is_file():
        return check(False, "P review note missing")
    review = norm(review_path.read_text())
    marker = "Audit (2026-12-18, O3-mind packet)."
    pos = text.find(marker)
    ok &= check(pos >= 0, "P audit paragraph missing")
    quotes = []
    if pos >= 0:
        m = re.search(r"AUDIT-STATUS:\s*<<(.*?)>>", text[pos:], re.S)
        if m:
            quotes.append(m.group(1))
    ok &= counted("P_audit_status_quotes", len(quotes))
    if quotes:
        ok &= check(norm(quotes[0]) in review, "P AUDIT-STATUS quote not verbatim in the review")
    return ok


# ---------------------------------------------------------------------------


def main(argv):
    global MODE
    deep = "--deep" in argv
    MODE = "deep" if deep else "default"
    if deep:
        qS, dS, gS = 4, 2, 22
        qK, dK, gK = 6, 2, 50
        qM, dM, gM = 6, 2, 50
        qN, dN, gN = 5, 2, 40
        qZ, dZ, gZ = 5, 3, 55
    else:
        qS, dS, gS = 4, 1, 16
        qK, dK, gK = 5, 2, 45
        qM, dM, gM = 5, 2, 45
        qN, dN, gN = 4, 2, 25
        qZ, dZ, gZ = 5, 2, 45

    blocks = [
        ("S symbolic forms vs definitional defect", lambda: block_S(qS, dS, gS)),
        ("K G-DIFF-POS kernel-lag reading", lambda: block_K(qK, dK, gK)),
        ("I same-instance refutation", block_I),
        ("M M-IND scan", lambda: block_M(qM, dM, gM)),
        ("N Lemma INSERT", lambda: block_N(qN, dN, gN)),
        ("T verdict table and scope text", block_T),
        ("Z common zero set", lambda: block_Z(qZ, dZ, gZ)),
        ("C ideal certificates", block_C),
        ("V packet verifier structure", block_V),
        ("P O3 gap-map entry", block_P),
    ]
    ok = True
    for label, fn in blocks:
        print("== %s ==" % label)
        ok = fn() and ok
    if "--record" in argv:
        print('    "%s": {' % MODE)
        for name in sorted(RECORD):
            print("        %r: %r," % (name, RECORD[name]))
        print("    },")
    import resource
    print("peak memory %.1f MB, elapsed %.1f s" % (
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, time.time() - T0))
    print("OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
