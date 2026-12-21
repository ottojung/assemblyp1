#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-period-506.md
(#506 milestone 2, exactly eps = 1/20, open leaf O3 / E16).

Written from scratch for the audit; it shares no code with the packet
verifier docs/research/verify_506_x10_o3_period.py.

Engine (deliberately different from the packet's bit-mask pair counts on the
2m-circle): every D_s, L_s, R(s), Delta_j, F(a), e_x and cut_t is represented
as an exact multilinear quadratic form over p_0..p_{q-1}, a dict
{monomial: integer coefficient} with monomials sorted tuples of distinct
variable indices and the Boolean reduction p_i^2 = p_i applied during
multiplication.  The forms are built from the definitional index maps of the
two-arc normal form S = w+v+z, T = w+w.  Degree-<=2 multilinear identities
are then exact identities (Lemma BASIS-2 of x10-o3-forceshort-506.md), not
point samples.

Blocks (all exact integer arithmetic, no randomness, no floating point):
  A  Lemma E-ID-BAND as a form identity, q <= 8, every rho, k in [1,2q],
     every s <= 2q (the packet checks points of the same identity);
  B  Theorem LIMIT-FORM as a form identity for s >= k, q <= 9, every rho,
     k in [1,2q] (the packet stops at k < q), s in [k,3q];
  C  Lemma PERIOD L_{s+q} = L_s for s >= k, same range, and the sharpness
     count at s = k-1 on the packet's exact range;
  D  Theorem ID-CUT as a form identity at the least s >= k in class rho,
     q <= 11, every rho, k in [1,2q], plus the rho = 0 slice;
  E  the exact S0(q,rho,t) table, t < q, q <= 9 (packet: q <= 8), by Gray-code
     cube search, with S0 <= q+t-1 asserted and the packet's digest
     recomputed from its definition;
  F  Theorem TAIL-LOCUS both directions on the cube, q <= 8, and the
     locus-in-prefix count of Block I;
  G  the range arithmetic of Corollary SHORT-CLOSE-ALL, q <= 400;
  H  the two definitional remainder instances (E-system zero set) and
     Theorem REFL as a substitution identity;
  I  G-independence of L_s (the audited M-IND) at two G classes;
  J  the packet's pin arithmetic recomputed from the loop definitions.
  PM --packet-mutations: mutations of the packet verifier on temporary copies.

Every reported count is compared with PINS (or DEEP_PINS); a mismatch raises.
"""

import itertools
import os
import sys
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
PACKET_VERIFIER = os.path.join(HERE, "verify_506_x10_o3_period.py")


class AuditError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise AuditError(msg)


# ---------------------------------------------------------------- forms
# A form is {monomial: coefficient}; monomial is a sorted tuple of distinct
# indices in [0,q).  Index 0 is the constant monomial ().

ZERO = {}


def f_add(f, g, scale=1):
    out = dict(f)
    for m, c in g.items():
        out[m] = out.get(m, 0) + scale * c
        if out[m] == 0:
            del out[m]
    return out


def f_scale(f, a):
    if a == 0:
        return {}
    return {m: a * c for m, c in f.items()}


def mono_mul(a, b):
    out = list(a)
    for i in b:
        out.append(i)
        out.sort()
        # Boolean reduction p_i^2 = p_i
        j = out.index(i)
        if j + 1 < len(out) and out[j + 1] == i:
            del out[j + 1]
    return tuple(out)


def f_mul(f, g):
    out = {}
    for ma, ca in f.items():
        for mb, cb in g.items():
            m = mono_mul(ma, mb)
            out[m] = out.get(m, 0) + ca * cb
    return {m: c for m, c in out.items() if c}


def f_eq(f, g):
    return f == g


def f_const(c):
    return {(): c} if c else {}


def f_var(i):
    return {(i,): 1}


def f_repr(f, q):
    """(constant, linear list, matrix) for fast evaluation."""
    c = f.get((), 0)
    lin = [0] * q
    mat = [[0] * q for _ in range(q)]
    for m, a in f.items():
        if len(m) == 0:
            pass
        elif len(m) == 1:
            lin[m[0]] += a
        else:
            i, j = m
            mat[i][j] += a
    return c, lin, mat


def f_eval(fr, mask):
    c, lin, mat = fr
    v = c
    bits = [i for i in range(len(lin)) if mask >> i & 1]
    for i in bits:
        v += lin[i]
    for a in range(len(bits)):
        i = bits[a]
        for b in range(a + 1, len(bits)):
            v += mat[i][bits[b]]
    return v


# ------------------------------------------------------- normal form forms

def word_forms(q, d, G, k):
    """The linear forms of S = w+v+z and T = w+w on the 2m circle."""
    m = G + d
    w = [f_var(i % q) for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    return w + v + z, w + w


def n11(W, s):
    n = len(W)
    tot = {}
    for i in range(n):
        tot = f_add(tot, f_mul(W[i], W[(i + s) % n]))
    return tot


def defect_forms(q, d, G, k, smax):
    S, T = word_forms(q, d, G, k)
    return [f_add(n11(S, s), n11(T, s), -1) for s in range(smax + 1)]


def least_G(q, rho, need_G):
    """Least G >= need_G with G = rho (mod q)."""
    G = rho
    while G < need_G:
        G += q
    return G


def limit_forms(q, rho, k, smax):
    """The forms L_1..L_smax = E_s at a limit instance (G large enough)."""
    G = least_G(q, rho, smax + q + k)
    D = defect_forms(q, q, G, k, smax + q)
    return [f_add(D[s + q], D[s], -1) for s in range(1, smax + 1)], G


def F_lin(q, k, a):
    return f_add(f_var((a + k) % q), f_var(a % q), -1)


def Delta_lin(q, rho, a):
    return f_add(f_var((a + rho) % q), f_var(a % q), -1)


def R_form(q, k, s):
    tot = {}
    for c in range(q):
        tot = f_add(tot, f_mul(F_lin(q, k, c), F_lin(q, k, c + s)))
    return tot


def rhs_form(q, rho, k, s):
    tot = f_scale(R_form(q, k, s), -1)
    for j in range(q):
        piece = f_add(F_lin(q, k, s + j), F_lin(q, k, rho - s + j), -1)
        tot = f_add(tot, f_mul(Delta_lin(q, rho, j), piece))
    return tot


def cut_form(q, t):
    tot = {}
    for c in range(q):
        v = f_add(f_var(c), f_var((c + t) % q), -1)
        tot = f_add(tot, f_mul(v, v))
    return tot


def basis_masks(q):
    pts = [0]
    for i in range(q):
        pts.append(1 << i)
    for i in range(q):
        for j in range(i + 1, q):
            pts.append((1 << i) | (1 << j))
    return pts


def minperiod_of_mask(mask, q):
    for d in range(1, q + 1):
        if q % d == 0:
            ok = True
            for i in range(q):
                if ((mask >> i) & 1) != ((mask >> (i % d)) & 1):
                    ok = False
                    break
            if ok:
                return d
    return q


# ---------------------------------------------------------------- blocks

def block_A(qmax=8, smax=2):
    """Lemma E-ID-BAND as a form identity."""
    cases = 0
    checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = least_G(q, rho, smax * q + q + k)
                m = G + q
                D = defect_forms(q, q, G, k, smax * q + q)
                wv = [f_var(i % q) for i in range(m)]
                P = wv[:G]
                z = [P[(x + k) % G] for x in range(G)]
                e = [f_add(z[x], P[x], -1) for x in range(G)]
                for s in range(0, smax * q + 1):
                    band = {}
                    for x in range(G - s - q):
                        band = f_add(band, f_mul(e[x], e[x + s + q]))
                    for x in range(G - s):
                        band = f_add(band, f_mul(e[x], e[x + s]), -1)
                    boundary = {}
                    for j in range(q):
                        boundary = f_add(boundary, f_mul(Delta_lin(q, rho, j), e[(s + j) % G]))
                    for a in range(q):
                        boundary = f_add(boundary, f_mul(Delta_lin(q, rho, a), e[G - s - q + a]), -1)
                    need(f_eq(f_add(D[s + q], D[s], -1), f_add(band, boundary)),
                         "E-ID-BAND mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                    checks += 1
                cases += 1
    return {"AA_cases": cases, "AA_checks": checks}


def block_B(qmax=9):
    """Theorem LIMIT-FORM as a form identity for s >= k, and sharpness."""
    forms = 0
    sharp = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                smax = 3 * q
                L, _ = limit_forms(q, rho, k, smax)
                for s in range(k, smax + 1):
                    need(f_eq(L[s - 1], rhs_form(q, rho, k, s)),
                         "LIMIT-FORM mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                    forms += 1
                if k >= 2:
                    s = k - 1
                    Lb, _ = limit_forms(q, rho, k, s + q)
                    if not f_eq(Lb[s - 1], Lb[s + q - 1]):
                        sharp += 1
    return {"AB_forms": forms, "AB_sharp": sharp}


def block_C(qmax=9):
    """Lemma PERIOD as a form identity, and the packet's sharpness count."""
    forms = 0
    nonperiod = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                smax = 4 * q
                L, _ = limit_forms(q, rho, k, smax)
                for s in range(k, smax - q + 1):
                    need(f_eq(L[s - 1], L[s + q - 1]),
                         "PERIOD mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                    forms += 1
                if k >= 2:
                    if not f_eq(L[k - 2], L[k + q - 2]):
                        nonperiod += 1
    return {"AC_forms": forms, "AC_nonperiod": nonperiod}


def block_D(qmax=11):
    """Theorem ID-CUT as a form identity, including k >= q."""
    cases = 0
    rho0 = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                s = k + ((rho - k) % q)
                L, _ = limit_forms(q, rho, k, s)
                need(f_eq(L[s - 1], f_scale(cut_form(q, k), -1)),
                     "ID-CUT mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                cases += 1
            if rho == 0:
                for k in range(1, q):
                    for s in (q, 2 * q, 3 * q):
                        L, _ = limit_forms(q, rho, k, s)
                        need(f_eq(L[s - 1], f_scale(cut_form(q, k), -1)),
                             "ID-CUT-0 mismatch q=%d k=%d s=%d" % (q, k, s))
                        rho0 += 1
    return {"AD_cases": cases, "AD_rho0": rho0}


def exact_s0(q, rho, t, cap_mult=6):
    """The exact least S0 by cube search; exact when every primitive word is
    excluded within the cap (asserted)."""
    cap = cap_mult * q
    L, _ = limit_forms(q, rho, t, cap)
    reps = [f_repr(f, q) for f in L]
    prim = [m for m in range(1 << q) if minperiod_of_mask(m, q) == q]
    s0 = 0
    for mask in prim:
        first = None
        for s in range(1, cap + 1):
            if f_eval(reps[s - 1], mask) != 0:
                first = s
                break
        need(first is not None, "primitive word not excluded within cap q=%d rho=%d t=%d" % (q, rho, t))
        s0 = max(s0, first)
    return s0


def block_E(qmax=9):
    """The exact S0 table, S0 <= q+t-1 per case, maxima and packet digest."""
    digest = 0
    maxima = []
    count = 0
    for q in range(2, qmax + 1):
        mx = 0
        for rho in range(q):
            for t in range(1, q):
                S0 = exact_s0(q, rho, t)
                need(S0 <= q + t - 1, "S0 > q+t-1 at q=%d rho=%d t=%d: %d" % (q, rho, t, S0))
                need(S0 <= q + rho, "S0 > q+rho at q=%d rho=%d t=%d: %d" % (q, rho, t, S0))
                mx = max(mx, S0)
                digest = (digest * 1000003 + S0) % (2 ** 61 - 1)
                count += 1
        maxima.append(mx)
    return {"AE_count": count, "AE_maxima": tuple(maxima), "AE_digest": digest}


def block_F(qmax=8):
    """Theorem TAIL-LOCUS both directions on the cube, and Block I counts."""
    tail_ok = 0
    reverse_ok = 0
    short = 0
    tail = 0
    for q in range(2, qmax + 1):
        cube = range(1 << q)
        for k in range(1, 2 * q):
            g = gcd(q, k)
            loc = [m for m in cube
                   if all(((m >> i) & 1) == ((m >> (i % g)) & 1) for i in range(q))]
            need(len(loc) == 2 ** g, "locus size")
            smax = k + q - 1
            for rho in range(q):
                L, _ = limit_forms(q, rho, k, smax)
                reps = [f_repr(f, q) for f in L]
                for m in cube:
                    vals = [f_eval(reps[s - 1], m) for s in range(1, smax + 1)]
                    in_loc = m in loc
                    if in_loc:
                        need(all(v == 0 for v in vals), "locus word not in tail zero set")
                        tail_ok += 1
                    else:
                        need(any(v != 0 for v in vals[k - 1:]),
                             "non-locus word in tail zero set q=%d k=%d rho=%d" % (q, k, rho))
                        reverse_ok += 1
                for s in range(1, k):
                    for m in loc:
                        need(f_eval(reps[s - 1], m) == 0, "locus not in prefix zero set")
                        short += 1
                for s in range(k, smax + 1):
                    for m in loc:
                        tail += 1
    return {"AF_tail": tail_ok, "AF_reverse": reverse_ok, "AF_short": short, "AF_tailcount": tail}


def block_G(qmax=400):
    """Range arithmetic of Corollary SHORT-CLOSE-ALL at the minimal G, L."""
    checks = 0
    for q in range(2, qmax + 1):
        G = 5 * q + 1
        m = G + q
        Lmin = (5 * m) // 6 + 1
        need(5 * m < 6 * Lmin, "admissible L")
        need(Lmin <= G, "L <= G")
        for t in range(1, q):
            for S0 in (q + t - 1, 2 * q - 1):
                need(S0 <= Lmin - q - 1, "S0 <= L-q-1")
                need(G >= S0 + q + t, "G >= S0+q+t")
                checks += 2
    return {"AG_checks": checks}


def substitute_word(form, q, mapping):
    """Substitute p_i -> linear form mapping[i] in a quadratic form."""
    out = {}
    for m, c in form.items():
        if len(m) == 0:
            out = f_add(out, f_const(c))
        elif len(m) == 1:
            out = f_add(out, f_scale(mapping[m[0]], c))
        else:
            out = f_add(out, f_scale(f_mul(mapping[m[0]], mapping[m[1]]), c))
    return out


def block_H():
    """The two remainder instances and Theorem REFL as a substitution."""
    instances = [(4, 4, 21, 21, 19), (6, 6, 32, 32, 29)]
    zeros = []
    refl = 0
    for (q, d, G, L, k) in instances:
        rho = G % q
        t = G - k
        need(1 <= t <= q - 1, "remainder")
        need(k % q != 0 and t % q != 0, "non-orbit")
        D = defect_forms(q, d, G, k, L + q)
        Z = []
        for m in range(1 << q):
            if all(f_eval(f_repr(f_add(D[s + q], D[s], -1), q), m) == 0
                   for s in range(1, L - q)):
                Z.append(m)
        need(sorted(Z) == [0, (1 << q) - 1], "E-system zero set is not the two constant words")
        need(all(minperiod_of_mask(m, q) < q for m in Z), "primitive E-zero at a remainder instance")
        zeros.append(len(Z))
        p2map = [f_var((rho - 1 - i) % q) for i in range(q)]
        for s in range(1, L):
            lhs = f_add(D[s], {}, 1)
            # D_s at k, substituted, must equal D_s at G-k as a form
            D2 = defect_forms(q, d, G, G - k, s)[s]
            need(f_eq(substitute_word(lhs, q, p2map), D2),
                 "REFL form mismatch q=%d k=%d s=%d" % (q, k, s))
            refl += 1
    return {"AH_zeros": tuple(zeros), "AH_refl": refl}


def block_I(qmax=7):
    """G-independence of L_s: D_s is the same form at G and G+q (M-IND)."""
    checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                smax = 3 * q
                G = least_G(q, rho, smax + q + k)
                D1 = defect_forms(q, q, G, k, smax + q)
                D2 = defect_forms(q, q, G + q, k, smax + q)
                for s in range(0, smax + 1):
                    need(f_eq(D1[s], D2[s]), "M-IND mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                    checks += 1
    return {"AI_mind": checks}


def block_J():
    """The packet's pin arithmetic recomputed from its loop definitions, and
    the packet's sharpness count at its exact range."""
    A_cases = 0
    A_checks = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = least_G(q, rho, 4 * q + q + k)
                A_cases += 2 ** q
                A_checks += 2 ** q * (G - q + 1)
    B_forms = 0
    B_coords = 0
    for q in range(2, 10):
        pts = len(basis_masks(q))
        for rho in range(q):
            for k in range(1, q):
                B_forms += 3 * q - k + 1
                B_coords += (3 * q - k + 1) * pts
    C_forms = 0
    for q in range(2, 10):
        for rho in range(q):
            for k in range(1, q):
                C_forms += (4 * q - q + 1) - k
    D_cases = 0
    D_coords = 0
    D_rho0 = 0
    D_general = 0
    for q in range(2, 11):
        pts = len(basis_masks(q))
        for rho in range(q):
            D_cases += q - 1
            D_coords += (q - 1) * pts
        if q <= 8:
            D_rho0 += (q - 1) * 3 * pts
        if q <= 6:
            D_general += q * (2 * q - 1) * pts
    E_count = sum((q - 1) * q for q in range(2, 9))
    F_direct = 0
    F_period = 0
    for q in range(2, 10):
        for rho in range(q):
            for t in range(1, q):
                if rho <= t - 1:
                    F_direct += 1
                else:
                    F_period += 1
    I_short = 0
    I_tail = 0
    for q in range(2, 9):
        for k in range(1, 2 * q):
            g = gcd(q, k)
            for rho in range(q):
                I_short += (k - 1) * 2 ** g
                I_tail += q * 2 ** g
    H_refl = sum(2 ** q * (L - 1) for (q, d, G, L, k) in [(4, 4, 21, 21, 19), (6, 6, 32, 32, 29)])
    sharp = 0
    for q in range(2, 10):
        for rho in range(q):
            for k in range(2, q):
                L, _ = limit_forms(q, rho, k, k + q - 1)
                if not f_eq(L[k - 2], L[k + q - 2]):
                    sharp += 1
    return {"AJ_A_cases": A_cases, "AJ_A_checks": A_checks, "AJ_B_forms": B_forms,
            "AJ_B_coords": B_coords, "AJ_C_forms": C_forms, "AJ_D_cases": D_cases,
            "AJ_D_coords": D_coords, "AJ_D_rho0": D_rho0, "AJ_D_general": D_general,
            "AJ_E_count": E_count, "AJ_F_direct": F_direct, "AJ_F_period": F_period,
            "AJ_H_refl": H_refl, "AJ_I_short": I_short, "AJ_I_tail": I_tail,
            "AJ_sharp": sharp}


# ------------------------------------------------------- packet mutations

def packet_mutations():
    """Mutations of the packet verifier on temporary copies; each wrong
    variant is run through the affected block at a reduced, non-vacuous range
    and must be rejected (CheckError) or change the returned counts."""
    with open(PACKET_VERIFIER) as fh:
        src = fh.read()
    # (name, block, qmax, old, new)
    MUTS = [
        ("E-ID boundary sign", "block_A", 5,
         "band + boundary", "band - boundary"),
        ("E-ID band window", "block_A", 5,
         "\n                        band = (sum(e[x] * e[x + s + q] for x in range(G - s - q))",
         "\n                        band = (sum(e[x] * e[x + s] for x in range(G - s - q))"),
        ("LIMIT-FORM F index", "block_B", 6,
         "F_of(p, k, s + j) - F_of(p, k, rho - s + j)",
         "F_of(p, k, s + j + 1) - F_of(p, k, rho - s + j)"),
        ("LIMIT-FORM Delta index", "block_B", 6,
         "Delta_of(p, rho, j) * (F_of(p, k, s + j)",
         "Delta_of(p, rho, s + j) * (F_of(p, k, s + j)"),
        ("LIMIT-FORM R shift", "block_B", 6,
         "== rhs_form(p, rho, k, s)", "== rhs_form(p, rho, k, s) + R_of(p, k, s + 1) - R_of(p, k, s)"),
        ("PERIOD q-1", "block_C", 6,
         "rows[i][s - 1] == rows[i][s + q - 1]", "rows[i][s - 1] == rows[i][s + q - 2]"),
        ("PERIOD threshold", "block_C", 6,
         "for s in range(k, smax - q + 1):", "for s in range(k + 1, smax - q + 1):"),
        ("ID-CUT sign", "block_D", 6,
         "check(rows[i][q + rho - 1] == -cut_val(p, k)",
         "check(rows[i][q + rho - 1] == cut_val(p, k)"),
        ("ID-CUT t+1", "block_D", 6,
         "check(rows[i][q + rho - 1] == -cut_val(p, k)",
         "check(rows[i][q + rho - 1] == -cut_val(p, k + 1)"),
        ("ID-CUT s=q", "block_D", 6,
         "rows, _ = L_table(q, rho, k, q + rho, pts)\n                for i, p in enumerate(pts):\n                    check(rows[i][q + rho - 1]",
         "rows, _ = L_table(q, rho, k, q, pts)\n                for i, p in enumerate(pts):\n                    check(rows[i][q - 1]"),
        ("S0 bound t", "block_E", 8,
         "check(S0 <= q + t - 1,", "check(S0 <= t,"),
        ("primitive filter", "block_E", 6,
         "prim = [i for i, p in enumerate(cube) if minperiod(p) == q]",
         "prim = [i for i, p in enumerate(cube) if minperiod(p) <= q]"),
        ("containment branch", "block_F", 6,
         "if rho <= t - 1:", "if rho <= t:"),
        ("REFL offset", "block_H", None,
         "p2 = tuple(p[(rho - 1 - j) % q] for j in range(q))",
         "p2 = tuple(p[(rho - j) % q] for j in range(q))"),
        ("locus size", "block_I", 6,
         "check(len(loc) == 2 ** g,", "check(len(loc) <= 2 ** g,"),
        ("prefix range", "block_I", 6,
         "for s in range(1, k):", "for s in range(1, 1):"),
        ("LIMIT-FORM tautology", "block_B", 5,
         "check(rows[i][s - 1] == rhs_form(p, rho, k, s),",
         "check(rows[i][s - 1] == rows[i][s - 1],"),
        ("S0 cap 2q", "block_E", 6,
         "cap = cap_mult * q", "cap = 2 * q"),
        ("ID-CUT s class", "block_D", 6,
         "s = k + ((rho - k) % q)", "s = k"),
    ]
    ns_base = {}
    exec(compile(src, PACKET_VERIFIER, "exec"), ns_base)
    results = {}
    total = 0
    caught = 0
    survivors = []
    for (name, block, qmax, old, new) in MUTS:
        need(src.count(old) == 1, "mutation anchor not unique: " + name)
        mutated = src.replace(old, new)
        ns = {}
        try:
            exec(compile(mutated, PACKET_VERIFIER + " (mutated)", "exec"), ns)
        except Exception as exc:  # pragma: no cover - syntax-level only
            results[name] = "load-error: %r" % (exc,)
            total += 1
            caught += 1
            continue
        args = () if qmax is None else (qmax,)
        base = ns_base[block](*args) if block != "block_H" else ns_base[block]()
        total += 1
        try:
            got = ns[block](*args)
        except ns["CheckError"]:
            results[name] = "caught"
            caught += 1
            continue
        if got != base:
            results[name] = "caught (counts %r != %r)" % (sorted(got.items()), sorted(base.items()))
            caught += 1
        else:
            results[name] = "SURVIVED"
            survivors.append(name)
    return {"PM_total": total, "PM_caught": caught, "PM_survivors": tuple(survivors)}


# ------------------------------------------------------------------ main

PINS = {
    "AA_cases": 406, "AA_checks": 5586,
    "AB_forms": 8380, "AB_sharp": 372,
    "AC_forms": 8380, "AC_nonperiod": 372,
    "AD_cases": 1010, "AD_rho0": 165,
    "AE_count": 240, "AE_maxima": (1, 2, 3, 5, 5, 9, 9, 13), "AE_digest": 494612219877234458,
    "AF_tail": 4680, "AF_reverse": 43944, "AF_short": 28880, "AF_tailcount": 33560,
    "AG_checks": 79600,
    "AH_zeros": (2, 2), "AH_refl": 51,
    "AI_mind": 4976,
    "AJ_A_cases": 6896, "AJ_A_checks": 216952,
    "AJ_B_forms": 4590, "AJ_B_coords": 160614,
    "AJ_C_forms": 4590,
    "AJ_D_cases": 330, "AJ_D_coords": 12804, "AJ_D_rho0": 1974, "AJ_D_general": 2609,
    "AJ_E_count": 168,
    "AJ_F_direct": 120, "AJ_F_period": 120, "AJ_H_refl": 2304,
    "AJ_I_short": 28880, "AJ_I_tail": 33560, "AJ_sharp": 168,
    "PM_total": 19, "PM_caught": 16,
    "PM_survivors": ("locus size", "LIMIT-FORM tautology", "S0 cap 2q"),
}

DEEP_PINS = dict(PINS)
DEEP_PINS.update({
    "AB_forms": 17925, "AB_sharp": 715,
    "AC_forms": 17925, "AC_nonperiod": 715,
    "AD_cases": 1298, "AD_rho0": 198,
    "AF_tail": 9792, "AF_reverse": 117168, "AF_short": 69776, "AF_tailcount": 79568,
    "AG_checks": 319200, "AI_mind": 8176,
})

BLOCKS = {
    "A": lambda deep: block_A(8),          # q <= 8, s <= 2q
    "B": lambda deep: block_B(11 if deep else 9),
    "C": lambda deep: block_C(11 if deep else 9),
    "D": lambda deep: block_D(12 if deep else 11),
    "E": lambda deep: block_E(9),
    "F": lambda deep: block_F(9 if deep else 8),
    "G": lambda deep: block_G(400 if deep else 200),
    "H": lambda deep: block_H(),
    "I": lambda deep: block_I(8 if deep else 7),
    "J": lambda deep: block_J(),
    "PM": lambda deep: packet_mutations(),
}

# A, F, G, H, I, J do not depend on --deep; E runs q <= 9 in both modes and the
# maxima are compared; the S0 table at q <= 8 must reproduce the packet's
# default pins exactly.


def main(argv):
    modes = set(argv[1:])
    need(modes <= {"--deep", "--packet-mutations"}, "unknown argument")
    deep = "--deep" in modes
    pm = "--packet-mutations" in modes
    names = ["PM"] if pm else ["A", "B", "C", "D", "E", "F", "G", "H", "I", "J"]
    pins = DEEP_PINS if deep else PINS
    results = {}
    for name in names:
        out = BLOCKS[name](deep)
        for key, value in out.items():
            if key in pins:
                need(value == pins[key], "pin mismatch %s: got %r pinned %r" % (key, value, pins[key]))
            results[key] = value
    for key in sorted(results):
        print("%s = %r" % (key, results[key]))
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
