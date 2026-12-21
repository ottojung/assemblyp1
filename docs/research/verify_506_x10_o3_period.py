#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-period-506.md (#506 milestone 2).

Standard library only, exact integers, no randomness, no floating point in any
decision.  Engine: binary bit-mask pair counts on the length-`2m` circle,
n_11(W,s) = popcount(W & rot(W,s)), for the limit forms
L_s(q,rho,k) = D_{s+q} - D_s at d = q, G = rho (mod q), G >= s+q+k
(L_s is G- and d-independent by Lemma M-IND and Corollary L-IND, audited).

The blocks:
  A  Lemma E-ID-BAND (proved in the note): D_{s+q}-D_s equals the band
     difference plus the Delta boundary, checked definitionally on the full
     cube, q <= 6, every rho, k in [1,2q], every s in [0,G-q];
  B  Theorem LIMIT-FORM (proved): L_s = -R(s) + sum_j Delta_j (F(s+j) -
     F(rho-s+j)) for s >= k, checked as exact degree-2 forms (basis points,
     Lemma BASIS-2) at q <= 9, every rho, every k in [1,q), every s in
     [k,3q]; plus the pinned failure at s = k-1;
  C  Lemma PERIOD (proved): L_{s+q} = L_s for s >= k in the same range,
     plus the pinned non-periodic (q,rho,k) at s = k-1;
  D  Theorem ID-CUT (proved): L_{q+rho}(q,rho,t) = -cut_t for every rho,
     t < q, q <= 10; and the rho = 0 slice at s = q,2q,3q;
  E  the exact S0(q,rho,t) table for t < q at q <= 8 (cap 6q), maxima and
     digest pinned, S0 <= q+t-1 asserted per case;
  F  the finite-system containment: -cut_t lies in {L_1,...,L_{q+t-1}} for
     every rho, t < q, q <= 9 (via s = q+rho, or via PERIOD at s = rho);
  G  the range arithmetic of the d = q closure for q <= 200;
  H  definitional d = q remainder instances (E-system zero set) and REFL;
  M  --mutate: ten semantic mutations, each a wrong variant that must be
     caught.

Every reported count is asserted against PINS (or DEEP_PINS).  Every block
failure is fatal: `check` raises CheckError and `main` returns nonzero unless
every block passes.
"""

import hashlib
import itertools
import sys
from math import gcd

class CheckError(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise CheckError(msg)

# ---------------------------------------------------------------- basic words

def words(q):
    return list(itertools.product((0, 1), repeat=q))

def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q

def word_mask(seq):
    m = 0
    for i, b in enumerate(seq):
        if b:
            m |= 1 << i
    return m

def basis_points(q):
    """The 1 + q + q(q-1)/2 points of weight <= 2 (Lemma BASIS-2)."""
    pts = [(0,) * q]
    for i in range(q):
        v = [0] * q
        v[i] = 1
        pts.append(tuple(v))
    for i in range(q):
        for j in range(i + 1, q):
            v = [0] * q
            v[i] = v[j] = 1
            pts.append(tuple(v))
    return pts

# ------------------------------------------------------------ normal-form cuts

def instance_masks(q, d, G, k, p):
    """The length-2m circular masks S = w+v+z and T = w+w of the normal form."""
    m = G + d
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    return word_mask(w + v + z), word_mask(w + w), 2 * m

def defect_vec(q, d, G, k, p, smax):
    """D_0..D_smax at one instance and one word p (exact integers)."""
    S, T, n = instance_masks(q, d, G, k, p)
    mask = (1 << n) - 1
    out = []
    rs, rt = S, T
    for s in range(smax + 1):
        if s:
            rs = ((S >> s) | (S << (n - s))) & mask
            rt = ((T >> s) | (T << (n - s))) & mask
        out.append((S & rs).bit_count() - (T & rt).bit_count())
    return out

def limit_G(q, rho, smax, k):
    """Least G = rho (mod q) with G >= smax+q+k (the limit-form side condition)."""
    G = rho
    while G < smax + q + k:
        G += q
    return G

def L_table(q, rho, k, smax, points, G=None):
    """(L_1..L_smax) per point, as exact integers."""
    check(q >= 2, "q >= 2")
    check(k >= 0, "k >= 0 (the limit forms are defined at k = 0, where F = 0)")
    check(0 <= rho < q, "rho in [0,q)")
    if G is None:
        G = limit_G(q, rho, smax, k)
    check(G % q == rho, "G class")
    check(G >= smax + q + k, "G side condition")
    rows = []
    for p in points:
        D = defect_vec(q, q, G, k, p, smax + q)
        rows.append(tuple(D[s + q] - D[s] for s in range(1, smax + 1)))
    return rows, G

# ------------------------------------------------------- closed-form functions

def F_of(p, k, a):
    q = len(p)
    return p[(a + k) % q] - p[a % q]

def Delta_of(p, rho, a):
    q = len(p)
    return p[(a + rho) % q] - p[a % q]

def R_of(p, k, s):
    q = len(p)
    return sum(F_of(p, k, c) * F_of(p, k, c + s) for c in range(q))

def rhs_form(p, rho, k, s):
    """The proved closed form -R(s) + sum_j Delta_j(F(s+j)-F(rho-s+j))."""
    q = len(p)
    return -R_of(p, k, s) + sum(Delta_of(p, rho, j) * (F_of(p, k, s + j) - F_of(p, k, rho - s + j))
                                for j in range(q))

def cut_val(p, t):
    q = len(p)
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))

# ---------------------------------------------------------------------- Block A

def block_A(qmax=6):
    """Lemma E-ID-BAND against the definitional defect on the full cube."""
    cases = 0
    checks = 0
    for q in range(2, qmax + 1):
        cube = words(q)
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = limit_G(q, rho, 4 * q, k)
                smax = G - q
                m = G + q
                for p in cube:
                    D = defect_vec(q, q, G, k, p, smax + q)
                    w = [p[i % q] for i in range(m)]
                    P = w[:G]
                    z = [P[(x + k) % G] for x in range(G)]
                    e = [z[x] - P[x] for x in range(G)]
                    for s in range(0, smax + 1):
                        band = (sum(e[x] * e[x + s + q] for x in range(G - s - q))
                                - sum(e[x] * e[x + s] for x in range(G - s)))
                        boundary = (sum(Delta_of(p, rho, j) * e[(s + j) % G] for j in range(q))
                                    - sum(Delta_of(p, rho, a) * e[G - s - q + a] for a in range(q)))
                        check(D[s + q] - D[s] == band + boundary,
                              "E-ID-BAND mismatch q=%d rho=%d k=%d s=%d p=%s" % (q, rho, k, s, p))
                        checks += 1
                    cases += 1
    return {"A_cases": cases, "A_checks": checks}

# ---------------------------------------------------------------------- Block B

def block_B(qmax=9):
    """Theorem LIMIT-FORM as a form identity for s >= k, and its sharpness."""
    forms = 0
    coords = 0
    sharp = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for rho in range(q):
            for k in range(1, q):
                smax = 3 * q
                rows, _ = L_table(q, rho, k, smax, pts)
                for s in range(k, smax + 1):
                    for i, p in enumerate(pts):
                        check(rows[i][s - 1] == rhs_form(p, rho, k, s),
                              "LIMIT-FORM mismatch q=%d rho=%d k=%d s=%d p=%s" % (q, rho, k, s, p))
                        coords += 1
                    forms += 1
                # sharpness at s = k-1 (k >= 2): some rho is non-periodic there
                if k >= 2:
                    s = k - 1
                    rows2, _ = L_table(q, rho, k, s + q, pts)
                    if any(rows2[i][s - 1] != rows2[i][s + q - 1] for i in range(len(pts))):
                        sharp += 1
    return {"B_forms": forms, "B_coords": coords, "B_sharp": sharp}

# ---------------------------------------------------------------------- Block C

def block_C(qmax=9):
    """Lemma PERIOD: L_{s+q} = L_s for every s >= k."""
    forms = 0
    coords = 0
    nonperiod = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for rho in range(q):
            for k in range(1, q):
                smax = 4 * q
                rows, _ = L_table(q, rho, k, smax, pts)
                for s in range(k, smax - q + 1):
                    for i in range(len(pts)):
                        check(rows[i][s - 1] == rows[i][s + q - 1],
                              "PERIOD mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                        coords += 1
                    forms += 1
                if k >= 2:
                    s = k - 1
                    if any(rows[i][s - 1] != rows[i][s + q - 1] for i in range(len(pts))):
                        nonperiod += 1
    return {"C_forms": forms, "C_coords": coords, "C_nonperiod": nonperiod}

# ---------------------------------------------------------------------- Block D

def block_D(qmax=10):
    """Theorem ID-CUT for every rho and every k in [1,q), the rho = 0 slice,
    and the general-s form L_s = -cut_k at s >= k, s = rho (mod q)."""
    cases = 0
    coords = 0
    zero_slice = 0
    general = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for rho in range(q):
            for k in range(1, q):
                rows, _ = L_table(q, rho, k, q + rho, pts)
                for i, p in enumerate(pts):
                    check(rows[i][q + rho - 1] == -cut_val(p, k),
                          "ID-CUT mismatch q=%d rho=%d k=%d p=%s" % (q, rho, k, p))
                    coords += 1
                cases += 1
            if q <= 6:
                for k in range(1, 2 * q):
                    s = k + ((rho - k) % q)
                    rows, _ = L_table(q, rho, k, s, pts)
                    for i, p in enumerate(pts):
                        check(rows[i][s - 1] == -cut_val(p, k),
                              "ID-CUT general-s mismatch q=%d rho=%d k=%d s=%d" % (q, rho, k, s))
                        general += 1
        if q <= 8:
            for k in range(1, q):
                rows, _ = L_table(q, 0, k, 3 * q, pts)
                for j in (q, 2 * q, 3 * q):
                    for i, p in enumerate(pts):
                        check(rows[i][j - 1] == -cut_val(p, k),
                              "ID-CUT-0 mismatch q=%d k=%d s=%d" % (q, k, j))
                        zero_slice += 1
    return {"D_cases": cases, "D_coords": coords, "D_rho0": zero_slice,
            "D_general": general}

# ---------------------------------------------------------------------- Block E

def block_E(qmax=8, cap_mult=6):
    """The exact least S0(q,rho,t), t < q, with S0 <= q+t-1 asserted."""
    digest = 0
    maxima = {}
    count = 0
    for q in range(2, qmax + 1):
        cube = words(q)
        prim = [i for i, p in enumerate(cube) if minperiod(p) == q]
        mx = 0
        for rho in range(q):
            for t in range(1, q):
                cap = cap_mult * q
                rows, _ = L_table(q, rho, t, cap, cube)
                S0 = None
                for S in range(1, cap + 1):
                    if all(any(rows[i][s - 1] != 0 for s in range(1, S + 1)) for i in prim):
                        S0 = S
                        break
                check(S0 is not None, "no S0 within the cap q=%d rho=%d t=%d" % (q, rho, t))
                check(S0 <= q + t - 1, "S0 > q+t-1 at q=%d rho=%d t=%d: %d" % (q, rho, t, S0))
                mx = max(mx, S0)
                digest = (digest * 1000003 + S0) % (2 ** 61 - 1)
                count += 1
        maxima[q] = mx
    return {"E_count": count, "E_maxima": tuple(maxima[q] for q in range(2, qmax + 1)),
            "E_digest": digest}

# ---------------------------------------------------------------------- Block F

def block_F(qmax=9):
    """-cut_t lies in the finite system {L_1,...,L_{q+t-1}}."""
    via_cut = 0
    via_period = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for rho in range(q):
            for t in range(1, q):
                smax = max(q + rho, q + t - 1)
                rows, _ = L_table(q, rho, t, smax, pts)
                if rho <= t - 1:
                    s = q + rho
                    check(s <= q + t - 1, "range")
                    for i, p in enumerate(pts):
                        check(rows[i][s - 1] == -cut_val(p, t), "containment direct")
                    via_cut += 1
                else:
                    for i, p in enumerate(pts):
                        check(rows[i][rho - 1] == rows[i][q + rho - 1], "period step")
                        check(rows[i][q + rho - 1] == -cut_val(p, t), "containment by period")
                    via_period += 1
    return {"F_direct": via_cut, "F_period": via_period}

# ---------------------------------------------------------------------- Block G

def block_G(qmax=200):
    """Range arithmetic of the d = q closure at the minimal admissible G, L."""
    checks = 0
    for q in range(2, qmax + 1):
        G = 5 * q + 1
        m = G + q
        Lmin = (5 * m) // 6 + 1
        check(5 * m < 6 * Lmin, "admissible L")
        check(Lmin <= G, "L <= G")
        for t in range(1, q):
            for S0 in (q + t - 1, 2 * q - 1):
                check(S0 <= Lmin - q - 1, "S0 <= L-q-1")
                check(G >= S0 + q + t, "G >= S0+q+t")
                checks += 2
    return {"G_checks": checks}

# ---------------------------------------------------------------------- Block H

def block_H():
    """Definitional remainder instances and the REFL bijection."""
    instances = [(4, 4, 21, 21, 19), (6, 6, 32, 32, 29)]
    zeros = []
    refl = 0
    for (q, d, G, L, k) in instances:
        cube = words(q)
        rho = G % q
        t = G - k
        check(1 <= t <= q - 1, "remainder")
        check(k % q != 0 and t % q != 0, "non-orbit")
        Z = []
        for p in cube:
            D = defect_vec(q, d, G, k, p, L - 1 - 0 + q)
            if all(D[s + q] - D[s] == 0 for s in range(1, L - q)):
                Z.append(p)
        check(all(minperiod(p) < q for p in Z), "primitive E-zero at a remainder instance")
        zeros.append(len(Z))
        for p in cube:
            p2 = tuple(p[(rho - 1 - j) % q] for j in range(q))
            D1 = defect_vec(q, d, G, k, p, L)
            D2 = defect_vec(q, d, G, G - k, p2, L)
            for s in range(1, L):
                check(D1[s] == D2[s], "REFL mismatch q=%d k=%d s=%d" % (q, k, s))
                refl += 1
    return {"H_zeros": tuple(zeros), "H_refl": refl}

# ---------------------------------------------------------------------- Block I

def block_I(qmax=8):
    """Theorem TAIL-LOCUS: on the gcd-locus, the tail vanishes and the prefix is the frontier."""
    short = 0
    tail = 0
    for q in range(2, qmax + 1):
        cube = words(q)
        for k in range(1, 2 * q):
            g = gcd(q, k)
            loc = [p for p in cube if all(p[i] == p[(i + g) % q] for i in range(q))]
            check(len(loc) == 2 ** g, "locus size")
            smax = k + q - 1
            for rho in range(q):
                rows, _ = L_table(q, rho, k, smax, loc)
                for s in range(1, k):
                    for i in range(len(loc)):
                        check(rows[i][s - 1] == 0, "locus not in prefix zero set")
                        short += 1
                for s in range(k, smax + 1):
                    for i in range(len(loc)):
                        check(rows[i][s - 1] == 0, "locus not in tail zero set")
                        tail += 1
    # the scaling route (COMPUTED only, not a claim): at a g-periodic p,
    # L_s(q,rho,k)(p) is (q/g) times the g-instance form with k' = 0
    scale = 0
    for (q, k) in [(6, 3), (8, 4), (8, 6)]:
        g = gcd(q, k)
        for rho in range(q):
            for p in words(q):
                if any(p[i] != p[(i + g) % q] for i in range(q)):
                    continue
                pp = p[:g]
                for s in range(1, 2 * q + 1):
                    a = L_table(q, rho, k, s, [p])[0][0][s - 1]
                    b = (q // g) * L_table(g, rho % g, k % g, s, [pp])[0][0][s - 1]
                    check(a == b, "scaling mismatch q=%d k=%d rho=%d s=%d" % (q, k, rho, s))
                    scale += 1
    return {"I_short": short, "I_tail": tail, "I_scale": scale}

# ------------------------------------------------------------------- mutations

def mutations(deep=False):
    """Semantic mutations: each asserts a wrong variant that must be rejected."""
    caught = 0
    total = 0
    q, rho, k, s = 5, 2, 3, 7
    pts = basis_points(q)
    rows, _ = L_table(q, rho, k, s + q, pts)

    def must_fail(fn, name):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except CheckError:
            caught += 1
        else:
            raise CheckError("mutation survived: " + name)

    # 1. period q-1 instead of q
    def m1():
        for i in range(len(pts)):
            check(rows[i][s - 1] == rows[i][s + q - 2], "m1")
    must_fail(m1, "period q-1")

    # 2. threshold s >= k+1 (the identity at s = k-1)
    def m2():
        s2 = k - 1
        r2, _ = L_table(q, rho, k, s2, pts)
        for i, p in enumerate(pts):
            check(r2[i][s2 - 1] == rhs_form(p, rho, k, s2), "m2")
    must_fail(m2, "threshold k+1")

    # 3. ID-CUT against -cut_{t+1}
    def m3():
        r3, _ = L_table(q, rho, k, q + rho, pts)
        for i, p in enumerate(pts):
            check(r3[i][q + rho - 1] == -cut_val(p, k + 1), "m3")
    must_fail(m3, "ID-CUT t+1")

    # 4. ID-CUT at s = q
    def m4():
        r4, _ = L_table(q, rho, k, q, pts)
        for i, p in enumerate(pts):
            check(r4[i][q - 1] == -cut_val(p, k), "m4")
    must_fail(m4, "ID-CUT s=q")

    # 5. the closed form with Delta_{s+j} instead of Delta_j, over the whole range
    def m5():
        big, _ = L_table(q, rho, k, 3 * q, pts)
        for ss in range(k, 3 * q + 1):
            for i, p in enumerate(pts):
                wrong = -R_of(p, k, ss) + sum(Delta_of(p, rho, ss + j) * (F_of(p, k, ss + j) - F_of(p, k, rho - ss + j))
                                              for j in range(q))
                check(big[i][ss - 1] == wrong, "m5")
    must_fail(m5, "Delta index")

    # 6. R(s) shifted to R(s+1), over the whole range
    def m6():
        big, _ = L_table(q, rho, k, 3 * q, pts)
        for ss in range(k, 3 * q + 1):
            for i, p in enumerate(pts):
                wrong = -R_of(p, k, ss + 1) + sum(Delta_of(p, rho, j) * (F_of(p, k, ss + j) - F_of(p, k, rho - ss + j))
                                                 for j in range(q))
                check(big[i][ss - 1] == wrong, "m6")
    must_fail(m6, "R shift")

    # 7. primitive filter dropped: the constant word is a common zero
    def m7():
        const = (1,) * q
        r7, _ = L_table(q, rho, k, 6 * q, [const])
        check(any(v != 0 for v in r7[0]), "m7")
    must_fail(m7, "primitive filter")

    # 8. the wrong bound S0 <= t at the q=8 argmax case (S0 = 9 > t = 5)
    def m8():
        cube = words(8)
        prim = [i for i, p in enumerate(cube) if minperiod(p) == 8]
        rr, _ = L_table(8, 2, 5, 48, cube)
        found = None
        for S in range(1, 49):
            if all(any(rr[i][u - 1] != 0 for u in range(1, S + 1)) for i in prim):
                found = S
                break
        check(found is not None and found <= 5, "m8")
    must_fail(m8, "S0 bound t")

    # 9. E-ID boundary sign flipped
    def m9():
        G = limit_G(q, rho, 4 * q, k)
        p = pts[-1]
        D = defect_vec(q, q, G, k, p, G)
        w = [p[i % q] for i in range(G + q)]
        P = w[:G]
        z = [P[(x + k) % G] for x in range(G)]
        e = [z[x] - P[x] for x in range(G)]
        s = 4
        band = (sum(e[x] * e[x + s + q] for x in range(G - s - q))
                - sum(e[x] * e[x + s] for x in range(G - s)))
        wrong = band - (sum(Delta_of(p, rho, j) * e[(s + j) % G] for j in range(q))
                        - sum(Delta_of(p, rho, a) * e[G - s - q + a] for a in range(q)))
        check(D[s + q] - D[s] == wrong, "m9")
    must_fail(m9, "E-ID boundary sign")

    # 10. band window shifted by one
    def m10():
        G = limit_G(q, rho, 4 * q, k)
        p = pts[-2]
        D = defect_vec(q, q, G, k, p, G)
        w = [p[i % q] for i in range(G + q)]
        P = w[:G]
        z = [P[(x + k) % G] for x in range(G)]
        e = [z[x] - P[x] for x in range(G)]
        s = 4
        band = (sum(e[x] * e[x + s + q] for x in range(G - s - q))
                - sum(e[x] * e[x + s] for x in range(G - s)))
        wrong = (sum(e[x + 1] * e[x + s + q] for x in range(G - s - q))
                 - sum(e[x] * e[x + s] for x in range(G - s))
                 + sum(Delta_of(p, rho, j) * e[(s + j) % G] for j in range(q))
                 - sum(Delta_of(p, rho, a) * e[G - s - q + a] for a in range(q)))
        check(D[s + q] - D[s] == wrong, "m10")
    must_fail(m10, "band window")

    return {"M_total": total, "M_caught": caught}

# ------------------------------------------------------------------------- main

PINS = {
    "A_cases": 6896, "A_checks": 216952,
    "B_forms": 4590, "B_coords": 160614, "B_sharp": 168,
    "C_forms": 4590, "C_coords": 160614, "C_nonperiod": 168,
    "D_cases": 330, "D_coords": 12804, "D_rho0": 1974, "D_general": 2609,
    "E_count": 168, "E_maxima": (1, 2, 3, 5, 5, 9, 9), "E_digest": 1036796964742550547,
    "F_direct": 120, "F_period": 120,
    "G_checks": 79600,
    "H_zeros": (2, 2), "H_refl": 2304,
    "I_short": 28880, "I_tail": 33560, "I_scale": 3136,
    "M_total": 10, "M_caught": 10,
}

DEEP_PINS = dict(PINS)
DEEP_PINS.update({
    "A_cases": 52208, "A_checks": 2187000,
    "B_forms": 10065, "B_coords": 501699, "B_sharp": 330,
    "C_forms": 10065, "C_coords": 501699, "C_nonperiod": 330,
    "D_cases": 572, "D_coords": 30602,
    "E_count": 240, "E_maxima": (1, 2, 3, 5, 5, 9, 9, 13), "E_digest": 494612219877234458,
    "F_direct": 220, "F_period": 220,
    "G_checks": 319200,
    "I_short": 172016, "I_tail": 193168,
})

BLOCKS = {
    "A": lambda deep: block_A(8 if deep else 6),
    "B": lambda deep: block_B(11 if deep else 9),
    "C": lambda deep: block_C(11 if deep else 9),
    "D": lambda deep: block_D(12 if deep else 10),
    "E": lambda deep: block_E(9 if deep else 8),
    "F": lambda deep: block_F(11 if deep else 9),
    "G": lambda deep: block_G(400 if deep else 200),
    "H": lambda deep: block_H(),
    "I": lambda deep: block_I(10 if deep else 8),
    "M": lambda deep: mutations(deep),
}

def compare(name, got, pinned):
    if pinned is None:
        return
    check(got == pinned, "pin mismatch %s: got %r pinned %r" % (name, got, pinned))

def main(argv):
    modes = set(argv[1:])
    check(modes <= {"--deep", "--mutate"}, "unknown argument")
    deep = "--deep" in modes
    mutate = "--mutate" in modes
    names = ["M"] if mutate else ["A", "B", "C", "D", "E", "F", "G", "H", "I"]
    pins = DEEP_PINS if deep else PINS
    results = {}
    for name in names:
        out = BLOCKS[name](deep)
        for key, value in out.items():
            compare(key, value, pins.get(key))
            results[key] = value
    for key in sorted(results):
        print("%s = %r" % (key, results[key]))
    print("OK")
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv))
