#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-middle-506.md (#506 milestone 2).

Standard library only, exact integers, no randomness, no floating point in any
decision.  Engine: binary bit-mask pair counts on the length-``2m`` circle,
``n_11(W,s) = popcount(W & rot(W,s))``, for the ``d = q`` instance
``S = w + v + z``, ``T = w + w`` with ``m = G+q``, ``w = p^infty[:m]``,
``P = w[:G]``, ``z = rot_k(P)``, together with the ``e``-vector
``e_x = z_x - P_x`` and the ``q``-periodic ``Delta_a = p_{a+rho} - p_a``.

The blocks:

  A  Lemma E-FORM (proved in the note): at the shift-``gcd(q,k)`` locus,
     ``e_x = 0`` for ``x < G-k`` and ``e_x = -Delta_{x-rho}`` for
     ``G-k <= x < G``, checked definitionally on every locus word, every
     ``rho``, ``k <= 3q`` and ``q <= 6`` (``--deep``: ``q <= 7``);
  B  Theorem PREFIX-VANISH's case split (proved): at the locus the
     ``E-ID-BAND`` decomposition ``E_s = B_s + C2_s + C3_s`` is recomputed
     definitionally, ``C2_s = 0``, and the three cases (``A``: ``s <= k-q-1``,
     ``B``: ``k-q <= s <= k-1``, ``C``: ``s >= k``) give ``E_s = 0``;
  C  LIMIT-Z on the cube: for every word, the zero set of
     ``{L_s : 1 <= s <= 2q}`` equals the shift-``gcd(q,k)`` locus, with the
     prefix ``s < k`` counted separately (``q <= 7``, ``--deep``: ``q <= 8``);
  D  Theorem S0-BOUND-MID: ``S0(q,rho,k) <= q+k-1`` for ``q ∤ k``, the exact
     ``S0`` values (``q <= 6``, ``--deep``: ``q <= 8``), the pinned witness
     ``S0(8,5,21) = 20 > q+rho``, and ``L_{s0} = -cut_k`` at
     ``s0 = least s >= k, s = rho (mod q)`` (the identity that proves it);
  E  Theorem MID-COVER: definitional ``E-FORCE`` and ``ROT-CLS-(1)`` at
     ``d = q`` instances for non-orbit ``k`` in the claimed range
     (``q <= 5``, ``--deep``: ``q <= 6``);
  F  the side-condition arithmetic of the corollary for ``q <= 200``.

``--mutate`` runs each semantic mutation of the statement layer and requires
the verifier to fail on it.
"""

from __future__ import annotations

import itertools
import sys
from math import gcd

# ------------------------------------------------------------------ harness

MUT = ""

def mut(name):
    return MUT == name

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def expect(name, got, pinned):
    check(got == pinned, "%s: got %r, pinned %r" % (name, got, pinned))

# ------------------------------------------------------------------ engine

def words(q):
    return list(itertools.product((0, 1), repeat=q))

def word_mask(seq):
    m = 0
    for i, b in enumerate(seq):
        if b:
            m |= 1 << i
    return m

def minperiod(p):
    q = len(p)
    for g in range(1, q + 1):
        if q % g == 0 and all(p[i] == p[(i + g) % q] for i in range(q)):
            return g
    return q

def locus(q, k, shift=0):
    g = gcd(q, k) + shift
    return [p for p in words(q) if all(p[i] == p[(i + g) % q] for i in range(q))]

def limit_G(q, rho, smax, k):
    G = rho
    while G < smax + q + k:
        G += q
    return G

def instance_masks(q, G, k, p):
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    z = [P[(i + k) % G] for i in range(G)]
    S = word_mask(w + w[G:m] + z)
    T = word_mask(w + w)
    return S, T, w, P, z

def defect_vec(q, G, k, p, smax):
    S, T, w, P, z = instance_masks(q, G, k, p)
    m = G + q
    n = 2 * m
    mask = (1 << n) - 1
    out = []
    rs, rt = S, T
    for s in range(smax + 1):
        if s:
            rs = ((S >> s) | (S << (n - s))) & mask
            rt = ((T >> s) | (T << (n - s))) & mask
        out.append((S & rs).bit_count() - (T & rt).bit_count())
    return out

def e_vec(q, G, k, p):
    S, T, w, P, z = instance_masks(q, G, k, p)
    return [z[x] - P[x] for x in range(G)]

def Delta(p, rho, a):
    q = len(p)
    return p[(a + rho) % q] - p[a % q]

def RD(p, rho, s):
    q = len(p)
    return sum(Delta(p, rho, c) * Delta(p, rho, c + s) for c in range(q))

def cut(p, t):
    q = len(p)
    if mut("cut_linear"):
        return sum(p[c] - p[(c + t) % q] for c in range(q))
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))

def limit_value(q, rho, k, p, s):
    G = limit_G(q, rho, s, k)
    D = defect_vec(q, G, k, p, s + q)
    return D[s + q] - D[s]

# ------------------------------------------------------------------ Block A

def block_A(qmax):
    cases = checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                smax = 2 * q
                G = limit_G(q, rho, smax, k)
                for p in locus(q, k):
                    e = e_vec(q, G, k, p)
                    start = G - k + (1 if mut("e_zero_start") else 0)
                    for x in range(G):
                        if x < start:
                            want = 0
                        else:
                            want = -Delta(p, rho, x - rho)
                            if mut("e_tail_sign"):
                                want = -want
                        check(e[x] == want,
                              "A: e[%d] = %d, want %d at %r" % (x, e[x], want, (q, rho, k, p)))
                        checks += 1
                    cases += 1
    return cases, checks

# ------------------------------------------------------------------ Block B

def block_B(qmax):
    total = 0
    cases = {"A": 0, "B": 0, "C": 0}
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                smax = 2 * q
                G = limit_G(q, rho, smax, k)
                for p in locus(q, k):
                    D = defect_vec(q, G, k, p, smax + q)
                    e = e_vec(q, G, k, p)
                    for s in range(1, smax + 1):
                        E = D[s + q] - D[s]
                        S1 = (sum(e[x] * e[x + s + q] for x in range(G - s - q))
                              if G - s - q > 0 else 0)
                        S2 = (sum(e[x] * e[x + s] for x in range(G - s))
                              if G - s > 0 else 0)
                        B = S1 - S2
                        C2 = sum(Delta(p, rho, j) * e[s + j] for j in range(q))
                        C3 = -sum(Delta(p, rho, a) * e[G - s - q + a] for a in range(q))
                        check(C2 == 0, "B: C2 = %d at %r" % (C2, (q, rho, k, p, s)))
                        check(E == B + C2 + C3,
                              "B: band identity at %r" % ((q, rho, k, p, s),))
                        if s <= k - q - 1:
                            cases["A"] += 1
                            target = RD(p, rho, s) if mut("caseA_sign") else -RD(p, rho, s)
                            check(B == target,
                                  "B: case A B = %d, target %d at %r" % (B, target, (q, rho, k, p, s)))
                            check(C3 == RD(p, rho, s),
                                  "B: case A C3 = %d, R = %d at %r" % (C3, RD(p, rho, s), (q, rho, k, p, s)))
                        elif s <= k - 1 - (1 if mut("caseC_shift") else 0):
                            cases["B"] += 1
                            check(S1 == 0, "B: case B S1 = %d at %r" % (S1, (q, rho, k, p, s)))
                            if mut("caseB_zero"):
                                check(B == 0, "B: case B B = %d at %r" % (B, (q, rho, k, p, s)))
                            else:
                                check(B + C3 == 0,
                                      "B: case B B+C3 = %d at %r" % (B + C3, (q, rho, k, p, s)))
                        else:
                            cases["C"] += 1
                            check(B == 0 and C3 == 0,
                                  "B: case C B = %d, C3 = %d at %r" % (B, C3, (q, rho, k, p, s)))
                        check(E == 0, "B: E = %d at %r" % (E, (q, rho, k, p, s)))
                        total += 1
    return total, cases

# ------------------------------------------------------------------ Block C

def block_C(qmax):
    cases = 0
    word_checks = 0
    prefix = 0
    for q in range(2, qmax + 1):
        cube = words(q)
        for k in range(1, 2 * q + 1):
            smax = 2 * q
            shift = 1 if mut("locus_shift") else 0
            loc = set(locus(q, k, shift))
            for rho in range(q):
                G = limit_G(q, rho, smax, k)
                for p in cube:
                    D = defect_vec(q, G, k, p, smax + q)
                    Es = [D[s + q] - D[s] for s in range(1, smax + 1)]
                    iszero = all(v == 0 for v in Es)
                    check(iszero == (p in loc),
                          "C: LIMIT-Z at %r, zeros = %r, locus = %r"
                          % ((q, rho, k, p), iszero, p in loc))
                    if p in loc:
                        for s in range(1, k):
                            check(Es[s - 1] == 0,
                                  "C: prefix at %r, s = %d" % ((q, rho, k, p), s))
                            prefix += 1
                    word_checks += 1
                cases += 1
    return cases, word_checks, prefix

# ------------------------------------------------------------------ Block D

def exact_S0(q, rho, k, cap):
    surv = [p for p in words(q) if minperiod(p) == q]
    s = 0
    while surv and s < cap:
        s += 1
        G = limit_G(q, rho, s, k)
        if mut("s0_regime"):
            G -= q
        nxt = []
        for p in surv:
            D = defect_vec(q, G, k, p, s + q)
            if D[s + q] - D[s] == 0:
                nxt.append(p)
        surv = nxt
    return None if surv else s

def block_D(qmax, do_all):
    # D1: the ID-CUT identity at s0, the mechanism of the bound.
    d1 = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                s0 = k + ((rho - k) % q)
                if mut("s0_residue"):
                    s0 = k + ((rho + 1 - k) % q)
                check(s0 >= k and s0 % q == rho % q and s0 <= q + k - 1,
                      "D: s0 range at %r" % ((q, rho, k),))
                for p in words(q):
                    check(limit_value(q, rho, k, p, s0) == -cut(p, k),
                          "D: ID-CUT at s0 fails at %r" % ((q, rho, k, p, s0),))
                    d1 += 1
    # D2: exact S0 values.
    dmax = {}
    dsum = 0
    dt_tmax = {}
    if do_all:
        for q in range(2, qmax + 1):
            best = 0
            tbest = 0
            for rho in range(q):
                for k in range(1, 3 * q + 1):
                    if k % q == 0:
                        continue
                    S = exact_S0(q, rho, k, q + k)
                    check(S is not None and S <= q + k - 1,
                          "D: S0 bound fails at %r, S0 = %r" % ((q, rho, k), S))
                    best = max(best, S)
                    dsum += S
                    if k < q:
                        tbest = max(tbest, S)
            dmax[q] = best
            dt_tmax[q] = tbest
    witness = exact_S0(8, 5, 21, 8 + 21)
    check(witness == 20, "D: S0(8,5,21) = %r" % (witness,))
    check(witness > 8 + 5, "D: witness does not exceed q+rho")
    witness2 = exact_S0(8, 4, 21, 8 + 21)
    check(witness2 == 4, "D: S0(8,4,21) = %r" % (witness2,))
    return d1, dmax, dsum, dt_tmax, witness, witness2

# ------------------------------------------------------------------ Block E

def admissible_L(q, G):
    lo = (5 * (G + q)) // 6 + 1
    while 6 * lo <= 5 * (G + q):
        lo += 1
    out = sorted(set([lo, (lo + G) // 2, G]))
    return [L for L in out if 5 * (G + q) < 6 * L and L <= G]

def block_E(qmax):
    inst = 0
    e_scans = 0
    d_scans = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            G = (6 * q + rho) if rho == 0 else (5 * q + rho)
            kbound = (G - 2 * q + 1) // 2
            kmirror = (G + 2 * q - 1 + 1) // 2
            ks = set(range(1, kbound + 1)) | set(range(kmirror, G))
            for L in admissible_L(q, G):
                for k in sorted(ks):
                    if k < 1 or k >= G:
                        continue
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    inst += 1
                    for p in words(q):
                        if minperiod(p) != q and not mut("mid_primitive"):
                            continue
                        D = defect_vec(q, G, k, p, L - 1)
                        ezero = all(D[s + q] - D[s] == 0 for s in range(1, L - q))
                        dzero = all(D[s] == 0 for s in range(1, L))
                        check(not ezero,
                              "E: E-FORCE fails at %r" % ((q, rho, G, L, k, p),))
                        check(not dzero,
                              "E: ROT-CLS-(1) fails at %r" % ((q, rho, G, L, k, p),))
                        e_scans += L - q - 1
                        d_scans += L - 1
    return inst, e_scans, d_scans

# ------------------------------------------------------------------ Block F

def block_F(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(0, 5):
                G = 5 * q + rho + j * q
                if G <= 5 * q:
                    continue
                for L in admissible_L(q, G):
                    k = (G - 2 * q + 1) // 2
                    if k < 1:
                        continue
                    check(5 * (G + q) < 6 * L and L <= G,
                          "F: admissibility at %r" % ((q, G, L),))
                    check(k <= L - 2 * q, "F: k <= L-2q at %r" % ((q, G, L, k),))
                    S0 = q + k - 1
                    if mut("corollary_S0"):
                        S0 += 1
                    check(S0 <= L - q - 1, "F: S0 <= L-q-1 at %r" % ((q, G, L, k),))
                    check(G >= S0 + q + k, "F: G >= S0+q+k at %r" % ((q, G, L, k),))
                    k2 = G - k
                    check(k2 <= (G - 2 * q + 1) // 2 or k2 >= (G + 2 * q - 1 + 1) // 2,
                          "F: mirror arithmetic at %r" % ((q, G, k2),))
                    checks += 4
    return checks

# ------------------------------------------------------------------ mutations

MUTATIONS = [
    "e_zero_start", "e_tail_sign", "caseA_sign", "caseB_zero", "caseC_shift",
    "locus_shift", "s0_residue", "cut_linear", "mid_primitive", "corollary_S0",
]

def run_mutations():
    global MUT
    caught = 0
    for name in MUTATIONS:
        MUT = name
        try:
            run_blocks(deep=False, full=False)
        except AssertionError:
            caught += 1
        else:
            print("SURVIVED:", name)
    MUT = ""
    print("mutations caught: %d/%d" % (caught, len(MUTATIONS)))
    return 0 if caught == len(MUTATIONS) else 1

# ------------------------------------------------------------------ pins

PINS = {
    "A_cases": 2544, "A_checks": 72000,
    "B_total": 27240, "B_A": 10832, "B_B": 9080, "B_C": 7328,
    "C_cases": 278, "C_words": 19440, "C_prefix": 28864,
    "D_idcut": 8424, "D_max": {2: 4, 3: 7, 4: 10, 5: 13, 6: 16},
    "D_sum": 575, "D_t_max": {2: 1, 3: 2, 4: 3, 5: 5, 6: 5},
    "D_witness": 20, "D_witness2": 4,
    "E_instances": 118, "E_e_scans": 50256, "E_d_scans": 61588,
    "F_checks": 1189236,
}

DEEP_PINS = dict(PINS)
DEEP_PINS.update({
    "A_cases": 5484, "A_checks": 182838,
    "C_cases": 406, "C_words": 52208, "C_prefix": 77504,
    "D_idcut": 67560,
    "D_max": {2: 4, 3: 7, 4: 10, 5: 13, 6: 16, 7: 19, 8: 22},
    "D_sum": 1720, "D_t_max": {2: 1, 3: 2, 4: 3, 5: 5, 6: 5, 7: 9, 8: 9},
    "E_instances": 214, "E_e_scans": 188604, "E_d_scans": 231040,
})

def run_blocks(deep, full=True):
    got = {}
    got["A_cases"], got["A_checks"] = block_A(7 if deep else 6)
    B_total, B_cases = block_B(6)
    got["B_total"] = B_total
    got["B_A"], got["B_B"], got["B_C"] = B_cases["A"], B_cases["B"], B_cases["C"]
    got["C_cases"], got["C_words"], got["C_prefix"] = block_C(8 if deep else 7)
    D1, Dmax, Dsum, Dtmax, Dw, Dw2 = block_D(8 if deep else 6, do_all=True)
    got["D_idcut"] = D1
    got["D_max"] = Dmax
    got["D_sum"] = Dsum
    got["D_t_max"] = Dtmax
    got["D_witness"] = Dw
    got["D_witness2"] = Dw2
    got["E_instances"], got["E_e_scans"], got["E_d_scans"] = block_E(6 if deep else 5)
    got["F_checks"] = block_F(200)
    return got

def main(argv):
    if "--mutate" in argv:
        return run_mutations()
    deep = "--deep" in argv
    got = run_blocks(deep=deep)
    pins = DEEP_PINS if deep else PINS
    for name in PINS:
        expect(name, got[name], pins[name])
    print("OK")
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
