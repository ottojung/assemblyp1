#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-middle-506.md (#506 M2).

Written from scratch for the independent audit; it shares no code with the
packet verifier ``verify_506_x10_o3_middle.py``.  Standard library only, exact
integers, no randomness, no floating point.

Engine.  For a binary word ``W`` of length ``n`` let
``hist(W)[s] = #{(i,j) : W_i = W_j = 1, i - j = s (mod n)}``, i.e. the
circular ordered-pair count ``n_11(W,s)``.  It is computed by one big-integer
polynomial product ``A * rev(A)`` where ``A = sum W_i 2^i`` and
``rev(A) = sum W_j 2^(n-1-j)``: the base digit at ``n-1+s`` is exactly
``hist(W)[s]``.  The fast engine is cross-checked against the naive double
loop.  The defect is ``D_s = hist(S)[s] - hist(T)[s]`` for the ``d = q``
normal form ``S = w + v + z``, ``T = w + w``.  No bit-mask rotation and no
``popcount`` engine of the packet is used.

Blocks
  X  engine cross-check (big-integer product against the naive pair loop);
  A  Lemma E-FORM (support and tail values at the locus);
  B  Lemma E-ID-BAND recomputed from the definition, and the three cases of
     Theorem PREFIX-VANISH (case A: B = -RD, C3 = RD; case B: first band sum
     empty, B + C3 = 0; case C: B = C3 = 0), with C2 = 0 and E_s = 0;
  P  the three case predicates are exhaustive and disjoint (pure arithmetic);
  C  LIMIT-Z on the cube for the first 2q limit forms, including the prefix
     ``s < k`` at locus words;
  D  Theorem S0-BOUND-MID: the ``s0`` identity ``L_{s0} = -cut_k`` at every
     word, and the exact ``S0`` values (the bound, the scanned maxima and the
     two q = 8 witnesses);
  E  Theorem MID-COVER: definitional E-FORCE / ROT-CLS-(1) at the covered
     instances, with the reduction side conditions;
  F  the side-condition arithmetic of Theorem MID-COVER (admissibility,
     ``k <= L-2q``, ``S0 <= L-q-1``, ``G >= S0+q+k`` and the mirror);
  G  Lemma BOUNDARY-ARITH as an arithmetic equivalence.

``--mutate`` runs statement-level mutations and requires each to be caught.
"""

from __future__ import annotations

import itertools
import sys
from math import gcd

# ------------------------------------------------------------------ harness

MUT = ""


def mut(name):
    return MUT == name


def need(cond, msg):
    if not cond:
        raise AssertionError(msg)


def pin(name, got, want):
    need(got == want, "%s: got %r, want %r" % (name, got, want))


# ------------------------------------------------------------------ engine

def cube(q):
    return list(itertools.product((0, 1), repeat=q))


def period(p):
    n = len(p)
    for g in range(1, n + 1):
        if n % g == 0 and all(p[i] == p[(i + g) % n] for i in range(n)):
            return g
    return n


def as_int(seq):
    v = 0
    for i, b in enumerate(seq):
        if b:
            v |= 1 << i
    return v


def hist_fast(seq, smax):
    """Circular ordered-pair counts for lags 0..smax by a base-2^width product.

    The word is spread over ``width``-bit digits (``width`` large enough that
    no coefficient overflows), so the product ``A * rev(A)`` has the pair
    counts as independent base digits: the digit at ``n-1+s`` counts the
    pairs with ``i-j = s`` and the digit at ``s-1`` those with
    ``i-j = s-n``; the two are folded for the circular lag ``s``.
    """
    n = len(seq)
    width = (n + 1).bit_length()
    A = 0
    R = 0
    for i, b in enumerate(seq):
        if b:
            A |= 1 << (width * i)
            R |= 1 << (width * (n - 1 - i))
    prod = A * R
    mask = (1 << width) - 1

    def coeff(e):
        return (prod >> (width * e)) & mask

    out = [coeff(n - 1)]
    for s in range(1, smax + 1):
        out.append(coeff(n - 1 + s) + coeff(s - 1))
    return out


def hist_slow(seq):
    n = len(seq)
    ones = [i for i, b in enumerate(seq) if b]
    out = [0] * n
    for i in ones:
        for j in ones:
            out[(i - j) % n] += 1
    return out


def normal_form(G, q, k, p):
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    z = [P[(i + k) % G] for i in range(G)]
    return w + w[G:m] + z, w + w


def defect(G, q, k, p, smax):
    S, T = normal_form(G, q, k, p)
    hS = hist_fast(S, smax)
    hT = hist_fast(T, smax)
    return [hS[s] - hT[s] for s in range(smax + 1)]


def least_G(q, rho, s, k):
    G = rho
    while G < s + q + k:
        G += q
    return G


def limit_form(q, rho, k, p, s):
    G = least_G(q, rho, s, k)
    D = defect(G, q, k, p, s + q)
    return D[s + q] - D[s]


def delta(p, rho, a):
    q = len(p)
    return p[(a + rho) % q] - p[a % q]


def RD(p, rho, s):
    q = len(p)
    return sum(delta(p, rho, c) * delta(p, rho, c + s) for c in range(q))


def cut(p, t):
    q = len(p)
    if mut("cut_linear"):
        return sum(p[c] - p[(c + t) % q] for c in range(q))
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))


def locus(q, k):
    g = gcd(q, k)
    return [p for p in cube(q) if all(p[i] == p[(i + g) % q] for i in range(q))]


def e_vec(G, q, k, p):
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    z = [P[(i + k) % G] for i in range(G)]
    return [z[x] - P[x] for x in range(G)]


# ------------------------------------------------------------------ Block X

def block_X(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = least_G(q, rho, 2 * q, k)
                for p in cube(q):
                    S, T = normal_form(G, q, k, p)
                    for W in (S, T):
                        need(hist_fast(W, len(W) - 1) == hist_slow(W),
                             "X: engine mismatch at %r" % ((q, rho, k, p),))
                        checks += len(W)
    return checks


# ------------------------------------------------------------------ Block A

def block_A(qmax):
    cases = coords = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                G = least_G(q, rho, 2 * q, k)
                for p in locus(q, k):
                    e = e_vec(G, q, k, p)
                    start = G - k + (1 if mut("e_start") else 0)
                    for x in range(G):
                        if x < start:
                            want = 0
                        else:
                            want = -delta(p, rho, x - rho)
                            if mut("e_sign"):
                                want = -want
                        need(e[x] == want,
                             "A: e[%d] = %d, want %d at %r"
                             % (x, e[x], want, (q, rho, k, p)))
                        coords += 1
                    cases += 1
    return cases, coords


# ------------------------------------------------------------------ Block B

def block_B(qmax):
    total = 0
    tally = {"A": 0, "B": 0, "C": 0}
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                G = least_G(q, rho, 2 * q, k)
                for p in locus(q, k):
                    D = defect(G, q, k, p, 3 * q)
                    e = e_vec(G, q, k, p)
                    for s in range(1, 2 * q + 1):
                        E = D[s + q] - D[s]
                        S1 = (sum(e[x] * e[x + s + q] for x in range(G - s - q))
                              if G - s - q > 0 else 0)
                        S2 = (sum(e[x] * e[x + s] for x in range(G - s))
                              if G - s > 0 else 0)
                        B = S2 - S1 if mut("band_sign") else S1 - S2
                        C2 = sum(delta(p, rho, j) * e[s + j] for j in range(q))
                        C3 = -sum(delta(p, rho, a) * e[G - s - q + a]
                                  for a in range(q))
                        need(C2 == 0, "B: C2 = %d at %r" % (C2, (q, rho, k, p, s)))
                        need(E == B + C2 + C3,
                             "B: band identity at %r" % ((q, rho, k, p, s),))
                        if s <= k - q - 1:
                            tally["A"] += 1
                            want = RD(p, rho, s) if mut("caseA") else -RD(p, rho, s)
                            need(B == want,
                                 "B: case A B = %d, want %d at %r"
                                 % (B, want, (q, rho, k, p, s)))
                            need(C3 == RD(p, rho, s),
                                 "B: case A C3 = %d, RD = %d at %r"
                                 % (C3, RD(p, rho, s), (q, rho, k, p, s)))
                        elif s <= k - 1:
                            tally["B"] += 1
                            need(S1 == 0, "B: case B first sum = %d at %r"
                                 % (S1, (q, rho, k, p, s)))
                            if mut("caseB"):
                                need(B == 0, "B: case B B = %d at %r"
                                     % (B, (q, rho, k, p, s)))
                            else:
                                need(B + C3 == 0, "B: case B B+C3 = %d at %r"
                                     % (B + C3, (q, rho, k, p, s)))
                        else:
                            tally["C"] += 1
                            need(B == 0 and C3 == 0,
                                 "B: case C B = %d, C3 = %d at %r"
                                 % (B, C3, (q, rho, k, p, s)))
                        need(E == 0, "B: E = %d at %r" % (E, (q, rho, k, p, s)))
                        total += 1
    return total, tally


# ------------------------------------------------------------------ Block P

def block_P():
    checks = 0
    for q in range(2, 31):
        for k in range(1, 61):
            for s in range(1, 2 * q + k + 1):
                first = s <= k - q - 1
                second = k - q <= s <= k - 1
                third = s >= k
                need(int(first) + int(second) + int(third) == 1,
                     "P: case split at %r" % ((q, k, s),))
                checks += 1
    return checks


# ------------------------------------------------------------------ Block C

def block_C(qmax):
    cases = words_checked = prefix = 0
    for q in range(2, qmax + 1):
        for k in range(1, 2 * q + 1):
            loc = set(locus(q, k))
            for rho in range(q):
                G = least_G(q, rho, 2 * q, k)
                for p in cube(q):
                    D = defect(G, q, k, p, 3 * q)
                    zero = all(D[s + q] - D[s] == 0 for s in range(1, 2 * q + 1))
                    need(zero == (p in loc),
                         "C: LIMIT-Z at %r, zeros = %r, locus = %r"
                         % ((q, rho, k, p), zero, p in loc))
                    if p in loc:
                        for s in range(1, k):
                            need(D[s + q] - D[s] == 0,
                                 "C: prefix at %r, s = %d" % ((q, rho, k, p), s))
                            prefix += 1
                    words_checked += 1
                cases += 1
    return cases, words_checked, prefix


# ------------------------------------------------------------------ Block D

def block_D1(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                s0 = k + ((rho - k) % q)
                if mut("s0_res"):
                    s0 = k + ((rho + 1 - k) % q)
                need(s0 >= k and s0 % q == rho % q and s0 <= q + k - 1,
                     "D: s0 range at %r" % ((q, rho, k),))
                for p in cube(q):
                    need(limit_form(q, rho, k, p, s0) == -cut(p, k),
                         "D: ID-CUT at s0 fails at %r" % ((q, rho, k, p, s0),))
                    checks += 1
    return checks


def exact_S0(q, rho, k, cap):
    if mut("keep_nonprimitive"):
        alive = cube(q)
    else:
        alive = [p for p in cube(q) if period(p) == q]
    s = 0
    while alive and s < cap:
        s += 1
        G = least_G(q, rho, s, k)
        keep = []
        for p in alive:
            D = defect(G, q, k, p, s + q)
            if D[s + q] - D[s] == 0:
                keep.append(p)
        alive = keep
    return None if alive else s


def block_D2(qmax):
    dmax = {}
    dtmax = {}
    dsum = 0
    for q in range(2, qmax + 1):
        best = tbest = 0
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                S = exact_S0(q, rho, k, q + k)
                need(S is not None and S <= q + k - 1,
                     "D: S0 bound fails at %r, S0 = %r" % ((q, rho, k), S))
                best = max(best, S)
                dsum += S
                if k < q:
                    tbest = max(tbest, S)
        dmax[q] = best
        dtmax[q] = tbest
    w1 = exact_S0(8, 5, 21, 8 + 21)
    w2 = exact_S0(8, 4, 21, 8 + 21)
    return dmax, dsum, dtmax, w1, w2


# ------------------------------------------------------------------ Block E

def admissible_L(q, G):
    lo = (5 * (G + q)) // 6 + 1
    while 6 * lo <= 5 * (G + q):
        lo += 1
    cand = sorted(set([lo, (lo + G) // 2, G]))
    return [L for L in cand if 5 * (G + q) < 6 * L and L <= G]


def block_E(qmax):
    inst = e_scans = d_scans = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            G = 6 * q + rho if rho == 0 else 5 * q + rho
            low = (G - 2 * q + 1) // 2
            ks = set(range(1, low + 1)) | set(range((G + 2 * q) // 2, G))
            for L in admissible_L(q, G):
                for k in sorted(ks):
                    if k < 1 or k >= G:
                        continue
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    inst += 1
                    kk = min(k, G - k)
                    S0 = q + kk - 1
                    need(G >= S0 + q + kk and S0 <= L - q - 1,
                         "E: side conditions at %r" % ((q, G, L, kk),))
                    for p in cube(q):
                        if period(p) != q:
                            continue
                        D = defect(G, q, k, p, L - 1)
                        need(any(D[s + q] - D[s] != 0 for s in range(1, L - q)),
                             "E: E-FORCE fails at %r" % ((q, rho, G, L, k, p),))
                        need(any(D[s] != 0 for s in range(1, L)),
                             "E: ROT-CLS-(1) fails at %r" % ((q, rho, G, L, k, p),))
                        e_scans += L - q - 1
                        d_scans += L - 1
    return inst, e_scans, d_scans


# ------------------------------------------------------------------ Block F

def block_F(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(5):
                G = 5 * q + rho + j * q
                if G <= 5 * q:
                    continue
                for L in admissible_L(q, G):
                    k = (G - 2 * q + 1) // 2
                    if k < 1:
                        continue
                    need(5 * (G + q) < 6 * L and L <= G,
                         "F: admissibility at %r" % ((q, G, L),))
                    need(k <= L - 2 * q, "F: k <= L-2q at %r" % ((q, G, L, k),))
                    S0 = q + k - 1
                    if mut("corollary"):
                        S0 += 1
                    need(S0 <= L - q - 1,
                         "F: S0 <= L-q-1 at %r" % ((q, G, L, k),))
                    need(G >= S0 + q + k,
                         "F: G >= S0+q+k at %r" % ((q, G, L, k),))
                    k2 = G - k
                    need(k2 <= (G - 2 * q + 1) // 2 or k2 >= (G + 2 * q) // 2,
                         "F: mirror arithmetic at %r" % ((q, G, k2),))
                    checks += 4
    return checks


# ------------------------------------------------------------------ Block G

def block_G():
    checks = 0
    for q in range(2, 25):
        for k in range(1, 60):
            for G in range(1, 120):
                need((G >= (q + k - 1) + q + k) == (2 * k <= G - 2 * q + 1),
                     "G: boundary arithmetic at %r" % ((q, k, G),))
                checks += 1
    return checks


# ------------------------------------------------------------------ pins

PINS = {
    "X_checks": 55968,
    "A_cases": 2544, "A_coords": 72000,
    "B_total": 27240, "B_A": 10832, "B_B": 9080, "B_C": 7328,
    "P_checks": 108750,
    "C_cases": 278, "C_words": 19440, "C_prefix": 28864,
    "D1_checks": 8424,
    "D_max": {2: 4, 3: 7, 4: 10, 5: 13, 6: 16, 7: 19, 8: 22},
    "D_sum": 1720,
    "D_t_max": {2: 1, 3: 2, 4: 3, 5: 5, 6: 5, 7: 9, 8: 9},
    "D_witness": 20, "D_witness2": 4,
    "E_instances": 214, "E_e_scans": 188604, "E_d_scans": 231040,
    "F_checks": 1189236,
    "G_checks": 161483,
}


def run_blocks():
    got = {}
    got["X_checks"] = block_X(4)
    got["A_cases"], got["A_coords"] = block_A(6)
    got["B_total"], tally = block_B(6)
    got["B_A"], got["B_B"], got["B_C"] = tally["A"], tally["B"], tally["C"]
    need(tally["A"] > 0 and tally["B"] > 0 and tally["C"] > 0,
         "B: a case is empty: %r" % (tally,))
    got["P_checks"] = block_P()
    got["C_cases"], got["C_words"], got["C_prefix"] = block_C(7)
    got["D1_checks"] = block_D1(6)
    dmax, dsum, dtmax, w1, w2 = block_D2(8)
    got["D_max"], got["D_sum"], got["D_t_max"] = dmax, dsum, dtmax
    got["D_witness"], got["D_witness2"] = w1, w2
    got["E_instances"], got["E_e_scans"], got["E_d_scans"] = block_E(6)
    got["F_checks"] = block_F(200)
    got["G_checks"] = block_G()
    return got


def main(argv):
    if "--mutate" in argv:
        global MUT
        caught = 0
        names = ["e_start", "e_sign", "caseA", "caseB", "band_sign",
                 "cut_linear", "s0_res", "keep_nonprimitive", "corollary"]
        for name in names:
            MUT = name
            try:
                run_blocks()
            except AssertionError:
                caught += 1
            else:
                print("SURVIVED:", name)
        MUT = ""
        print("mutations caught: %d/%d" % (caught, len(names)))
        return 0 if caught == len(names) else 1
    got = run_blocks()
    for name in PINS:
        pin(name, got[name], PINS[name])
    print("OK x10-o3-middle-audit %r" % (got,))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
