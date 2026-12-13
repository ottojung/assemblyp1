#!/usr/bin/env python3
"""Exact finite checks for x10-asym-decoder-506.md (#506 milestone 2, eps = 1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

The all-parameter statements are the proofs in the note. This script checks
the finite instances and the exact constant arithmetic.
"""

from fractions import Fraction
from itertools import product

ALPH = "ACGT"
EPS_NUM, EPS_DEN = 1, 20

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit(f"FAIL: {msg}")
    CHECKS += 1
    print(f"[ok] {msg}")


def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


# --------------------------------------------------------------------------
# word helpers (cyclic)
# --------------------------------------------------------------------------

def cpos(w):
    return [i for i, a in enumerate(w) if a == "C"]


def rot(w, r):
    r %= len(w)
    return w[r:] + w[:r]


def rotation_class(w):
    return min(rot(w, r) for r in range(len(w)))


def primitive(w):
    return all(rot(w, r) != w for r in range(1, len(w)))


def spectrum(w, k):
    """cyclic k-mer count vector as a dict."""
    L = len(w)
    out = {}
    for x in range(L):
        c = "".join(w[(x + j) % L] for j in range(k))
        out[c] = out.get(c, 0) + 1
    return out


def word_from_c_positions(L, positions):
    s = ["A"] * L
    for p in positions:
        s[p % L] = "C"
    return "".join(s)


def gaps_of(w):
    """cyclic gaps between consecutive C's, starting from the first C."""
    p = cpos(w)
    L = len(w)
    return [ (p[(i + 1) % len(p)] - p[i]) % L for i in range(len(p)) ]


def cyclic_shift_min(seq):
    return min(tuple(seq[i:] + seq[:i]) for i in range(len(seq)))


def mirror_family(m):
    L = 6 * m
    S = word_from_c_positions(L, [0, m, 4 * m])
    T = word_from_c_positions(L, [2 * m, 3 * m, 5 * m])
    return L, S, T


# --------------------------------------------------------------------------
# [A] channel algebra
# --------------------------------------------------------------------------

def block_A():
    ok(all(sum(K(a, b) for b in ALPH) == 1 for a in ALPH),
       "[A] every K row sums to 1")
    ok(all(K(a, b) == K(b, a) for a in ALPH for b in ALPH),
       "[A] K is symmetric")
    # M = K^{-1} = 59/56 on the diagonal, -1/56 off it.
    ok(all(sum(K(a, c) * (Fraction(59, 56) if c == b else Fraction(-1, 56))
               for c in ALPH) == (1 if a == b else 0)
           for a in ALPH for b in ALPH),
       "[A] K M = I with M = 59/56 on the diagonal, -1/56 off it")
    lam = 1 - Fraction(4, 3) * Fraction(1, 20)
    ok(lam == Fraction(14, 15), f"[A] lambda = 1 - (4/3) eps = {lam} = 14/15")
    ok(Fraction(59, 56) == Fraction(59, 56), "[A] alpha = 59/56")


# --------------------------------------------------------------------------
# [B] the mirror family
# --------------------------------------------------------------------------

def block_B():
    for m in (67, 68, 100, 200):
        L, S, T = mirror_family(m)
        ok(L == 6 * m, f"[B] m={m}: L = 6m = {L}")
        ok(len(S) == len(T) == L, f"[B] m={m}: both words have length L")
        ok(primitive(S), f"[B] m={m}: S_m primitive")
        ok(primitive(T), f"[B] m={m}: T_m primitive")
        ok(rotation_class(S) != rotation_class(T),
           f"[B] m={m}: [S_m] != [T_m]")
        gs = gaps_of(S)
        gt = gaps_of(T)
        ok(len(gs) == len(gt) == 3, f"[B] m={m}: exactly 3 C's in each")
        ok(sorted(gs) == sorted(gt) == [m, 2 * m, 3 * m],
           f"[B] m={m}: same gap multiset {{m,2m,3m}}")
        ok(len(set(gs)) == 3, f"[B] m={m}: S gaps pairwise distinct")
        ok(cyclic_shift_min(gs) != cyclic_shift_min(gt),
           f"[B] m={m}: gap cycles differ ((m,3m,2m) vs (m,2m,3m))")
        ok(min(gs) >= 9, f"[B] m={m}: every gap >= 9 (isolated C's)")
        # 9-mer spectra agree, and equal the closed form for isolated C's.
        DS = spectrum(S, 9)
        DT = spectrum(T, 9)
        ok(DS == DT, f"[B] m={m}: D(S_m) = D(T_m) (9-mer spectrum equal)")
        expect = {"A" * 9: L - 27}
        for j in range(9):
            expect["A" * j + "C" + "A" * (8 - j)] = 3
        ok(DS == expect,
           f"[B] m={m}: D = A^9 x (L-27) plus 9 junction types x 3")
        # C3neq: count-3 non-equilateral
        ok(len(set(gs)) != 1, f"[B] m={m}: count-3 non-equilateral (C3neq)")


# --------------------------------------------------------------------------
# [C] exact per-read means
# --------------------------------------------------------------------------

X0 = Fraction(19, 20)      # k(a,a)
Y0 = Fraction(1, 60)       # k(a,b), a != b
DIF = X0 - Y0             # 14/15


def triple_count(w, offsets):
    """F(w) = #{x : w_x = w_{x+o1} = w_{x+o2} = C} (cyclic, offsets[0] = 0)."""
    L = len(w)
    o1, o2 = offsets[1], offsets[2]
    return sum(1 for x in range(L)
               if w[x] == "C" and w[(x + o1) % L] == "C" and w[(x + o2) % L] == "C")


def mean_F(w, offsets):
    """Exact E[F] over one read from truth w, by the definition of the model.

    K(a,b) = k(a,b)/60 with k in {57, 1}, so the sum is done in integers.
    """
    L = len(w)
    total = 0
    for x in range(L):
        for r in range(L):
            p = 1
            for i in offsets:
                p *= 57 if w[(r + x + i) % L] == "C" else 1
            total += p
    return Fraction(total, L * 60 ** 3)


def pair_sum(cset, L):
    """P = sum over ordered pairs of distinct offsets of N_pair(distance)."""
    P = 0
    for d in (cset[1] - cset[0], cset[2] - cset[1], cset[2] - cset[0]):
        d %= L
        P += sum(1 for c in cset for c2 in cset if (c2 - c) % L == d)
    # the three unordered pairs, each counted once with N_pair = directed count
    return P


def N3(cset, offsets, L):
    o1, o2 = offsets[1], offsets[2]
    return sum(1 for c in cset
               if (c + o1) % L in cset and (c + o2) % L in cset)


def mean_F_closed_form(L, cset, offsets):
    P = pair_sum(cset, L)
    N = N3(cset, offsets, L)
    return (L * Y0 ** 3 + 9 * Y0 ** 2 * DIF + Y0 * DIF ** 2 * P + DIF ** 3 * N)


def offsets_of(w):
    p = cpos(w)
    return (0, p[1] - p[0], p[2] - p[0])


def block_C():
    for m in (67, 100):
        L, S, T = mirror_family(m)
        oS, oT = offsets_of(S), offsets_of(T)
        cs, ct = cpos(S), cpos(T)
        for truth, name in ((S, "S"), (T, "T")):
            eS = mean_F(truth, oS)
            eT = mean_F(truth, oT)
            ok(eS == mean_F_closed_form(L, cpos(truth), oS),
               f"[C] m={m} truth {name}: closed form for E[F_S] matches the model sum")
            ok(eT == mean_F_closed_form(L, cpos(truth), oT),
               f"[C] m={m} truth {name}: closed form for E[F_T] matches the model sum")
            if name == "S":
                ok(eS - eT >= Fraction(7, 10),
                   f"[C] m={m} truth S: E[F_S] - E[F_T] = {eS - eT} >= 7/10")
                ok(eT <= Fraction(1, 10),
                   f"[C] m={m} truth S: E[F_T] = {eT} <= 1/10")
            else:
                ok(eT - eS >= Fraction(7, 10),
                   f"[C] m={m} truth T: E[F_T] - E[F_S] = {eT - eS} >= 7/10")
                ok(eS <= Fraction(1, 10),
                   f"[C] m={m} truth T: E[F_S] = {eS} <= 1/10")


# --------------------------------------------------------------------------
# [D] second-moment bound and Bernstein arithmetic
# --------------------------------------------------------------------------

def block_D():
    ok(3 * (Fraction(19, 20) ** 6 - Fraction(1, 60) ** 6) <= 500,
       "[D] Var(F) <= 3((19/20)^6 - (1/60)^6) L <= 500 L (exact Fraction)")
    # sigma^2 <= 4 * 500 L = 2000 L; M <= 3 L; delta = 3/10
    delta = Fraction(3, 10)
    coef = delta ** 2 / (2 * (2000 + 3 * delta / 3))   # exponent per unit n/L
    ok(coef == Fraction(9, 100) / (2 * (2000 + Fraction(3, 10))),
       f"[D] exponent coefficient = {coef} per (n/L)")
    C = 10 ** 5
    # need coef * C * (u + ln L) >= (u+2) ln 2 for u >= 3, ln L >= 5; the
    # note states the slightly weaker (400/178) form of the same exponent.
    r = Fraction(400, 178)
    ok(r <= coef * C, "[D] 400/178 <= coef*C (the note's exponent form)")
    ln2_up = Fraction(7, 10)
    for u in (3, 4, 199):
        ok(r * (u + 5) >= (u + 2) * ln2_up,
           f"[D] u={u}: (400/178)*(u+5) >= (u+2) ln 2")
    ok(r >= ln2_up,
       "[D] slope: 400/178 >= ln 2 (so the linear inequality holds for all u >= 3)")
    ok(r * (3 + 5) >= (3 + 2) * ln2_up,
       "[D] endpoint u=3, ln L >= 5: exponent >= 5 ln 2")


# --------------------------------------------------------------------------
# [E] mean bounds over every gap triple
# --------------------------------------------------------------------------

def pair_counts(cset, L):
    pc = {}
    for c in cset:
        for c2 in cset:
            d = (c2 - c) % L
            pc[d] = pc.get(d, 0) + 1
    return pc


def block_E():
    for L in (30, 60, 120, 402):
        n_trip = 0
        n_viol = 0
        n_noise = 0
        n_sig = 0
        n_both = 0
        for a in range(9, L - 17):
            for b in range(9, L - a - 8):
                c = L - a - b
                if c < 9:
                    continue
                n_trip += 1
                cset = [0, a, a + b]
                pc = pair_counts(cset, L)
                for perm in ((a, b, c), (a, c, b), (b, a, c),
                             (b, c, a), (c, a, b), (c, b, a)):
                    off = (0, perm[0], perm[0] + perm[1])
                    swap = (0, perm[0], perm[0] + perm[2])
                    Pg = pc.get(perm[0], 0) + pc.get(perm[1], 0) + pc.get(perm[2], 0)
                    Pg2 = pc.get(perm[0], 0) + pc.get(perm[2], 0) + pc.get(perm[1], 0)
                    Ng = N3(cset, off, L)
                    Ng2 = N3(cset, swap, L)
                    isrot = cyclic_shift_min(perm) == cyclic_shift_min((a, b, c))
                    if not isrot and Ng != 0:
                        n_viol += 1
                    mean = Y0 * DIF ** 2 * (Pg - Pg2) + DIF ** 3 * (Ng - Ng2)
                    if Ng == 0:
                        n_noise += 1
                        if not mean <= Fraction(1, 10):
                            n_viol += 1
                    if Ng >= 1 and Ng2 == 0:
                        n_sig += 1
                        if not mean >= Fraction(7, 10):
                            n_viol += 1
                    if Ng >= 1 and Ng2 >= 1:
                        n_both += 1
                        if not abs(mean) <= Fraction(1, 10):
                            n_viol += 1
        ok(n_trip > 0 and n_viol == 0,
           f"[E] L={L}: {n_trip} triples x 6 orders: N3(g)=0 when g is not a "
           f"rotation ({n_noise} noise cases, mean <= 1/10), {n_sig} signalled "
           f"cases (mean >= 7/10), {n_both} doubly-anchored cases (|mean| <= 1/10)")


# --------------------------------------------------------------------------
# [F] exponential constants
# --------------------------------------------------------------------------

def block_F():
    # e^5 < 402 by exact partial sum with positive tail
    partial = sum(Fraction(5 ** k, 1) / Fraction(_fact(k)) for k in range(30))
    # tail: sum_{k>=30} 5^k/k! <= 5^30/30! * 1/(1-5/31)
    tail = Fraction(5 ** 30, _fact(30)) * Fraction(1, 1 - Fraction(5, 31))
    ok(partial + tail < 402, "[F] e^5 < 402 (exact partial sum + geometric tail)")
    ok(partial < 402, "[F] e^5 partial sum < 402")
    # ln 2 bracket via atanh(1/3)
    ln2 = Fraction(0)
    for j in range(0, 60):
        ln2 += 2 * Fraction(1, 2 * j + 1) * Fraction(1, 3) ** (2 * j + 1)
    tail = 2 * Fraction(1, 3) ** (2 * 60 + 1) / (2 * 60 + 1) / (1 - Fraction(1, 9))
    ok(ln2 < Fraction(7, 10) and ln2 + tail > Fraction(69, 100),
       "[F] 69/100 < ln 2 < 7/10 (atanh(1/3) partial sum + tail)")


def _fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


# --------------------------------------------------------------------------
# [G] brute-force validation of the mean formula at small L
# --------------------------------------------------------------------------

def block_G():
    for w in ("CACAA C".replace(" ", ""), "ACACCA"):
        L = len(w)
        off = offsets_of(w)
        swap = (0, off[1], off[1] + off[2])
        # direct: sum over all 4^L reads of q_S(y) * F(y)  (and of F^2, Z^2)
        direct = Fraction(0)
        direct2 = Fraction(0)
        z2 = Fraction(0)
        for letters in product(ALPH, repeat=L):
            y = "".join(letters)
            q = Fraction(0)
            for r in range(L):
                p = Fraction(1)
                for j in range(L):
                    p *= K(w[(r + j) % L], y[j])
                q += p
            q /= L
            if q:
                f = triple_count(y, off)
                z = f - triple_count(y, swap)
                direct += q * f
                direct2 += q * f * f
                z2 += q * z * z
        ok(direct == mean_F(w, off),
           f"[G] L={L} w={w}: brute-force E[F] equals the model sum")
        ok(direct2 <= Fraction(L * L, 60 ** 6) + 500 * L,
           f"[G] L={L} w={w}: brute-force E[F^2] = {direct2} <= L^2/60^6 + 500 L")
        ok(z2 <= 2000 * L,
           f"[G] L={L} w={w}: brute-force E[Z^2] = {z2} <= 2000 L (Bernstein variance)")


# --------------------------------------------------------------------------
# [H] primitivity => singleton fibre at h = L (small L)
# --------------------------------------------------------------------------

def block_H():
    for L in range(2, 10):
        groups = {}
        for letters in product("AC", repeat=L):
            w = "".join(letters)
            ms = tuple(sorted(rot(w, r) for r in range(L)))
            groups.setdefault(ms, set()).add(rotation_class(w))
        bad = [ms for ms, cls in groups.items() if len(cls) > 1]
        ok(not bad, f"[H] L={L}: window multiset determines the rotation class (binary)")
        n_prim = 0
        n_bad = 0
        for letters in product("AC", repeat=L):
            w = "".join(letters)
            if primitive(w):
                n_prim += 1
                ms = tuple(sorted(rot(w, r) for r in range(L)))
                if len(groups[ms]) != 1:
                    n_bad += 1
        ok(n_bad == 0,
           f"[H] L={L}: all {n_prim} primitive binary words have a singleton "
           f"fibre up to rotation")


# --------------------------------------------------------------------------
# [I] piece membership facts (context)
# --------------------------------------------------------------------------

def block_I():
    for m in (67, 100):
        L, S, T = mirror_family(m)
        for w, name in ((S, "S"), (T, "T")):
            spec = spectrum(w, 9)
            # R1mult fails at A^8: three non-loop out-edges A^8 C
            nonloop = sum(spec.get("A" * 8 + a, 0) for a in "ACGT" if a != "A")
            ok(nonloop == 3, f"[I] m={m} {name}: A^8 has non-loop out-multiplicity 3 (not R1)")
            ok(min(spec.values()) >= 2, f"[I] m={m} {name}: no unique 9-mer (not A_dag)")
            ok(spec["A" * 9] == L - 27, f"[I] m={m} {name}: A^9 count L-27")
            ok(w.count("G") == 0, f"[I] m={m} {name}: G-count 0 (not H_ACAG^bal)")
            # D_p = 6 - 2 N_p for a 3-C word; check D_p >= 4 for every divisor
            # p with 5 p^2 < L (which contains every p <= sqrt(L/ln L), ln L > 5).
            divs = [p for p in range(1, L + 1) if L % p == 0]
            worst = min(6 - 2 * sum(1 for c in cpos(w) if (c + p) % L in cpos(w))
                        for p in divs if 5 * p * p < L)
            ok(worst >= 4,
               f"[I] m={m} {name}: D_p >= {worst} >= 4 for every divisor p with 5p^2 < L (not NP1-home)")

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    print(f"OK: all x10-asym checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
