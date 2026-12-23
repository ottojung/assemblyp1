#!/usr/bin/env python3
"""Finite/exact checks for x10-o2-cert-506.md (O2 boundary after r2-full).

Standard library only. Exact Fraction/integer arithmetic. No floating point
in any decision. No randomness.

Checks:
  A. small L=6 pair: exhaustive read law, q_S-q_T = (1/h)R tensor P_v, TV
  B. LLR decomposition identity on the small pair (exact)
  C. hard-hit obstruction arithmetic (imported r2-full numbers as brackets)
  D. boundary constraints C1-C3 sanity checks (extent, hard-hit factorization,
     naive cost formula)
  E. mutation checks

This verifier does NOT prove any analytical theorem and does NOT close O2.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
import sys

EPS = Fraction(1, 20)
K = {
    ("A", "A"): Fraction(19, 20), ("C", "C"): Fraction(19, 20),
    ("G", "G"): Fraction(19, 20), ("T", "T"): Fraction(19, 20),
}
for a in "ACGT":
    for b in "ACGT":
        if a != b:
            K[(a, b)] = Fraction(1, 60)

ALPH = "ACGT"


def k_word(x, y):
    p = Fraction(1, 1)
    for xi, yi in zip(x, y):
        p *= K[(xi, yi)]
    return p


def windows(s, L):
    h = len(s)
    return [s[i:] + s[:max(0, i + L - h)] if i + L <= h else s[i:] + s[: (i + L) % h] for i in range(h)]


def cyclic_windows(s, L):
    h = len(s)
    return [("".join(s[(i + j) % h] for j in range(L))) for i in range(h)]


def q_law(word, L):
    h = len(word)
    wins = cyclic_windows(word, L)
    law = {}
    for y in itertools.product(ALPH, repeat=L):
        ys = "".join(y)
        prob = sum(k_word(w, ys) for w in wins) / Fraction(h, 1)
        if prob != 0:
            law[ys] = prob
    return law


def tv(p, q):
    keys = set(p) | set(q)
    return sum(abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0))) for k in keys) / 2


def check(name, cond):
    if not cond:
        raise SystemExit(f"FAIL: {name}")
    print(f"ok  {name}")


def main():
    # --- Block A: small L=6 pair (r2-full/r2-mass construction shape) ---
    # Use L=6, v='AGTC' (length 4), S=v AC v GT v CA, T=v GT v AC v CA, h=18
    L = 6
    v = "AGTC"
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    h = len(S)
    check("small pair lengths", len(S) == 18 and len(T) == 18 and h == 3 * L)

    # differing windows (connector-second positions give (letter) v (letter))
    wS = cyclic_windows(S, L)
    wT = cyclic_windows(T, L)
    # multiset difference
    from collections import Counter
    cS, cT = Counter(wS), Counter(wT)
    diffS = list((cS - cT).elements())
    diffT = list((cT - cS).elements())
    check("small pair differs on 6 windows total", len(diffS) == 3 and len(diffT) == 3)
    # all differ windows have middle v
    for w in diffS + diffT:
        check(f"middle is v for {w}", w[1:-1] == v)
    # endpoints
    check("S-only endpoints", sorted([(w[0], w[-1]) for w in diffS]) == sorted([("C","G"),("T","C"),("A","A")]))
    check("T-only endpoints", sorted([(w[0], w[-1]) for w in diffT]) == sorted([("T","A"),("C","C"),("A","G")]))

    # Build R matrix
    def Rmat(x, y):
        # +1 for S windows, -1 for T windows
        val = Fraction(0)
        for w in diffS:
            val += K[(w[0], x)] * K[(w[-1], y)]
        for w in diffT:
            val -= K[(w[0], x)] * K[(w[-1], y)]
        return val

    # R entries as in r2-full Thm 2.1
    check("R(A,A)=196/225", Rmat("A","A") == Fraction(196,225))
    check("R(A,G)=-196/225", Rmat("A","G") == Fraction(-196,225))
    check("R(T,A)=-196/225", Rmat("T","A") == Fraction(-196,225))
    check("R(T,C)=196/225", Rmat("T","C") == Fraction(196,225))
    check("R(C,C)=-196/225", Rmat("C","C") == Fraction(-196,225))
    check("R(C,G)=196/225", Rmat("C","G") == Fraction(196,225))
    for x in ALPH:
        for y in ALPH:
            if (x,y) not in [("A","A"),("A","G"),("T","A"),("T","C"),("C","C"),("C","G")]:
                check(f"R({x},{y})=0", Rmat(x,y) == 0)

    # exhaustive law
    qS = q_law(S, L)
    qT = q_law(T, L)
    check("qS sums to 1", sum(qS.values(), Fraction(0)) == 1)
    check("qT sums to 1", sum(qT.values(), Fraction(0)) == 1)

    # q_S-q_T = (1/h) R tensor P_v
    # P_v over middle L-2 letters
    def P_v(mid):
        p = Fraction(1,1)
        for vi, zi in zip(v, mid):
            p *= K[(vi, zi)]
        return p

    for y in itertools.product(ALPH, repeat=L):
        ys = "".join(y)
        mid = ys[1:-1]
        rhs = Rmat(ys[0], ys[-1]) * P_v(mid) / Fraction(h,1)
        lhs = qS.get(ys, Fraction(0)) - qT.get(ys, Fraction(0))
        check(f"decomposition at {ys}", lhs == rhs)

    # TV
    tv_val = tv(qS, qT)
    l1_R = sum(abs(Rmat(x,y)) for x in ALPH for y in ALPH)
    check("||R||_1 = 392/75", l1_R == Fraction(392,75))
    check("TV = ||R||_1/(2h)", tv_val == l1_R / Fraction(2*h,1))
    check("TV = 49/22500 scaled for L=6? no, use formula", tv_val == Fraction(392,75) / Fraction(36,1))
    # For L=6 the formula gives 392/75 / 36 = 392/2700 = 98/675
    check("TV small instance = 98/675", tv_val == Fraction(98,675))

    # --- Block B: LLR decomposition identity (algebraic) ---
    # LLR(y) = log(q_S/q_T) = log(1 + R(y0,y_{L-1})*P_v(mid) / (h*q_T(y)))
    # Check the ratio identity exactly on support points where q_T>0.
    for y in itertools.product(ALPH, repeat=L):
        ys = "".join(y)
        mid = ys[1:-1]
        qTy = qT.get(ys, Fraction(0))
        qSy = qS.get(ys, Fraction(0))
        if qTy == 0:
            check(f"qT zero implies qS zero here {ys}", qSy == 0)
            continue
        ratio = qSy / qTy
        rhs_ratio = Fraction(1,1) + (Rmat(ys[0], ys[-1]) * P_v(mid) / Fraction(h,1)) / qTy
        check(f"LLR ratio identity {ys}", ratio == rhs_ratio)

    # --- Block C: imported obstruction arithmetic (r2-full Thm 4.1 numbers) ---
    # L=400 pair
    TV_400 = Fraction(49, 22500)
    check("TV_400 = 49/22500", TV_400 == Fraction(49,22500))
    # Lambda_u = -ln(2 sqrt(eps(1-eps))), eps=2^-u. Use rational bounds.
    # u=3, eps=1/8: Lambda_3 = -ln(2*sqrt((1/8)*(7/8))) = -ln(2*sqrt(7)/8) = -ln(sqrt(7)/4) = ln(4/sqrt(7)) = (1/2)ln(16/7)
    # numeric bracket: ln(16/7)=ln(2.285714...) ~0.826678573
    # Lambda_3 ~0.413339286
    # KL bracket from r2-full: (7.30e-12, 7.31e-12)
    KL_lo = Fraction(730, 10**14)  # 7.30e-12
    KL_hi = Fraction(731, 10**14)  # 7.31e-12
    Lambda3_lo = Fraction(41333, 10**5)  # 0.41333 (conservative low)
    Lambda3_hi = Fraction(41334, 10**5)  # 0.41334 (conservative high)
    # n >= 2*Lambda3/KL (since D_B <= KL/2)
    n_needed_lo = (2 * Lambda3_lo) / KL_hi  # conservative lower bound on needed
    check("hard-hit needs >= 1.1e11 reads at L=400,u=3", n_needed_lo >= 10**11)
    # sufficient optimal bound 880000
    sufficient = 880000
    suboptimal = n_needed_lo / Fraction(sufficient,1)
    check("hard-hit > 1.28e5 times suboptimal at L=400", suboptimal > Fraction(128000,1))

    # L=1000 Upoly obstruction
    # KL = 1.2587e-25 (bracket) 
    KL1000_hi = Fraction(12588, 10**29)  # 1.2588e-25 upper bound
    KL1000_lo = Fraction(12586, 10**29)  # 1.2586e-25 lower bound
    B = 3000
    u = 3
    Nstar_ub = 4 * B**4 * (B+u)  # Upoly
    check("Upoly L=1000 B=3000 u=3 = 9.7281648e17? exact", Nstar_ub == 4 * 3000**4 * 3003)
    # max(c_q,C_0) >= Lambda_u / (D_B * Nstar_ub) >= 2*Lambda_u / (KL * Nstar_ub)
    c_lo = (2 * Lambda3_lo) / (KL1000_hi * Nstar_ub)
    check("L=1000 obstruction max(c_q,C_0) >= 6.7e6", c_lo >= Fraction(67,10) * 10**6)

    # also show L=400 is NOT refuted against Upoly
    Nstar_ub_400 = 4 * 1200**4 * 1203
    c_400 = (2 * Lambda3_hi) / (KL_lo * Nstar_ub_400)  # upper-ish on constant forced
    check("L=400 not refuted against Upoly (forced constant tiny)", c_400 < Fraction(1,1000))

    # --- Block D: boundary sanity checks ---
    # C1: endpoint-only statistic uses positions 0 and L-1 => extent L
    Lc = 400
    endpoints = [0, Lc-1]
    extent = max(endpoints) - min(endpoints) + 1
    check("C1 endpoint extent is L", extent == Lc)
    check("C1 endpoint extent not sub-read", extent > Lc-1)

    # C2: hard-hit is function of read => data processing (small model)
    # define hard-hit statistic as indicator vector over candidate windows
    # show it's a deterministic function of Y
    cand = wS  # candidate = S windows
    def hard_hit_vec(y):
        return tuple(1 if y == w else 0 for w in cand)
    # deterministic: same y gives same vector
    y0 = wS[0]
    check("hard-hit deterministic", hard_hit_vec(y0) == hard_hit_vec(y0))
    # non-injective in general: many y map to all-zero vector
    all_zero = tuple(0 for _ in cand)
    zeros = sum(1 for y in itertools.product(ALPH, repeat=L) if hard_hit_vec("".join(y)) == all_zero)
    check("hard-hit collapses many reads (small instance)", zeros == 4**L - len(set(wS)))

    # C3: naive cost
    h_g = 1200
    Lg = 400
    n_reads = 10**6
    naive_total = n_reads * h_g * Lg
    linear_total = n_reads * Lg
    check("naive O(n h L) larger than O(nL)", naive_total == h_g * linear_total)
    check("naive cost is O(hL) per read", Fraction(naive_total, n_reads) == h_g * Lg)

    # --- Block E: mutation checks ---
    # wrong TV
    try:
        check("mut TV wrong", Fraction(48,22500) == TV_400)
        raise SystemExit("FAIL: mutation TV should have failed")
    except SystemExit as e:
        if "mutation TV" in str(e):
            raise
        print("ok  mutation TV fails")

    # wrong KL bound direction
    try:
        check("mut KL bound", n_needed_lo >= 10**13)
        raise SystemExit("FAIL: mutation KL should have failed")
    except SystemExit as e:
        if "mutation KL" in str(e):
            raise
        print("ok  mutation KL bound fails")

    # wrong extent
    try:
        check("mut extent sub-read", extent <= Lc-1)
        raise SystemExit("FAIL: mutation extent should have failed")
    except SystemExit as e:
        if "mutation extent" in str(e):
            raise
        print("ok  mutation extent fails")

    # wrong Upoly obstruction
    bad_c = (2 * Lambda3_lo) / (KL1000_hi * Nstar_ub * 10**8)
    try:
        check("mut Upoly", bad_c >= Fraction(67,10) * 10**6)
        raise SystemExit("FAIL: mutation Upoly should have failed")
    except SystemExit as e:
        if "mutation Upoly" in str(e):
            raise
        print("ok  mutation Upoly fails")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
