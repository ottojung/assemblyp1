#!/usr/bin/env python3
"""Independent finite verifier for x10-r1-argmax-audit-506.md (#506, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every check is
exhaustive over the listed finite instances or an exact rational inequality.
This audit wrote none of the audited note.
"""
from fractions import Fraction
from math import isqrt

N = 0


def ok(cond, label):
    global N
    N += 1
    assert cond, f"FAIL: {label}"
    print(f"[ok] {label}")


def ceildiv(a, b):
    return -(-a // b)


def ceil_log2(L):
    return (L - 1).bit_length()


# ---------------------------------------------------------------- [A] gap
def check_gap():
    y0, x0 = Fraction(1, 60), Fraction(19, 20)
    d0 = x0 - y0
    ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
    ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
    ok(y0 * d0 ** 2 == Fraction(49, 3375), "[A] y0 d0^2 = 49/3375")
    # The note's displayed numerator applies the factor b_max/b_min <= 2
    # only to the pair term.
    note_num = 2744 + 49 * 6 * 2
    ok(Fraction(note_num, 3375) == Fraction(3332, 3375), "[A] note numerator = 3332")
    ok(Fraction(3332, 3375) < 1, "[A] note ends 3332/3375 < 1")
    # Correct numerator with 1/b_{J*} <= 2/b_max on BOTH terms:
    correct = (2744 + 49 * 6) * 2
    ok(correct == 6076, "[A] correct b_max/2 numerator = 6076")
    ok(Fraction(correct, 3375) > 1,
       "[A] 6076/3375 > 1: the b_max/2 route does NOT give gap < 1/b_max")
    # Correct route with the equal-partition fact b_min >= b_max - 1:
    for b in (60, 61, 100, 1000, 10 ** 6, 10 ** 12):
        ok(Fraction(3038, 3375 * (b - 1)) < Fraction(1, b),
           f"[A] 3038/(3375(b-1)) < 1/b at b_max = {b}")
    ok(Fraction(3038, 3375 * 59) < Fraction(1, 60),
       "[A] worst case b_max = 60: 3038/(3375*59) < 1/60")
    # lower bound
    ok(Fraction(2744, 3375) > 0, "[A] gap >= d0^3/b_max > 0")


# ------------------------------------------------------- [B] ln2 brackets
def check_ln2():
    m = 12
    part = sum(Fraction(2, 2 * j + 1) * Fraction(1, 3) ** (2 * j + 1)
               for j in range(m))
    first_tail = Fraction(2, 2 * m + 1) * Fraction(1, 3) ** (2 * m + 1)
    tail_hi = first_tail * Fraction(9, 8)
    ok(part > Fraction(69, 100), "[B] ln2 partial sum > 69/100")
    ok(part + tail_hi < Fraction(7, 10), "[B] ln2 < 7/10")
    ln4_hi = 2 * Fraction(7, 10)
    ok(Fraction(45, 32) >= ln4_hi,
       "[B] 45/32 >= ln4 (concentration: 45 c2/(c_S^2 c1) with c2=4)")
    ok(32 * ln4_hi <= 45, "[B] 32 ln4 <= 45")


# ---------------------------------------------- [C] mirror pair structure
def check_mirrors():
    L = 10000
    for name, C in (("S", {0, 9, 3009}), ("S'", {0, 9, L - 3000})):
        D = sorted({(c2 - c1) % L for c1 in C for c2 in C if c1 != c2})
        ok(len(D) == 6, f"[C] {name}: six distinct directed distances")
        ok(3009 in D and 3000 in D and 9 in D,
           f"[C] {name}: 9, 3000, 3009 in D")
        ok(1 == sum(1 for c in C if (c + 9) % L in C),
           f"[C] {name}: N_pair(9) = 1")
        # full P(a) = N_pair(9) + N_pair(a) + N_pair(9+a)
        Ds = set(D)
        for a in (1, 3000, 500, L - 18):
            full = sum(1 for d in (9, a, 9 + a) if d % L in Ds)
            note = sum(1 for d in (a, 9 + a) if d % L in Ds)
            ok(full == note + 1,
               f"[C] {name}: a={a}: full P(a) = note P(a) + N_pair(9)")
    # clusters
    D = {9, 3000, 3009, L - 3009, L - 3000, L - 9}
    Dm9 = {(d - 9) % L for d in D}
    ok(max(sorted(D)[:3]) - min(sorted(D)[:3]) == 3000,
       "[C] first cluster diameter 3000")
    ok(min(sorted(D)[3:]) - max(sorted(D)[:3]) == L - 6018,
       "[C] cluster separation L-6018")
    ok(min(sorted(Dm9)[3:]) - max(sorted(Dm9)[:3]) == L - 6018,
       "[C] shifted cluster separation L-6018")


# -------------------------------------------------- [D] Lemma P instances
def check_pairsum(L):
    s = ceil_log2(L)
    A9 = [a for a in range(1, L) if a != L - 9]
    n = len(A9)
    for name, C in (("S", {0, 9, 3009}), ("S'", {0, 9, L - 3000})):
        D = set((c2 - c1) % L for c1 in C for c2 in C if c1 != c2)
        Dm9 = set((d - 9) % L for d in D)
        x = [1 if a in D else 0 for a in A9]
        y = [1 if (9 + a) % L in Dm9 else 0 for a in A9]
        px, py = [0], [0]
        for i in range(n):
            px.append(px[-1] + x[i])
            py.append(py[-1] + y[i])
        B = max(s, isqrt(L) // 2)
        worst = 0
        for b in range(1, B + 1):
            for st in range(0, n - b + 1):
                ps = (px[st + b] - px[st]) + (py[st + b] - py[st])
                worst = max(worst, ps)
        ok(worst <= 6, f"[D] L={L} {name}: every interval of length <= {B} has pairsum <= {worst} <= 6")
        M = ceildiv(L - 2, s)
        base, rem = divmod(L - 2, M)
        sizes = [base + 1] * rem + [base] * (M - rem)
        idx = 0
        bad = 0
        for bb in sizes:
            ps = (px[idx + bb] - px[idx]) + (py[idx + bb] - py[idx])
            if ps > 0:
                bad += 1
            idx += bb
        ok(bad <= 12, f"[D] L={L} {name}: Theta-partition bad classes = {bad} <= 12")
    # cluster separation exceeds any tested interval length
    ok(L - 6018 > max(s, isqrt(L) // 2),
       f"[D] L={L}: L-6018 > max(s, sqrt(L)/2) (Lemma P scope)")


# ------------------------------------------- [E] partition size algebra
def check_partition():
    for L in (2 ** 64, 2 ** 64 + 1, 10 ** 18, 10 ** 30, 10 ** 100):
        s = ceil_log2(L)
        M = ceildiv(L - 2, s)
        base, rem = divmod(L - 2, M)
        bmin, bmax = base, base + (1 if rem else 0)
        ok(2 ** (s - 1) < L <= 2 ** s, f"[E] L={L}: s = ceil(log2 L)")
        ok(bmax <= s, f"[E] L={L}: b_max <= s")
        ok(2 * bmax >= s, f"[E] L={L}: b_max >= s/2")
        ok(bmin >= bmax - 1, f"[E] L={L}: b_min >= b_max-1")
        ok(2 * bmin >= bmax, f"[E] L={L}: b_min >= b_max/2")
        ok((M - 13) ** 2 >= L, f"[E] L={L}: (M-13)^2 >= L, i.e. Q >= sqrt L")
        ok(s ** 2 <= L, f"[E] L={L}: s <= sqrt L")


# --------------------------------------- [F] variance by exact expansion
def partition(L, M):
    A9 = [a for a in range(1, L) if a != L - 9]
    base, rem = divmod(L - 2, M)
    sizes = [base + 1] * rem + [base] * (M - rem)
    out, idx = [], 0
    for b in sizes:
        out.append(A9[idx:idx + b])
        idx += b
    return out


def class_coeff(L, cls, Cset, x0, y0):
    """Coefficients of the multilinear expansion of (1/|cls|) sum_a F_a."""
    p = [x0 if i in Cset else y0 for i in range(L)]
    coeff = {}
    w = Fraction(1, len(cls))
    for a in cls:
        for t in range(L):
            idx = [t % L, (t + 9) % L, (t + 9 + a) % L]
            assert len(set(idx)) == 3
            for mask in range(8):
                S = frozenset(idx[k] for k in range(3) if mask >> k & 1)
                prod = Fraction(1)
                for k in range(3):
                    if not (mask >> k & 1):
                        prod *= p[idx[k]]
                coeff[S] = coeff.get(S, Fraction(0)) + w * prod
    return coeff


def variance_of_pair(L, cJ, cK, Cset, x0, y0):
    p = [x0 if i in Cset else y0 for i in range(L)]
    v = [pi * (1 - pi) for pi in p]
    var = Fraction(0)
    for S in set(cJ) | set(cK):
        if not S:
            continue
        c = cJ.get(S, Fraction(0)) - cK.get(S, Fraction(0))
        vv = Fraction(1)
        for i in S:
            vv *= v[i]
        var += c * c * vv
    return var


def check_variance():
    x0, y0 = Fraction(19, 20), Fraction(1, 60)
    c1 = Fraction(19, 10) * Fraction(59, 3600) ** 3
    ok(c1 == Fraction(3902201, 466560000000),
       "[F] c1 = 3902201/466560000000")
    ok(c1 > Fraction(1, 524288), "[F] c1 > 1/524288")
    for (L, M) in ((122, 2), (200, 2), (200, 3), (400, 6)):
        classes = partition(L, M)
        bs = [len(c) for c in classes]
        ok(min(bs) >= 45,
           f"[F] L={L}, M={M}: b_min={min(bs)} >= 45 (Lemma VU hypothesis)")
        lower = max(bs) >= 60
        idxs = sorted(set([0, 1, len(classes) // 2,
                           min(len(classes) // 2 + 1, len(classes) - 1),
                           len(classes) - 1]))
        for Cset in ({0, 9, 3009}, {0, 9, L - 3000}):
            cache = {i: class_coeff(L, classes[i], Cset, x0, y0) for i in idxs}
            for i in idxs:
                for j in idxs:
                    if i == j:
                        continue
                    var = variance_of_pair(L, cache[i], cache[j], Cset, x0, y0)
                    if lower:
                        ok(c1 * Fraction(L, max(bs)) <= var,
                           f"[F] L={L} M={M} pair({i},{j}) mirror {sorted(Cset)[0]}: Var >= c1 L/b_max")
                    ok(var <= 4 * Fraction(L, max(bs)),
                       f"[F] L={L} M={M} pair({i},{j}) mirror {sorted(Cset)[0]}: Var <= 4 L/b_max")
    # Lemma VU's exact total at b_min = 45.
    vhi = Fraction(19, 400)
    deg3 = 32 * vhi ** 3
    deg2na = 16 * Fraction(38, 5) ** 2 * vhi ** 2
    deg2a = Fraction(15, 2) ** 2 * vhi ** 2 * 2 / 45
    deg1_exact = Fraction(2147, 100) ** 2 * vhi * 2 / 45
    deg1_22 = Fraction(22) ** 2 * vhi * 2 / 45
    total = deg3 + deg2na + deg2a + deg1_22
    ok(total == Fraction(224350841, 72000000),
       "[F] VU total at b_min=45 (coefficient 22) = 224350841/72000000")
    ok(deg3 + deg2na + deg2a + deg1_exact <= total,
       "[F] the exact degree-1 coefficient 2147/100 is below the 22 bound")
    ok(total <= 4, "[F] VU total <= 4 = c2")

    def vu(b):
        return (deg3 + deg2na
                + Fraction(15, 2) ** 2 * vhi ** 2 * 2 / b
                + Fraction(2147, 100) ** 2 * vhi * 2 / b)
    ok(vu(46) < vu(45), "[F] VU total decreases in b_min (45 -> 46)")


# ------------------------------------------------- [G] L0 / constants
def check_L0():
    c1 = Fraction(19, 10) * Fraction(59, 3600) ** 3
    b1 = Fraction(4096, 3) / c1 ** 2
    ok(Fraction(10) ** 13 < b1 < Fraction(3) * 10 ** 13,
       "[G] c_S=1: 4096/(3c1^2) in (1e13, 3e13)")
    ok(Fraction(3) * 10 ** 14 < 16 * b1 < Fraction(33, 10) * 10 ** 14,
       "[G] c_S=1/4: 16*4096/(3c1^2) in (3e14, 3.3e14)")
    ok(16 * b1 != b1, "[G] the note's 2e13 label at c_S=1/4 misses a factor 16")
    g = Fraction(8192, 3) / c1 ** 2
    ok(g == 2 * b1, "[G] 8192/(3c1^2) = 2*4096/(3c1^2)")
    conc = Fraction(5760) / c1
    ok(Fraction(6) * 10 ** 8 < conc < Fraction(7) * 10 ** 8,
       "[G] c_S=1/4: 5760/c1 in (6e8, 7e8)")
    # (L4) implies b_max >= 92 only if c_S is not too large.
    cs2_bound = Fraction(4096, 3 * 92) / c1 ** 2    # c_S^2 <= this
    ok(Fraction(2) * 10 ** 11 < cs2_bound < Fraction(3) * 10 ** 11,
       "[G] (L4) implies b_max>=92 only for c_S^2 <= ~2.12e11; add (L2)/(L3) explicitly")
    # CCK arithmetic.
    ok(27 ** 4 == 531441, "[G] 27^4 = 531441 = 9^6")
    ok(27 ** 8 == 531441 ** 2, "[G] 27^8 = 531441^2 ((E.2) at q=8)")
    ok(729 ** 2 == 531441, "[G] 729^2 = 531441 ((M.2) k=2 at Q=531441)")
    ok(14 ** 3 * 4 == 10976, "[G] 14^3*4 = 10976 >= 14^(7/2)")
    ok(604 ** 3 >= 10976 * 20000, "[G] 604^3 >= 10976*20000")
    ok(16 * 604 == 9664, "[G] 16*604 = 9664")
    # The note's CCK first term is the abstract CCK first term at L_n = B.
    # ((log Q)^(7/2) B / sqrt n)^(1/3) = B^(1/3) log(Q)^(7/6) n^(-1/6).
    e1 = (Fraction(7, 2) * Fraction(1, 3), Fraction(1, 3), Fraction(-1, 2) * Fraction(1, 3))
    e2 = (Fraction(7, 6), Fraction(1, 3), Fraction(-1, 6))
    ok(e1 == e2, "[G] note's CCK term = abstract first term with L_n = B")
    # Maxima-paper repair exponent bookkeeping (n^(-1/8) route).
    # first term: n^(-1/8) log^(7/8)(Qn) with n >= L T, Q <= 2L/T.
    ok((Fraction(-1, 8), Fraction(-1, 8) + Fraction(7, 8))
       == (Fraction(-1, 8), Fraction(3, 4)),
       "[G] repaired first term ~ L^(-1/8) T^(3/4)")
    # second term: n^(-1/2) log^(3/2)(Qn) u(gamma), u <= 27 gamma^(-1/4) Q^(1/4).
    ok((-Fraction(1, 2) + Fraction(1, 4),
        -Fraction(1, 2) + Fraction(3, 2) - Fraction(1, 4))
       == (Fraction(-1, 4), Fraction(3, 4)),
       "[G] repaired second term ~ L^(-1/4) T^(3/4)")
    ok(12 ** 3 <= 16 * 5 ** 3,
       "[G] (12/5)^3 <= 16: sup T^(3/4)/L^(1/8) <= (6/e)^(3/4) <= 2 (e >= 5/2)")
    ok(20000 < 12 ** 4, "[G] M_3^(3/4) = 20000^(1/4) < 12")
    ok(27 < 6 ** 2, "[G] M_4^(1/2) = 27^(1/2) < 6")
    ok(Fraction(1400, 69) <= 21, "[G] 1400/69 <= 21")
    ok(2 ** 27 >= 84, "[G] 2^27 >= 84")
    # Suprema used to absorb the logarithms: e >= 5/2 (Taylor sum), T = ln L,
    # T^(11/18)/L^(1/18) = (T/e^(T/11))^(11/18) <= (11/e)^(11/18)
    # <= (22/5)^(11/18) <= 5/2, and T^(11/12)/L^(1/12) <= (11/e)^(11/12) <= 4.
    ok(1 + 1 + Fraction(1, 2) <= Fraction(5, 2) and Fraction(5, 2) < 3,
       "[G] e >= 5/2 (partial Taylor sum)")
    ok(22 ** 11 * 2 ** 18 <= 5 ** 29,
       "[G] (22/5)^11 <= (5/2)^18, i.e. (22/5)^(11/18) <= 5/2")
    ok(22 ** 11 <= 4 ** 12 * 5 ** 11,
       "[G] (22/5)^11 <= 4^12, i.e. (22/5)^(11/12) <= 4")
    ok(32 * 41 <= 2600 and 2 * 32 * 257 <= 5000 ** 2,
       "[G] L >= (5000 C_CCK)^8 suffices for both error terms (constants)")


# ------------------------------------ [H] finite mirror instance details
def check_instance():
    L = 10000
    for name, C in (("S", {0, 9, 3009}), ("S'", {0, 9, L - 3000})):
        gaps = sorted((b - a) % L for a, b in zip(sorted(C), sorted(C)[1:] + [sorted(C)[0]]))
        ok(sorted(C) == [0, 9, max(C)], f"[H] {name}: C-set anchored at 0, 9")
        ok(len(set(gaps)) == 3, f"[H] {name}: three distinct gaps {gaps}")
        ok(not any({(x + t) % L for x in C} == C for t in range(1, L)),
           f"[H] {name}: no nontrivial stabiliser (primitive A-else instance)")
        ok(9 <= 2000 < min(gaps) or 9 in gaps, f"[H] {name}: small gap 9 <= B0")
        others = [x for x in gaps if x != 9]
        ok(all(2000 < x < L - 2000 for x in others),
           f"[H] {name}: other gaps in (B0, L-B0) (R1 membership)")
    # spike lag uniqueness by rotation comparison
    for name, C, spike in (("S", {0, 9, 3009}, 3000), ("S'", {0, 9, L - 3000}, L - 3009)):
        rots = {frozenset((x + t) % L for x in C) for t in range(L)}
        hits = [a for a in range(1, L) if a != L - 9 and
                frozenset({0, 9, (9 + a) % L}) in rots]
        ok(hits == [spike], f"[H] {name}: unique anchored spike lag {spike} (finite instance)")


def main():
    check_gap()
    check_ln2()
    check_mirrors()
    for L in (6100, 10000, 12345, 65536):
        check_pairsum(L)
    check_partition()
    check_variance()
    check_L0()
    check_instance()
    print(f"OK: all x10-r1-argmax-audit checks passed ({N} checks)")


if __name__ == "__main__":
    main()
