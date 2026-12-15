#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-lag-506.md (#506 milestone 2, O3 lag packet).

Standard library only; exact integer / Fraction arithmetic; no randomness;
no floating point in any decision.

Checks:
  A channel algebra: K M = I, the exact e2/cross values, power bounds;
  B Lemma B-L-EXACT: exhaustive binary instances L = 3..6 (every S, g and
    every count-1 pattern P of g), plus an explicit tolerance-1/L sharpness
    pair where the integer conclusion fails;
  C Lemma B-L-LEN: the exact rational threshold
    L^2 > 7.875*10^8 c (1 + (2/3) sqrt L) at the explicit L0(c)
    for c in {1, 10, 10^6, 10^12} (tested by squaring, no floating point);
  D Theorem B-L-GATE: the exact boundary Bcap <= L/16 iff G <= 1/1024 at
    n = G L^3 u, the gate bookkeeping K = G L, L >= 1024 K, and
    n1 >= C0 * 15000 L(u + ln L) on displayed values;
  E Corollary B-L-CQ: the lower bound L^2/(1024*15000*(1+ln L/3)) exceeds
    10^12 at L = 10^13 (exact upper bound for ln);
  F LAG-FIBRE / LAG-TILE: the two-C example at L = 400 has spectrum(S) =
    2 spectrum(g), S primitive, g^2 not primitive; a tiling instance;
  G exhaustive binary no-counterexample search for the all-words lag lemma
    at L = 3..7 (finite evidence only).

Universal statements are the analytic proofs in the note.  Blocks B and G
are exhaustive over their displayed finite ranges; they are evidence only.
"""
from fractions import Fraction
from collections import Counter
from itertools import combinations, product
from math import isqrt

CHECKS = 0


def chk(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {msg}")


# ---------- helpers (alphabet: 0 = A, 1 = C for the binary blocks) ----------
def windows_counter(w, L):
    h = len(w)
    return Counter(tuple(w[(p + j) % h] for j in range(L)) for p in range(h))


def prim(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return False
    return True


def rot_min(w):
    h = len(w)
    return min(tuple(w[(i + j) % h] for j in range(h)) for i in range(h))


def rotations(w):
    h = len(w)
    return {tuple(w[(i + j) % h] for j in range(h)) for i in range(h)}


def circ_count(w, offs, lets):
    h = len(w)
    return sum(1 for p in range(h) if all(w[(p + d) % h] == a for d, a in zip(offs, lets)))


def lag_pairs(w, s):
    h = len(w)
    c = Counter()
    for p in range(h):
        c[(w[p], w[(p + s) % h])] += 1
    return c


def all_words(h, k):
    for t in range(k ** h):
        yield tuple((t // (k ** i)) % k for i in range(h))


# ---------- Block A: channel algebra ----------
def block_A():
    sig = [0, 1, 2, 3]
    K = {(a, b): Fraction(19, 20) if a == b else Fraction(1, 60) for a in sig for b in sig}
    M = {(a, b): Fraction(59, 56) if a == b else Fraction(-1, 56) for a in sig for b in sig}
    for a in sig:
        for b in sig:
            chk(sum(K[(a, y)] * M[(y, b)] for y in sig) == (1 if a == b else 0), "K M = I")
    for a in sig:
        for s in sig:
            e2 = sum(K[(s, y)] * M[(a, y)] ** 2 for y in sig)
            chk(e2 == (Fraction(3307, 3136) if s == a else Fraction(59, 3136)), "e2 value")
            for b in sig:
                if b == a:
                    continue
                cr = sum(K[(s, y)] * M[(a, y)] * M[(b, y)] for y in sig)
                chk(cr == (Fraction(-57, 3136) if s in (a, b) else Fraction(-1, 3136)), "cross value")
    m = Fraction(59, 56)
    chk(m ** 3 < Fraction(6, 5), "M^3 < 6/5")
    chk(m ** 4 < Fraction(5, 4), "M^4 < 5/4")
    chk(m ** 18 < 4, "M^18 < 4")
    chk(Fraction(3307, 3136) ** 4 > 1, "e2^4 > 1")
    chk(Fraction(59, 3136) ** 4 > 0, "positive background")


# ---------- Block B: Lemma B-L-EXACT ----------
def block_B():
    sharp = None
    for L in range(3, 7):
        words = list(all_words(L, 2))
        for S in words:
            for g in words:
                for r in (1, 2, 3):
                    for offs in combinations(range(L), r):
                        if offs[0] != 0:
                            continue
                        for P in product(range(2), repeat=r):
                            if circ_count(g, offs, P) != 1:
                                continue
                            diffs = {}
                            for x in range(L):
                                for a in range(2):
                                    dd = dict(zip(offs, P))
                                    if x in dd and dd[x] != a:
                                        cs = cg = 0
                                    else:
                                        dd[x] = a
                                        oo = tuple(sorted(dd))
                                        pp = tuple(dd[o] for o in oo)
                                        cs = circ_count(S, oo, pp)
                                        cg = circ_count(g, oo, pp)
                                    diffs[(x, a)] = abs(Fraction(cs, L) - Fraction(cg, L))
                            hyp = (abs(Fraction(circ_count(S, offs, P), L) - Fraction(1, L))
                                   <= Fraction(1, 16 * L)
                                   and all(d <= Fraction(1, 16 * L) for d in diffs.values()))
                            if hyp:
                                chk(S in rotations(g), "B-L-EXACT conclusion")
                            if (sharp is None and S not in rotations(g)
                                    and abs(Fraction(circ_count(S, offs, P), L) - Fraction(1, L)) <= Fraction(1, L)
                                    and all(d <= Fraction(1, L) for d in diffs.values())):
                                sharp = (L, S, g, offs, P)
    # sharpness at tolerance 1/L: the integer conclusion fails
    chk(sharp is not None, "sharpness witness exists")
    L, S, g, offs, P = sharp
    chk(abs(Fraction(circ_count(S, offs, P), L) - Fraction(1, L)) <= Fraction(1, L), "sharpness (a0)")
    for x in range(L):
        for a in range(2):
            dd = dict(zip(offs, P))
            if x in dd and dd[x] != a:
                cs = cg = 0
            else:
                dd[x] = a
                oo = tuple(sorted(dd))
                pp = tuple(dd[o] for o in oo)
                cs = circ_count(S, oo, pp)
                cg = circ_count(g, oo, pp)
            chk(abs(Fraction(cs, L) - Fraction(cg, L)) <= Fraction(1, L), "sharpness (b0)")
    chk(S not in rotations(g), "sharpness non-rotation")


# ---------- Block C: Lemma B-L-LEN ----------
def len_condition(L, C):
    """Exact test of L^2 > C (1 + (2/3) sqrt L), by squaring."""
    d = Fraction(L * L) - C
    if d <= 0:
        return False
    return 9 * d * d > 4 * C * C * L


def ceil_sqrt(C):
    s = isqrt(C)
    return s if s * s == C else s + 1


def n0(C):
    # least n with 9 n^3 >= 64 C^2
    lo, hi = 0, 1
    while 9 * hi ** 3 < 64 * C * C:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if 9 * mid ** 3 >= 64 * C * C:
            hi = mid
        else:
            lo = mid + 1
    return lo


def l0(c):
    C = Fraction(787500000) * c
    Ci = C.numerator // C.denominator
    return max(400, 2 * ceil_sqrt(Ci), n0(Ci) + 1)


def block_C():
    for c in (1, 10, 10 ** 6, 10 ** 12):
        L = l0(c)
        C = Fraction(787500000) * c
        chk(len_condition(L, C), "L0 satisfies the true condition")
        chk(L >= 2 * ceil_sqrt(C.numerator // C.denominator), "L0 >= 2 sqrt C")
        Ci = C.numerator // C.denominator
        chk(9 * L ** 3 >= 64 * Ci * Ci, "L0^(3/2) >= 8C/3")
        chk(L >= 400, "L0 >= 400")


# ---------- Block D: Theorem B-L-GATE ----------
def block_D():
    for G in (Fraction(1, 2048), Fraction(1, 1024), Fraction(3, 2048)):
        # Bcap^4 <= G L^4/64  and  Bcap <= L/16  iff  G <= 1/1024
        chk(((G / 64) <= Fraction(1, 65536)) == (G <= Fraction(1, 1024)), "gate boundary")
    for L in (10 ** 4, 10 ** 10):
        for G in (Fraction(1, 1024),):
            # nL/(64u) at n = G L^3 u
            chk(Fraction(G * L ** 3) * L / 64 == G * Fraction(L ** 4, 64), "Bcap fourth power")
            chk(L >= 1024 * G * L, "L >= 1024 K")
    for L in (10 ** 14, 10 ** 16):
        u = isqrt(L) + 1
        for C0 in (1, 10 ** 12):
            G = Fraction(1, 1024)
            # n1 = G L^3 u >= C0 * 15000 L (u + ln L), using ln L <= L - 1
            chk(G * L ** 3 * u >= C0 * 15000 * L * (u + (L - 1)), "n1 >= C0 N* upper")


# ---------- Block E: Corollary B-L-CQ ----------
def block_E():
    for L in (10 ** 12, 10 ** 13):
        # ln L <= 2(isqrt L + 1)
        upper = Fraction(L * L) / (1024 * 15000 * (1 + Fraction(2, 3) * (isqrt(L) + 1)))
        if L == 10 ** 13:
            chk(upper > 10 ** 12, "c_q lower bound exceeds 10^12")
        else:
            chk(upper < 10 ** 12, "c_q lower bound still below at 10^12")


# ---------- Block F: LAG-FIBRE / LAG-TILE ----------
def block_F():
    for L in (400, 401):
        gh = tuple([0, 1] + [0] * (L - 1))      # A C A^{L-1}
        g = gh                                  # one C, length L+1
        S = gh + gh[1:] + (0,)                   # A C A^{L-1} C A^L
        chk(len(S) == 2 * len(g), "h = 2m")
        chk(prim(g), "g primitive")
        chk(prim(S), "S primitive")
        scaled = Counter({k: 2 * v for k, v in windows_counter(g, L).items()})
        chk(windows_counter(S, L) == scaled, "spectrum(S) = 2 spectrum(g)")
        g2 = g + g
        chk(not prim(g2), "g^2 not primitive")
        chk(windows_counter(S, L) == windows_counter(g2, L), "g^2 is an all-words rival")
    # LAG-TILE instance: g = A A A C, P = A C, S = g^2, all gaps = m
    g = (0, 0, 0, 1)
    m = len(g)
    S = g + g
    offs, P = (0, 1), (0, 1)                     # AC occurs once (positions 2,3)
    chk(circ_count(g, offs, P) == 1, "tile P count 1")
    starts = [p for p in range(len(S)) if all(S[(p + d) % len(S)] == a for d, a in zip(offs, P))]
    gaps = [(starts[(i + 1) % len(starts)] - starts[i]) % len(S) for i in range(len(starts))]
    chk(starts and all(x == m for x in gaps), "all gaps = m")
    chk(not prim(S), "tiled S is a repetition")


# ---------- Block G: exhaustive all-words lag search (finite evidence) ----------
def block_G():
    for L in range(3, 8):
        for m in range(L, (6 * L - 1) // 5 + 1):
            for h in range(2 * m, 2 * L + 5, m):
                classes = {}
                for T in all_words(h, 2):
                    if T > rot_min(T):
                        continue
                    key = tuple(sorted(windows_counter(T, L).items()))
                    classes.setdefault(key, []).append(T)
                singles = [v[0] for v in classes.values() if len(v) == 1 and prim(v[0])]
                by_letters = {}
                for S in singles:
                    key = tuple(sorted(Counter(S).items()))
                    by_letters.setdefault(key, []).append(S)
                for g in all_words(m, 2):
                    if g > rot_min(g):
                        continue
                    pats = set()
                    for r in (1, 2, 3):
                        for offs in combinations(range(0, (19 * L) // 20 + 1), r):
                            if offs[0] != 0:
                                continue
                            for P in product(range(2), repeat=r):
                                if circ_count(g, offs, P) == 1:
                                    pats.add((P, offs))
                    for P, offs in pats:
                        c = h // m
                        key = tuple(sorted((a, c * q) for a, q in Counter(g).items()))
                        for S in by_letters.get(key, []):
                            if circ_count(S, offs, P) != c:
                                continue
                            good = True
                            for x in range(m):
                                for a in range(2):
                                    dd = dict(zip(offs, P))
                                    if x in dd and dd[x] != a:
                                        cs = cg = 0
                                    else:
                                        dd[x] = a
                                        oo = tuple(sorted(dd))
                                        pp = tuple(dd[o] for o in oo)
                                        cs = circ_count(S, oo, pp)
                                        cg = circ_count(g, oo, pp)
                                    if cs != c * cg:
                                        good = False
                                        break
                                if not good:
                                    break
                            if not good:
                                continue
                            for s in range(L):
                                cg = lag_pairs(g, s)
                                cs = lag_pairs(S, s)
                                if any(cs[k] != c * cg[k] for k in set(cg) | set(cs)):
                                    good = False
                                    break
                            if good:
                                # a counterexample would contradict the finite evidence claim
                                chk(False, "all-words lag counterexample found in searched range")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"OK: {CHECKS} checks passed")


if __name__ == "__main__":
    main()
