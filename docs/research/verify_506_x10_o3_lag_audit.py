#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o3-lag-506.md.

Written from scratch for the audit (session 50, 2026-12-15); it does not
import, copy or run the packet's verifier verify_506_x10_o3_lag.py.
Standard library and fractions.Fraction only; no randomness; no floating
point in any decision.

Blocks (packet item in brackets):
  A  channel algebra: M is the two-sided inverse of K, exact e2/cross
     values, power bounds used by the marker variance [all];
  B  Lemma B-L-EXACT: exhaustive binary L = 3..6 over all S, g and every
     count-1 pattern P of g with r <= 3, plus an explicit tolerance-1/L
     witness where the conclusion fails; Lemma B-L-LEN: the exact
     threshold condition at the explicit L0(c) [item 1];
  C  Theorem B-L-GATE: the exact cap equivalence at n = G L^3 u, the
     integer cap at the boundary G = 1/1024, the regime inequalities, and
     the refutation at G = 1/1024 itself; Corollary B-L-CQ: the lower
     bound and its growth; the standard-error constant of Sec. 3.3 [item 2];
  D  imported constants: ANCHOR 4L(u+2) <= 6*10^8 N* (via X5(4)),
     R12 c_R1 = 3*10^12 (via T_R1 <= 28000 L(u+ln L)), k-mer
     c_10 = 1.4*10^12, MARK** c_q = 1.05*10^15 and the G = 10^8
     coefficients, c_B = 1/52500 [item 3];
  E  LAG-TILE and LAG-FIBRE instances, and the exhaustive binary
     no-counterexample search for the all-words lag lemma at L = 3..7
     (stated range) plus an extended range at L <= 5 [item 5].

Universal statements are the analytic proofs in the notes; every finite
computation here is evidence for the displayed range only.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

CHECKS = 0


def ok(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


# --------------------------------------------------------------------------
# exact word tools (binary alphabet 0/1 for the exhaustive blocks)
# --------------------------------------------------------------------------
def words(length, q=2):
    for code in range(q ** length):
        yield tuple((code // (q ** i)) % q for i in range(length))


def rots(w):
    h = len(w)
    return {w[i:] + w[:i] for i in range(h)}


def canonical(w):
    return min(rots(w))


def necklaces(length):
    return [w for w in words(length) if w == canonical(w)]


def count_at(w, offsets, letters):
    h = len(w)
    return sum(1 for p in range(h)
               if all(w[(p + d) % h] == a for d, a in zip(offsets, letters)))


def lag_pairs(w, s):
    h = len(w)
    out = Counter()
    for p in range(h):
        out[(w[p], w[(p + s) % h])] += 1
    return out


def primitive(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return False
    return True


def windows(w, L):
    h = len(w)
    return Counter(tuple(w[(p + j) % h] for j in range(L)) for p in range(h))


# --------------------------------------------------------------------------
# Block A: channel algebra
# --------------------------------------------------------------------------
def block_A():
    sig = range(4)
    K = {(s, y): (Fraction(19, 20) if s == y else Fraction(1, 60))
         for s in sig for y in sig}
    M = {(a, y): (Fraction(59, 56) if a == y else Fraction(-1, 56))
         for a in sig for y in sig}
    for a in sig:
        for b in sig:
            left = sum(K[(a, y)] * M[(y, b)] for y in sig)
            right = sum(M[(a, y)] * K[(y, b)] for y in sig)
            ok(left == (1 if a == b else 0), "K M = I")
            ok(right == (1 if a == b else 0), "M K = I")
    for a in sig:
        for s in sig:
            e2 = sum(K[(s, y)] * M[(a, y)] ** 2 for y in sig)
            ok(e2 == (Fraction(3307, 3136) if s == a else Fraction(59, 3136)),
               "e2")
            for b in sig:
                if b == a:
                    continue
                cr = sum(K[(s, y)] * M[(a, y)] * M[(b, y)] for y in sig)
                ok(cr == (Fraction(-57, 3136) if s in (a, b)
                          else Fraction(-1, 3136)), "cross")
    big = Fraction(59, 56)
    ok(big ** 3 < Fraction(6, 5), "(59/56)^3 < 6/5")
    ok(big ** 4 < Fraction(5, 4), "(59/56)^4 < 5/4")
    ok(big ** 18 < 4, "(59/56)^18 < 4")
    ok(Fraction(59, 3136) ** 3 < Fraction(1, 150000), "v0 < 1/150000")


# --------------------------------------------------------------------------
# Block B: item 1 (B-L-EXACT, B-L-LEN)
# --------------------------------------------------------------------------
def block_B():
    # B-L-EXACT, exhaustive binary L = 3..6 (same range as the packet).
    for L in range(3, 7):
        ws = list(words(L))
        for g in ws:
            pats = []
            for r in (1, 2, 3):
                for offs in combinations(range(L), r):
                    if offs[0] != 0:
                        continue
                    for lets in product((0, 1), repeat=r):
                        if count_at(g, offs, lets) == 1:
                            pats.append((offs, lets))
            for S in ws:
                for offs, lets in pats:
                    hyp = abs(Fraction(count_at(S, offs, lets), L)
                              - Fraction(1, L)) <= Fraction(1, 16 * L)
                    if not hyp:
                        continue
                    for x in range(L):
                        for a in (0, 1):
                            dd = dict(zip(offs, lets))
                            if x in dd and dd[x] != a:
                                cs = cg = 0
                            else:
                                dd[x] = a
                                oo = tuple(sorted(dd))
                                pp = tuple(dd[o] for o in oo)
                                cs = count_at(S, oo, pp)
                                cg = count_at(g, oo, pp)
                            if abs(Fraction(cs, L) - Fraction(cg, L)) > Fraction(1, 16 * L):
                                hyp = False
                                break
                        if not hyp:
                            break
                    if hyp:
                        ok(S in rots(g), "B-L-EXACT")
    # Sharpness at tolerance 1/L: find the first binary witness.
    witness = None
    for L in range(2, 6):
        ws = list(words(L))
        for S in ws:
            for g in ws:
                if S in rots(g):
                    continue
                for r in (1, 2, 3):
                    for offs in combinations(range(L), r):
                        if offs[0] != 0:
                            continue
                        for lets in product((0, 1), repeat=r):
                            if count_at(g, offs, lets) != 1:
                                continue
                            if abs(Fraction(count_at(S, offs, lets), L)
                                   - Fraction(1, L)) > Fraction(1, L):
                                continue
                            good = True
                            for x in range(L):
                                for a in (0, 1):
                                    dd = dict(zip(offs, lets))
                                    if x in dd and dd[x] != a:
                                        cs = cg = 0
                                    else:
                                        dd[x] = a
                                        oo = tuple(sorted(dd))
                                        pp = tuple(dd[o] for o in oo)
                                        cs = count_at(S, oo, pp)
                                        cg = count_at(g, oo, pp)
                                    if abs(Fraction(cs, L) - Fraction(cg, L)) > Fraction(1, L):
                                        good = False
                                        break
                                if not good:
                                    break
                            if good and witness is None:
                                witness = (L, S, g, offs, lets)
        if witness is not None:
            break
    ok(witness is not None, "tolerance-1/L witness exists")
    L, S, g, offs, lets = witness
    ok(S not in rots(g), "witness is not a rotation")
    ok(abs(Fraction(count_at(S, offs, lets), L) - Fraction(1, L)) <= Fraction(1, L),
       "witness (a) at 1/L")
    for x in range(L):
        for a in (0, 1):
            dd = dict(zip(offs, lets))
            if x in dd and dd[x] != a:
                cs = cg = 0
            else:
                dd[x] = a
                oo = tuple(sorted(dd))
                pp = tuple(dd[o] for o in oo)
                cs = count_at(S, oo, pp)
                cg = count_at(g, oo, pp)
            ok(abs(Fraction(cs, L) - Fraction(cg, L)) <= Fraction(1, L),
               "witness (b) at 1/L")

    # B-L-LEN: the exact threshold at the explicit L0(c).
    def condition(L, C):
        d = Fraction(L) ** 2 - C
        return d > 0 and 9 * d * d > 4 * C * C * L

    def ceil_sqrt(v):
        s = isqrt(v)
        return s if s * s == v else s + 1

    def least_n(C):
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

    for c in (1, 10, 10 ** 6, 10 ** 12):
        C = 787500000 * c
        L0 = max(400, 2 * ceil_sqrt(C), least_n(C) + 1)
        ok(L0 >= 400, "L0 >= 400")
        ok(L0 * L0 >= 4 * C, "L0 >= 2 sqrt C")
        ok(9 * L0 ** 3 >= 64 * C * C, "L0^(3/2) >= 8C/3")
        ok(condition(L0, Fraction(C)), "threshold holds at L0")


# --------------------------------------------------------------------------
# Block C: item 2 (B-L-GATE boundary, B-L-CQ, variance remark constant)
# --------------------------------------------------------------------------
def block_C():
    # The cap equivalence at n = G L^3 u: Bcap^4 <= G L^4/64 and
    # Bcap <= L/16 iff G/64 <= 1/65536.
    for G in (Fraction(1, 4096), Fraction(1, 2048), Fraction(1, 1024),
              Fraction(3, 2048), Fraction(1, 512)):
        ok(((G / 64) <= Fraction(1, 65536)) == (G <= Fraction(1, 1024)),
           "cap equivalence")
    # Exact integer cap at the boundary and just above it (fourth root by
    # integer square roots; n is integral for these displayed values).
    L, u = 10 ** 10, 10 ** 5
    for G, expect in ((Fraction(1, 1024), "eq"), (Fraction(1025, 1024 * 1024), "gt")):
        n = G * L ** 3 * u
        ok(n.denominator == 1, "displayed n integral")
        room = (int(n) * L) // (64 * u)
        b = isqrt(isqrt(room))
        while 64 * (b + 1) ** 4 * u <= n * L:
            b += 1
        while 64 * b ** 4 * u > n * L:
            b -= 1
        ok(64 * (b + 1) ** 4 * u > n * L, "Bcap maximal")
        if expect == "eq":
            ok(b == L // 16, "Bcap = L/16 at G = 1/1024")
        else:
            ok(b > L // 16, "Bcap > L/16 just above 1/1024")
    # K = ceil(G L) <= L/1024 whenever L(1/1024 - G) >= 1.
    for G in (Fraction(1, 2048), Fraction(1, 1536), Fraction(999, 1024 * 1000)):
        for L in (10 ** 10, 10 ** 12, (10 ** 10) // 3 * 3):
            if L * (Fraction(1, 1024) - G) < 1:
                continue
            K = -((-G * L) // 1)  # ceil
            ok(K >= 1 and K <= Fraction(L, 1024), "K <= L/1024")
            ok(L >= 1024 * K, "L >= 1024 K")
    # At G = 1/1024 the refutation still runs: L a multiple of 1024,
    # K = L/1024, L >= 1024 K with equality, and n1 >= C0 * 15000 L (u+lnL)
    # (using ln L <= 2 sqrt L <= 2(isqrt L + 1)).
    for L in (10 ** 10, 10 ** 14):
        L = L // 1024 * 1024
        u = isqrt(L)
        if u * u < L:
            u += 1
        K = L // 1024
        ok(L == 1024 * K, "boundary equality L = 1024 K")
        n1 = K * L ** 2 * u
        for C0 in (1, 10 ** 12):
            ok(n1 >= C0 * 15000 * L * (u + 2 * isqrt(L) + 2),
               "boundary n1 >= C0 N* upper")
    # B-L-CQ: the lower bound with a certified ln upper bound.
    def cq_bound(L, u):
        ln_up = Fraction(2 * (isqrt(L) + 1))
        return Fraction(L * L) / (1024 * 15000 * (1 + ln_up / (3)))

    prev = None
    for L in (400, 10 ** 6, 10 ** 9, 10 ** 13, 10 ** 15, 10 ** 18):
        u = max(3, isqrt(L))
        val = cq_bound(L, u)
        if prev is not None:
            ok(val > prev, "c_q bound grows")
        prev = val
    ok(cq_bound(10 ** 13, isqrt(10 ** 13)) > 10 ** 12, "bound exceeds 10^12")
    # The standard-error threshold of Sec. 3.3 is 441*1024*10^8 (= 4.5*10^13),
    # not 4.5*10^5: n >= 441*1024 L and n >= c*10^-8 L(u+lnL).
    ok(441 * 1024 == 451584, "441*1024")
    ok(451584 * 10 ** 8 > 45 * 10 ** 12, "correct c threshold 4.5*10^13")
    ok(451584 < 45 * 10 ** 6, "the printed 4.5*10^5 is too small")


# --------------------------------------------------------------------------
# Block D: item 3 (imported constants)
# --------------------------------------------------------------------------
def block_D():
    # ANCHOR: N_q = 4L(u+2) <= 6*10^8 N*, N* >= 10^-8 L(u+lnL), ln L >= 1/2
    # for L >= 2 (e^{1/2} < 2 since e < 4).
    for u in (3, 4, 10):
        ok(4 * (u + 2) <= 6 * (u + Fraction(1, 2)),
           "anchor: 4(u+2) <= 6(u+lnL), lnL >= 1/2")
    # R12: T_R1 <= 28000 L(u+lnL) and N* >= 10^-8 L(u+lnL) give 2.8*10^12.
    ok(Fraction(28000, 1) * 10 ** 8 == Fraction(28, 10) * 10 ** 12, "R12 constant")
    ok(Fraction(28, 10) * 10 ** 12 <= 3 * 10 ** 12, "c_R1 = 3*10^12 covers")
    # k-mer decoder: n = 14000 L (t + ln L) => c_10 = 1.4*10^12.
    ok(14000 * 10 ** 8 == Fraction(14, 10) * 10 ** 12, "k-mer constant")
    # MARK**: c_q = 2*C1/c_B, G = 10^8 coefficients.
    C1, cB = 10 ** 10, Fraction(1, 52500)
    ok(2 * C1 / cB == Fraction(105, 100) * 10 ** 15, "c_q = 1.05*10^15")
    ok(64 * 23 ** 4 <= 10 ** 8, "64*23^4 <= G")
    ok(4363 ** 2 <= 10 ** 8, "4363^2 <= G")
    ok(Fraction(10 ** 12) / 52500 <= 10 ** 8, "C0 c_B <= G")
    ok(10 ** 8 <= C1, "G <= C1")
    # The X5 constants used in the B = L sandwich.
    ok(15000 * 52500 == 787500000, "15000 c_B^-1 = 7.875*10^8")


# --------------------------------------------------------------------------
# Block E: item 5 (LAG-TILE, LAG-FIBRE, exhaustive search)
# --------------------------------------------------------------------------
def block_E():
    # LAG-FIBRE on the primitive-only pair: spectrum(S) = 2 spectrum(g).
    for L in (400, 401):
        gh = (0, 1) + (0,) * (L - 1)          # A C A^{L-1}
        g = gh                               # length L+1
        S = gh + gh[1:] + (0,)                # A C A^{L-1} C A^L, length 2L+2
        ok(len(S) == 2 * len(g), "h = 2m")
        ok(primitive(g) and primitive(S), "both primitive")
        ok(windows(S, L) == Counter({k: 2 * v for k, v in windows(g, L).items()}),
           "spectrum(S) = 2 spectrum(g)")
        g2 = g + g
        ok(not primitive(g2), "g^2 not primitive")
        ok(windows(S, L) == windows(g2, L), "g^2 is an all-words rival")
        # lag-0 proportionality: multiset(S) = 2 multiset(g)
        ok(Counter(S) == Counter({k: 2 * v for k, v in Counter(g).items()}),
           "lag-0 proportionality")
    # LAG-TILE instance: g = A A A C, P = A C, S = g^2, every gap = m.
    g = (0, 0, 0, 1)
    m = len(g)
    S = g + g
    offs, lets = (0, 1), (0, 1)
    ok(count_at(g, offs, lets) == 1, "tile pattern count 1")
    starts = [p for p in range(len(S))
              if all(S[(p + d) % len(S)] == a for d, a in zip(offs, lets))]
    gaps = [(starts[(i + 1) % len(starts)] - starts[i]) % len(S)
            for i in range(len(starts))]
    ok(starts and all(x == m for x in gaps), "all gaps = m")
    ok(not primitive(S), "tiled S is a repetition")

    # Exhaustive binary search, stated range L = 3..7, h <= 2L+4.
    ok(search(3, 8, lambda L: 2 * L + 4) == 0, "no counterexample L <= 7")
    # Extended range as extra finite evidence: L = 3..5, h <= 3L.
    ok(search(3, 6, lambda L: 3 * L, quiet=True) == 0,
       "no counterexample in the extended range L <= 5")


def search(Lmin, Lmax, hcap, quiet=False):
    """Exhaustive binary no-counterexample search for the all-words lag lemma.

    For L in [Lmin, Lmax), m in [L, 6L/5), h = c m (c >= 2) with h <= hcap(L),
    S a primitive circular binary word with singleton all-words L-fibre,
    g circular binary of length m, P a count-1 pattern of g (r <= 3,
    span <= floor(19L/20)), check (a), (b) exactly and lag proportionality
    for every s < L. Returns the number of counterexamples found.
    """
    found = 0
    for L in range(Lmin, Lmax):
        spanmax = (19 * L) // 20
        for m in range(L, (6 * L - 1) // 5 + 1):
            gs = necklaces(m)
            pats = {}
            for g in gs:
                ps = []
                for r in (1, 2, 3):
                    for offs in combinations(range(spanmax + 1), r):
                        if offs[0] != 0:
                            continue
                        for lets in product((0, 1), repeat=r):
                            if count_at(g, offs, lets) == 1:
                                ps.append((offs, lets))
                pats[g] = ps
            h = 2 * m
            while h <= hcap(L):
                c = h // m
                classes = {}
                for w in necklaces(h):
                    classes.setdefault(tuple(sorted(windows(w, L).items())),
                                       []).append(w)
                singles = [v[0] for v in classes.values()
                           if len(v) == 1 and primitive(v[0])]
                byletters = {}
                for S in singles:
                    byletters.setdefault(tuple(sorted(Counter(S).items())),
                                         []).append(S)
                for g in gs:
                    key = tuple(sorted((a, c * q) for a, q in Counter(g).items()))
                    cand = byletters.get(key, [])
                    if not cand:
                        continue
                    for offs, lets in pats[g]:
                        for S in cand:
                            if count_at(S, offs, lets) != c:
                                continue
                            good = True
                            for x in range(m):
                                dd = dict(zip(offs, lets))
                                for a in (0, 1):
                                    if x in dd and dd[x] != a:
                                        cs = cg = 0
                                    else:
                                        dd2 = dict(dd)
                                        dd2[x] = a
                                        oo = tuple(sorted(dd2))
                                        pp = tuple(dd2[o] for o in oo)
                                        cs = count_at(S, oo, pp)
                                        cg = count_at(g, oo, pp)
                                    if cs != c * cg:
                                        good = False
                                        break
                                if not good:
                                    break
                            if good:
                                for s in range(L):
                                    cg = lag_pairs(g, s)
                                    cs = lag_pairs(S, s)
                                    if any(cs[k] != c * cg[k]
                                           for k in set(cg) | set(cs)):
                                        good = False
                                        break
                            if good:
                                found += 1
                h += m
        if not quiet:
            print(f"  search L={L} done", flush=True)
    return found


def main():
    for blk in (block_A, block_B, block_C, block_D, block_E):
        blk()
        print(f"{blk.__name__} done ({CHECKS} checks)", flush=True)
    print(f"OK: {CHECKS} checks passed")


if __name__ == "__main__":
    main()
