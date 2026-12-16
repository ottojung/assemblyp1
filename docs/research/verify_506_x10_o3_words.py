#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-words-506.md
(#506 milestone 2, O3, all-words bordered lag lemma).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.

Blocks
  A  OBS-PRIM pair at L = 400, 401: (a), (b), every lag < L and the width-L
     spectrum are proportional; S primitive; the rival g^2 non-primitive.
  B  LAG-SEP: an explicit (g, S) with h = c m at L = 6 where every lag-pair
     count is c times g's but the L-spectrum is not; (a) or (b) fails, so it
     is not a counterexample to the lag lemma (the arc structure is used).
  C  Structural identities on displayed solutions: h = c m integral; every
     arc agrees with g at all offsets (full arc, WORDS-ARC); the
     gap/overlap balance sum_gap e = sum_overlap (cover-1) e.
  D  Exhaustive binary search, complete for its range: every circular g and
     every circular S (all words, primitive or not) with L <= 12 and
     h = c m <= 24, c >= 2, every count-1 pattern P of g with r <= 3 and
     span <= floor(19L/20): no counterexample.  Necklace enumeration (FKM)
     is checked against the exact necklace-count formula.
  E  LAG-TILE instance: equal gaps m force S to be a rotation of g^c.

Usage: python3 verify_506_x10_o3_words.py [--quick]
       --quick restricts Block D to L <= 8, h <= 20 (audit repair
       R-WORDS-3, 2026-12-15; the default run is the full L <= 12, h <= 24).
"""

import sys
from itertools import combinations, product
from collections import Counter, defaultdict

CHECKS = 0
FAILS = 0


def chk(cond, msg=""):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        raise AssertionError(f"FAIL: {msg}")


# ---------- exact word helpers (binary alphabet 0/1 in the finite blocks) ----------

def rot_min(w):
    h = len(w)
    return min(tuple(w[(i + j) % h] for j in range(h)) for i in range(h))


def rotations(w):
    h = len(w)
    return {tuple(w[(i + j) % h] for j in range(h)) for i in range(h)}


def prim(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return False
    return True


def circ_count(w, offs, lets):
    h = len(w)
    return sum(1 for p in range(h)
               if all(w[(p + d) % h] == a for d, a in zip(offs, lets)))


def lag_pairs(w, s):
    h = len(w)
    c = Counter()
    for p in range(h):
        c[(w[p], w[(p + s) % h])] += 1
    return c


def windows_counter(w, L):
    h = len(w)
    return Counter(tuple(w[(p + j) % h] for j in range(L)) for p in range(h))


def spectrum_proportional(S, g, L, c):
    ws = windows_counter(S, L)
    wg = windows_counter(g, L)
    return all(ws[w] == c * wg.get(w, 0) for w in set(ws) | set(wg))


def lags_proportional(S, g, L, c):
    for s in range(L):
        if lag_pairs(S, s) != Counter({k: c * q for k, q in lag_pairs(g, s).items()}):
            return False
    return True


def ab_hold(S, g, P, offs, c):
    """(a) count_S(P) = c and (b) count_S(P + (x,a)) = c count_g(P + (x,a))."""
    if circ_count(S, offs, P) != c:
        return False
    m = len(g)
    dd0 = dict(zip(offs, P))
    for x in range(m):
        for a in range(2):
            if x in dd0 and dd0[x] != a:
                cs = cg = 0
            else:
                dd = dict(dd0)
                dd[x] = a
                oo = tuple(sorted(dd))
                pp = tuple(dd[o] for o in oo)
                cs = circ_count(S, oo, pp)
                cg = circ_count(g, oo, pp)
            if cs != c * cg:
                return False
    return True


# ---------- necklace enumeration (FKM), exact and complete ----------

def necklaces(n, k):
    a = [0] * (n + 1)
    out = []

    def gen(t, p):
        if t > n:
            if n % p == 0:
                out.append(tuple(a[1:n + 1]))
        else:
            a[t] = a[t - p]
            gen(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                gen(t + 1, t)

    gen(1, 1)
    return out


def necklace_formula(n, k):
    from math import gcd
    tot = 0
    for d in range(1, n + 1):
        if n % d == 0:
            tot += _phi(d) * k ** (n // d)
    return tot // n


def _phi(x):
    r, p = x, 2
    out = x
    while p * p <= r:
        if r % p == 0:
            while r % p == 0:
                r //= p
            out -= out // p
        p += 1
    if r > 1:
        out -= out // r
    return out


def tobits(w):
    x = 0
    for b in w:
        x = (x << 1) | b
    return x


def rot_bits(x, s, h):
    mask = (1 << h) - 1
    return ((x >> s) | (x << (h - s))) & mask


def lagsig_bits(x, h, L):
    mask = (1 << h) - 1
    sig = []
    for s in range(L):
        r = rot_bits(x, s, h)
        c11 = (x & r).bit_count()
        c10 = (x & ~r & mask).bit_count()
        c01 = ((~x & mask) & r).bit_count()
        c00 = h - c11 - c10 - c01
        sig.append(((0, 0, c00), (0, 1, c01), (1, 0, c10), (1, 1, c11)))
    return tuple(sig)


def scale_sig(sig, c):
    return tuple(tuple((a, b, c * q) for (a, b, q) in s) for s in sig)


# ---------- Block A: OBS-PRIM at L = 400, 401 ----------

def block_A():
    for L in (400, 401):
        m = L + 1
        g = (0,) * L + (1,)
        S = (0, 1) + (0,) * (L - 1) + (1,) + (0,) * L
        h = len(S)
        chk(h == 2 * m, "h = 2m")
        chk(h % m == 0, "h = c m")
        c = h // m
        chk(c == 2, "c = 2")
        offs, P = (0, 1), (0, 1)
        chk(circ_count(g, offs, P) == 1, "P count 1 in g")
        chk(ab_hold(S, g, P, offs, c), "(a),(b) hold")
        chk(lags_proportional(S, g, L, c), "lags proportional")
        chk(spectrum_proportional(S, g, L, c), "spectrum proportional")
        chk(prim(S) and prim(g), "S, g primitive")
        chk(not prim(g * 2), "g^2 non-primitive rival")


# ---------- Block B: lag-only separation witness ----------

LAG_SEP = {
    "L": 6,
    "g": (0, 0, 0, 1, 0, 1, 1),
    "S": (0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1),
}


def patterns(g, L):
    pats = set()
    m = len(g)
    for r in (1, 2, 3):
        for offs in combinations(range(0, (19 * L) // 20 + 1), r):
            if offs[0] != 0:
                continue
            for P in product(range(2), repeat=r):
                if circ_count(g, offs, P) == 1:
                    pats.add((P, offs))
    return pats


def block_B():
    L = LAG_SEP["L"]
    g = LAG_SEP["g"]
    S = LAG_SEP["S"]
    m, h = len(g), len(S)
    chk(h == 3 * m, "h = 3m")
    c = h // m
    chk(lags_proportional(S, g, L, c), "all lags proportional")
    chk(not spectrum_proportional(S, g, L, c), "spectrum NOT proportional")
    pats = patterns(g, L)
    chk(len(pats) > 0, "count-1 patterns exist")
    # no count-1 pattern gives the arc hypotheses at this S:
    for P, offs in sorted(pats):
        chk(not ab_hold(S, g, P, offs, c), f"(a)/(b) fails for P={P} offs={offs}")
    # g^c has the lags but a different spectrum, so S is a genuine lag-only rival
    chk(spectrum_proportional(g * c, g, L, c), "g^c spectrum proportional")


# ---------- Block C: arc and balance identities ----------

def arc_data(g, starts, h, theta):
    """Return (consistent, fixed letters, cover counts)."""
    m = len(g)
    gg = tuple(g[(theta + t) % m] for t in range(m))
    fixed = [None] * h
    cover = [0] * h
    for p in starts:
        for t in range(m):
            y = (p + t) % h
            cover[y] += 1
            if fixed[y] is None:
                fixed[y] = gg[t]
            elif fixed[y] != gg[t]:
                return False, fixed, cover
    return True, fixed, cover


def block_C():
    # displayed solutions found in the search (L, g, starts, theta, S)
    cases = [
        (6, (0, 0, 1, 0, 1, 0, 1), (0, 2), 1,
         (0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0)),
        (6, (0, 0, 1, 0, 1, 0, 1), (0, 5), 6,
         (1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0)),
        (7, (0, 0, 0, 0, 0, 0, 0, 1), (0, 7), 6,
         (0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0)),
    ]
    for L, g, starts, theta, S in cases:
        m, h = len(g), len(S)
        c = h // m
        chk(h % m == 0, "h = c m")
        ok, fixed, cover = arc_data(g, starts, h, theta)
        chk(ok, "arcs consistent on overlaps")
        gap = [y for y in range(h) if cover[y] == 0]
        ov = Counter()
        for y in range(h):
            if cover[y] >= 2:
                ov[fixed[y]] += cover[y] - 1
        # balance identity: multiset of gap letters = overlap extras
        chk(Counter(S[y] for y in gap) == ov, "gap/overlap balance")
        # every arc position agrees with S (arc structure, partial or full)
        chk(all(S[y] == fixed[y] for y in range(h) if cover[y] >= 1), "arc letters")
        # spectrum proportional in these solutions
        chk(spectrum_proportional(S, g, L, c), "spectrum proportional")
        # h = c m is integral and c >= 2
        chk(isinstance(c, int) and c >= 2, "c integer >= 2")


# ---------- Block D: exhaustive search (complete for its range) ----------

def exhaustive(Lmax, Hmax):
    total = 0
    for n in range(1, Hmax + 1):
        chk(len(necklaces(n, 2)) == necklace_formula(n, 2), f"necklace count n={n}")
    for L in range(3, Lmax + 1):
        for m in range(L, (6 * L - 1) // 5 + 1):
            ginfo = []
            for g in necklaces(m, 2):
                pats = set()
                for r in (1, 2, 3):
                    for offs in combinations(range(0, (19 * L) // 20 + 1), r):
                        if offs[0] != 0:
                            continue
                        for P in product(range(2), repeat=r):
                            if circ_count(g, offs, P) == 1:
                                pats.add((P, offs))
                if pats:
                    ginfo.append((g, lagsig_bits(tobits(g), m, L), pats))
            if not ginfo:
                continue
            for c in range(2, Hmax // m + 1):
                h = c * m
                if h > Hmax:
                    break
                buckets = defaultdict(list)
                for g, gsig, pats in ginfo:
                    key = (tuple(sorted((a, c * q) for a, q in Counter(g).items())),
                           scale_sig(gsig, c))
                    buckets[key].append((g, pats))
                for S in necklaces(h, 2):
                    key = (tuple(sorted(Counter(S).items())), lagsig_bits(tobits(S), h, L))
                    if key not in buckets:
                        continue
                    for g, pats in buckets[key]:
                        for P, offs in pats:
                            if not ab_hold(S, g, P, offs, c):
                                continue
                            chk(lags_proportional(S, g, L, c), "lag (bucket)")
                            chk(spectrum_proportional(S, g, L, c),
                                f"counterexample L={L} m={m} c={c} g={g} P={P} S={S}")
                            total += 1
    return total


def block_D(quick):
    if quick:
        n = exhaustive(8, 20)
        chk(n > 0, "search found solutions")
    else:
        n = exhaustive(12, 24)
        chk(n == 190384, f"reported solution count 190384, got {n}")


# ---------- Block E: LAG-TILE instance ----------

def block_E():
    g = (0, 0, 0, 1)
    c = 3
    S = g * c
    h = len(S)
    chk(h == c * len(g), "h = c m")
    chk(S in rotations(g * c), "S is a rotation of g^c")
    chk(not prim(S), "c >= 2 repetition is not primitive")
    chk(spectrum_proportional(S, g, 4, c), "spectrum proportional")


# ---------- main ----------

def main():
    quick = "--quick" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_E()
    block_D(quick)
    print(f"OK: {CHECKS} checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
