#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-lagfib-506.md (#506 milestone 2, eps = 1/20).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.  Words are Python ints (arbitrary precision: no fixed
mask width, so the `uint64` overflow that invalidated the `m = 33` census row
of the O3-rotcls packet cannot occur here) or strings for the small instances.

Blocks
  A  the m = 31 full-lag non-rotation: exact data and the fibre exclusion
  B  count-one: an explicit legal marker, condition (b), full marker census
  C  q-orbit classification of the lag-valid rotations (exact finite range)
  E  the r = 0 case: lag d forces z = P (ZERO-LAG regression)
  F  the m = 13 fibre example: q-orbit membership does not give the spectrum
  G  width guard: Python ints are exact beyond 2m = 64

Usage: python3 verify_506_x10_o3_lagfib.py [--m0 N] [--quick]
The default rotation scan is m <= 40 (the O3-rotcls range); --m0 N changes it.
"""

import sys
from itertools import combinations, permutations

CHECKS = 0
BLOCK = "?"


def check(cond, what=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("block %s failed: %s" % (BLOCK, what))


def minperiod(s):
    n = len(s)
    for p in range(1, n + 1):
        if n % p == 0 and all(s[i] == s[i % p] for i in range(n)):
            return p
    return n


def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def n11(W, s):
    n = len(W)
    return sum(1 for i in range(n) if W[i] == "1" and W[(i + s) % n] == "1")


def spectrum(W, L):
    n = len(W)
    return sorted("".join(W[(i + j) % n] for j in range(L)) for i in range(n))


def pattern_occ(W, offs, labs):
    n = len(W)
    return [i for i in range(n) if all(W[(i + o) % n] == a for o, a in zip(offs, labs))]


def anagrams(P):
    return sorted({''.join(t) for t in permutations(P)})


# ---------------------------------------------------------------- block A/B
def witness():
    m, L, d, u = 31, 26, 2, "10"
    w = (u * (m // d + 1))[:m]
    G, r = m - d, m % d
    P = w[:G]
    v = w[G:m]
    z = "01101010101010101010101010110"
    S = w + v + z
    T = w + w
    return m, L, d, u, w, G, r, P, v, z, S, T


def block_A():
    global BLOCK
    BLOCK = "A"
    m, L, d, u, w, G, r, P, v, z, S, T = witness()
    check(5 * m < 6 * L, "5m < 6L")
    check(G >= L, "G >= L")
    check(len(z) == G and len(S) == 2 * m and len(T) == 2 * m, "lengths")
    check(sorted(z) == sorted(P), "z is a multiset permutation of P")
    check(minperiod(w) == m, "w primitive")
    check(minperiod(S) == 2 * m, "S primitive, minimal period 62")
    check(spectrum(S, L) == spectrum(T, L), "spectrum(S) = spectrum(T)")
    check(spectrum(T, L) == sorted(spectrum(w, L) * 2), "spectrum(T) = 2 spectrum(w)")
    rotsT = {T[i:] + T[:i] for i in range(2 * m)}
    check(S not in rotsT, "S is not a rotation of T = w^2")
    fails = [(s, n11(S, s) - n11(T, s)) for s in range(1, m) if n11(S, s) != n11(T, s)]
    check(all(s >= L for s, _ in fails), "every lag 1 <= s < L vanishes")
    check(fails and fails[0] == (26, 1), "first failing lag is s = 26 with D = 1")
    diff = [t for t in range(G) if z[t] != P[t]]
    check(diff == [0, 1, 27, 28], "z differs from P exactly at t = 0,1,27,28")
    check([ord(z[t]) - ord(P[t]) for t in diff] == [-1, 1, 1, -1],
          "difference -1,+1,+1,-1 (double swap at both ends)")
    check(len(occ_str(w, P)) == 2, "the word w[:G] occurs twice in circular w")
    check(G > 3, "w[:G] has G = 29 offsets, so it is not a legal marker (r <= 3)")


def occ_str(W, pat):
    n = len(W)
    pl = len(pat)
    return [i for i in range(n) if all(W[(i + j) % n] == pat[j] for j in range(pl))]


def cond_b(W, S, D, labs):
    """Condition (b) for one marker: count_S(Q_{x,a}) == 2 count_g(Q_{x,a})."""
    for x in range(len(W)):
        for a in "01":
            if x in D and labs[D.index(x)] != a:
                cg = cS = 0
            else:
                pairs = sorted(set(zip(list(D) + [x], list(labs) + [a])))
                Qo = [o for o, _ in pairs]
                Ql = [l for _, l in pairs]
                cg = len(pattern_occ(W, Qo, Ql))
                cS = len(pattern_occ(S, Qo, Ql))
            if cS != 2 * cg:
                return False, (x, a, cg, cS)
    return True, None


def block_B():
    global BLOCK
    BLOCK = "B"
    m, L, d, u, w, G, r, P, v, z, S, T = witness()
    span_cap = (19 * L) // 20
    check(span_cap == 24, "span cap floor(19L/20) = 24")
    # an explicit legal marker satisfying (a) and (b)
    offs, labs = (0, 6, 8), ("0", "0", "1")
    check(len(offs) <= 3 and max(offs) <= span_cap, "marker offsets legal")
    check(len(pattern_occ(w, offs, labs)) == 1, "count_g(M) = 1 for the marker M")
    check(len(pattern_occ(S, offs, labs)) == 2, "count_S(M) = 2")
    ok, bad = cond_b(w, S, offs, labs)
    check(ok, "condition (b) holds for M")
    # (a) alone is not enough: the marker 11 has count_S = 2 but violates (b)
    check(len(pattern_occ(w, (0, 1), ("1", "1"))) == 1, "count_g(11) = 1")
    check(len(pattern_occ(S, (0, 1), ("1", "1"))) == 2, "count_S(11) = 2")
    ok11, bad11 = cond_b(w, S, (0, 1), ("1", "1"))
    check(not ok11 and bad11 == (26, "0", 1, 1), "11 fails (b) at x=26, a=0: 1 != 2*1")
    # full census of legal markers (r <= 3, span <= span_cap, count_g = 1)
    markers = set()
    for size in (1, 2, 3):
        for extra in combinations(range(1, span_cap + 1), size - 1):
            D = (0,) + extra
            for p in range(m):
                markers.add((D, tuple(w[(p + o) % m] for o in D)))
    legal = [key for key in markers if len(pattern_occ(w, key[0], key[1])) == 1]
    check(len(legal) == 180, "exactly 180 legal markers (count-1 in g)")
    check(sorted({len(pattern_occ(S, D, l)) for D, l in legal}) == [2],
          "every legal marker has count_S = 2 (so (a) holds)")
    full = [key for key in legal if cond_b(w, S, key[0], key[1])[0]]
    check(len(full) == 74, "74 legal markers satisfy (a)+(b): count-one does not exclude")


# ---------------------------------------------------------------- block C/D
def block_C(m0):
    global BLOCK
    BLOCK = "C"
    instances = 0
    valid_total = 0
    for m in range(2, m0 + 1):
        for L in range(5 * m // 6 + 1, m + 1):
            h = m - L
            for d in range(1, h + 1):
                G = m - d
                seen_u = set()
                for ux in range(2 ** d):
                    u = "".join("1" if (ux >> i) & 1 else "0" for i in range(d))
                    cu = canon(u)
                    if cu in seen_u:
                        continue
                    seen_u.add(cu)
                    q = minperiod(u)
                    w = (u * (m // d + 1))[:m]
                    P = w[:G]
                    v = w[G:m]
                    T = w + w
                    W = int(w[::-1], 2)
                    V = int(v[::-1], 2)
                    Pm = int(P[::-1], 2)
                    Tm = int(T[::-1], 2)
                    two_m = 2 * m
                    mask2 = (1 << two_m) - 1
                    sw = spectrum(w, L)

                    def rot(X, s):
                        return ((X >> s) | (X << (two_m - s))) & mask2

                    def n11m(X, s):
                        return (X & rot(X, s)).bit_count()

                    valid = []
                    for k in range(G):
                        z = (Pm >> k) | ((Pm & ((1 << k) - 1)) << (G - k))
                        S = W | (V << m) | (z << (m + d))
                        ok = all(n11m(S, s) == n11m(Tm, s) for s in range(1, L))
                        if ok:
                            valid.append(k)
                            check(k % q == 0 or (G - k) % q == 0,
                                  "lag-valid k outside q-orbit (m=%d L=%d d=%d u=%s k=%d)" % (m, L, d, u, k))
                            check(min(k, G - k) % q == 0,
                                  "lag-valid k with q not dividing min(k,G-k)")
                            Sstr = w + v + P[k:] + P[:k]
                            check(spectrum(Sstr, L) == sorted(sw * 2),
                                  "lag-valid rotation with non-proportional spectrum")
                    offs = sorted({min(k, G - k) for k in valid})
                    check(offs == list(range(0, (offs[-1] if offs else -q) + 1, q)),
                          "balanced-interval form")
                    instances += 1
                    valid_total += len(valid)
    # a single lag does not force the q-orbit: D_{L-1} = 0 at a non-q-orbit k
    m, L, d, u = 25, 21, 4, "1000"
    q = minperiod(u)
    w = (u * (m // d + 1))[:m]
    G = m - d
    P = w[:G]
    v = w[G:m]
    T = w + w
    k = 2
    S = w + v + P[k:] + P[:k]
    check(n11(S, L - 1) == n11(T, L - 1), "m=25: D_{L-1} = 0")
    check(k % q != 0 and (G - k) % q != 0, "m=25: k is not in the q-orbit")
    check(any(n11(S, s) != n11(T, s) for s in range(1, L)), "m=25: not lag-valid")
    check(instances > 0, "scan non-empty")
    return instances, valid_total


# ---------------------------------------------------------------- block E
def block_E(m0):
    global BLOCK
    BLOCK = "E"
    checked = 0
    for m in range(2, m0 + 1):
        for L in range(5 * m // 6 + 1, m + 1):
            h = m - L
            for d in range(1, h + 1):
                if m % d != 0:
                    continue  # ZERO-LAG needs r = 0
                G = m - d
                seen_u = set()
                for ux in range(2 ** d):
                    u = "".join("1" if (ux >> i) & 1 else "0" for i in range(d))
                    cu = canon(u)
                    if cu in seen_u:
                        continue
                    seen_u.add(cu)
                    w = (u * (m // d + 1))[:m]
                    P = w[:G]
                    v = w[G:m]
                    T = w + w
                    for z in anagrams(P):
                        S = w + v + z
                        if n11(S, d) == n11(T, d):
                            check(z == P, "ZERO-LAG: lag d forces z = P")
                            checked += 1
    check(checked > 0, "ZERO-LAG regression non-empty")


# ---------------------------------------------------------------- block F
def block_F():
    global BLOCK
    BLOCK = "F"
    m, L, d, u = 13, 11, 2, "01"
    w = (u * (m // d + 1))[:m]
    G = m - d
    P = w[:G]
    v = w[G:m]
    T = w + w
    check(G == L, "the example has G = L = 11")

    def specS(z):
        return spectrum(w + v + z, L)

    mates = [P[i:] + P[:i] for i in range(G)]
    check(len(set(mates)) == G and minperiod(P) == G, "P is primitive, eleven rotations")
    check(all(sorted(spectrum(z, L)) == sorted(spectrum(P, L)) for z in mates),
          "the eleven rotations of P share P's circular spectrum (as gap words)")
    bad = [z for z in mates if specS(z) != sorted(spectrum(w, L) * 2)]
    check(len(bad) == 10, "ten of the eleven have a bad spectrum")
    check([z for z in mates if z not in bad] == [P], "the only good one is P")
    valid = [k for k in range(G)
             if all(n11(w + v + (P[k:] + P[:k]), s) == n11(T, s) for s in range(1, L))]
    check(valid == [0], "the only lag-valid rotation is k = 0")


# ---------------------------------------------------------------- block G
def block_G():
    global BLOCK
    BLOCK = "G"
    for n in (64, 65, 66, 100, 130):
        mask = (1 << n) - 1
        X = mask
        for s in range(n):
            check(((X >> s) | (X << (n - s))) & mask == X, "full mask rotates to itself")
        Y = sum(1 << i for i in range(0, n, 2))
        for s in (0, 1, 63, 64, 65):
            if s < n:
                rot = ((Y >> s) | (Y << (n - s))) & mask
                check(rot == sum(1 << ((i - s) % n) for i in range(0, n, 2)),
                      "exact rotation at n=%d s=%d (no uint64 truncation)" % (n, s))


def main(argv):
    m0 = 40
    if "--quick" in argv:
        m0 = 22
    if "--m0" in argv:
        m0 = int(argv[argv.index("--m0") + 1])
    counts = {}
    for name, fn in (("A", block_A), ("B", block_B), ("F", block_F), ("G", block_G)):
        before = CHECKS
        fn()
        counts[name] = CHECKS - before
    before = CHECKS
    inst, valid = block_C(m0)
    counts["C"] = CHECKS - before
    before = CHECKS
    block_E(min(m0, 12))
    counts["E"] = CHECKS - before
    print("blocks: " + " ".join("%s:%d" % kv for kv in counts.items()))
    print("rotation scan m <= %d: %d instances, %d lag-valid rotations" % (m0, inst, valid))
    print("%d checks" % CHECKS)
    print("OK")


if __name__ == "__main__":
    main(sys.argv[1:])
