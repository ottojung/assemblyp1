#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o3-lagfib-506.md
(#506 milestone 2, exactly eps = 1/20, open leaf O3, case c = 2).

Written from scratch for the audit: no code is shared with the packet
verifier verify_506_x10_o3_lagfib.py.  Words are tuples of 0/1 integers
(for proofs and spectra) or Python ints with bit t = letter at position t
(for the lag scan, the mirror of the packet's reversed-word convention);
periods use a KMP failure function, spectra use Counter of window tuples,
and the marker census enumerates every labelled pattern (offset set and
all label assignments), not only the patterns read off one position.
Standard library only, exact integer arithmetic, no randomness.

Blocks
  A  the m = 31 full-lag non-rotation; FIBRE-EXCL premises (primitivity,
     doubled spectrum, distinct non-primitive rival)
  B  the marker census: legal markers, count-one, condition (b)
  C  q-orbit scan of every G >= L instance with m <= 40 (own code)
  D  the single-lag counterexample (m = 25, L = 21, d = 4, u = 1000)
  E  the m = 13 fibre example (ten bad rotations, one lag-valid)
  F  ZERO-LAG regression (r = 0: lag d forces z = P)
  G  width guard: exact rotations beyond 2m = 64 and the uint64 failure
  H  DICHOTOMY: a good spectrum gives the non-primitive rival w^2
  I  census cross-check against the committed Go logs

Usage: python3 verify_506_x10_o3_lagfib_audit.py [--scan-max M] [--census-max M]
The default rotation scan is m <= 40 (the packet range); --scan-max changes it.
The census cross-check runs m <= 22 (about two seconds) by default; --census-max
26 reaches the deepest range reproduced independently here (about a minute).
"""

import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0
BLOCK = "?"


def check(cond, what=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("block %s failed: %s" % (BLOCK, what))


# ------------------------------------------------------------------ words
def minperiod(t):
    """Minimal period by the KMP failure function (different from the packet)."""
    n = len(t)
    fail = [0] * n
    for i in range(1, n):
        j = fail[i - 1]
        while j and t[i] != t[j]:
            j = fail[j - 1]
        if t[i] == t[j]:
            j += 1
        fail[i] = j
    p = n - fail[n - 1]
    return p if n % p == 0 else n


def canon(t):
    return min(t[i:] + t[:i] for i in range(len(t)))


def rotations(t):
    return {t[i:] + t[:i] for i in range(len(t))}


def to_int(W):
    X = 0
    for i, b in enumerate(W):
        X |= b << i
    return X


def rot_left(X, s, n):
    s %= n
    if s == 0:
        return X
    return ((X << s) | (X >> (n - s))) & ((1 << n) - 1)


def n11_int(X, s, n):
    """Circular 11-pair count of a bit mask, bit t = position t."""
    return (X & rot_left(X, s, n)).bit_count()


def n11(W, s):
    n = len(W)
    return sum(W[i] & W[(i + s) % n] for i in range(n))


def spectrum(W, L):
    n = len(W)
    return Counter(tuple(W[(i + j) % n] for j in range(L)) for i in range(n))


def doubled(counter):
    return Counter({key: 2 * c for key, c in counter.items()})


def count_pattern(W, offs, labs):
    n = len(W)
    return sum(
        1 for i in range(n) if all(W[(i + o) % n] == a for o, a in zip(offs, labs))
    )


def periodic_word(u, m):
    d = len(u)
    return tuple(u[t % d] for t in range(m))


# ------------------------------------------------------------- block A
def block_A():
    """The witness, the FIBRE-EXCL premises and the count-one remark."""
    global BLOCK
    BLOCK = "A"
    m, L, d, u = 31, 26, 2, (1, 0)
    w = periodic_word(u, m)
    G, r = m - d, m % d
    P, v = w[:G], w[G:]
    z = tuple(int(c) for c in "01101010101010101010101010110")
    S, T = w + v + z, w + w

    check(5 * m < 6 * L and G >= L, "regime 5m < 6L, G >= L")
    check(len(z) == G and len(S) == len(T) == 2 * m, "lengths")
    check(sorted(z) == sorted(P), "z is a multiset permutation of P")
    check(minperiod(w) == m, "w is primitive")
    check(minperiod(S) == 2 * m == 62, "S is primitive with minimal period 62")
    check(minperiod(T) <= m < len(T), "T = w^2 has period m, so is not primitive")

    spec_w = spectrum(w, L)
    check(spectrum(S, L) == spectrum(T, L), "spectrum_L(S) = spectrum_L(T)")
    check(spectrum(T, L) == doubled(spec_w), "spectrum_L(T) = 2 spectrum_L(w)")
    check(spectrum(S, L) == doubled(spec_w), "spectrum_L(S) = 2 spectrum_L(w)")

    # every rotation of T is non-primitive (same minimal period), S is primitive
    rots = rotations(T)
    check(len(rots) == m, "T has m = 31 distinct rotations")
    check(all(minperiod(R) < len(R) for R in rots), "no rotation of T is primitive")
    check(S not in rots, "S is not a rotation of T = w^2")
    check(S not in {r2 for R in rots for r2 in rotations(R)},
          "S is not a rotation of any rotation of T")

    fails = [(s, n11(S, s) - n11(T, s)) for s in range(1, m) if n11(S, s) != n11(T, s)]
    check(all(s >= L for s, _ in fails), "every lag 1 <= s < L vanishes")
    check(fails[:1] == [(26, 1)], "first failing lag s = 26 with D = 1")
    check([dv for _, dv in fails[:5]] == [1, -2, 3, -4, 5],
          "D = 1, -2, 3, -4, 5 at s = 26..30")

    diff = [t for t in range(G) if z[t] != P[t]]
    check(diff == [0, 1, 27, 28], "z differs from P exactly at t = 0, 1, 27, 28")
    check([z[t] - P[t] for t in diff] == [-1, 1, 1, -1],
          "difference -1, +1, +1, -1 (double swap at both ends)")
    check(count_pattern(w, tuple(range(G)), P) == 2,
          "the word w[:G] occurs twice in circular w")
    check(G > 3, "w[:G] has 29 offsets, so it is not a legal marker (r <= 3)")

    # the fibre conclusion, stated as a check over the rival
    check(spectrum(T, L) == spectrum(S, L) and T not in rotations(S),
          "T is a rival of S: same L-spectrum, not a rotation")


# ------------------------------------------------------------- block B
def block_B():
    """The marker census with a complete labelled-pattern enumeration."""
    global BLOCK
    BLOCK = "B"
    m, L, d, u = 31, 26, 2, (1, 0)
    w = periodic_word(u, m)
    G = m - d
    P, v = w[:G], w[G:]
    z = tuple(int(c) for c in "01101010101010101010101010110")
    S = w + v + z
    span_cap = (19 * L) // 20
    check(span_cap == 24, "span cap floor(19L/20) = 24")

    # every labelled pattern with r <= 3 offsets, 0 in the offsets, span
    # <= span_cap and ALL label assignments (the packet reads labels off w)
    patterns = []
    for size in (1, 2, 3):
        for extra in combinations(range(1, span_cap + 1), size - 1):
            offs = (0,) + extra
            for labs in product((0, 1), repeat=size):
                patterns.append((offs, labs))
    check(len(patterns) == 2306, "2306 labelled patterns enumerated")
    legal = [key for key in patterns if count_pattern(w, key[0], key[1]) == 1]
    check(len(legal) == 180, "exactly 180 legal markers (count-1 in g)")

    occ_S = {count_pattern(S, offs, labs) for offs, labs in legal}
    check(occ_S == {2}, "every legal marker has count_S = 2 (condition (a))")

    def cond_b(offs, labs):
        for x in range(m):
            for a in (0, 1):
                if x in offs and labs[offs.index(x)] != a:
                    cg = cS = 0
                else:
                    pairs = sorted(set(list(zip(offs, labs)) + [(x, a)]))
                    Qo = tuple(o for o, _ in pairs)
                    Ql = tuple(l for _, l in pairs)
                    cg, cS = count_pattern(w, Qo, Ql), count_pattern(S, Qo, Ql)
                if cS != 2 * cg:
                    return False, (x, a, cg, cS)
        return True, None

    full = [key for key in legal if cond_b(*key)[0]]
    check(len(full) == 74, "74 legal markers satisfy (a) and (b)")
    check(((0, 6, 8), (0, 0, 1)) in full, "the marker (0,6,8)/(0,0,1) is one of them")

    ok11, bad11 = cond_b((0, 1), (1, 1))
    check(count_pattern(w, (0, 1), (1, 1)) == 1, "count_g(11) = 1")
    check(count_pattern(S, (0, 1), (1, 1)) == 2, "count_S(11) = 2")
    check(not ok11 and bad11 == (26, 0, 1, 1),
          "11 violates (b) at x = 26, a = 0: count_S = 1 != 2 = 2 count_g")

    # a marker with r <= 3 and span <= cap must exist for the count-one
    # reading of the printed w[:G] argument to be legitimate; it is not
    check(G == 29 and G > 3, "w[:G] has 29 offsets, not a marker")


# ------------------------------------------------------------- block C
def scan_qorbit(M, quick=False):
    """Every G >= L instance with m <= M, u one per rotation class."""
    instances = 0
    valid_total = 0
    for m in range(2, M + 1):
        for L in range(5 * m // 6 + 1, m + 1):
            h = m - L
            for d in range(1, h + 1):
                G = m - d
                n = 2 * m
                seen = set()
                for ux in range(1 << d):
                    u = tuple((ux >> i) & 1 for i in range(d))
                    cu = canon(u)
                    if cu in seen:
                        continue
                    seen.add(cu)
                    q = minperiod(u)
                    w = periodic_word(u, m)
                    P, v = w[:G], w[G:]
                    T = w + w
                    Ti = to_int(T)
                    target = [0] * L
                    for s in range(1, L):
                        target[s] = n11_int(Ti, s, n)
                    sw = spectrum(w, L)
                    valid = []
                    for k in range(G):
                        z = P[k:] + P[:k]
                        Si = to_int(w + v + z)
                        if all(n11_int(Si, s, n) == target[s] for s in range(1, L)):
                            valid.append(k)
                    for k in valid:
                        check(k % q == 0 or (G - k) % q == 0,
                              "lag-valid k outside the q-orbit "
                              "(m=%d L=%d d=%d u=%s k=%d)" % (m, L, d, u, k))
                        check(min(k, G - k) % q == 0,
                              "lag-valid k with q not dividing min(k,G-k)")
                        z = P[k:] + P[:k]
                        check(spectrum(w + v + z, L) == doubled(sw),
                              "lag-valid rotation with non-proportional spectrum")
                    offs = sorted({min(k, G - k) for k in valid})
                    check(offs == list(range(0, (offs[-1] if offs else -q) + 1, q)),
                          "valid offsets are {0, q, ..., t q}")
                    instances += 1
                    valid_total += len(valid)
                    if quick and instances >= 40:
                        return instances, valid_total
    return instances, valid_total


def block_C(M):
    global BLOCK
    BLOCK = "C"
    instances, valid_total = scan_qorbit(M)
    if M >= 40:
        check(instances == 1024, "1024 G >= L instances with m <= 40")
        check(valid_total == 18689, "18689 lag-valid rotations with m <= 40")
    else:
        check(instances > 0 and valid_total > 0, "sub-scan non-empty")
    # two named extremes of the balanced interval
    for (m, L, d, u, t) in ((13, 11, 2, (0, 1), 0), (26, 24, 2, (1, 0), 6)):
        w = periodic_word(u, m)
        G = m - d
        P, v = w[:G], w[G:]
        T = w + w
        valid = [k for k in range(G)
                 if all(n11(w + v + P[k:] + P[:k], s) == n11(T, s)
                        for s in range(1, L))]
        offs = sorted({min(k, G - k) for k in valid})
        check(len(offs) - 1 == t, "m=%d L=%d has t=%d" % (m, L, t))


# ------------------------------------------------------------- block D
def block_D():
    global BLOCK
    BLOCK = "D"
    m, L, d, u, k = 25, 21, 4, (1, 0, 0, 0), 2
    q = minperiod(u)
    w = periodic_word(u, m)
    G = m - d
    P, v = w[:G], w[G:]
    T = w + w
    S = w + v + P[k:] + P[:k]
    check(n11(S, L - 1) == n11(T, L - 1), "D_{L-1} = 0")
    check(n11(S, 1) - n11(T, 1) == -1, "D_1 = -1")
    check(k % q != 0 and (G - k) % q != 0, "k is outside the q-orbit")
    check(any(n11(S, s) != n11(T, s) for s in range(1, L)), "not lag-valid")


# ------------------------------------------------------------- block E
def block_E():
    global BLOCK
    BLOCK = "E"
    m, L, d, u = 13, 11, 2, (0, 1)
    w = periodic_word(u, m)
    G = m - d
    P, v = w[:G], w[G:]
    T = w + w
    check(G == L, "G = L = 11")
    mates = [P[i:] + P[:i] for i in range(G)]
    check(len(set(mates)) == G and minperiod(P) == G,
          "P is primitive, eleven distinct rotations")
    check(all(spectrum(z, L) == spectrum(P, L) for z in mates),
          "the eleven rotations of P share P's circular spectrum")
    sw = doubled(spectrum(w, L))
    bad = [z for z in mates if spectrum(w + v + z, L) != sw]
    check(len(bad) == 10, "ten of the eleven have a bad S-spectrum")
    check([z for z in mates if z not in bad] == [P], "the only good one is P")
    valid = [k for k in range(G)
             if all(n11(w + v + P[k:] + P[:k], s) == n11(T, s)
                    for s in range(1, L))]
    check(valid == [0], "the only lag-valid rotation is k = 0")
    check(all(k % 2 == 0 or (G - k) % 2 == 0 for k in range(G)),
          "every rotation is in the q-orbit (q = 2) by the disjunction")


# ------------------------------------------------------------- block F
def block_F(M):
    global BLOCK
    BLOCK = "F"
    checked = 0
    nonempty = False
    for m in range(2, M + 1):
        for L in range(5 * m // 6 + 1, m + 1):
            h = m - L
            for d in range(1, h + 1):
                if m % d:
                    continue  # ZERO-LAG needs r = 0
                G = m - d
                for ux in range(1 << d):
                    u = tuple((ux >> i) & 1 for i in range(d))
                    if canon(u) != u:
                        continue
                    w = periodic_word(u, m)
                    P, v = w[:G], w[G:]
                    T = w + w
                    for z in sorted(anagrams(P)):
                        if n11(w + v + z, d) == n11(T, d):
                            nonempty = True
                            check(z == P, "ZERO-LAG: lag d forces z = P")
                            checked += 1
    check(nonempty and checked > 0, "ZERO-LAG regression non-empty")


def anagrams(P):
    """All distinct permutations of a binary word, as tuples."""
    out = set()
    ones = sum(P)
    for pos in combinations(range(len(P)), ones):
        z = [0] * len(P)
        for t in pos:
            z[t] = 1
        out.add(tuple(z))
    return out


# ------------------------------------------------------------- block G
def block_G():
    global BLOCK
    BLOCK = "G"
    for n in (64, 65, 66, 100, 130):
        mask = (1 << n) - 1
        X = mask
        for s in range(n):
            check(rot_left(X, s, n) == X, "full mask rotates to itself")
        Y = sum(1 << i for i in range(0, n, 2))
        for s in range(0, n, 7):
            check(rot_left(Y, s, n) == sum(1 << ((i + s) % n) for i in range(0, n, 2)),
                  "exact rotation at n=%d s=%d" % (n, s))

    # the m = 33 census row: exact arithmetic vs the Go uint64 truncation
    m, d, u = 33, 5, (1, 1, 1, 1, 1)
    Lmin = 5 * m // 6 + 1
    L = Lmin
    G = m - d
    check(G >= L, "m = 33 row is in the G >= L regime")
    w = periodic_word(u, m)
    P, v = w[:G], w[G:]
    T = w + w
    z = P
    S = w + v + z
    check(all(n11(S, s) == n11(T, s) for s in range(1, L)),
          "exact: z = P has no failing lag")
    check(spectrum(S, L) == doubled(spectrum(w, L)),
          "exact: z = P has a proportional spectrum")

    def rotr64(x, s):
        # the committed searcher's rotr with uint64 words of nominal width n:
        # Go shifts by >= 64 give 0, and (uint64(1) << 66) is 0, so the mask
        # is 2^64 - 1.
        s %= 66
        if s == 0:
            return x
        lo = 0 if s >= 64 else x >> s
        hi = 0 if 66 - s >= 64 else x << (66 - s)
        return (lo | hi) & ((1 << 64) - 1)

    n = 2 * m
    Tw = 0
    for t in range(m):
        Tw |= w[t] << t
    Tw |= Tw << m
    Tw &= (1 << 64) - 1
    pre = 0
    for t in range(m + d):
        pre |= (w[t] if t < m else v[t - m]) << t
    Sw = (pre | (to_int(z) << (m + d))) & ((1 << 64) - 1)
    check(Tw == (1 << 64) - 1 and Sw == (1 << 64) - 1,
          "uint64: both words are the full 64-bit mask after truncation")
    target = [0] * m
    for s in range(1, m):
        target[s] = (Tw & rotr64(Tw, s)).bit_count()
    lagok = all((Sw & rotr64(Sw, s)).bit_count() == target[s] for s in range(1, L))
    check(lagok, "uint64: the truncated lag check still passes for z = P")

    def windows64(X, L, n):
        # windowSpectrum of the Go searcher on int words of length n
        word = [(X >> i) & 1 for i in range(n)]
        return Counter(tuple(word[(i + j) % n] for j in range(L)) for i in range(n))

    specT = windows64(Tw, L, m)
    specT = Counter({key: 2 * c for key, c in specT.items()})
    check(windows64(Sw, L, n) != specT,
          "uint64: the truncated spectrum differs (BADSPEC), so m = 33 is invalid")


# ------------------------------------------------------------- block H
def block_H(M):
    """DICHOTOMY: a good spectrum gives the non-primitive rival w^2.

    For every G >= L instance with m <= M and every lag-valid anagram z:
    spectrum_L(w^2) = 2 spectrum_L(w); if the S-spectrum is proportional and
    S is primitive then w^2 is a distinct rival (same spectrum, not a
    rotation), so S is not in C_506.  A non-primitive S is not in C_506.
    Hence an admissible instance has a bad spectrum.
    """
    global BLOCK
    BLOCK = "H"
    good = 0
    primitive_good = 0
    for m in range(2, M + 1):
        for L in range(5 * m // 6 + 1, m + 1):
            for d in range(1, m - L + 1):
                G = m - d
                for ux in range(1 << d):
                    u = tuple((ux >> i) & 1 for i in range(d))
                    if canon(u) != u:
                        continue
                    w = periodic_word(u, m)
                    P, v = w[:G], w[G:]
                    T = w + w
                    check(spectrum(T, L) == doubled(spectrum(w, L)),
                          "w^2 doubles w's L-spectrum (m >= L)")
                    for z in anagrams(P):
                        S = w + v + z
                        if not all(n11(S, s) == n11(T, s) for s in range(1, L)):
                            continue
                        if spectrum(S, L) != doubled(spectrum(w, L)):
                            continue
                        good += 1
                        if minperiod(S) == 2 * m:
                            primitive_good += 1
                            check(T not in rotations(S),
                                  "primitive S with a good spectrum and w^2 a rotation")
    check(good > 0 and primitive_good > 0,
          "non-vacuous: lag-valid good-spectrum primitive instances exist")


# ------------------------------------------------------------- block I
def census(m):
    """Own census, same counting convention as the committed Go searcher."""
    Lmin = 5 * m // 6 + 1
    mValid = mMulti = mNonrot = mBad = 0
    perL = {}
    for d in range(1, m):
        G = m - d
        if G < Lmin:
            continue
        n = 2 * m
        seen = set()
        for ux in range(1 << d):
            u = tuple((ux >> i) & 1 for i in range(d))
            cu = canon(u)
            if cu in seen:
                continue
            seen.add(cu)
            w = periodic_word(u, m)
            P, v = w[:G], w[G:]
            T = w + w
            Ti = to_int(T)
            target = [0] * m
            for s in range(1, m):
                target[s] = n11_int(Ti, s, n)
            pre = to_int(w + v)
            sols = []
            for z in anagrams(P):
                Si = pre | (to_int(z) << (m + d))
                bad = m
                for s in range(1, m):
                    if n11_int(Si, s, n) != target[s]:
                        bad = s
                        break
                if bad >= Lmin:
                    sols.append((z, bad))
            for L in range(Lmin, m + 1):
                if G < L:
                    continue
                here = [(z, bad) for z, bad in sols if L <= bad]
                if not here:
                    continue
                mValid += len(here)
                perL[L] = perL.get(L, 0) + len(here)
                if len(here) > 1:
                    mMulti += 1
                for z, _ in here:
                    if not any(P[k:] + P[:k] == z for k in range(G)):
                        mNonrot += 1
                    if spectrum(w + v + z, L) != doubled(spectrum(w, L)):
                        mBad += 1
    return mValid, mMulti, mNonrot, mBad, perL


def summary_line(m, data):
    v, mu, nr, b, perL = data
    tail = "".join(" %d:%d" % (k, perL[k]) for k in sorted(perL))
    return "# m=%d valid=%d multi=%d nonrot=%d bad=%d perL%s" % (m, v, mu, nr, b, tail)


def block_I(M):
    global BLOCK
    BLOCK = "I"
    committed = HERE / "verify_506_x10_o3_crot_census_gel_02_30.txt"
    ref = {}
    for line in committed.read_text().splitlines():
        if line.startswith("# m="):
            tag = int(line.split()[1].split("=")[1])
            ref[tag] = line.rstrip()
    check(len(ref) == 29, "committed G >= L log has m = 2..30")
    for m in range(2, M + 1):
        check(summary_line(m, census(m)) == ref[m],
              "own census matches the committed row at m=%d" % m)

    # the m = 31, 32 rows: re-verify every printed witness independently
    rows = (HERE / "verify_506_x10_o3_rotcls_census_ge_l_31_32.txt").read_text().splitlines()
    count = Counter()
    for line in rows:
        parts = line.split()
        if not parts or parts[0] not in ("MULTI", "NONROT", "BADSPEC"):
            continue
        count[parts[0]] += 1
        if parts[0] == "BADSPEC":
            check(False, "a BADSPEC line exists in the committed m = 31, 32 output")
            continue
        m = int(parts[1].split("=")[1])
        L = int(parts[2].split("=")[1])
        d = int(parts[3].split("=")[1])
        ux = int(parts[4].split("=")[1])
        G = int(parts[5].split("=")[1])
        u = tuple((ux >> i) & 1 for i in range(d))
        w = periodic_word(u, m)
        P, v = w[:G], w[G:]
        T = w + w
        zs = []
        pending = None
        for field in parts[6:]:
            if field.startswith("z="):
                # s.z has bit t = letter t and Go prints %b MSB-first, so the
                # printed string is the reversed word with leading zeros
                # dropped: word = reverse(printed) + 0^missing
                digits = field[2:]
                pending = tuple(reversed(tuple(int(c) for c in digits))) + (0,) * (G - len(digits))
                zs.append(pending)
            elif field.startswith("k="):
                k = int(field[2:])
                if k == -1:
                    check(not any(P[j:] + P[:j] == pending for j in range(G)),
                          "printed k=-1 for a non-rotation")
                else:
                    check(pending == P[k:] + P[:k],
                          "printed k is the rotation offset of the preceding z")
        for z in zs:
            check(sorted(z) == sorted(P), "printed z is an anagram of P")
            check(all(n11(w + v + z, s) == n11(T, s) for s in range(1, L)),
                  "printed z is lag-valid at the printed L")
            check(spectrum(w + v + z, L) == doubled(spectrum(w, L)),
                  "printed z has a proportional spectrum")
        if parts[0] == "NONROT":
            check(not any(P[k:] + P[:k] == z for k in range(G) for z in zs),
                  "printed NONROT z is not a rotation of P")
    check(count["NONROT"] == 1, "one printed non-rotation at m = 31")
    check(count["MULTI"] == 11, "eleven printed MULTI lines (8 at m = 31, 3 at m = 32)")
    check(count["BADSPEC"] == 0, "no printed BADSPEC lines")

    # the summary rows quoted by the note
    for m, want in ((31, "valid=73 multi=8 nonrot=1 bad=0"),
                    (32, "valid=60 multi=3 nonrot=0 bad=0")):
        line = next(l for l in rows if l.startswith("# m=%d " % m))
        check(want in line, "committed m = %d row says %s" % (m, want))


# ---------------------------------------------------------------- driver
def main(argv):
    scan_max = 40
    census_max = 22
    if "--scan-max" in argv:
        scan_max = int(argv[argv.index("--scan-max") + 1])
    if "--census-max" in argv:
        census_max = int(argv[argv.index("--census-max") + 1])
    counts = {}
    for name, fn in (("A", block_A), ("B", block_B), ("D", block_D),
                     ("E", block_E), ("G", block_G)):
        before = CHECKS
        fn()
        counts[name] = CHECKS - before
    before = CHECKS
    block_C(scan_max)
    counts["C"] = CHECKS - before
    before = CHECKS
    block_F(min(14, scan_max))
    counts["F"] = CHECKS - before
    before = CHECKS
    block_H(16)
    counts["H"] = CHECKS - before
    before = CHECKS
    block_I(census_max)
    counts["I"] = CHECKS - before
    print("blocks: " + " ".join("%s:%d" % kv for kv in counts.items()))
    print("%d checks" % CHECKS)
    print("OK")


if __name__ == "__main__":
    main(sys.argv[1:])
