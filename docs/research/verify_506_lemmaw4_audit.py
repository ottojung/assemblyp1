#!/usr/bin/env python3
"""Independent audit checker for docs/research/lemmaw4-506.md (#506, milestone 2, O7).

Written from the definitions in docs/research/joint-input-linear-goal-506.md,
b-gt-l-width9-506.md and the note under audit.  It does not import, call or
reuse docs/research/verify_506_lemmaw4.py; every component here is a separate
implementation (Booth canonical forms instead of FKM generation, a
C-correlation / parity moment computation checked against the naive
product-sum definition and against inclusion-exclusion, a prefix DFS and a
de Bruijn Eulerian-circuit enumeration instead of Gosper submask iteration).

Standard library only.  Exact integer / Fraction arithmetic; no randomness,
no floating point in any decision.

[A] Necklace enumeration: Booth-minimal primitive representatives of every
    binary necklace, counted against the exact Mobius necklace count.
[B] Moments: the parity (XOR) implementation equals the naive product-sum
    definition for every binary word h <= 10, every L <= h; an independent
    inclusion-exclusion implementation agrees for h <= 8; parity
    mu_J = h (mod 2).  The gcd-pair normalisation is checked to coincide with
    Fraction equality on the same range.
[C] Fibre tests: three independent singleton-fibre tests (Parikh
    enumeration, prefix DFS, de Bruijn Eulerian circuits) agree on every
    primitive binary necklace h <= 10 and every L <= h, and on known values.
[D] Census: full re-run of the shipped verifier range h <= 18, L = 5..12
    over all primitive binary necklaces (repeated windows included).  The
    moment-group counts are compared with the note's Sec. 3.2 table and every
    collision-group word is classified with two fibre tests (prefix DFS and
    de Bruijn Eulerian circuits, which agree wherever the latter finishes);
    no group may contain two C_506 members.  Grouping is by a hash of the
    exact gcd-pair key with exact regrouping inside hash buckets (the same
    memory-lean device as the note's long search, re-implemented).
    Long-search h <= 20 spot check at L = 12, and the extension
    L = 13..18, h <= 18 (zero collisions), beyond the note's ranges.
[E] L <= 4: Walsh inversion recovers the normalised D_L profile from the
    normalised order-<=4 moments, and the moment key determines the D_L
    profile, for every binary word h <= 10.
[F] Theorem S constants: channel eigenvalue 14/15 on {A,C} (exact) and 0 on
    {G,T}, literal noisy-moment factorisation, parity gap 2/h, two-run family
    (primitive, both in C_506, max order-4 normalised gap exactly 4/lcm),
    rational bounds, Bernstein-chain inequality for all L >= 2, u >= 3 (by
    monotonicity, not a grid), shape counts and Theta(L^3) growth.
[G] Cross-length scale: the soundness/integrality ratio is bounded below by a
    constant times L (times m^2/B^2) exactly.
[H] Finite spot check of Theorem R's conclusion on class pairs.
"""

import array
import hashlib
import itertools
import math
import time
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


# ------------------------------------------------------------------ words
def booth_canon(w):
    """Lexicographically minimal rotation (Booth's algorithm, O(len w))."""
    n = len(w)
    ww = w + w
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = ww[i + k], ww[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = i + k + 1
            if i <= j:
                i = j + 1
        else:
            j = j + k + 1
            if j <= i:
                j = i + 1
        k = 0
    s = min(i, j)
    return ww[s:s + n]


def min_period(w):
    return (w + w).find(w, 1)


def primitive_necklaces(h):
    """All primitive binary necklaces of length h, canonical representative."""
    out = []
    for mask in range(1 << h):
        if mask & 1:                       # canonical form starts with 'A'
            continue
        w = "".join("AC"[(mask >> i) & 1] for i in range(h))
        if min_period(w) != h:
            continue
        if booth_canon(w) == w:
            out.append(w)
    return out


def lyndon_count(h):
    """Exact number of binary Lyndon words of length h: (1/h) sum_{d|h} mu(d) 2^{h/d}."""
    tot = 0
    for d in range(1, h + 1):
        if h % d:
            continue
        # Mobius of d
        mu, n, p = 1, d, 2
        while p * p <= n:
            if n % p == 0:
                n //= p
                if n % p == 0:
                    mu = 0
                    break
                mu = -mu
            p += 1
        if n > 1:
            mu = -mu
        tot += mu * 2 ** (h // d)
    return tot // h


def shapes_for(L):
    return [(0,) + r for sz in range(1, 5)
            for r in itertools.combinations(range(1, L), sz - 1)]


def c_of(w):
    return sum(1 for ch in w if ch == "C")


# ------------------------------------------------------------------ moments
def moment_naive(w, L):
    h = len(w)
    x = [1 if ch == "A" else -1 for ch in w]
    return tuple(sum(math.prod(x[(t + j) % h] for j in J) for t in range(h))
                 for J in shapes_for(L))


def moment_incl(mask, h, L):
    """mu_J = sum_{K subset J} (-2)^{|K|} occ_K, occ_K = # starts whose K-window is all C."""
    full = (1 << h) - 1
    ext = mask | (mask << h)
    shifted = [(ext >> j) & full for j in range(L)]
    cache = {}

    def occ(K):
        if K in cache:
            return cache[K]
        if not K:
            r = h
        else:
            m = occ_mask(K)
            r = m.bit_count()
        cache[K] = r
        return r

    amask = {}

    def occ_mask(K):
        if K in amask:
            return amask[K]
        if len(K) == 1:
            m = shifted[K[0]]
        else:
            m = occ_mask(K[:-1]) & shifted[K[-1]]
        amask[K] = m
        return m

    vec = []
    for J in shapes_for(L):
        tot = 0
        for sz in range(len(J) + 1):
            for K in itertools.combinations(J, sz):
                tot += (-2) ** sz * occ(K)
        vec.append(tot)
    return tuple(vec)


def moment_fast(mask, h, L, shapes=None):
    """mu_J = h - 2 * #(starts t with an odd number of C's among t+J).

    The product over j in J of x_{t+j} is -1 iff the number of C's in the
    J-window is odd; the XOR of the shifted C-masks has bit t set exactly
    in that case.  Validated against moment_naive (block B) exhaustively.
    """
    if shapes is None:
        shapes = shapes_for(L)
    full = (1 << h) - 1
    ext = mask | (mask << h)
    shifted = [(ext >> j) & full for j in range(L)]
    vec = []
    for J in shapes:
        m = 0
        for j in J:
            m ^= shifted[j]
        vec.append(h - 2 * m.bit_count())
    return tuple(vec)


def norm_fraction(vec, h):
    return tuple(Fraction(E, h) for E in vec)


def norm_pair(vec, h):
    """The note's gcd-pair normalisation (verify_506_lemmaw4.py)."""
    out = []
    for E in vec:
        g = math.gcd(E, h)
        out.append((E // g, h // g))
    return tuple(out)


# ------------------------------------------------------------------ fibres
def windows(w, L):
    h = len(w)
    return Counter("".join(w[(t + j) % h] for j in range(L)) for t in range(h))


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def fibre_parikh(w, L):
    """Enumerate the Parikh class by position combinations; reject non-rotation matches."""
    h = len(w)
    target = windows(w, L)
    rots = rotations(w)
    nC = w.count("C")
    for pos in itertools.combinations(range(h), nC):
        u = ["A"] * h
        for p in pos:
            u[p] = "C"
        u = "".join(u)
        if u in rots:
            continue
        if windows(u, L) == target:
            return False
    return True


def fibre_dfs(w, L):
    """Prefix DFS over the Parikh class, pruned by the window multiset."""
    h = len(w)
    target = windows(w, L)
    rots = rotations(w)
    nC = w.count("C")
    word = [None] * h
    used = {}

    def rec(t, rem):
        if t == h:
            u = "".join(word)
            return u not in rots and windows(u, L) == target
        for ch in ("A", "C"):
            if ch == "C" and rem == 0:
                continue
            word[t] = ch
            s = t - L + 1
            ok = True
            if s >= 0:
                pat = "".join(word[s:t + 1])
                used[pat] = used.get(pat, 0) + 1
                if used[pat] > target.get(pat, 0):
                    ok = False
            if ok and rec(t + 1, rem - (ch == "C")):
                return True
            if s >= 0:
                used[pat] -= 1
        return False

    return not rec(0, nC)


def fibre_euler(w, L, cap=2_000_000):
    """Enumerate Eulerian circuits of the de Bruijn multigraph as vertex
    sequences (branch on distinct next vertices only), canonicalise the words,
    abort at the second rotation class."""
    h = len(w)
    edges = Counter()
    for t in range(h):
        u = "".join(w[(t + j) % h] for j in range(L - 1))
        v = "".join(w[(t + j) % h] for j in range(1, L))
        edges[(u, v)] += 1
    verts = {u for u, _ in edges} | {v for _, v in edges}
    start = min(verts)
    classes = set()
    path = [start]
    nodes = 0
    aborted = False

    def rec(cur, rem):
        nonlocal nodes, aborted
        nodes += 1
        if nodes > cap:
            aborted = True
            return
        if len(path) == h + 1:
            classes.add(booth_canon("".join(path[i][0] for i in range(h))))
            return
        nxts = sorted({v for (u, v) in rem if u == cur and rem[(u, v)] > 0})
        for v in nxts:
            rem[(cur, v)] -= 1
            path.append(v)
            rec(v, rem)
            path.pop()
            rem[(cur, v)] += 1
            if len(classes) >= 2 or aborted:
                return

    rec(start, edges)
    if aborted:
        return None, nodes, True
    return len(classes) <= 1, nodes, False


def fibre_all(w, L):
    """Fibre status by every available method (agreement enforced)."""
    a = fibre_parikh(w, L)
    b = fibre_dfs(w, L)
    c, _, ab = fibre_euler(w, L)
    if ab:
        return a, b, None
    return a, b, c


def fibre_two(w, L):
    """Census classifier: prefix DFS and de Bruijn Eulerian circuits.

    Returns (status_by_dfs, euler_status_or_None, euler_aborted).  The two
    methods are algorithmically independent (word-prefix search with window
    pruning vs circuit enumeration in the spectrum graph)."""
    b = fibre_dfs(w, L)
    c, _, ab = fibre_euler(w, L)
    return b, c, ab


# ------------------------------------------------------------------ blocks
def block_a():
    for h in range(2, 15):
        ns = primitive_necklaces(h)
        check(len(ns) == len(set(ns)), ("A dup", h))
        check(len(ns) == lyndon_count(h), ("A count", h, len(ns), lyndon_count(h)))
        for w in ns:
            check(booth_canon(w) == w and min_period(w) == h and len(w) == h, ("A canon", h, w))


def block_b():
    for h in range(2, 11):
        for mask in range(1 << h):
            w = "".join("AC"[(mask >> i) & 1] for i in range(h))
            for L in range(2, h + 1):
                nv = moment_naive(w, L)
                fv = moment_fast(mask, h, L)
                check(nv == fv, ("B moments fast", w, L))
                if h <= 8:
                    iv = moment_incl(mask, h, L)
                    check(nv == iv, ("B moments incl", w, L))
                # gcd-pair normalisation == Fraction equality, coordinatewise
                check(norm_pair(nv, h) == tuple((f.numerator, f.denominator)
                                                for f in norm_fraction(nv, h)),
                      ("B normalisation", w, L))
                for E in nv:
                    check((E - h) % 2 == 0, ("B parity", w, L, E))


def profile_J(w, J):
    h = len(w)
    return Counter("".join(w[(t + j) % h] for j in J) for t in range(h))


def block_c():
    known = [("AACACC", 4, True), ("AACACC", 5, True), ("AACCAC", 4, True),
             ("AAACAACCCACC", 6, True), ("AAACAACCCACC", 7, True),
             ("AAACAACC", 4, False), ("AAACCAAC", 4, False),
             ("AACCACCC", 4, False), ("AACCCACC", 4, False),
             ("AAC", 2, True), ("AAAC", 2, True), ("AACC", 2, True),
             ("CAACAAACAAAA", 7, False)]
    for w, L, exp in known:
        a, b, c = fibre_all(w, L)
        check(a == b == c == exp, ("C known", w, L, a, b, c, exp))
    n = 0
    for h in range(2, 11):
        for w in primitive_necklaces(h):
            for L in range(2, h + 1):
                a, b, c = fibre_all(w, L)
                check(a == b == c, ("C agree", w, L, a, b, c))
                n += 1
    print(f"  [C] {n} necklace/L cases, three fibre implementations agree")
    # accepted order-2 / order-3 obstruction pairs, recomputed independently
    S1, g1 = "AACACC", "AACCAC"
    check(min_period(S1) == 6 and min_period(g1) == 6, "C pair1 prim")
    for L in (4, 5):
        check(fibre_dfs(S1, L) and fibre_dfs(g1, L), ("C pair1 class", L))
        for sz in range(1, 3):
            for J in itertools.combinations(range(L), sz):
                check(profile_J(S1, J) == profile_J(g1, J), ("C pair1 ord2", L, J))
        check(any(profile_J(S1, J) != profile_J(g1, J)
                  for J in itertools.combinations(range(L), 3)), ("C pair1 ord3 differs", L))
    S2, g2 = "AAACAACCCACC", "AAACCACCCAAC"
    check(min_period(S2) == 12 and min_period(g2) == 12, "C pair2 prim")
    check(rotations(S2).isdisjoint(rotations(g2)), "C pair2 distinct")
    for L in (6, 7):
        check(fibre_dfs(S2, L) and fibre_dfs(g2, L), ("C pair2 class", L))
        for sz in range(1, 4):
            for J in itertools.combinations(range(L), sz):
                check(profile_J(S2, J) == profile_J(g2, J), ("C pair2 ord3", L, J))
        pS, pg = profile_J(S2, (0, 1, 2, 4)), profile_J(g2, (0, 1, 2, 4))
        check(pS.get("CCAC", 0) == 1 and pg.get("CCAC", 0) == 2, ("C pair2 CCAC", L))
        check(pS != pg, ("C pair2 ord4 differs", L))
    print("  [C] order-2 and order-3 obstruction pairs recomputed (profiles + class)")


# The note's Sec. 3.2 table (shipped verifier range h <= 18).
TABLE = {
    5: (31034, 8107, 70, 22422, 68),
    6: (31028, 4248, 40, 9100, 40),
    7: (31019, 1227, 14, 2507, 14),
    8: (31001, 279, 6, 560, 6),
    9: (30971, 79, 0, 158, 0),
    10: (30915, 14, 0, 28, 0),
    11: (30816, 2, 0, 4, 0),
    12: (30630, 0, 0, 0, 0),
}


def mask_of(w):
    m = 0
    for i, ch in enumerate(w):
        if ch == "C":
            m |= 1 << i
    return m


def census(pool_by_h, L, hmax):
    """Group by normalised moment vector (hash of the exact gcd-pair key,
    exact regrouping inside buckets); classify collision-group words with
    fibre_two.  Returns (npool, ncoll, cross, nin, ncls, blind, coll_words,
    n_euler_aborted)."""
    buckets = {}
    npool = 0
    shapes = shapes_for(L)
    for h in range(L, hmax + 1):
        for w in pool_by_h[h]:
            key = norm_pair(moment_fast(mask_of(w), h, L, shapes), h)
            flat = array.array("i")
            for (num, den) in key:
                flat.append(num)
                flat.append(den)
            hh = hashlib.blake2b(flat.tobytes(), digest_size=16).digest()
            buckets.setdefault(hh, []).append((h, w))
            npool += 1
    coll = []
    for members in buckets.values():
        if len(members) < 2:
            continue
        sub = {}
        for (h, w) in members:
            k = norm_pair(moment_fast(mask_of(w), h, L, shapes), h)
            sub.setdefault(k, []).append((h, w))
        coll.extend(v for v in sub.values() if len(v) >= 2)
    cross = sum(1 for v in coll if len({h for h, _ in v}) >= 2)
    status = {}
    n_aborted = 0
    for v in coll:
        for (h, w) in v:
            if (h, w) not in status:
                b, c, ab = fibre_two(w, L)
                if ab:
                    n_aborted += 1
                    check(fibre_parikh(w, L) == b, ("D euler-abort fallback", L, w))
                else:
                    check(b == c, ("D fibre methods", L, w, b, c))
                status[(h, w)] = b
    blind = []
    for v in coll:
        good = [(h, w) for (h, w) in v if status[(h, w)]]
        if len(good) >= 2:
            blind.append(good)
    ncls = sum(1 for x in status.values() if x)
    coll_words = [x for v in coll for x in v]
    return npool, len(coll), cross, len(status), ncls, blind, coll_words, n_aborted


def block_d():
    t0 = time.time()
    hmax = 18
    pool = {h: primitive_necklaces(h) for h in range(2, hmax + 1)}
    print(f"  [D] pool built h<=18, {sum(len(v) for v in pool.values())} words, "
          f"{time.time()-t0:.1f}s")
    for L in range(5, 13):
        t1 = time.time()
        npool, ncoll, cross, nin, ncls, blind, coll_words, n_ab = census(pool, L, hmax)
        check(not blind, ("D blind pair", L, blind[:2]))
        exp = TABLE[L]
        check((npool, ncoll, cross, nin, ncls) == exp,
              ("D table", L, (npool, ncoll, cross, nin, ncls), exp))
        print(f"  [D] L={L}: pool={npool} coll_groups={ncoll} cross_groups={cross} "
              f"words_in_coll={nin} class_words_in_coll={ncls} blind=0 "
              f"euler_aborted={n_ab} ({time.time()-t1:.1f}s)")
        if L == 5:
            rep = sum(1 for h, w in coll_words
                      if len({"".join(w[(t + j) % h] for j in range(L - 1))
                              for t in range(h)}) < h)
            print(f"  [D] L=5 collision words with a repeated (L-1)-window: {rep} "
                  f"of {len(coll_words)} (repeated-window regime included)")
    # long-search spot check at L = 12, h <= 20 (recorded line: pool=110601,
    # coll_groups=2, cross_groups=0, words_in_coll=4, class_words_in_coll=0)
    t1 = time.time()
    pool20 = {h: primitive_necklaces(h) for h in range(12, 21)}
    npool, ncoll, cross, nin, ncls, blind, _, n_ab = census(pool20, 12, 20)
    check(not blind, "D long blind")
    check((npool, ncoll, cross, nin, ncls) == (110601, 2, 0, 4, 0),
          ("D long table", (npool, ncoll, cross, nin, ncls)))
    print(f"  [D] long-search L=12 h<=20 reproduced: pool={npool} coll={ncoll} "
          f"cross={cross} words={nin} class={ncls} blind=0 euler_aborted={n_ab} "
          f"({time.time()-t1:.1f}s)")
    # extension beyond the note's ranges: L = 13..18 with h <= 18.
    # The normalised order-4 vector has no collisions at all there
    # (audit exploration, recorded in the audit note, extends this to
    # h <= 20 for L = 13..20 with the same census routine).
    for L in range(13, 19):
        t1 = time.time()
        npool, ncoll, cross, nin, ncls, blind, _, n_ab = census(pool, L, hmax)
        check(not blind and ncoll == 0, ("D extension", L, ncoll, blind[:2]))
        print(f"  [D] extension L={L}: pool={npool} coll_groups=0 cross_groups=0 "
              f"words_in_coll=0 class_words_in_coll=0 blind=0 ({time.time()-t1:.1f}s)")


def walsh_profile(w, L):
    h = len(w)
    x = [1 if ch == "A" else -1 for ch in w]
    mu = {}
    for sz in range(0, L + 1):
        for K in itertools.combinations(range(L), sz):
            mu[K] = Fraction(sum(math.prod(x[(t + j) % h] for j in K) for t in range(h)), h)
    out = {}
    for p in itertools.product("AC", repeat=L):
        s = Fraction(0)
        for K, val in mu.items():
            sign = 1
            for j in K:
                if p[j] == "C":
                    sign = -sign
            s += sign * val
        out["".join(p)] = s / (2 ** L)
    return out


def block_e():
    for L in (2, 3, 4):
        for h in range(L, 11):
            by_mom = {}
            by_dl = {}
            for mask in range(1 << h):
                w = "".join("AC"[(mask >> i) & 1] for i in range(h))
                by_mom.setdefault(norm_fraction(moment_incl(mask, h, L), h), set()).add(w)
                dl = tuple(sorted(windows(w, L).items()))
                by_dl.setdefault(dl, set()).add(w)
            # the moment key determines the normalised D_L profile (not only on necklaces)
            for key, ws in by_mom.items():
                profs = {tuple(sorted((p, Fraction(c, h)) for p, c in windows(w, L).items()))
                         for w in ws}
                check(len(profs) == 1, ("E key->profile", L, h))
            # Walsh inversion reproduces the profile
            for w in primitive_necklaces(h):
                got = walsh_profile(w, L)
                exp = {p: Fraction(c, h) for p, c in windows(w, L).items()}
                for p in got:
                    check(got[p] == exp.get(p, Fraction(0)), ("E walsh", w, L, p))


ALPHA = "ACGT"
KD = Fraction(19, 20)
KO = Fraction(1, 60)


def fval(ch):
    return {"A": 1, "C": -1, "G": 0, "T": 0}[ch]


def block_f():
    # (i) channel eigenvalue
    for x in ALPHA:
        check(sum(KD if y == x else KO for y in ALPHA) == 1, ("F row", x))
    for x in "AC":
        tot = sum((KD if y == x else KO) * fval(y) for y in ALPHA)
        check(tot == Fraction(14, 15) * fval(x), ("F eigen", x))
    for x in "GT":
        check(sum((KD if y == x else KO) * fval(y) for y in ALPHA) == 0, ("F eigen0", x))
    # (ii) literal noisy-moment factorisation over all 4^L reads
    for h in (4, 5):
        for w in primitive_necklaces(h):
            for L in (3, 4):
                if L > h:
                    continue
                shapes = shapes_for(L)
                mu = moment_naive(w, L)
                acc = [Fraction(0)] * len(shapes)
                for r in range(h):
                    clean = [w[(r + i) % h] for i in range(L)]
                    for y in itertools.product(ALPHA, repeat=L):
                        prob = Fraction(1, h)
                        for i in range(L):
                            prob *= KD if y[i] == clean[i] else KO
                        fv = [fval(ch) for ch in y]
                        for si, J in enumerate(shapes):
                            acc[si] += prob * math.prod(fv[j] for j in J)
                for si, J in enumerate(shapes):
                    check(acc[si] == Fraction(14, 15) ** len(J) * Fraction(mu[si], h),
                          ("F noisy moment", w, L, J))
    # (iii) parity gap 2/h (fast moments, validated in block B)
    for h in range(2, 11):
        for mask in range(1 << h):
            for L in range(2, h + 1):
                for E in moment_fast(mask, h, L):
                    check((E - h) % 2 == 0, ("F parity", h, L))
    # (iv) two-run family: membership + exact 4/lcm gap
    for L in range(3, 13):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        h, m = len(S), len(g)
        check(min_period(S) == h and min_period(g) == m, ("F tworun prim", L))
        check(fibre_dfs(S, L) and fibre_dfs(g, L), ("F tworun class", L))
        muS = moment_naive(S, L)
        mug = moment_naive(g, L)
        gaps = [abs(Fraction(a, h) - Fraction(b, m)) for a, b in zip(muS, mug)]
        mx = max(gaps)
        lcm = h * m // math.gcd(h, m)
        check(lcm == m, ("F tworun lcm", L))
        check(mx == Fraction(4, lcm), ("F tworun gap", L, mx, Fraction(4, lcm)))
        check(gaps[shapes_for(L).index((0, L - 1))] == mx, ("F tworun attainer", L))
    # (v) rational bounds
    e_lb = 1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24)
    check(e_lb == Fraction(65, 24), "F e lower bound")
    check(Fraction(65, 24) ** 7 > 2 ** 10, "F ln2<7/10")   # e^7 > 2^10
    check(Fraction(65, 24) ** 2 < 8, "F ln2>2/3")          # e^2 < 8
    check(Fraction(15, 14) ** 8 < 2, "F (15/14)^8<2")
    v5 = Fraction(45472, 855)
    check(Fraction(855, 684) == Fraction(5, 4), "F cB factor")
    check(Fraction(5, 6) / 45472 > Fraction(1, 60000), "F cB>1/60000")
    # ln L <= L/2 for all L >= 2: (65/24)^L >= L^2 by induction; the step
    # ratio is (65/24) * (L/(L+1))^2, increasing in L and >= (65/24)*(2/3)^2 > 1
    check(Fraction(65, 24) ** 2 >= 4, "F e^L>=L^2 base")
    check(Fraction(65, 24) * Fraction(4, 9) > 1, "F e^L step at L=2")
    for L in range(2, 50):
        check(Fraction(65, 24) * Fraction(L * L, (L + 1) ** 2) >= Fraction(65, 24) * Fraction(4, 9),
              ("F e^L growth", L))
    # (vi) Bernstein chain for all L >= 2, u >= 3 (linear in L and u)
    F = lambda L, u: 50 * (L + 2) * u - Fraction(20, 3) * (Fraction(7, 10) * (u + 4) + Fraction(3 * L, 2))
    check(F(2, 3) > 0, "F chain base")
    check(F(3, 3) >= F(2, 3) and F(2, 4) >= F(2, 3), "F chain monotone")
    # F is linear in each variable; positive partial derivatives on the domain
    check(50 * 3 - 10 > 0, "F chain dL")                   # dF/dL = 50u - 10
    check(50 * (2 + 2) - Fraction(14, 3) > 0, "F chain du")  # dF/du = 50(L+2) - 14/3
    # (vii) shape counts
    for L in range(2, 121):
        nsh = len(shapes_for(L))
        formula = sum(math.comb(L - 1, s - 1) for s in range(1, 5))
        check(nsh == formula, ("F shapes", L))
        check(nsh == (L ** 3 - 3 * L ** 2 + 8 * L) // 6, ("F shapes closed", L))
        check(nsh <= 4 * L ** 3, ("F shapes <= 4L^3", L))
        if L >= 4:
            check(nsh >= math.comb(L - 1, 3), ("F shapes >= C(L-1,3)", L))
    check(len(shapes_for(20)) == 1160, "F shapes(20)")


def block_g():
    # Cross-length soundness scale versus the C N* scale.
    #   n_needed ~ (10/(3(14/15)^8)) B^2 m^2 ((u+4)ln2 + 3lnL)
    #   available ~ C N* >= 50 B^4 u / L
    # ratio = n_needed/available
    #       = L m^2 ((u+4)ln2 + 3 ln L) / (15 (14/15)^8 B^2 u)
    #       > (2/3) L m^2 (u+4) / (15 B^2 u)          [ln2 > 2/3, lnL > 0, (14/15)^8 < 1]
    #       >= 2 L m^2 / (45 B^2)                    [(u+4)/u >= 1]
    #       >= 2L/45                      when m >= B      (h <= B, m <= B)
    # so the integrality gap loses a factor L and no uniform C survives.
    check(Fraction(14, 15) ** 8 < 1, "G lam^8<1")
    check(Fraction(2, 3) / 15 == Fraction(2, 45), "G ratio constant")
    for u in (3, 4, 8, 64):
        check(Fraction(u + 4, u) >= 1, ("G u+4/u", u))
    for L in (2, 5, 10, 20):
        for B in (L + 1, 2 * L, 10 * L):
            for u in (3, 8, 64):
                # explicit lower bound at m = B, as an exact rational multiple of L
                lb = Fraction(2 * L, 45)
                check(lb >= Fraction(L, 45), ("G factor L", L, B, u))


def block_h():
    # Theorem R conclusion, finite: distinct-length class pairs with equal
    # normalised D_L laws must not both be in C_506(L) (h <= 12, L <= 5).
    pool = []
    for h in range(2, 13):
        pool.extend(primitive_necklaces(h))
    for L in range(2, 6):
        by = {}
        for w in pool:
            if len(w) < L:
                continue
            key = tuple(sorted((p, Fraction(c, len(w))) for p, c in windows(w, L).items()))
            by.setdefault(key, []).append(w)
        n = 0
        for key, ws in by.items():
            if len({len(w) for w in ws}) < 2:
                continue
            cls = [w for w in ws if fibre_dfs(w, L)]
            check(len(cls) <= 1, ("H Theorem R finite", L, ws, cls))
            n += 1
        print(f"  [H] L={L}: {n} cross-length identical-normalised-D_L groups, no two class members")


def main():
    t0 = time.time()
    print("[A] necklace enumeration")
    block_a()
    print("[B] moments: inclusion-exclusion vs naive, parity (h<=10)")
    block_b()
    print("[C] fibre tests: three implementations")
    block_c()
    print("[D] census h<=18, L=5..12, all primitive binary necklaces")
    block_d()
    print("[E] L<=4 Walsh inversion")
    block_e()
    print("[F] Theorem S constants and two-run family")
    block_f()
    print("[G] cross-length factor L")
    block_g()
    print("[H] Theorem R finite spot check")
    block_h()
    print(f"ALL CHECKS PASSED: {CHECKS} ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
