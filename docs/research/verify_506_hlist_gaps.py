#!/usr/bin/env python3
"""Exact finite checks for docs/research/hlist-gaps-506.md (#506, B = L).

Standard library only.  Every decision is exact integer arithmetic; there is
no floating point and no Monte Carlo.  The checks are finite evidence for the
note's statements, not a proof of (H-List).

The exhaustive U2 values L = 15,16 are produced by the companion C census
verify_506_hlist_gaps_census.c, not here; this script checks their arithmetic
against the independent closed forms.
"""

from itertools import permutations, product
from math import gcd

LET = "ACGT"
IDX = {c: i for i, c in enumerate(LET)}


def pair_signature(w):
    """Exact labelled pair counts Q_d(a,b), packed into one integer."""
    L = len(w)
    counts = [0] * (16 * L)
    for d in range(L):
        base = 16 * d
        for x in range(L):
            counts[base + 4 * IDX[w[x]] + IDX[w[(x + d) % L]]] += 1
    sig = 0
    for t, c in enumerate(counts):
        sig |= c << (4 * t)
    return sig


def diff_signature(points, L):
    """Difference multiset D_A(d) = #{(x,y) in A^2 : y-x = d}, packed."""
    pts = set(points)
    sig = 0
    for d in range(L):
        c = sum(1 for x in pts if (x + d) % L in pts)
        sig |= c << (4 * d)
    return sig


def rotations(w):
    return [w[r:] + w[:r] for r in range(len(w))]


def rot_min(w):
    return min(rotations(w)) if w else w


def letters(w):
    L = len(w)
    return [[i for i in range(L) if w[i] == b] for b in LET]


def homometric_class(points, L):
    """All subsets of Z_L with the same difference multiset (as sets)."""
    target = diff_signature(points, L)
    out = []
    for mask in range(1 << L):
        cand = [i for i in range(L) if mask >> i & 1]
        if diff_signature(cand, L) == target:
            out.append(cand)
    return out


def count2_class(w, Delta):
    """Exact pair class for a word in which letter w[0] occurs twice.

    Implements Theorem 3.1 with the candidate A' = A and the particular
    solution P_b = A_b: on each orbit of x -> x+Delta the kernel is
    (-1)^j c, so an admissible c is the intersection over positions of
    (-1)^j (e_a - A(x_j)).  The product is enumerated and filtered by the
    exact pair signature.
    """
    L = len(w)
    g = gcd(Delta, L)
    n = L // g
    assert n % 2 == 0
    X = w[0]
    xi = IDX[X]
    pos = [i for i in range(L) if w[i] == X]
    assert len(pos) == 2 and (pos[1] - pos[0]) % L in (Delta, L - Delta)
    A = [[1 if w[x] == LET[b] else 0 for b in range(4)] for x in range(L)]
    opts = []
    for r in range(g):
        xs = [(r + j * Delta) % L for j in range(n)]
        allowed = None
        for j, x in enumerate(xs):
            here = set()
            for a in range(4):
                c = tuple(((-1) ** j) * ((1 if b == a else 0) - A[x][b])
                          for b in range(4))
                if c[xi] == 0 and sum(c) == 0:
                    here.add(c)
            allowed = here if allowed is None else allowed & here
        opts.append(sorted(allowed))
    target = pair_signature(w)
    classes = set()
    for choice in product(*opts):
        arr = [None] * L
        good = True
        for r, c in enumerate(choice):
            for j in range(n):
                x = (r + j * Delta) % L
                v = [A[x][b] + ((-1) ** j) * c[b] for b in range(4)]
                if sum(v) != 1 or any(q not in (0, 1) for q in v):
                    good = False
                    break
                arr[x] = LET[v.index(1)]
            if not good:
                break
        if not good:
            continue
        ww = "".join(arr)
        if pair_signature(ww) == target:
            classes.add(rot_min(ww))
    return classes, max(len(o) for o in opts)


def h_no_exactly_one(q, t):
    """Number of length-t words over q letters with no letter exactly once."""
    import math
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def f(qq, tt):
        if qq == 0:
            return 1 if tt == 0 else 0
        return sum(math.comb(tt, c) * f(qq - 1, tt - c)
                   for c in [0] + list(range(2, tt + 1)))

    return f(q, t)


def mu(n):
    if n == 1:
        return 1
    p = 2
    m = n
    primes = 0
    while p * p <= m:
        if m % p == 0:
            m //= p
            primes += 1
            if m % p == 0:
                return 0
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        primes += 1
    return -1 if primes % 2 else 1


def mobius_sum_pow4(L):
    return sum(mu(d) * 4 ** (L // d) for d in range(1, L + 1) if L % d == 0)


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)
    print("[ok] " + msg)


def main():
    # [1] pair class is contained in the product of the four homometric classes
    for L in (5, 6):
        groups = {}
        for tup in product(LET, repeat=L):
            w = "".join(tup)
            groups.setdefault(pair_signature(w), []).append(w)
        worst = 0
        for ws in groups.values():
            S = ws[0]
            Sg = sorted(set(rot_min(w) for w in ws))
            hom = [len(homometric_class(points, L)) for points in letters(S)]
            prodh = 1
            for h in hom:
                prodh *= h
            assert len(Sg) <= prodh
            worst = max(worst, len(Sg))
            for w in ws:
                for b, points in enumerate(letters(w)):
                    assert diff_signature(points, L) == diff_signature(letters(S)[b], L)
        check(True, "pair class inside the product of the four homometric classes, "
                    "all DNA words L=%d (max rotation classes %d)" % (L, worst))

    # [2] binary pair class == homometric class of the 1-set (translation orbits)
    for L in (6, 7, 8):
        for mask in range(1 << L):
            w = "".join("A" if mask >> i & 1 else "C" for i in range(L))
            groups = {}
            for t in product("AC", repeat=L):
                v = "".join(t)
                groups.setdefault(pair_signature(v), []).append(v)
            pc = sorted(set(rot_min(v) for v in groups[pair_signature(w)]))
            A = [i for i in range(L) if w[i] == "A"]
            hom = homometric_class(A, L)
            canon = lambda b: min(tuple(sorted((x + r) % L for x in b))
                                  for r in range(L))
            orbits = len(set(canon(b) for b in hom if b)) + (1 if any(not b for b in hom) else 0)
            assert len(pc) == orbits, (w, len(pc), orbits)
        check(True, "binary pair class == translation orbits of the homometric "
                    "class, all binary words L=%d" % L)

    # [3] equilateral count-3 reduction at L=6: A'_X = A_X and per-orbit multiset
    L = 6
    d = L // 3
    groups = {}
    for tup in product(LET, repeat=L):
        w = "".join(tup)
        groups.setdefault(pair_signature(w), []).append(w)
    tested = 0
    for tup in product(LET, repeat=L):
        S = "".join(tup)
        for X in LET:
            xp = [i for i in range(L) if S[i] == X]
            if len(xp) == 3 and all((xp[(j + 1) % 3] - xp[j]) % L in (d, 2 * d) for j in range(3)):
                tested += 1
                orbs = [[x, x + d, x + 2 * d] for x in range(d)]
                base_ms = [sorted(S[i] for i in o) for o in orbs]
                for w in groups[pair_signature(S)]:
                    ok = False
                    for r in range(L):
                        v = w[r:] + w[:r]
                        if [i for i in range(L) if v[i] == X] != xp:
                            continue
                        if all(sorted(v[i] for i in o) == base_ms[j]
                               for j, o in enumerate(orbs)):
                            ok = True
                            break
                    assert ok, (S, w)
        if tested > 64:
            break
    check(True, "equilateral count-3 reduction checked on %d marked words at L=6" % tested)

    # [3b] equilateral finite census at L=9: max pair class over all words with
    # A at {0,3,6} is one rotation class (the class of words has size 3).
    L = 9
    d = L // 3
    groups = {}
    for tup in product(LET, repeat=L):
        w = "".join(tup)
        groups.setdefault(pair_signature(w), []).append(w)
    mx = 0
    others = [i for i in range(L) if i not in (0, d, 2 * d)]
    for fill in product("CGT", repeat=len(others)):
        arr = ["A"] * L
        for i, c in zip(others, fill):
            arr[i] = c
        w = "".join(arr)
        mx = max(mx, len(set(rot_min(v) for v in groups[pair_signature(w)])))
    check(mx == 1, "equilateral census L=9: max pair class is 1 rotation class")

    # [4] count-2 lister: witnesses and seeded random samples
    witnesses = {
        (12, (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)): 3,
        (16, (0, 1, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 1, 3, 1)): 4,
        (18, (0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2)): 6,
    }
    for (L, wv), expected in witnesses.items():
        w = "".join(LET[c] for c in wv)
        pos = [i for i in range(L) if wv[i] == 0]
        cls, mx = count2_class(w, (pos[1] - pos[0]) % L)
        check(len(cls) == expected and mx <= 2,
              "count-2 witness L=%d has %d rotation classes (per-orbit <= 2)"
              % (L, len(cls)))

    import random
    rnd = random.Random(20261212)
    worst = 0
    for _ in range(60):
        L = rnd.randrange(4, 21)
        Delta = rnd.randrange(1, L)
        g = gcd(Delta, L)
        if (L // g) % 2:
            continue
        arr = [rnd.choice("CGT") for _ in range(L)]
        arr[0] = arr[Delta] = "A"
        w = "".join(arr)
        cls, mx = count2_class(w, Delta)
        assert mx <= 2 and len(cls) <= 2 ** g
        worst = max(worst, len(cls))
    check(True, "seeded random count-2 samples: per-orbit <= 2, |class| <= 2^g "
                "(max class %d)" % worst)

    # [5] homometric census at small L (exact, all subsets)
    expected = {6: 12, 8: 16, 10: 40, 12: 48}
    for L, exp in expected.items():
        classes = {}
        for mask in range(1 << L):
            pts = [i for i in range(L) if mask >> i & 1]
            classes.setdefault(diff_signature(pts, L), 0)
            classes[diff_signature(pts, L)] += 1
        mx = max(classes.values())
        check(mx == exp, "homometric census: max class (as sets) at L=%d is %d" % (L, mx))

    # [6] U2 arithmetic at L=15,16 against the closed forms
    rows = {
        14: (19172790, 19158654, 6058428, 13114362, 5740188, 5424, 8712),
        15: (71582716, 71513968, 18444476, 53138240, 17757804, 24816, 43932),
        16: (268431360, 268156188, 55921908, 212509452, 54449028, 107016, 168156),
    }
    for L, (total, r1, sing, nosing, one, nrs, u2) in rows.items():
        assert total == r1 + nrs + u2
        assert total == sing + nosing
        assert nosing == (h_no_exactly_one(4, L) - 4 ** L + mobius_sum_pow4(L)) // L
        assert sing == (4 ** L - h_no_exactly_one(4, L)) // L
        assert one == 4 * h_no_exactly_one(3, L - 1)
    check(True, "U2 rows L=14,15,16 satisfy the exact partition and closed forms "
                "(U2(15)=43932, U2(16)=168156)")

    print("OK: all hlist-gaps finite checks passed")


if __name__ == "__main__":
    main()
