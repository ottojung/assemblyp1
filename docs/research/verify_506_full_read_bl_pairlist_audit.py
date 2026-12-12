#!/usr/bin/env python3
"""Independent verifier for the audit of `full-read-bl-pairlist-506.md` (#506).

Standard library only; exact integer/Fraction arithmetic throughout (no
Monte Carlo).  It re-derives, independently of the audited verifier:

  A. the pair/Fourier identity on DNA words (bounded exhaustive);
  B. the binary pair class is the homometric class of the 1-set, and a
     primitive binary word is never homometric to a periodic one (so the
     shipped census's primitive-only enumeration is exact);
  C. the audited verifier's count-2 lister, transcribed, is NOT exact:
     it disagrees with brute force (L=4 example and L=6 count);
  D. a corrected count-2 enumeration agrees with brute force L=4..7,
     has at most 2 admissible kernel values per orbit, satisfies
     |pair class| <= 2^g and is a singleton when L/gcd(Delta,L) is odd;
  E. the count-2 witnesses 3, 4, 6 at L=12, 16, 18;
  F. count-3 words: the pair class is <= 2 off the equilateral triple
     (bounded exhaustive L=6..8);
  G. the binary census table up to L=16 (the C census supplies L>=17);
  H. the convolution reduction: one run gives half the values, the
     reversed run gives the other half, and the "by symmetry" step is
     invalid as written;
  I. the C0 arithmetic as displayed (unrepaired Theorem C) and with the
     decoder audit's union-bound repair (N = all possible tests);
  J. the Theorem U step-2 interaction (AC at L=2);
  K. reflection mates: pair data and 9-mer spectrum equal, triple
     separator (0,9,19)/CCC = 1 vs 0 for several L.

Bounded: the longest exhaustive DNA census is L=7 (plus a count-3 pass at
L=8); no census is iterated without a fixed bound.
"""

from __future__ import annotations

import collections
import itertools
import math
import random
from fractions import Fraction

ALPHA = ("A", "C", "G", "T")


# ------------------------------------------------------------------ helpers
def canon(w):
    L = len(w)
    return min(w[i:] + w[:i] for i in range(L))


def primitive(w):
    L = len(w)
    for p in range(1, L):
        if L % p == 0 and all(w[i] == w[i % p] for i in range(L)):
            return False
    return True


def pair_sig(w):
    L = len(w)
    Q = {}
    for d in range(L):
        for x in range(L):
            key = (d, w[x], w[(x + d) % L])
            Q[key] = Q.get(key, 0) + 1
    return tuple(sorted(Q.items()))


def triple_count(w, offsets, pattern):
    L = len(w)
    return sum(1 for x in range(L)
               if all(w[(x + t) % L] == p for t, p in zip(offsets, pattern)))


def spectrum(w, r):
    L = len(w)
    return tuple(sorted(collections.Counter(
        tuple(w[(x + j) % L] for j in range(r)) for x in range(L)).items()))


# ---------------------------------------------- A. pair/Fourier identity
def check_pair_fourier():
    for L in range(2, 5):
        for w in itertools.product(range(4), repeat=L):
            Q = [[[0] * 4 for _ in range(4)] for _ in range(L)]
            A = [[0] * L for _ in range(4)]
            for x, a in enumerate(w):
                A[a][x] += 1
            for d in range(L):
                for x in range(L):
                    Q[d][w[x]][w[(x + d) % L]] += 1
            for a in range(4):
                for b in range(4):
                    for d in range(L):
                        rhs = sum(A[a][x] * A[b][(x + d) % L] for x in range(L))
                        if Q[d][a][b] != rhs:
                            return False, f"pair/Fourier identity failed L={L} w={w}"
    return True, "pair data == A_a(x^-1)A_b(x), all DNA words L=2..4 (exact)"


# ------------------------------- B. binary pair class == homometric class
def check_binary_homometric():
    for L in range(6, 13):
        by_pair = collections.defaultdict(set)
        by_diff = collections.defaultdict(set)
        for mask in range(1 << L):
            w = tuple((mask >> i) & 1 for i in range(L))
            c = canon(w)
            by_pair[pair_sig(w)].add(c)
            d = [0] * L
            for x in range(L):
                if not w[x]:
                    continue
                for y in range(L):
                    if w[y]:
                        d[(y - x) % L] += 1
            by_diff[tuple(d)].add(c)
        if sorted(map(tuple, by_pair.values())) != sorted(map(tuple, by_diff.values())):
            return False, f"binary pair class != homometric class at L={L}"
    # every homometric class of a primitive word is entirely primitive
    for L in range(6, 13):
        groups = collections.defaultdict(list)
        for mask in range(1 << L):
            w = tuple((mask >> i) & 1 for i in range(L))
            d = [0] * L
            for x in range(L):
                if not w[x]:
                    continue
                for y in range(L):
                    if w[y]:
                        d[(y - x) % L] += 1
            groups[tuple(d)].append(w)
        for g in groups.values():
            flags = {primitive(w) for w in g}
            if len(flags) > 1:
                return False, f"homometric class mixes primitive and periodic at L={L}"
    return True, ("binary pair class == homometric class, L=6..12; "
                  "no homometric class mixes primitive and periodic words (so the census is exact)")


# ---------------------- C. the audited verifier's count-2 lister (transcribed)
def shipped_kernel_orbits(w, X, Delta):
    """Exact transcription of the audited verifier's kernel_orbits()."""
    L = len(w)
    g = math.gcd(Delta, L)
    n = L // g
    R = [[0] * 4 for _ in range(L)]
    for x in range(L):
        for b in range(4):
            R[x][b] = int(w[x] == b) + int(w[(x + Delta) % L] == b)
    orbits = []
    for r in range(g):
        pos = [(r + j * Delta) % L for j in range(n)]
        P = []
        for b in range(4):
            if n % 2 == 0:
                p0 = Fraction(R[pos[0]][b], 2)
            else:
                p0 = sum(((-1) ** (n - 1 - j)) * R[pos[j]][b]
                         for j in range(n)) / 2
            vals = [p0]
            for j in range(n - 1):
                vals.append(Fraction(R[pos[j]][b]) - vals[-1])
            assert Fraction(R[pos[n - 1]][b]) - vals[-1] == vals[0]
            P.append(vals)
        Pvec = [tuple(P[b][j] for b in range(4)) for j in range(n)]
        allowed = None
        for j in range(n):
            s = 1 if j % 2 == 0 else -1
            v = Pvec[j]
            if pos[j] in (0, Delta):
                here = {tuple(Fraction(0) if b == X else -s * v[b]
                              for b in range(4))}
            else:
                here = set()
                for a in range(4):
                    if a == X:
                        continue
                    here.add(tuple(Fraction(0) if b == X
                                   else s * (Fraction(int(a == b)) - v[b])
                                   for b in range(4)))
            allowed = here if allowed is None else allowed & here
        cands = [c for c in sorted(allowed) if sum(c) == 0]
        orbits.append((pos, cands))
    return g, n, orbits


def shipped_count2_class(w, X, Delta):
    """Exact transcription of the audited verifier's count2_pair_class()."""
    L = len(w)
    g, n, orbits = shipped_kernel_orbits(w, X, Delta)
    if n % 2 == 1:
        return {canon(tuple(w))}, orbits
    sig = pair_sig(w)
    choices = [c for _, c in orbits]
    out = set()
    for combo in itertools.product(*choices):
        arr = [[0] * 4 for _ in range(L)]
        for (pos, _), c in zip(orbits, combo):
            R = [[int(w[x] == b) + int(w[(x + Delta) % L] == b)
                  for b in range(4)] for x in pos]
            P = []
            for b in range(4):
                vals = [Fraction(R[0][b], 2)]
                for j in range(len(pos) - 1):
                    vals.append(Fraction(R[j][b]) - vals[-1])
                P.append(vals)
            for j, x in enumerate(pos):
                for b in range(4):
                    v = P[b][j] + (c[b] if j % 2 == 0 else -c[b])
                    if b != X:
                        assert v in (0, 1)
                        arr[x][b] = int(v)
        word = tuple(next(b for b in range(4) if arr[x][b] == 1)
                     if any(arr[x][b] for b in range(4)) else X for x in range(L))
        if pair_sig(word) == sig:
            out.add(canon(word))
    return out, orbits


def check_shipped_count2_bug():
    # L=4, w=(0,1,1,2), X=1 at positions 1,2, Delta=1: brute force class size 1
    w = (0, 1, 1, 2)
    cls, _ = shipped_count2_class(w, 1, 1)
    brute = len({canon(x) for x in itertools.product(range(4), repeat=4)
                 if pair_sig(x) == pair_sig(w)})
    if not (len(cls) == 0 and brute == 1):
        return False, f"expected the shipped lister to miss the class: got {len(cls)} vs {brute}"
    # mismatch count at L=6
    groups = collections.defaultdict(set)
    for x in itertools.product(range(4), repeat=6):
        groups[pair_sig(x)].add(canon(x))
    total = bad = 0
    for x in itertools.product(range(4), repeat=6):
        if not primitive(x):
            continue
        cnt = collections.Counter(x)
        twos = [a for a in cnt if cnt[a] == 2]
        if not twos:
            continue
        total += 1
        X = twos[0]
        pos = [i for i in range(6) if x[i] == X]
        cls, _ = shipped_count2_class(x, X, (pos[1] - pos[0]) % 6)
        if cls != groups[pair_sig(x)]:
            bad += 1
    if bad == 0:
        return False, "transcribed shipped lister unexpectedly agreed at L=6"
    return True, (f"audited verifier's count-2 lister is not exact: L=4 w={w} "
                  f"returns 0 classes vs 1, and {bad}/{total} primitive count-2 words mismatch at L=6")


# ------------------------------- D. corrected count-2 kernel enumeration
def orbits_exact(w, X, Delta):
    """Per-orbit admissible kernel coefficients, exactly from Theorem 3.1.

    Particular solution with P_X = A (the X-set) and
    P_b(z) + P_b(z+Delta) = R_b(z), R_b(z) = [w_z=b] + [w_{z+Delta}=b]."""
    L = len(w)
    g = math.gcd(Delta, L)
    n = L // g
    A = {i for i in range(L) if w[i] == X}
    R = [[0] * 4 for _ in range(L)]
    for x in range(L):
        for b in range(4):
            R[x][b] = int(w[x] == b) + int(w[(x + Delta) % L] == b)
    out = []
    for r in range(g):
        pos = [(r + j * Delta) % L for j in range(n)]
        P = [None] * 4
        P[X] = [Fraction(1 if x in A else 0) for x in pos]
        for b in range(4):
            if b == X:
                continue
            if n % 2 == 0:
                p0 = Fraction(R[pos[0]][b], 2)
            else:
                p0 = Fraction(sum(((-1) ** (n - 1 - j)) * R[pos[j]][b]
                                  for j in range(n)), 2)
            vals = [p0]
            for j in range(n - 1):
                vals.append(Fraction(R[pos[j]][b]) - vals[-1])
            assert Fraction(R[pos[n - 1]][b]) - vals[-1] == vals[0]
            P[b] = vals
        allowed = None
        for j in range(n):
            s = 1 if j % 2 == 0 else -1
            vj = tuple(P[b][j] for b in range(4))
            here = {tuple(s * (Fraction(int(a == b)) - vj[b]) for b in range(4))
                    for a in range(4)}
            allowed = here if allowed is None else allowed & here
            if not allowed:
                break
        Pv = [tuple(P[b][j] for b in range(4)) for j in range(n)]
        out.append((pos, sorted(allowed), Pv))
    return g, n, out


def count2_class_exact(w, X, Delta):
    L = len(w)
    g, n, orbs = orbits_exact(w, X, Delta)
    sig = pair_sig(w)
    out = set()
    if n % 2 == 1:  # kernel zero: the word is P itself
        arr = [[0] * 4 for _ in range(L)]
        for pos, _, Pv in orbs:
            for j, x in enumerate(pos):
                for b in range(4):
                    v = Pv[j][b]
                    if v not in (0, 1):
                        return set(), orbs
                    arr[x][b] = int(v)
        if not all(sum(row) == 1 for row in arr):
            return set(), orbs
        word = tuple(next(b for b in range(4) if arr[x][b] == 1) for x in range(L))
        return ({canon(word)} if pair_sig(word) == sig else set()), orbs
    for combo in itertools.product(*[cs for _, cs, _ in orbs]):
        arr = [[0] * 4 for _ in range(L)]
        ok = True
        for (pos, _, Pv), c in zip(orbs, combo):
            for j, x in enumerate(pos):
                s = 1 if j % 2 == 0 else -1
                v = [Pv[j][b] + s * c[b] for b in range(4)]
                if any(t < 0 or t > 1 for t in v):
                    ok = False
                    break
                arr[x] = [int(t) for t in v]
            if not ok:
                break
        if not ok or not all(sum(row) == 1 for row in arr):
            continue
        word = tuple(next(b for b in range(4) if arr[x][b] == 1) for x in range(L))
        if pair_sig(word) == sig:
            out.add(canon(word))
    return out, orbs


def check_count2_exact():
    lines = []
    for L in range(4, 8):
        groups = collections.defaultdict(set)
        for x in itertools.product(range(4), repeat=L):
            groups[pair_sig(x)].add(canon(x))
        mx = 0
        checked = 0
        for x in itertools.product(range(4), repeat=L):
            cnt = collections.Counter(x)
            twos = [a for a in cnt if cnt[a] == 2]
            if not twos:
                continue
            X = twos[0]
            pos = [i for i in range(L) if x[i] == X]
            Delta = (pos[1] - pos[0]) % L
            cls, orbs = count2_class_exact(x, X, Delta)
            assert cls == groups[pair_sig(x)], (L, x)
            assert max(len(cs) for _, cs, _ in orbs) <= 2, (L, x)
            g = math.gcd(Delta, L)
            assert len(cls) <= 2 ** g, (L, x, len(cls), g)
            if L // g % 2 == 1:
                assert len(cls) == 1, (L, x)
            mx = max(mx, len(cls))
            checked += 1
        lines.append(f"L={L}:{checked} words,max={mx}")
    return True, ("corrected count-2 kernel lister == brute force for all count-2 words "
                  "L=4..7, per-orbit <= 2, |class| <= 2^g, singleton for odd L/g ("
                  + "; ".join(lines) + ")")


def check_count2_random():
    rnd = random.Random(20261212)
    checked = enum = odd = 0
    maxorbit = 0
    for _ in range(200):
        L = rnd.randrange(4, 49)
        w = [rnd.randrange(4) for _ in range(L)]
        X = rnd.randrange(4)
        pos = rnd.sample(range(L), 2)
        for i in range(L):
            if i not in pos and w[i] == X:
                w[i] = (X + 1) % 4
        w[pos[0]] = X
        w[pos[1]] = X
        if not primitive(w):
            continue
        Delta = (pos[1] - pos[0]) % L
        if Delta == 0:
            continue
        g, n, orbs = orbits_exact(tuple(w), X, Delta)
        checked += 1
        maxorbit = max(maxorbit, max(len(cs) for _, cs, _ in orbs))
        if n % 2 == 1:
            cls, _ = count2_class_exact(tuple(w), X, Delta)
            assert cls == {canon(tuple(w))}
            odd += 1
        elif g <= 6:
            cls, _ = count2_class_exact(tuple(w), X, Delta)
            assert len(cls) <= 2 ** g
            enum += 1
    return True, (f"random count-2 words L<=48: {checked} checked, max per-orbit={maxorbit}, "
                  f"odd-cofactor singletons={odd}, full enumerations g<=6={enum} all <= 2^g")


def check_witnesses():
    witnesses = {
        (12, (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)): 3,
        (16, (0, 1, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 1, 3, 1)): 4,
        (18, (0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2)): 6,
    }
    got = []
    for (L, w), expected in witnesses.items():
        pos = [i for i in range(L) if w[i] == 0]
        cls, _ = count2_class_exact(w, 0, (pos[1] - pos[0]) % L)
        got.append(len(cls))
        assert len(cls) == expected, (L, len(cls), expected)
    return True, f"count-2 witnesses at L=12,16,18 have pair classes {got[0]},{got[1]},{got[2]} (exact)"


# ------------------------------------------------ F. count-3 words
def check_count3():
    lines = []
    for L in range(6, 9):
        groups = collections.defaultdict(set)
        for x in itertools.product(range(4), repeat=L):
            groups[pair_sig(x)].add(canon(x))
        mx = 0
        mxeq = 0
        neq = 0
        for x in itertools.product(range(4), repeat=L):
            cnt = collections.Counter(x)
            threes = [a for a in cnt if cnt[a] == 3]
            if not threes:
                continue
            X = threes[0]
            pos = [i for i in range(L) if x[i] == X]
            gaps = [(pos[1] - pos[0]) % L, (pos[2] - pos[1]) % L,
                    (pos[0] - pos[2]) % L]
            c = len(groups[pair_sig(x)])
            if L % 3 == 0 and all(g == L // 3 for g in gaps):
                mxeq = max(mxeq, c)
                neq += 1
            else:
                mx = max(mx, c)
        assert mx <= 2, (L, mx)
        lines.append(f"L={L}: off-equilateral max={mx}, equilateral max={mxeq} ({neq} words)")
    return True, ("count-3 words: pair class <= 2 off the equilateral triple, L=6..8 ("
                  + "; ".join(lines) + ")")


# ------------------------------------------------- G. binary census
def check_binary_census():
    expected = {6: 2, 7: 2, 8: 2, 9: 2, 10: 4, 11: 2, 12: 4, 13: 4, 14: 4,
                15: 4, 16: 8}
    got = {}
    for L in range(6, 17):
        groups = collections.defaultdict(int)
        for mask in range(1 << L):
            w = tuple((mask >> i) & 1 for i in range(L))
            if not primitive(w):
                continue
            d = [0] * L
            for x in range(L):
                if not w[x]:
                    continue
                for y in range(L):
                    if w[y] and x != y:
                        d[(y - x) % L] += 1
            groups[tuple(d)] += 1
        got[L] = max(groups.values()) // L
        assert got[L] == expected[L], (L, got[L], expected[L])
    return True, ("binary pair-class maxima L=6..16 match the audited table "
                  f"({', '.join(f'{L}:{got[L]}' for L in sorted(got))}); "
                  "the C census supplies L=17..24")


# ------------------------------------------------- H. convolution
def check_convolution():
    def make_word(u, v):
        s = [0 if x else 1 for x in u]
        s += [2 if y else 3 for y in reversed(v)]
        return s

    def pair_counts(w):
        L = len(w)
        Q = [[[0] * 4 for _ in range(4)] for _ in range(L)]
        for d in range(L):
            for x in range(L):
                Q[d][w[x]][w[(x + d) % L]] += 1
        return Q

    def conv(u, v):
        N = len(u)
        return [sum(u[x] * v[z - x] for x in range(N) if 0 <= z - x < N)
                for z in range(2 * N - 1)]

    rnd = random.Random(506)
    for _ in range(30):
        N = rnd.choice([3, 4, 5, 6])
        u = [rnd.randrange(2) for _ in range(N)]
        v = [rnd.randrange(2) for _ in range(N)]
        c = conv(u, v)
        Q = pair_counts(make_word(u, v))
        for d in range(N, 2 * N):
            assert Q[d][0][2] == c[2 * N - 1 - d]
        Qr = pair_counts(make_word(list(reversed(u)), list(reversed(v))))
        for d in range(N, 2 * N):
            z = 2 * N - 1 - d
            assert Qr[d][0][2] == c[2 * N - 2 - z]
    # the "remaining values follow by symmetry" step is invalid:
    u, v = [1, 0], [1, 0]
    c = conv(u, v)
    assert c[0] != c[2 * len(u) - 2]
    return True, ("convolution embedding: forward run covers z in [0,N-1], the reversed "
                  "run covers z in [N-1,2N-2] (so all values are obtained with two runs); "
                  "the written 'by symmetry u*v=v*u' step is invalid (u=v=[1,0]: conv[0]=1 != conv[2]=0)")


# ------------------------------------------------- I. C0 arithmetic
def check_constants():
    alpha = Fraction(59, 56)
    C9 = 4 * (2 * 81 * alpha ** 18 + 2 * alpha ** 9 / 3)
    assert Fraction(1662) < C9 < Fraction(1663)
    # as displayed (Theorem C without the adaptive-test repair):
    # 160(t+46+1+(100/69)lnL) <= 160*17(t+lnL)
    t = Fraction(3)
    lnL = Fraction(69, 100)
    assert Fraction(47) <= 16 * t + (17 - Fraction(100, 69)) * lnL
    # C9(t+46+2+1+5*(100/69)lnL) <= 1663*16(t+lnL)
    assert Fraction(49) <= 15 * t + (16 - 5 * Fraction(100, 69)) * lnL
    assert 160 * 17 + 1663 * 16 <= 30000
    assert Fraction(30000) <= Fraction(10 ** 13) * Fraction(1, 10 ** 8)
    # with the decoder audit's repair N <= C(M,2) Q_L <= (9*4^9/2)L^18 (M<=L^5):
    # log2(2N) <= 19 + 17/7 + 18*(100/69) ln L   [log2(9/2) <= 17/7]
    # C9(t+46+19+17/7+(1800/69)lnL) <= C9*27(t+lnL)  (67.43 <= 78 + 0.913*0.69)
    assert Fraction(67) + Fraction(3, 7) <= 26 * t + (27 - Fraction(1800, 69)) * lnL
    assert 160 * 17 + C9 * 27 <= 100000
    return True, ("C(9)=%.4f<1663; displayed C0 check 29328<=30000<=1e13*1e-8; with the "
                  "audit's union-bound repair (N = all possible tests) the constant is "
                  "160*17+C(9)*27 < 47622 <= 1e5, so C0=1e13 still suffices" % float(C9))


# ------------------------------------------------- J. Theorem U interaction
def check_theorem_u():
    w = (0, 1)  # AC
    cnt = collections.Counter(w)
    singles = [a for a in cnt if cnt[a] == 1]
    assert len(singles) == 2
    # written step: exactly one singleton -> abstains
    assert len(singles) != 1
    # repaired step: pick any singleton X; Q_d(X,a) is the read-off
    X = singles[0]
    pos = w.index(X)
    read_off = tuple(w[(pos + d) % 2] for d in range(2))
    assert canon(read_off) == canon(w)
    return True, ("AC at L=2 has two singleton letters: the written Theorem U step 2 "
                  "('exactly one') abstains, the repaired 'at least one' reads it off")


# ------------------------------------------------- K. reflection mates
def check_reflection():
    vals = []
    for L in (30, 32, 40, 50, 60):
        gaps = (9, 10, L - 19)
        assert len(set(gaps)) == 3 and min(gaps) >= 9 and L % 2 == 0
        assert all(2 * g != L for g in gaps)
        S = [1] * L
        S2 = [1] * L
        p = 0
        for g in gaps:
            S[p] = 2
            p += g
        p = 0
        for g in (gaps[0], gaps[2], gaps[1]):
            S2[p] = 2
            p += g
        assert pair_sig(S) == pair_sig(S2)
        assert spectrum(S, 9) == spectrum(S2, 9)
        assert canon(tuple(S)) != canon(tuple(S2))
        assert primitive(S) and primitive(S2)
        t1 = triple_count(S, (0, 9, 19), (2, 2, 2))
        t2 = triple_count(S2, (0, 9, 19), (2, 2, 2))
        assert (t1, t2) == (1, 0), (L, t1, t2)
        vals.append(L)
    return True, (f"reflection mates L in {vals}: pair data and 9-mer spectrum equal, "
                  "distinct, triple (0,9,19)/CCC = 1 vs 0")


def main():
    checks = [
        check_pair_fourier(),
        check_binary_homometric(),
        check_shipped_count2_bug(),
        check_count2_exact(),
        check_count2_random(),
        check_witnesses(),
        check_count3(),
        check_binary_census(),
        check_convolution(),
        check_constants(),
        check_theorem_u(),
        check_reflection(),
    ]
    for ok, msg in checks:
        assert ok, msg
        print(f"[ok] {msg}")
    print("OK: all full-read B=L pair-list audit checks passed")


if __name__ == "__main__":
    main()
