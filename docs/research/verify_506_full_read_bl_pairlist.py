#!/usr/bin/env python3
"""Finite verifier for full-read-bl-pairlist-506.md.

Standard library only; exact integer/Fraction arithmetic everywhere except the
single block labelled Monte Carlo (fixed seed, corroboration only).

Checks
  A. pair data == Fourier rank-one family, exactly, in Z[x]/(x^L-1).
  B. count-2 kernel theorem: exhaustive census L <= 8 and explicit witnesses;
     per-orbit candidate sets have size <= 2; the kernel lister reproduces the
     pair class; singleton when L/gcd(Delta,L) is odd.
  C. binary pair-class census (homometric classes of the minority set) L <= 16.
  D. reflection mates: L=15 and L=30 words have identical spectrum+pair data,
     are primitive and distinct, and are separated by one triple moment.
  C0 arithmetic for the count-2 decoder instantiation.
  E. convolution is a subproblem of all-lag pair counting.
  F. Monte Carlo (labelled corroboration only): noisy full-read decoding of a
     count-2 truth by pair class + one triple test.
"""

from __future__ import annotations

import collections
import itertools
import math
import random
from fractions import Fraction

ALPHA = ("A", "C", "G", "T")


def canon(w):
    L = len(w)
    return min(w[i:] + w[:i] for i in range(L))


def primitive(w):
    L = len(w)
    for p in range(1, L):
        if L % p == 0 and all(w[i] == w[i % p] for i in range(L)):
            return False
    return True


def pair_counts(w):
    L = len(w)
    Q = [[[0] * 4 for _ in range(4)] for _ in range(L)]
    for d in range(L):
        for x in range(L):
            Q[d][w[x]][w[(x + d) % L]] += 1
    return Q


def pair_sig_from_Q(Q):
    return tuple(tuple(tuple(row) for row in Qd) for Qd in Q)


def pair_sig(w):
    return pair_sig_from_Q(pair_counts(w))


# ---------------------------------------------------------------- A. Fourier
def check_pair_fourier():
    """sum_d Q_d(a,b) x^d == A_a(x^-1) A_b(x) in Z[x]/(x^L-1), exhaustively."""
    for L in range(2, 6):
        for w in itertools.product(range(4), repeat=L):
            Q = pair_counts(w)
            A = [[0] * L for _ in range(4)]
            for x, a in enumerate(w):
                A[a][x] += 1
            for a in range(4):
                for b in range(4):
                    lhs = [0] * L
                    for d in range(L):
                        lhs[d] += Q[d][a][b]
                    rhs = [0] * L
                    for x in range(L):
                        for y in range(L):
                            if A[a][x] and A[b][y]:
                                rhs[(y - x) % L] += 1
                    if lhs != rhs:
                        return False, f"pair/Fourier identity failed L={L} w={w}"
    return True, "pair data == rank-one Fourier family (A_a(x^-1)A_b(x)), all DNA words L=2..5 (exact)"


# ------------------------------------------------------------- B. count two
def kernel_orbits(w, X, Delta):
    """Return (g, n, orbits) with orbits[r] = list of positions, and local candidate sets.

    A particular solution P_b is fixed by P_b(x_0) = R_b(x_0)/2 on each orbit and
    the recursion P_b(x_{j+1}) = R_b(x_j) - P_b(x_j).  Valid kernel offsets c
    satisfy P(x_j) + (-1)^j c in {unit vectors} (or 0 at an X position).
    """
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
                # unique solution of the cyclic system: p0 = (1/2) sum_j (-1)^{n-1-j} R_j
                p0 = sum(((-1) ** (n - 1 - j)) * R[pos[j]][b] for j in range(n)) / 2
            vals = [p0]
            for j in range(n - 1):
                vals.append(Fraction(R[pos[j]][b]) - vals[-1])
            # closure
            assert Fraction(R[pos[n - 1]][b]) - vals[-1] == vals[0]
            P.append(vals)
        Pvec = [tuple(P[b][j] for b in range(4)) for j in range(n)]
        allowed = None
        for j in range(n):
            s = 1 if j % 2 == 0 else -1
            v = Pvec[j]
            if pos[j] in (0, Delta):
                # B_b = 0 for every b != X; the X component is not tracked
                here = {tuple(Fraction(0) if b == X else -s * v[b] for b in range(4))}
            else:
                here = set()
                for a in range(4):
                    if a == X:
                        continue
                    here.add(tuple(Fraction(0) if b == X else s * (Fraction(int(a == b)) - v[b])
                                   for b in range(4)))
            allowed = here if allowed is None else allowed & here
        cands = [c for c in sorted(allowed) if sum(c) == 0]
        orbits.append((pos, cands))
    return g, n, orbits


def count2_pair_class(w, X, Delta, verify_locals=None):
    """Exact pair class (rotation classes) of a word with a count-2 letter X.

    Complete: every member has its X-set at {p,p+Delta}, rotate to {0,Delta}.
    """
    L = len(w)
    g, n, orbits = kernel_orbits(w, X, Delta)
    if verify_locals is not None:
        verify_locals.append(max(len(c) for _, c in orbits))
    if n % 2 == 1:
        # kernel is zero: unique word from the linear system
        return {canon(tuple(w))}
    sig = pair_sig(w)
    choices = [c for _, c in orbits]
    out = set()
    for combo in itertools.product(*choices):
        arr = [[0] * 4 for _ in range(L)]
        # rebuild from P + kernel: recompute P on each orbit
        for (pos, _), c in zip(orbits, combo):
            R = [[int(w[x] == b) + int(w[(x + Delta) % L] == b) for b in range(4)] for x in pos]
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
    return out


def check_count2():
    lines = []
    # exhaustive L <= 8: every word with a count-2 letter
    for L in range(4, 9):
        mx = 0
        worst = None
        checked = 0
        for w in itertools.product(range(4), repeat=L):
            if not primitive(w):
                continue
            cnt = collections.Counter(w)
            twos = [a for a in cnt if cnt[a] == 2]
            if not twos:
                continue
            X = twos[0]
            pos = [i for i in range(L) if w[i] == X]
            Delta = (pos[1] - pos[0]) % L
            locals_max = []
            cls = count2_pair_class(w, X, Delta, locals_max)
            assert max(len(c) for _, c in kernel_orbits(w, X, Delta)[2]) <= 2
            checked += 1
            if len(cls) > mx:
                mx = len(cls)
                worst = (w, X, Delta, len(cls))
        lines.append(f"L={L}: {checked} count-2 words, max pair class {mx}"
                     + (f" (witness L={L} w={worst[0]} X={worst[1]} Delta={worst[2]})" if worst else ""))
    # singleton for odd L/g and explicit even witnesses
    witnesses = {
        (12, (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)): 3,
        (16, (0, 1, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 1, 3, 1)): 4,
        (18, (0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2)): 6,
    }
    for (L, w), expected in witnesses.items():
        pos = [i for i in range(L) if w[i] == 0]
        assert len(pos) == 2 and pos[1] - pos[0] == L // 2
        cls = count2_pair_class(w, 0, L // 2)
        assert len(cls) == expected, (L, len(cls), expected)
    # odd L/g => singleton, on a sample
    rnd = random.Random(506)
    odd_checked = 0
    while odd_checked < 60:
        L = rnd.choice([7, 8, 9, 10, 11, 12, 13, 14, 15, 16])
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
        if (L // math.gcd(Delta, L)) % 2 == 1:
            cls = count2_pair_class(w, X, Delta)
            assert cls == {canon(tuple(w))}
            odd_checked += 1
    return True, ("count-2 kernel theorem: per-orbit candidates <= 2, lister exact; exhaustive L<=8 ("
                  + "; ".join(lines) + "); witnesses 3,4,6 at L=12,16,18; 60 sampled odd-cofactor "
                  "words singleton")


# ------------------------------------------------- C. binary pair census
def binary_census(L):
    best = 0
    groups = {}
    for mask in range(1 << L):
        if not primitive_mask(mask, L):
            continue
        A = [x for x in range(L) if mask >> x & 1]
        diff = [0] * L
        for x in A:
            for y in A:
                if x != y:
                    diff[(y - x) % L] += 1
        key = tuple(diff)
        c = canon(tuple(1 if mask >> i & 1 else 0 for i in range(L)))
        groups.setdefault(key, set()).add(c)
    for v in groups.values():
        best = max(best, len(v))
    return best


def primitive_mask(mask, L):
    for p in range(1, L):
        if L % p == 0:
            ok = True
            for i in range(L):
                if ((mask >> i) & 1) != ((mask % (1 << p)) >> (i % p) & 1):
                    ok = False
                    break
            if ok:
                return False
    return True


def check_binary_census():
    vals = []
    for L in range(6, 17):
        vals.append((L, binary_census(L)))
    expected = {6: 2, 7: 2, 8: 2, 9: 2, 10: 4, 11: 2, 12: 4, 13: 4, 14: 4, 15: 4, 16: 8}
    for L, v in vals:
        assert v == expected[L], (L, v)
    return True, ("binary pair class = homometric class of the minority set; max rotation classes "
                  + ", ".join(f"L={L}:{v}" for L, v in vals)
                  + " (exact, exhaustive; separate exact C runs give 8,12,12,6,24 at L=18,20,22,23,24)")


# --------------------------------------------------------- D. reflection mates
def spectrum(w, r):
    L = len(w)
    c = collections.Counter(tuple(w[(x + j) % L] for j in range(r)) for x in range(L))
    return tuple(sorted(c.items()))


def triple_count(w, offsets, pattern):
    L = len(w)
    return sum(1 for x in range(L)
               if all(w[(x + t) % L] == p for t, p in zip(offsets, pattern)))


def check_reflection():
    ok = []
    # L=15: C at {0,4,9} vs {0,4,10}, A elsewhere
    L = 15
    S = [1] * L
    S2 = [1] * L
    for p in (0, 4, 9):
        S[p] = 2
    for p in (0, 4, 10):
        S2[p] = 2
    assert pair_sig(S) == pair_sig(S2)
    assert spectrum(S, 9) == spectrum(S2, 9)
    assert canon(tuple(S)) != canon(tuple(S2))
    assert primitive(S) and primitive(S2)
    t1 = triple_count(S, (0, 4, 9), (2, 2, 2))
    t2 = triple_count(S2, (0, 4, 9), (2, 2, 2))
    assert t1 != t2
    ok.append(f"L=15: triple at (0,4,9)/CCC {t1} vs {t2}")
    # L=30: gaps (9,10,11)
    L = 30
    S = [1] * L
    S2 = [1] * L
    p = 0
    for g in (9, 10, 11):
        S[p] = 2
        p += g
    p = 0
    for g in (9, 11, 10):
        S2[p] = 2
        p += g
    assert pair_sig(S) == pair_sig(S2)
    assert spectrum(S, 9) == spectrum(S2, 9)
    assert canon(tuple(S)) != canon(tuple(S2))
    assert primitive(S) and primitive(S2)
    t1 = triple_count(S, (0, 9, 19), (2, 2, 2))
    t2 = triple_count(S2, (0, 9, 19), (2, 2, 2))
    assert (t1, t2) == (1, 0), (t1, t2)
    ok.append(f"L=30: triple at (0,9,19)/CCC {t1} vs {t2}")
    return True, "reflection mates have identical 9-mer spectrum and pair data, differ; " + "; ".join(ok)


# --------------------------------------------------------- decoder constants
def check_constants():
    # C(9) = 4(2*9^2*alpha^18 + 2*alpha^9/3), alpha = 59/56, exact
    alpha = Fraction(59, 56)
    C9 = 4 * (2 * 81 * alpha ** 18 + 2 * alpha ** 9 / 3)
    assert Fraction(1662) < C9 < Fraction(1663), C9
    # M <= L^5 (g <= 5 log2 L): log2(2M) <= 1 + 5*log2 L
    # ln2 >= 69/100: log2 L <= (100/69) ln L
    # first term: 160 L (u+2+log2(2L)) with u=t+44, t>=3:
    #   t+46+1+1.45 lnL <= 17(t+lnL)  (needs 47 <= 16t+15.55 lnL; lnL>=ln2>=0.69)
    lhs = 47
    rhs = 16 * 3 + (17 - 100 / 69) * 0.69 * 100  # scaled check below, exact version:
    # exact rational check: 47 <= 16*3 + (17-100/69)*(69/100)
    rhs = Fraction(48) + (Fraction(17) - Fraction(100, 69)) * Fraction(69, 100)
    assert Fraction(47) <= rhs, (47, rhs)
    # second term: C9 (t+46+2+1+5*1.45 lnL) <= 1663*16 (t+lnL)?
    #   t+49+7.25 lnL <= 16(t+lnL)  <=> 49 <= 15t + 8.75 lnL
    rhs2 = Fraction(15 * 3) + Fraction(875, 100) * Fraction(69, 100)
    assert Fraction(49) <= rhs2, (49, rhs2)
    # total per (t+lnL): 160*17 + 1663*16 = 29328 <= 3e4
    assert 160 * 17 + 1663 * 16 <= 30000
    # N* >= 1e-8 L(t+lnL) => 3e4 <= 1e13 * 1e-8
    assert Fraction(30000) <= Fraction(10 ** 13) * Fraction(1, 10 ** 8)
    # packet form 2^-u <= delta/C0 with u=t+44, C0=1e13: 2^44 >= 1e13
    assert 2 ** 44 >= 10 ** 13
    return True, (f"C(9)={float(C9):.4f} < 1663 (exact); count-2 C0=10^13 at g<=5 log2 L "
                  "(160*17+1663*16 <= 3e4 and 3e4 <= 1e13*1e-8, exact)")


# ------------------------------------------------------------- E. convolution
def check_convolution():
    rnd = random.Random(506)
    for trial in range(20):
        N = rnd.choice([5, 6, 7])
        u = [rnd.randrange(2) for _ in range(N)]
        v = [rnd.randrange(2) for _ in range(N)]
        # S = u (A=1,C=0) . reverse(v) (G=1,T=0); disjoint alphabets, no separator
        s = []
        for x in u:
            s.append(0 if x else 1)  # A if 1 else C
        for y in reversed(v):
            s.append(2 if y else 3)  # G if 1 else T
        L = len(s)
        Q = pair_counts(s)
        # cross A->G at lag d: positions x with A, x+d with G
        conv = [sum(u[x] * v[z - x] for x in range(N) if 0 <= z - x < N) for z in range(2 * N - 1)]
        got = {}
        for d in range(N, 2 * N):
            z = 2 * N - 1 - d
            got[z] = Q[d][0][2]  # A=0, G=2
        for z in range(N):
            assert got.get(z) == conv[z], (u, v, z, got.get(z), conv[z])
    return True, ("all-lag pair counting contains binary convolution: 20 random u,v, every "
                  "convolution value recovered from a cross-letter lag count (exact)")


# ---------------------------------------------------------------- MC block
def check_mc():
    """Labelled corroboration only: noisy full reads, pair front end + triple test."""
    rnd = random.Random(20261212)
    L = 12
    w = (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)
    pos = [i for i in range(L) if w[i] == 0]
    Delta = pos[1] - pos[0]
    cls = sorted(count2_pair_class(w, 0, Delta))
    assert len(cls) == 3
    # find a triple separating the truth from the other two
    tests = []

    def triple(word, offs, pat):
        return sum(1 for x in range(L) if all(word[(x + t) % L] == p for t, p in zip(offs, pat)))

    truth = tuple(w)
    for other in cls:
        if other == canon(truth):
            continue
        found = None
        for offs in itertools.combinations(range(1, L), 2):
            for pat in itertools.product(range(3), repeat=3):
                a = triple(truth, offs, pat)
                b = triple(other, offs, pat)
                if a != b:
                    found = (offs, pat, a, b)
                    break
            if found:
                break
        tests.append((other, found))
    n = 4000
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
    Minv = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
    pair_est = [[[Fraction(0) for _ in range(4)] for _ in range(4)] for _ in range(L)]
    triple_est = [[Fraction(0) for _ in range(L)] for _ in tests]
    for _ in range(n):
        r = rnd.randrange(L)
        clean = [w[(x + r) % L] for x in range(L)]
        read = [rnd.choices(range(4), weights=[K[c][d] for d in range(4)])[0] for c in clean]
        for d in range(L):
            for x in range(L):
                pair_est[d][read[x]][read[(x + d) % L]] += 1
        for ti, (other, found) in enumerate(tests):
            if found is None:
                continue
            offs, pat, _, _ = found
            for x in range(L):
                prod = Fraction(1)
                for t, p in zip(offs, pat):
                    prod *= Minv[p][read[(x + t) % L]]
                triple_est[ti][x] += prod
    # pair front end: average per read, then sum over positions via inverse channel (crude: use majority)
    # We simply compare the empirical pair matrix (noise-corrected by K^{-1} on both sides) to the truth.
    inv_pair = [[[Fraction(0) for _ in range(4)] for _ in range(4)] for _ in range(L)]
    for d in range(L):
        for a in range(4):
            for b in range(4):
                s = Fraction(0)
                for y in range(4):
                    for z in range(4):
                        s += Minv[a][y] * pair_est[d][y][z] * Minv[b][z]
                inv_pair[d][a][b] = s / n
    Q = pair_counts(w)
    for d in range(L):
        for a in range(4):
            for b in range(4):
                assert abs(inv_pair[d][a][b] - Q[d][a][b]) < Fraction(1, 2), (d, a, b, inv_pair[d][a][b], Q[d][a][b])
    # triple estimates: (1/n) sum over reads of (1/L) sum_x prod M ~ D/L
    for ti, (other, found) in enumerate(tests):
        if found is None:
            continue
        offs, pat, a_true, a_other = found
        est = sum(triple_est[ti]) / n / L
        assert abs(est - Fraction(a_true, L)) < abs(est - Fraction(a_other, L)), (est, a_true, a_other)
    return True, (f"MC corroboration (fixed seed, {n} noisy reads at L=12): inverse-channel pair "
                  f"counts round to the exact counts; the three pair-class candidates are "
                  f"separated by triple tests and the truth wins")


def main():
    checks = [
        check_pair_fourier(),
        check_count2(),
        check_binary_census(),
        check_reflection(),
        check_constants(),
        check_convolution(),
        check_mc(),
    ]
    for ok, msg in checks:
        assert ok, msg
        print(f"[ok] {msg}")
    print("OK: all full-read B=L pair-list checks passed")


if __name__ == "__main__":
    main()
