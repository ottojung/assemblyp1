#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-rotcls-506.md (#506/O3, eps = 1/20).

Standard library only, exact integer arithmetic, no randomness, no floating
point in any decision.  Convention: a word is a string of '0'/'1' with
character t = letter t; a circular word of length n is read mod n.

Blocks
  A  Lemma ROT-GEN: the general rotation defect shape.
  B  Corollary ROT-PER: the period-family defect shape.
  C  Proposition ROT-PER-LOW: low-lag vanishing for the period family.
  D  Rotation classification in range: every lag-valid rotation lies in the
     q-orbit, the valid set is a balanced interval of q-multiples, and every
     lag-valid rotation has proportional spectrum.
  E  Witnesses: the extra rotation families (m = 31, 33, 35, 41), the m = 31
     non-rotation full-lag solution, and the m = 25 low-valid double swap.
  F  Lemma N10-ID: the exact n10 identity for arbitrary anagrams.
"""

import sys
from collections import Counter
from itertools import combinations, product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- core words
def make(m, d, u):
    """r, w, G, P, v from u (length d), w = u^q u[:r] of length m."""
    assert len(u) == d
    r = m % d
    w = (u * (m // d + 1))[:m]
    G = m - d
    return r, w, G, w[:G], w[G:]


def minperiod(u):
    d = len(u)
    for q in range(1, d + 1):
        if d % q == 0 and all(u[i] == u[i % q] for i in range(d)):
            return q
    return d


def n11(W, s):
    n = len(W)
    return sum(1 for j in range(n) if W[j] == '1' and W[(j + s) % n] == '1')


def n10(W, s):
    n = len(W)
    return sum(1 for j in range(n) if W[j] == '1' and W[(j + s) % n] == '0')


def defect(m, d, u, z):
    r, w, G, P, v = make(m, d, u)
    S = w + v + z
    T = w + w
    return [n11(S, s) - n11(T, s) for s in range(m)]


def lagvalid(m, d, u, z, L):
    r, w, G, P, v = make(m, d, u)
    S = w + v + z
    T = w + w
    for s in range(1, L):
        if n11(S, s) != n11(T, s):
            return False
    return True


def rot(z, k):
    G = len(z)
    return z[k % G:] + z[:k % G]


def spec(W, L):
    n = len(W)
    return Counter(tuple(W[(i + t) % n] for t in range(L)) for i in range(n))


def spec_prop(m, d, u, z, L):
    r, w, G, P, v = make(m, d, u)
    S = w + v + z
    sS, sT = spec(S, L), spec(w + w, L)
    return all(sS[x] == sT.get(x, 0) for x in set(sS) | set(sT))


def anagrams(P):
    G = len(P)
    ones = P.count('1')
    for pos in combinations(range(G), ones):
        z = ['0'] * G
        for i in pos:
            z[i] = '1'
        yield ''.join(z)


def instances(mmax, dmax):
    """All G >= L instances (5m < 6L) with m <= mmax, d <= dmax, all u."""
    for d in range(1, dmax + 1):
        for u in map(''.join, product('01', repeat=d)):
            for m in range(2 * d + 2, mmax + 1):
                for L in range(5 * m // 6 + 1, m):
                    if m - d < L:
                        continue
                    yield m, L, d, u


# ---------------------------------------------------------------------- blocks
def block_A():
    """ROT-GEN: for z = rot_k(P), b = A - X is
    Delta on [0,d), f_{k mod d}(t) on t < G-k, f_{(k-r) mod d}(t) on t >= G-k,
    where f_s(t) = p[t+s] - p[t]."""
    cases = 0
    for m, L, d, u in instances(14, 6):
        r, w, G, P, v = make(m, d, u)
        p = (u * (m + d))[: m + d]
        Delta = [int(p[i + r]) - int(p[i]) for i in range(d)]
        for k in range(G):
            z = rot(P, k)
            A, X = v + z, w
            b = [int(A[j]) - int(X[j]) for j in range(m)]
            pred = [Delta[j] for j in range(d)]
            for t in range(G):
                s = k % d if t < G - k else (k - r) % d
                pred.append(int(p[t + s]) - int(p[t]))
            check(b == pred, f"ROT-GEN m={m} d={d} u={u} k={k}")
            cases += 1
    return cases


def block_B():
    """ROT-PER: for k in the q-orbit (0 < k <= G), b is Delta on [0,d),
    zero on [d,m-k) and -Delta (period d) on the tail [m-k,m)."""
    cases = 0
    for m, L, d, u in instances(14, 6):
        r, w, G, P, v = make(m, d, u)
        q = minperiod(u)
        p = (u * (m + d))[: m + d]
        Delta = [int(p[i + r]) - int(p[i]) for i in range(d)]
        for k in range(1, G + 1):
            if k % q:
                continue
            z = rot(P, k)
            A, X = v + z, w
            b = [int(A[j]) - int(X[j]) for j in range(m)]
            pred = [0] * m
            for j in range(d):
                pred[j] = Delta[j]
            for t in range(k):
                pred[m - k + t] = -Delta[t % d]
            check(b == pred, f"ROT-PER m={m} d={d} u={u} k={k}")
            # Q_s pieces: 1_{s<d}T_s + 1_{s<k} sum_{t<k-s} Delta_t Delta_{t+s}
            #              - 1_{s>G-k} TOP_{m-k-s}
            for s in range(1, m - k + 1):
                Q = sum(b[j] * b[j + s] for j in range(m - s))
                T_s = sum(Delta[t + s] * Delta[t] for t in range(d - s)) if s < d else 0
                tail = sum(Delta[t % d] * Delta[(t + s) % d] for t in range(k - s)) if s < k else 0
                g = m - k - s
                TOP = sum(Delta[t + g] * Delta[t] for t in range(d - g)) if 0 <= g < d else 0
                check(Q == T_s + tail - TOP, f"ROT-PER Q m={m} d={d} u={u} k={k} s={s}: {Q} vs {T_s + tail - TOP}")
            cases += 1
    return cases


def block_C():
    """ROT-PER-LOW: for k in the q-orbit, 0 < k <= G/2, D_s = 0 for s <= G-k."""
    cases = 0
    for m, L, d, u in instances(16, 5):
        r, w, G, P, v = make(m, d, u)
        q = minperiod(u)
        for k in range(1, G // 2 + 1):
            if k % q:
                continue
            D = defect(m, d, u, rot(P, k))
            check(all(D[s] == 0 for s in range(1, G - k + 1)),
                  f"ROT-PER-LOW m={m} d={d} u={u} k={k}")
            cases += 1
    return cases


def block_D():
    """Rotation classification in range: the q-orbit condition, the balanced
    interval form of the valid set, and spectrum for valid words."""
    cases = 0
    for m, L, d, u in instances(20, 5):
        r, w, G, P, v = make(m, d, u)
        q = minperiod(u)
        valid = [k for k in range(G) if lagvalid(m, d, u, rot(P, k), L)]
        # (i) every valid rotation is a q-orbit rotation (balanced form)
        check(all(min(k, G - k) % q == 0 for k in valid),
              f"q-orbit m={m} L={L} d={d} u={u} valid={valid}")
        # (ii) the balanced offsets form {0, q, ..., t q}
        kb = sorted({min(k, G - k) for k in valid})
        if kb:
            check(kb == list(range(0, kb[-1] + 1, q)),
                  f"interval m={m} L={L} d={d} u={u} {kb}")
        cases += 1
        # (iii) spectrum for every valid rotation
        for k in valid:
            check(spec_prop(m, d, u, rot(P, k), L),
                  f"spec m={m} L={L} d={d} u={u} k={k}")
            cases += 1
    return cases



# --------------------------------------------- exact bitmask form (block D2)
def word_to_int(s):
    x = 0
    for t, ch in enumerate(s):
        if ch == '1':
            x |= 1 << t
    return x


def rotr_int(x, n, s):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def n11_int(x, n, s):
    return bin(x & rotr_int(x, n, s)).count('1')


def defect_int(m, d, u, z):
    r, w, G, P, v = make(m, d, u)
    n = 2 * m
    wi, vi, zi = word_to_int(w), word_to_int(v), word_to_int(z)
    S = wi | (vi << m) | (zi << (m + d))
    T = wi | (wi << m)
    return [n11_int(S, n, s) - n11_int(T, n, s) for s in range(m)]


def block_D2():
    """Bitmask form of block D over a wider range: m <= 40, d <= 8, all u.
    The same three structural claims (q-orbit, balanced interval, spectrum)."""
    cases = 0
    for d in range(1, 9):
        for u in map(''.join, product('01', repeat=d)):
            q = minperiod(u)
            for m in range(2 * d + 2, 41):
                for L in range(5 * m // 6 + 1, m):
                    G = m - d
                    if G < L:
                        continue
                    r, w, G, P, v = make(m, d, u)
                    valid = []
                    for k in range(G):
                        z = rot(P, k)
                        D = defect_int(m, d, u, z)
                        if all(D[s] == 0 for s in range(1, L)):
                            valid.append(k)
                            check(spec_prop(m, d, u, z, L),
                                  f"D2 spec m={m} L={L} d={d} u={u} k={k}")
                    kb = sorted({min(k, G - k) for k in valid})
                    check(all(x % q == 0 for x in kb),
                          f"D2 q-orbit m={m} L={L} d={d} u={u} {kb}")
                    check(not kb or kb == list(range(0, kb[-1] + 1, q)),
                          f"D2 interval m={m} L={L} d={d} u={u} {kb}")
                    cases += 1
    return cases


def block_E():
    """Displayed witnesses."""
    cases = 0
    # (i) extra rotation families beyond the end-swap orbit
    fam = [
        (31, 26, 4, '1010', [0, 2, 25]),
        (33, 28, 2, '10', [0, 2, 4, 27, 29]),
        (33, 28, 4, '1010', [0, 2, 27]),
        (35, 30, 2, '10', [0, 2, 4, 29, 31]),
        (41, 35, 2, '10', [0, 2, 4, 35, 37]),
        (41, 36, 2, '10', [0, 2, 4, 35, 37]),
    ]
    for (m, L, d, u, expect) in fam:
        r, w, G, P, v = make(m, d, u)
        check(5 * m < 6 * L and G >= L, f"regime {m} {L} {d}")
        valid = [k for k in range(G) if lagvalid(m, d, u, rot(P, k), L)]
        check(valid == expect, f"witness set m={m} L={L} d={d} u={u}: {valid}")
        for k in valid:
            check(spec_prop(m, d, u, rot(P, k), L), f"witness spec {m} {k}")
            cases += 1
        check(any(min(k, G - k) not in (0, d) for k in valid),
              f"witness outside end-swap orbit {m} {L} {d}")
        cases += 2
    # (ii) the m = 31 non-rotation full-lag solution
    m, L, d, u = 31, 26, 2, '10'
    z = '01101010101010101010101010110'
    r, w, G, P, v = make(m, d, u)
    check(5 * m < 6 * L and G >= L and len(z) == G, "nonrot regime")
    check(sorted(z) == sorted(P), "nonrot anagram")
    check(not any(z == rot(P, k) for k in range(G)), "nonrot is not a rotation")
    D = defect(m, d, u, z)
    check(all(D[s] == 0 for s in range(1, L)), "nonrot full lags")
    check(spec_prop(m, d, u, z, L), "nonrot spectrum")
    S = w + v + z
    check(minperiod(S) == 2 * m, "nonrot S primitive")
    check(sum(1 for t in range(G) if z[t] != P[t]) == 4, "nonrot hamming")
    check(sum(1 for i in range(m) if all(w[(i + t) % m] == P[t] for t in range(G))) == 2,
          "nonrot P count")
    cases += 8
    # (iii) the m = 25 low-valid double swap
    m, L, d, u = 25, 21, 4, '1010'
    r, w, G, P, v = make(m, d, u)
    cap = min(L - 1, G - d)
    Vlow = [z for z in anagrams(P)
            if all(defect(m, d, u, z)[s] == 0 for s in range(1, cap + 1))]
    check(sorted(Vlow) == sorted(['101010101010101011010',
                                 '101010101010101010110',
                                 '101010101010101010101',
                                 '011010101010101010110',
                                 '011010101010101010101',
                                 '010110101010101010101']), "m=25 V_low")
    check(len(Vlow) == 6, "m=25 V_low size")
    z = '011010101010101010110'
    D = defect(m, d, u, z)
    check(all(D[s] == 0 for s in range(1, cap + 1)), "m=25 low valid")
    check([(s, D[s]) for s in (18, 19, 20)] == [(18, 1), (19, -2), (20, 3)],
          "m=25 top failures")
    check(not lagvalid(m, d, u, z, L), "m=25 not full valid")
    Vfull = [z for z in anagrams(P) if lagvalid(m, d, u, z, L)]
    check(Vfull == [P], "m=25 V_full = {P}")
    check(sum(1 for i in range(m) if all(w[(i + t) % m] == P[t] for t in range(G))) == 3,
          "m=25 P count")
    cases += 8
    return cases


def block_F():
    """N10-ID: D_s = n10(w,s) - n10(B,s) - sum_{i<s} w_{m-s+i}(w_i - B_i)."""
    cases = 0
    for m, L, d, u in instances(12, 4):
        r, w, G, P, v = make(m, d, u)
        for z in anagrams(P):
            B = v + z
            D = defect(m, d, u, z)
            for s in range(1, m):
                rhs = n10(w, s) - n10(B, s) - sum(
                    int(w[(m - s + i) % m]) * (int(w[i]) - int(B[i]))
                    for i in range(s))
                check(D[s] == rhs, f"N10 m={m} d={d} u={u} z={z} s={s}")
                cases += 1
    return cases


def main():
    counts = {}
    for name, fn in [('A', block_A), ('B', block_B), ('C', block_C),
                     ('D', block_D), ('D2', block_D2), ('E', block_E), ('F', block_F)]:
        before = CHECKS
        fn()
        counts[name] = CHECKS - before
    print('blocks: ' + ' '.join(f'{k}:{v}' for k, v in counts.items()))
    print(f'{CHECKS} checks')
    print('OK')


if __name__ == '__main__':
    sys.exit(main())
