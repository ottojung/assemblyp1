#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-res-506.md.

Standard library and fractions only. Exact integer/Fraction arithmetic,
no randomness, no floating point in any decision. Finite checks are
evidence for the parametric statements of the note; they are not proofs.

Blocks:
  [A] ln 2 and e brackets, ln L >= 2 for L >= 10
  [B] constants of Lemma T13 and Theorems R13-C / R13-S
  [C] Lemma 5.1: exact false-match fraction and the distance polynomial
  [D] the prefer-max de Bruijn sequence of order 9 on 4 letters
  [E] a second de Bruijn sequence with the same spectrum, other rotation
  [F] toy transition reconstruction, primitivity, out13 logic
  [G] the run-swap example: equal 9-mer spectra and transitions
  [H] the multiplicity lemma on a small de Bruijn word
"""

from fractions import Fraction
from itertools import product
from math import gcd

CHECKS = 0


def ok(block, msg, cond):
    global CHECKS
    if not cond:
        raise SystemExit(f"[{block}] FAILED: {msg}")
    CHECKS += 1
    print(f"[ok] [{block}] {msg}")


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


# ---------------------------------------------------------------- [A]
def ln2_bracket(K):
    """ln 2 = sum_{k>=1} 1/(k 2^k): partial sum and upper bound."""
    lo = sum(Fraction(1, k * 2 ** k) for k in range(1, K + 1))
    # tail <= sum_{k>K} 2^-k / (K+1) = 2^-K /(K+1)
    tail = Fraction(1, (K + 1) * 2 ** K)
    return lo, lo + tail


def e_bracket(K):
    lo = sum(Fraction(1, fact(k)) for k in range(K + 1))
    # tail = sum_{j>=1} 1/(K+j)! <= (1/K!) sum_j (1/(K+1))^j = (1/K!)/K
    tail = Fraction(1, fact(K) * K)
    return lo, lo + tail


def block_A():
    lo, hi = ln2_bracket(24)
    ok("A", "69/100 < ln 2 by exact partial sum",
       Fraction(69, 100) < lo)
    ok("A", "ln 2 < 7/10 by exact partial sum + geometric tail", hi < Fraction(7, 10))
    elo, ehi = e_bracket(12)
    ok("A", "e < 68/25 by exact partial sum + tail", ehi < Fraction(68, 25))
    ok("A", "e^2 < (68/25)^2 < 10, so 10 > e^2 and ln L >= 2 for L >= 10",
       Fraction(68, 25) ** 2 < 10 and 10 > Fraction(68, 25) ** 2)
    return lo, hi


# ---------------------------------------------------------------- [B]
def T(u, L):
    b = 0
    while 2 ** b < L:
        b += 1
    return 14140 * L * (u + 1) + 9940 * L * b


def block_B(ln2_lo, ln2_hi):
    # T <= 28000 L (u + ln L): 14140 <= 13860 u + 8120 ln L at u>=3, lnL>=2
    ok("B", "14140 <= 13860*3 + 8120*2, so T <= 28000 L(u+lnL) linearly",
       14140 <= 13860 * 3 + 8120 * 2)
    ok("B", "28000 * 10^8 <= 3 * 10^12", 28000 * 10 ** 8 <= 3 * 10 ** 12)
    ok("B", "3 * 10^12 * 10^-8 = 30000 >= 28000",
       3 * 10 ** 12 // 10 ** 8 * 1 >= 28000)
    # true-pair lower tail: p = (19/20)^10, threshold 1/2, Var <= L E,
    # E <= 1 at m = 1: exponent coefficient g = d^2/(2*1 + (2/3)*d)
    p = Fraction(19, 20) ** 10
    gap = p - Fraction(1, 2)
    g = gap ** 2 / (2 + Fraction(2, 3) * gap)
    ok("B", "p - 1/2 > 0 and the true-pair exponent coefficient g >= 1/213",
       gap > 0 and g >= Fraction(1, 213))
    # false-pair exponent
    Q = 1 - Fraction(19, 20) ** 10
    d = Fraction(1, 2) - Q
    E = d ** 2 / (2 * Q + Fraction(2, 3) * d)
    ok("B", "Q < 1/2 and d = 1/2 - Q > 0", Q < Fraction(1, 2) and d > 0)
    ok("B", "14140 E >= 158 and 9940 E >= 111", 14140 * E >= 158 and 9940 * E >= 111)
    ok("B", "158(u+1) + 111 lnL >= ln2 (u+2) + 14 + lnL for u>=3, lnL>=2",
       158 * 4 + 111 * 2 >= Fraction(7, 10) * 5 + 14 + 2)
    return Q


# ---------------------------------------------------------------- [C]
def valid_dist_bruteforce(q, k, W):
    """All valid U (|U|=2k, U[1..k-1]=U[k..2k-2]) by Hamming distance to W."""
    dist = {}
    for free in product(range(q), repeat=k + 1):
        U = [0] * (2 * k)
        U[0] = free[0]
        for i in range(1, k):
            U[i] = free[i]
        for i in range(k, 2 * k - 1):
            U[i] = U[i - k + 1]
        U[2 * k - 1] = free[k]
        dd = sum(1 for i in range(2 * k) if U[i] != W[i])
        dist[dd] = dist.get(dd, 0) + 1
    return dist


def valid_dist_formula(q, k, W):
    poly = {0: 1}

    def mul(f):
        r = {}
        for a, ca in poly.items():
            for b, cb in f.items():
                if ca * cb:
                    r[a + b] = r.get(a + b, 0) + ca * cb
        return r

    poly = mul({0: 1, 1: q - 1})
    poly = mul({0: 1, 1: q - 1})
    for i in range(1, k):
        f = {0: 1, 2: q - 1} if W[i] == W[i + k - 1] else {1: 2, 2: q - 2}
        poly = mul(f)
    return poly


def block_C():
    Q = 1 - Fraction(19, 20) ** 10
    ok("C", "Lemma 5.1 exact false-match bound Q = 1-(19/20)^10 < 1/2",
       Q < Fraction(1, 2))
    ok("C", "Q > 0.4 (recorded numeric bracket)", Q > Fraction(4, 10))
    # verify V(z) = (1+(q-1)z)^10 by brute force over all 10-mers
    from math import comb
    for q in (2, 3):
        formula = {d: comb(10, d) * (q - 1) ** d for d in range(11)}
        W0 = tuple([0] * 10)
        brute = {}
        for U in product(range(q), repeat=10):
            dd = sum(1 for i in range(10) if U[i] != W0[i])
            brute[dd] = brute.get(dd, 0) + 1
        ok("C", f"distance distribution of 10-mers matches (1+{q - 1}z)^10 for q={q}",
           brute == formula)
    return Q


# ---------------------------------------------------------------- [D]
def de_bruijn_greedy(k, n, prefer_max=True):
    seen = set()
    start = (0,) * n
    seen.add(start)
    seq = list(start)
    total = k ** n
    while len(seen) < total:
        for c in (range(k - 1, -1, -1) if prefer_max else range(k)):
            w = tuple(seq[-(n - 1):]) + (c,) if n > 1 else (c,)
            if w not in seen:
                seen.add(w)
                seq.append(c)
                break
    return seq[:total]


def windows(S, k):
    L = len(S)
    return [tuple(S[i:i + k] if i + k <= L else S[i:] + S[:i + k - L])
            for i in range(L)]


def runs_of(S):
    L = len(S)
    # find a boundary
    start = 0
    for i in range(L):
        if S[i] != S[(i - 1) % L]:
            start = i
            break
    else:
        return [(S[0], L)]
    out = []
    cur = S[start]
    ln = 0
    for t in range(L):
        c = S[(start + t) % L]
        if c == cur:
            ln += 1
        else:
            out.append((cur, ln))
            cur, ln = c, 1
    out.append((cur, ln))
    return out


def primitive(S):
    L = len(S)
    # enough to check periods L/p for prime p | L
    n = L
    primes = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            primes.add(d)
            n //= d
        d += 1
    if n > 1:
        primes.add(n)
    for p in primes:
        per = L // p
        if all(S[i] == S[i % per] for i in range(L)):
            return False
    return True


def booth(S):
    n = len(S)
    ss = S + S
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = ss[i + k], ss[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = i + k + 1
        else:
            j = j + k + 1
        if i == j:
            j += 1
        k = 0
    return min(i, j)


def canon(S):
    r = booth(S)
    return S[r:] + S[:r]


def transitions(S):
    L = len(S)
    T = {}
    for i in range(L):
        e = tuple(S[i:i + 9] if i + 9 <= L else S[i:] + S[:i + 9 - L])
        j = (i + 1) % L
        f = tuple(S[j:j + 9] if j + 9 <= L else S[j:] + S[:j + 9 - L])
        T[(e, f)] = T.get((e, f), 0) + 1
    return T


def tens(S):
    """Cyclic 10-mer multiset of S (equivalently the consecutive 9-mer pairs)."""
    L = len(S)
    T = {}
    for i in range(L):
        U = tuple(S[i:i + 10] if i + 10 <= L else S[i:] + S[:i + 10 - L])
        T[U] = T.get(U, 0) + 1
    return T


def spec9(S):
    D = {}
    for w in windows(S, 9):
        D[w] = D.get(w, 0) + 1
    return D


def fold_defects(S, p):
    L = len(S)
    cols = [dict() for _ in range(p)]
    for i, c in enumerate(S):
        cols[i % p][c] = cols[i % p].get(c, 0) + 1
    defect = 0
    for col in cols:
        tot = sum(col.values())
        defect += tot - max(col.values())
    return defect


def divisors(L):
    return [d for d in range(1, L + 1) if L % d == 0]


def block_D():
    k, n = 4, 9
    L = k ** n
    S = de_bruijn_greedy(k, n, prefer_max=True)
    ok("D", "prefer-max de Bruijn length is 4^9", len(S) == L)
    W = windows(S, 9)
    ok("D", "every 9-mer occurs exactly once (support size 4^9, no repeats)",
       len(set(W)) == L and len(W) == L)
    rr = runs_of(S)
    ok("D", "all run lengths <= 9 and more than four runs",
       max(l for _, l in rr) <= 9 and len(rr) > 4)
    counts = {}
    for c in S:
        counts[c] = counts.get(c, 0) + 1
    ok("D", "letter counts are 4^8 = 65536 each",
       sorted(counts.values()) == [4 ** 8] * 4)
    # W(a) = sum over the full support: (1+3/60)^9 - 1
    Wa = Fraction(0)
    for dd in range(10):
        from math import comb
        Wa += comb(9, dd) * 3 ** dd * Fraction(1, 60) ** dd
    Wa -= 1
    ok("D", "W(a) = (21/20)^9 - 1 > 1/20 for every 9-mer a (support is full)",
       Wa == Fraction(21, 20) ** 9 - 1 and Wa > Fraction(1, 20))
    # R1mult fails
    out_nl = {}
    for w in W:
        v = w[:8]
        if w[:8] != w[1:]:
            out_nl[v] = out_nl.get(v, 0) + 1
    ok("D", "R1mult fails: vertex A^8 has three non-loop out-edges",
       out_nl[(0,) * 8] == 3 and max(out_nl.values()) > 1)
    ok("D", "S is primitive", primitive(S))
    # NP1-home fold evidence (the proof is the distinct-9-mer argument)
    bad = [p for p in divisors(L) if p <= 145 and fold_defects(S, p) == 1]
    ok("D", "no divisor p <= 145 has fold defect 1 (evidence; proof by 9-mer distinctness)",
       bad == [])
    # transitions
    T = transitions(S)
    succ = {}
    functional = True
    for (e, f), cnt in T.items():
        if e in succ and succ[e] != f:
            functional = False
        succ[e] = f
    start = next(iter(succ))
    cur, steps = start, 0
    while True:
        cur = succ[cur]
        steps += 1
        if cur == start:
            break
    ok("D", "transition map is functional and a single cycle of length L",
       functional and steps == L and len(succ) == L)
    ok("D", "all runs <= 9 < ceil(L/8), so S is not H_ACAG^bal",
       max(l for _, l in rr) <= 9 and 9 < (L + 7) // 8)
    return S


def block_E(S):
    k, n = 4, 9
    # a second de Bruijn sequence: relabel the prefer-max one (still every
    # 9-mer exactly once)
    S2 = [(c + 1) % k for c in S]
    ok("E", "relabelled de Bruijn sequence has the same 9-mer spectrum",
       set(windows(S2, 9)) == set(windows(S, 9)))
    ok("E", "the two de Bruijn sequences are not rotations (Booth)",
       canon(S) != canon(S2) and S != S2)


# ---------------------------------------------------------------- [F]
def reconstruct_from_T(T):
    succ = {e: f for (e, f) in T}
    start = next(iter(succ))
    seq = [start]
    cur = succ[start]
    while cur != start:
        seq.append(cur)
        cur = succ[cur]
    return seq


def block_F():
    S = de_bruijn_greedy(2, 4, prefer_max=True)  # length 16
    T10 = tens(S)
    succ = {}
    functional = True
    for U in T10:
        e, f = U[:9], U[1:]
        if e in succ and succ[e] != f:
            functional = False
        succ[e] = f
    start = next(iter(succ))
    seq, cur = [start], succ[start]
    while cur != start:
        seq.append(cur)
        cur = succ[cur]
    g = [w[0] for w in seq]
    ok("F", "binary de Bruijn order 4: 10-mer cycle reconstructs [S]",
       functional and canon(tuple(g)) == canon(tuple(S)))
    # non-primitive functional word (cycle)^2
    cyc = "ACGTA"
    S2 = cyc * 2
    D2 = spec9(S2)
    ok("F", "non-primitive (cycle)^2 has constant 9-mer multiplicity 2",
       set(D2.values()) == {2})
    succ2 = {}
    for U in tens(S2):
        succ2[U[:9]] = U[1:]
    start = next(iter(succ2))
    steps, cur = 0, start
    while True:
        cur = succ2[cur]
        steps += 1
        if cur == start:
            break
    ok("F", "its transition cycle is the 5-cycle, and primitivity rejects the 10-letter word",
       steps == 5 and not primitive(S2) and primitive(cyc))
    # out13 logic on the exact 10-mer support of the de Bruijn order 4
    F = set(T10.keys())
    supp = set(spec9(S).keys())
    succ3 = {}
    good = True
    for e in supp:
        fs = {U[1:] for U in F if U[:9] == e}
        if len(fs) != 1:
            good = False
            break
        succ3[e] = fs.pop()
    ok("F", "out13 logic on exact counts: every 9-mer has one successor", good)


# ---------------------------------------------------------------- [G]
def block_G():
    x, z, y, w = 12, 11, 10, 9
    S = "A" * x + "C" * y + "A" * z + "G" * w
    S2 = "A" * x + "G" * w + "A" * z + "C" * y
    ok("G", "run-swap instance: equal 9-mer spectra", spec9(S) == spec9(S2))
    ok("G", "run-swap instance: equal 10-mer multisets (transition multisets)",
       tens(S) == tens(S2))
    ok("G", "run-swap instance: not rotations, both primitive",
       canon(S) != canon(S2) and primitive(S) and primitive(S2))


# ---------------------------------------------------------------- [H]
def block_H():
    S = de_bruijn_greedy(2, 4, prefer_max=True)
    T10 = tens(S)
    D = spec9(S)
    ok("H", "de Bruijn order 4 is 9-mer-singleton: 10-mer row sums are 1",
       all(sum(c for U, c in T10.items() if U[:9] == w) == 1 for w in D))
    ok("H", "so m = 1 around the transition cycle", set(D.values()) == {1})


def main():
    ln2_lo, ln2_hi = block_A()
    block_B(ln2_lo, ln2_hi)
    block_C()
    S = block_D()
    block_E(S)
    block_F()
    block_G()
    block_H()
    print(f"OK: all x10-res checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
