#!/usr/bin/env python3
"""Bounded verifier for docs/research/alignability-split-full-read-506.md.

Standard library only.  Exact Fraction/integer arithmetic except where a
line is explicitly labelled numeric.  It checks the finite arithmetic and
the finite instances of the note; the all-parameter statements are proofs.
"""

from fractions import Fraction
from itertools import product, permutations
from math import comb
from collections import Counter
import random

ALPHABET = "ACGT"


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def windows(w, k):
    L = len(w)
    return ["".join(w[(x + i) % L] for i in range(k)) for x in range(L)]


def kmer_multiset(w, k):
    return Counter(windows(w, k))


def profile(S, d, k, beta):
    """W_d(S) = sum_x beta^{H_k(x,x+d)}."""
    L = len(S)
    total = Fraction(0)
    for x in range(L):
        h = hamming(
            [S[(x + i) % L] for i in range(k)],
            [S[(x + d + i) % L] for i in range(k)],
        )
        total += beta ** h
    return total


def upper_exp_neg(x):
    """Rational upper bound for exp(-x), x >= 0 (exact Fraction input)."""
    candidates = [(1 + x / 2) ** -2]
    if x <= 3:
        candidates.append(1 - x + x * x / 2)
    if x <= 2:
        candidates.append(1 - x + x * x / 2 - x ** 3 / 6)
    return min(c for c in candidates if c > 0)


def ceil_ln(L):
    """ceil(ln L) for integer L >= 2, decided with rational bounds on e."""
    import math

    k = math.ceil(math.log(L))
    # exact decision using e_lo < e < e_hi
    e_lo = Fraction(2718281828, 10 ** 9)
    e_hi = Fraction(2718281829, 10 ** 9)
    while e_hi ** k < L:
        k += 1
    while k > 1 and e_lo ** (k - 1) >= L:
        k -= 1
    return k


def main():
    mu = Fraction(271, 300)
    p_ne = Fraction(29, 900)
    beta = Fraction(29, 813)
    E = Fraction(27183, 10000)  # e < 2.7183

    # ---- 1. channel constants ------------------------------------------------
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
    mu1 = sum(K[0][b] ** 2 for b in range(4))
    p_diff = sum(K[0][b] * K[1][b] for b in range(4))
    assert mu1 == mu and p_diff == p_ne and p_diff / mu1 == beta
    assert 1 - mu == Fraction(29, 300)
    print("[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813 (exact)")

    # ---- 2. e < 2.7183 and the rational bounds used for ceil(ln L) -----------
    # e = sum 1/j! < 1+1+1/2+1/6+1/24+1/120 + (1/720)*(1/(1-1/7)) = 1957/720
    assert Fraction(1957, 720) < E
    partial = sum(Fraction(1, __import__("math").factorial(j)) for j in range(14))
    remainder = Fraction(14, 13 * __import__("math").factorial(13))
    assert Fraction(2718281828, 10 ** 9) < partial
    assert partial + remainder < Fraction(2718281829, 10 ** 9)
    print("[ok] e < 2.7183 and 2.718281828 < e < 2.718281829 (exponential series, exact)")

    # ---- 3. convexity of beta^h ----------------------------------------------
    for h in range(1, 12):
        second = beta ** (h + 1) - 2 * beta ** h + beta ** (h - 1)
        assert second == beta ** (h - 1) * (beta - 1) ** 2 and second > 0
    print("[ok] beta^h strictly convex: second difference = beta^(h-1)(beta-1)^2 > 0")

    # ---- 4. beta^0.7 < 1/10 ---------------------------------------------------
    # beta^(7/10) < 10^(-1)  <=>  (29/813)^7 * 10^10 < 813^7
    assert 29 ** 7 * 10 ** 10 < 813 ** 7
    print("[ok] beta^(7/10) < 1/10  (29^7 * 10^10 < 813^7, exact integers)")

    # ---- 5. tail bound (2.2) for L in [100, 400] and monotonicity -------------
    worst = (Fraction(0), None)
    for L in range(100, 401):
        k = ceil_ln(L)
        m0 = L * mu ** k
        theta = max(1, (m0.numerator + 2 * m0.denominator - 1) // (2 * m0.denominator))
        x = (m0 - theta) ** 2 / (2 * m0) if theta < m0 else Fraction(0)
        tail0 = upper_exp_neg(x)
        tail_false = (E * (m0 / 10) / theta) ** theta
        bound = tail0 + tail_false
        assert bound <= Fraction(1, 20), (L, bound)
        if bound > worst[0]:
            worst = (bound, L)
    print(f"[ok] tail bound (2.2) <= 1/20 for L=100..400 (exact Fractions; worst {float(worst[0]):.4f} at L={worst[1]})")

    # monotonicity for L >= 400: m0 >= (271/300) L^(89728/100000)
    # >= (271/300) L^(22/25) >= 96, and the bound is decreasing in m0.
    assert 400 ** 22 * 271 ** 25 >= 110 ** 25 * 300 ** 25
    m0_lb = Fraction(110)
    theta = 55
    x = (m0_lb - theta) ** 2 / (2 * m0_lb)
    assert upper_exp_neg(x) + (E * (m0_lb / 10) / theta) ** theta <= Fraction(1, 20)
    print("[ok] for L>=400: m0 >= (271/300) L^(22/25) >= 110 and the bound is decreasing (exact)")

    # ---- 6. flat profile of A^(L-1)C ------------------------------------------
    for L in range(4, 61):
        k = ceil_ln(L) if L >= 2 else 1
        k = max(1, k)
        S = "A" * (L - 1) + "C"
        for d in range(1, L):
            W = profile(S, d, k, beta)
            assert W >= L - 2 * k, (L, d, W)
    print("[ok] A^(L-1)C: W_d >= L-2k for every d, L=4..60 (exact)")

    # ---- 7. repeat and period bounds -----------------------------------------
    for (S, d) in [("AAACAAA", 1), ("ACGACGACG", 3), ("ACGTACGTAC", 4)]:
        k = 2
        m = 0
        x = 0
        # longest repeat at shift d
        best = 0
        for start in range(len(S)):
            run = 0
            while run < len(S) and S[(start + run) % len(S)] == S[(start + run + d) % len(S)]:
                run += 1
            best = max(best, run)
        assert profile(S, d, k, beta) >= max(0, best - k + 1)
    # d-periodic with r defects
    S = ("ACG" * 4)[:11] + "T"  # length 12, period 3 except one defect
    d, k = 3, 2
    W = profile(S, d, k, beta)
    assert W >= 12 - 2 * k * 1
    print("[ok] repeat bound W_d >= m and period bound W_d >= L-2kr on examples (exact)")

    # ---- 8. run-word spectrum ambiguity: r! classes ---------------------------
    for k, runs, letters in [(2, (2, 3, 4), "CGT"), (3, (3, 4, 5), "CGT")]:
        words = []
        for perm in permutations(zip(runs, letters)):
            w = "".join("A" * m + b for m, b in perm)
            words.append(w)
        spectra = {tuple(sorted(kmer_multiset(w, k).items())) for w in words}
        assert len(spectra) == 1
        classes = {min(rotations(w)) for w in words}
        assert len(classes) == 2  # (r-1)! = 2 cyclic orders for r = 3
    print("[ok] run words: 6 permutations share one k-mer spectrum and lie in (r-1)!=2 rotation classes")

    # ---- 9. folding invariant for r=1 ----------------------------------------
    rng = random.Random(7)
    for d, L in [(2, 6), (3, 12), (2, 8), (4, 16), (3, 9)]:
        assert L % d == 0
        W = "".join(rng.choice(ALPHABET) for _ in range(d))
        e = rng.randrange(L)
        a = next(c for c in ALPHABET if c != W[e % d])
        S = "".join(a if x == e else W[x % d] for x in range(L))
        # every word with the period word rotated by s and the defect moved
        # by -s (mod d) is a rotation of S (rotation by u = s + jd)
        for s in range(d):
            Wr = (W + W)[s:s + d]
            for e2 in range((e - s) % d, L, d):
                if a == Wr[e2 % d]:
                    continue  # would be the pure periodic (non-primitive) word
                S2 = "".join(a if x == e2 else Wr[x % d] for x in range(L))
                assert S2 in rotations(S), (d, L, s, e2)
    print("[ok] r=1 folding: (W up to rotation, e mod d, letter) determines the rotation class")

    # ---- 10. A^(L-1)C: k-mer multiset realizations are rotations, L<=9 -------
    for L in range(2, 10):
        k = min(3, L)
        S = "A" * (L - 1) + "C"
        target = kmer_multiset(S, k)
        for tup in product(ALPHABET, repeat=L):
            w = "".join(tup)
            if kmer_multiset(w, k) == target:
                assert w in rotations(S), (L, w)
    print("[ok] A^(L-1)C: every word with the same cyclic k-mer multiset is a rotation, L<=9")

    # ---- 11. identity (1.1): P(noisy windows equal) = mu beta^H ---------------
    # exact enumeration of noisy window pairs for a small word
    S = "ACGTA"
    L, k = len(S), 2
    chan = {
        u: [(v, Fraction(19, 20) if u == v else Fraction(1, 60)) for v in ALPHABET]
        for u in ALPHABET
    }

    def noisy_window_dist(x):
        dist = Counter()
        for letters in product(ALPHABET, repeat=k):
            p = Fraction(1)
            for i, v in enumerate(letters):
                p *= dict(chan[S[(x + i) % L]])[v]
            dist[letters] += p
        return dist

    for x in range(L):
        for d in range(L):
            dist_x = noisy_window_dist(x)
            dist_y = noisy_window_dist(x + d)
            p_eq = sum(p * dist_y.get(w, Fraction(0)) for w, p in dist_x.items())
            h = hamming(
                [S[(x + i) % L] for i in range(k)],
                [S[(x + d + i) % L] for i in range(k)],
            )
            assert p_eq == mu ** k * beta ** h
    print("[ok] identity (1.1) checked by exact enumeration (L=5, k=2, all x,d)")

    # ---- 12. k-spaced windows are disjoint ------------------------------------
    for L in range(2, 30):
        for k in range(1, L // 2 + 1):
            for x in range(L):
                w1 = {(x + i) % L for i in range(k)}
                w2 = {(x + k + i) % L for i in range(k)}
                assert not (w1 & w2)
    print("[ok] windows at distance k are disjoint (so residue classes are independent)")

    # ---- 13. end-to-end seeded simulation at L=200 ----------------------------
    rng = random.Random(12345)
    L = 200
    k = ceil_ln(L)

    def random_primitive(L):
        while True:
            S = "".join(rng.choice(ALPHABET) for _ in range(L))
            if all(S != S[t:] + S[:t] for t in range(1, L)):
                return S

    def noisy_read(S):
        L = len(S)
        R = rng.randrange(L)
        out = []
        for x in range(L):
            c = S[(R + x) % L]
            if rng.random() < 0.05:
                out.append(rng.choice([b for b in ALPHABET if b != c]))
            else:
                out.append(c)
        return "".join(out)

    S = random_primitive(L)
    assert max(profile(S, d, k, beta) for d in range(1, L)) <= Fraction(L, 10)
    t = 3
    n = int(500 * (t + __import__("math").log(L)))
    reads = [noisy_read(S) for _ in range(n)]
    ref = reads[0]
    index = {}
    for y in range(L):
        index.setdefault("".join(ref[(y + i) % L] for i in range(k)), []).append(y)
    counts = [Counter() for _ in range(L)]
    correct = 0
    for Z in reads:
        votes = [0] * L
        for x in range(L):
            w = "".join(Z[(x + i) % L] for i in range(k))
            for y in index.get(w, ()):
                votes[(x - y) % L] += 1
        d = max(range(L), key=lambda i: (votes[i], -i))
        for x in range(L):
            counts[(x - d) % L][Z[x]] += 1
        if d == 0:
            correct += 1
    consensus = "".join(max(c, key=lambda a: (c[a], a)) for c in counts)
    assert consensus in rotations(S), "seeded simulation failed"
    print(f"[ok] seeded end-to-end simulation L={L}, n={n}: recovered the class "
          f"({correct}/{n} reads at the reference offset)")

    print("OK: all bldecode4 checks passed")


if __name__ == "__main__":
    main()
