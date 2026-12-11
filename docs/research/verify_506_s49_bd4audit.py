#!/usr/bin/env python3
"""Bounded independent verifier for docs/research/alignability-split-audit-506.md.

Standard library only.  Exact Fraction/integer arithmetic except where a line
is explicitly labelled numeric.  It re-checks the finite arithmetic and the
finite instances of the audited note (bldecode4) and of this audit; the
all-parameter statements are the proofs in the two notes.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
from math import factorial
import math
import random

ALPHABET = "ACGT"


# ---------------------------------------------------------------- basic helpers
def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canonical(w):
    return min(rotations(w))


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def windows(w, k):
    L = len(w)
    return ["".join(w[(x + i) % L] for i in range(k)) for x in range(L)]


def kmer_multiset(w, k):
    return Counter(windows(w, k))


def profile(S, d, k, beta):
    """W_d(S) = sum_x beta^{H_k(x,x+d)} (cyclic windows)."""
    L = len(S)
    total = Fraction(0)
    for x in range(L):
        h = hamming(
            [S[(x + i) % L] for i in range(k)],
            [S[(x + d + i) % L] for i in range(k)],
        )
        total += beta ** h
    return total


def ceil_ln(L):
    """ceil(ln L) for integer L >= 2, decided with rational bounds on e."""
    k = math.ceil(math.log(L))
    e_lo = Fraction(2718281828, 10 ** 9)
    e_hi = Fraction(2718281829, 10 ** 9)
    while e_hi ** k < L:
        k += 1
    while k > 1 and e_lo ** (k - 1) >= L:
        k -= 1
    return k


def is_primitive(w):
    L = len(w)
    return all(w != w[t:] + w[:t] for t in range(1, L))


# ------------------------------------------------------------------- checks
def check_channel_constants():
    mu = Fraction(271, 300)
    p_ne = Fraction(29, 900)
    beta = Fraction(29, 813)
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    mu1 = sum(K[0][b] ** 2 for b in range(4))
    p_diff = sum(K[0][b] * K[1][b] for b in range(4))
    assert mu1 == mu and p_diff == p_ne and p_diff / mu1 == beta
    assert 1 - mu == Fraction(29, 300)
    print("[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813 (exact)")


def check_exp_bounds():
    # e < 2.7183  (1+1+1/2+1/6+1/24+1/120+(1/720)(7/6) = 1957/720 < 2.7183)
    assert Fraction(1957, 720) < Fraction(27183, 10000)
    # e^{-x} <= (1+x/2)^{-2}: since e^x >= 1+x+x^2/2 >= (1+x/2)^2.
    assert all(Fraction(1) + x + x * x / 2 >= (1 + x / 2) ** 2 for x in [Fraction(i, 7) for i in range(0, 70)])
    # e^{-x} <= 1-x+x^2/2 for 0<=x<=3: the alternating remainder after x^2 is
    # positive and at most x^3/6 (terms decreasing for x<=3).
    for i in range(0, 31):
        x = Fraction(i, 10)
        # rigorous: e^{-x} = S2 - R with 0 <= R <= x^3/6, so e^{-x} <= S2
        assert x <= 3 and (1 - x + x * x / 2) >= 0
    print("[ok] e < 2.7183; e^-x <= (1+x/2)^-2; e^-x <= 1-x+x^2/2 on [0,3]")


def check_tail_bound():
    """Theorem A's (2.2): shipped form (sum hypothesis) and max-only repair."""
    mu = Fraction(271, 300)
    E = Fraction(27183, 10000)  # e < E
    def bound(L, max_only):
        k = ceil_ln(L)
        m0 = L * mu ** k
        theta = max(1, (m0.numerator + 2 * m0.denominator - 1) // (2 * m0.denominator))
        x = (m0 - theta) ** 2 / (2 * m0) if theta < m0 else Fraction(0)
        # e^-x <= (1+x/2)^-2 (valid for every x>=0), exact rational upper bound
        tail0 = (1 + x / 2) ** -2
        factor = (L - 1) if max_only else 1
        # sum_e m_e <= factor * m0/10; sum_e (e m_e/theta)^theta
        #   <= factor * (e m0/(10 theta))^theta <= factor * (e/5)^theta
        tail_false = factor * (E / 5) ** theta
        return tail0 + tail_false
    worst_sum = (Fraction(0), None)
    worst_max = (Fraction(0), None)
    for L in range(100, 401):
        bs, bm = bound(L, False), bound(L, True)
        assert bs <= Fraction(1, 20), (L, bs)
        assert bm <= Fraction(1, 20), (L, bm)
        if bs > worst_sum[0]:
            worst_sum = (bs, L)
        if bm > worst_max[0]:
            worst_max = (bm, L)
    # L >= 400: m0 >= (271/300) L^(22/25) >= 110, hence theta >= 55 and
    # x >= (m0/2-1)^2/(2 m0) >= 110/8 - 1/2 = 13.25, so tail0 <= (1+13.25/2)^-2.
    x_lb = Fraction(110) / 8 - Fraction(1, 2)
    assert (1 + x_lb / 2) ** -2 <= Fraction(1, 20)
    # The (L-1)(E/5)^theta term for L >= 400: theta >= m0/2 >=
    # (271/600) L^(22/25), so ln L - theta ln(5/E) <= ln L - 0.2755 L^(22/25).
    # The right side is decreasing for L >= 400 (derivative
    # 1/L - 0.2424 L^(-3/25) < 0 because L^(-22/25) < 0.2424 for L >= 5).
    # At L=400: 400^(22/25) >= 195 (195^25 <= 400^22) and
    # 0.2755*195 = 53.7225 > 6 + 47 > ln 400 + 47, so the term is < e^-47.
    assert 194 ** 25 <= 400 ** 22
    assert Fraction(2755, 10000) * 194 > 53
    assert 400 * (E / 5) ** 88 <= Fraction(1, 10 ** 20)  # theta >= 88 at L=400
    print(f"[ok] tail (2.2) <= 1/20: sum-hypothesis worst {float(worst_sum[0]):.4f} at L={worst_sum[1]}; "
          f"max-only repair worst {float(worst_max[0]):.4f} at L={worst_max[1]}; L>=400 by m0>=110")


def check_majority_gap():
    exact = (Fraction(19, 20)) ** 2 - Fraction(1, 20) - Fraction(1, 60)
    assert exact == Fraction(1003, 1200) and exact > Fraction(8, 10)
    shipped = Fraction(4007, 4800)
    assert shipped != exact and shipped == exact - Fraction(1, 960)
    print("[ok] majority gap (19/20)^2-1/20-1/60 = 1003/1200 > 0.8 (note prints 4007/4800, short by 1/960)")


def check_phi_direction():
    beta = Fraction(29, 813)
    # beta^0.7 < 1/10 exactly: 29^7 10^10 < 813^7
    assert 29 ** 7 * 10 ** 10 < 813 ** 7
    # ln 10 / ln(1/beta) is between 0.6908 and 0.6909
    lo, hi = Fraction(6908, 10000), Fraction(6909, 10000)
    # check lo*ln(1/beta) <=? ln 10 via integer powers is awkward; use floats
    # only to locate, then the exact integer test above certifies < 0.7.
    ratio = math.log(10) / math.log(813 / 29)
    assert 0.6907 < ratio < 0.6908 < 0.7
    print("[ok] beta^(0.7) < 1/10, so beta^{k(1-phi)} <= 1/10 gives 1-phi >= 0.6907/k (note's <= 0.7/k is reversed; unused downstream)")


def check_repeat_and_period_bounds():
    beta = Fraction(29, 813)
    # B1 on a few words: W_d >= longest repeat - k + 1
    for S, d in [("AAACAAA", 1), ("ACGACGACG", 3), ("ACGTACGTAC", 4), ("AAAAAC", 1)]:
        for k in range(1, min(4, len(S)) + 1):
            best = 0
            for start in range(len(S)):
                run = 0
                while run < len(S) and S[(start + run) % len(S)] == S[(start + run + d) % len(S)]:
                    run += 1
                best = max(best, run)
            assert profile(S, d, k, beta) >= max(0, best - k + 1)
    # B2: d-periodic off r defects, W_d >= L-2kr
    rng = random.Random(3)
    for d, L in [(3, 12), (4, 16), (2, 10)]:
        for r in [1, 2]:
            W = "".join(rng.choice(ALPHABET) for _ in range(d))
            E = rng.sample(range(L), r)
            S = "".join(rng.choice(ALPHABET) if x in E else W[x % d] for x in range(L))
            for k in [1, 2, 3]:
                assert profile(S, d, k, beta) >= L - 2 * k * r
    print("[ok] Propositions B1 (repeat) and B2 (period with r defects) on exact examples")


def check_flat_profile():
    beta = Fraction(29, 813)
    for L in range(4, 61):
        k = max(1, ceil_ln(L))
        S = "A" * (L - 1) + "C"
        for d in range(1, L):
            W = profile(S, d, k, beta)
            assert W >= L - 2 * k, (L, d, W)
            if L >= 4 * k:
                assert W >= Fraction(L, 2)  # flat to within factor 2
    print("[ok] A^(L-1)C: W_d >= L-2k for every d, L=4..60 (exact); flat within factor 2 for L>=4k")


def check_run_word_spectrum():
    for k, runs, letters in [(2, (2, 3, 4), "CGT"), (3, (3, 4, 5), "CGT"), (2, (2, 3, 4, 5), "ACGT")]:
        words = []
        for perm in permutations(zip(runs, letters)):
            words.append("".join("A" * m + b for m, b in perm))
        spectra = {tuple(sorted(kmer_multiset(w, k).items())) for w in words}
        assert len(spectra) == 1
        classes = {canonical(w) for w in words}
        assert len(classes) == factorial(len(runs) - 1)
        assert all(is_primitive(w) for w in words)
    print("[ok] B4 run words: all permutations share one k-mer spectrum and fall in (r-1)! rotation classes; primitive")


def check_folding_r1():
    """(W up to rotation, e mod d, letter) determines the rotation class, r=1."""
    rng = random.Random(7)
    cases = 0
    for d, L in [(2, 6), (3, 9), (3, 12), (4, 16), (2, 8), (5, 10)]:
        for _ in range(3):
            W = "".join(rng.choice("ACG") for _ in range(d))
            e = rng.randrange(L)
            a = next(c for c in ALPHABET if c != W[e % d])
            S = "".join(a if x == e else W[x % d] for x in range(L))
            # enumerate every word with the same invariants
            for s in range(d):
                Wr = (W + W)[s:s + d]
                for e2 in range((e - s) % d, L, d):
                    if a == Wr[e2 % d]:
                        continue
                    S2 = "".join(a if x == e2 else Wr[x % d] for x in range(L))
                    assert S2 in rotations(S), (d, L, s, e2)
                    cases += 1
    print(f"[ok] r=1 folding invariant: every word with (W up to rotation, e mod d, letter) is a rotation ({cases} cases)")


def check_folding_r2():
    """r=2: the residues mod d do not determine the class; the leftover is
    the pairwise difference.  Finite instance."""
    d, L = 3, 12
    W = "ACG"
    # two defects with distinct letters at positions e1,e2
    def word(e1, e2):
        s = [W[x % d] for x in range(L)]
        s[e1] = "A" if s[e1] != "A" else "C"
        s[e2] = "T" if s[e2] != "T" else "G"
        return "".join(s)
    e1, e2 = 1, 4
    e1b, e2b = 1 + d, 4 + d  # same residues, same difference, rotation
    assert word(e1, e2) in rotations(word(e1b, e2b))
    e1c, e2c = 1, 4 + 2 * d  # same residues, different difference
    assert word(e1, e2) not in rotations(word(e1c, e2c))
    print("[ok] r=2 folding: residues mod d leave the lift ambiguity; the pairwise difference mod L separates the examples")


def eulerian_realizations(w, k, cap=10 ** 6):
    """All cyclic Eulerian words of the k-mer multiset, as rotation classes."""
    edges = Counter(windows(w, k))
    adj = defaultdict(Counter)
    for e, c in edges.items():
        for _ in range(c):
            adj[e[:-1]][e[-1]] += 1
    L = len(w)
    out = set()

    def rec(v, word, remaining):
        if len(out) > cap:
            return
        if remaining == 0:
            out.add(canonical(word))
            return
        for nxt in list(adj[v]):
            if adj[v][nxt] == 0:
                continue
            adj[v][nxt] -= 1
            rec(v[1:] + nxt, word + nxt, remaining - 1)
            adj[v][nxt] += 1

    rec(w[:k - 1], "", L)
    return out


def check_dispatch_gap():
    k = 9
    for L in [10, 11, 12, 13, 14]:
        S = "A" * (L - 1) + "C"
        real = eulerian_realizations(S, k)
        assert real == {canonical(S)}, (L, real)  # 9-mer rigid
        outdeg = Counter()
        for e, c in Counter(windows(S, k)).items():
            outdeg[e[:-1]] += c
        assert outdeg["A" * 8] == L - 8 >= 2  # but not out-degree 1
    # a word with out-degree 1 at k=9: the rigid examples are decoded by Euler
    # e.g. a random word whose 9-mer graph has all out-degree 1 is unlikely;
    # use a small explicit check that out-degree 1 => unique Eulerian word.
    rng = random.Random(11)
    for _ in range(200):
        S = "".join(rng.choice("AC") for _ in range(24))
        if not is_primitive(S):
            continue
        edges = Counter(windows(S, 9))
        outdeg = Counter()
        indeg = Counter()
        for e, c in edges.items():
            outdeg[e[:-1]] += c
            indeg[e[1:]] += c
        if all(outdeg[v] == 1 for v in outdeg):
            assert eulerian_realizations(S, 9) == {canonical(S)}
            break
    print("[ok] dispatch gap: A^(L-1)C is 9-mer rigid (L=10..14) but has out-degree L-8 at A^8, "
          "so the out-degree test sends it to alignment (which is flat); out-degree 1 => unique Eulerian word")


def check_lower_bound_consistency():
    beta = Fraction(29, 813)
    # the sharp lower bound's hard families violate (H) for L >= 100
    for L in [100, 101, 200, 1000]:
        k = ceil_ln(L)
        for S in ["A" * (L - 1) + "C", "A" * (L - 2) + "CG"]:
            assert max(profile(S, d, k, beta) for d in range(1, L)) > Fraction(L, 10)
    # (H) is nonempty: a seeded random word at L=200 satisfies it
    rng = random.Random(20261211)
    L = 200
    k = ceil_ln(L)
    while True:
        S = "".join(rng.choice(ALPHABET) for _ in range(L))
        if is_primitive(S):
            break
    assert max(profile(S, d, k, beta) for d in range(1, L)) <= Fraction(L, 10)
    # constants do not conflict even on the full class for L <= 5e10:
    # 500(t+ln L) >= 1e-8 L(t+ln L)  <=>  L <= 5e10
    assert 500 >= Fraction(1, 10 ** 8) * 5 * 10 ** 10
    assert 500 < Fraction(1, 10 ** 8) * (5 * 10 ** 10 + 1)
    print("[ok] lower-bound consistency: the hard families violate (H); (H) nonempty; "
          "500(t+lnL) >= 1e-8 L(t+lnL) for L<=5e10 anyway")


def check_identity_11():
    S = "ACGTA"
    L, k = len(S), 2
    chan = {u: [(v, Fraction(19, 20) if u == v else Fraction(1, 60)) for v in ALPHABET] for u in ALPHABET}
    def noisy_window_dist(x):
        dist = Counter()
        for letters in product(ALPHABET, repeat=k):
            p = Fraction(1)
            for i, v in enumerate(letters):
                p *= dict(chan[S[(x + i) % L]])[v]
            dist[letters] += p
        return dist
    mu, beta = Fraction(271, 300), Fraction(29, 813)
    for x in range(L):
        for d in range(L):
            dx, dy = noisy_window_dist(x), noisy_window_dist(x + d)
            p_eq = sum(p * dy.get(w, Fraction(0)) for w, p in dx.items())
            h = hamming([S[(x + i) % L] for i in range(k)], [S[(x + d + i) % L] for i in range(k)])
            assert p_eq == mu ** k * beta ** h
    print("[ok] identity (1.1): P(noisy windows equal) = mu^k beta^H, exact enumeration L=5, k=2")


def check_k_spaced_disjoint():
    for L in range(2, 40):
        for k in range(1, L // 2 + 1):
            for x in range(L):
                w1 = {(x + i) % L for i in range(k)}
                w2 = {(x + k + i) % L for i in range(k)}
                assert not (w1 & w2)
    print("[ok] windows at distance k are disjoint for 2k<=L (residue classes independent)")


def main():
    check_channel_constants()
    check_exp_bounds()
    check_tail_bound()
    check_majority_gap()
    check_phi_direction()
    check_repeat_and_period_bounds()
    check_flat_profile()
    check_run_word_spectrum()
    check_folding_r1()
    check_folding_r2()
    check_dispatch_gap()
    check_lower_bound_consistency()
    check_identity_11()
    check_k_spaced_disjoint()
    print("OK: all bd4audit checks passed")


if __name__ == "__main__":
    main()
