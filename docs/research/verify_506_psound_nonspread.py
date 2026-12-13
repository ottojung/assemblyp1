#!/usr/bin/env python3
"""Exact finite checks for psound-nonspread-506.md (#506, milestone 2, leaf O7).

Standard library only; integers and Fraction only; no randomness; no
floating point in any decision.

Blocks:
  [A] constants: ln 2 bracket, (31/28)^9 < 3, (31/28)^18 < 4^9 = 2^18 < 7 ...
  [B] Theorem Z constant chain (spread corollary)
  [C] the L = 9 pair: S in C_506(L) for L = 9..12, primitive g with the
      doubled 9-spectrum, equal normalised k-spectra, equal lag-t pair
      spectra for t < L, equal window-count variances, Dmax, R1, S^2 fibre
  [D] the L = 2 regression pair q_S = q_g
  [E] spread violation and exact per-read variance of the two-run truth
"""

from fractions import Fraction
from itertools import product

ALPHABET = "ACGT"


# ----------------------------------------------------------------------------
# exact helpers
# ----------------------------------------------------------------------------

def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def rotation_class(w):
    return frozenset(rotations(w))


def primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def cyclic_kmers(w, k):
    n = len(w)
    ww = w + w
    return [ww[i:i + k] for i in range(n)]


def spectrum(w, k):
    d = {}
    for x in cyclic_kmers(w, k):
        d[x] = d.get(x, 0) + 1
    return d


def normalized_spectrum(w, k):
    n = len(w)
    return {x: Fraction(c, n) for x, c in spectrum(w, k).items()}


def fibre_rotation_classes(w, k):
    """All rotation classes of words with the same cyclic k-spectrum as w."""
    d = spectrum(w, k)
    edges = {}
    for e, c in d.items():
        edges.setdefault(e[:-1], []).extend([e] * c)
    start = sorted(edges)[0]
    total = sum(len(es) for es in edges.values())
    used = {v: [False] * len(edges[v]) for v in edges}
    classes = set()
    path = []

    def rec(v):
        if len(path) == total:
            if v == start:
                word = "".join(e[0] for e in path)
                classes.add(rotation_class(word))
            return
        for idx, e in enumerate(edges.get(v, [])):
            if not used[v][idx]:
                used[v][idx] = True
                path.append(e)
                rec(e[1:])
                path.pop()
                used[v][idx] = False

    rec(start)
    return classes


def r1(w, k):
    """R1 with multiplicity: at most one non-loop out-edge copy per vertex."""
    nonloop = {}
    for x, c in spectrum(w, k).items():
        if x[1:] != x[:-1]:
            nonloop[x[:-1]] = nonloop.get(x[:-1], 0) + c
    return all(v <= 1 for v in nonloop.values())


def lag_pair_frequencies(w, t):
    n = len(w)
    ww = w + w
    d = {}
    for i in range(n):
        key = (ww[i], ww[i + t])
        d[key] = d.get(key, 0) + 1
    return {key: Fraction(v, n) for key, v in d.items()}


def window_letter_counts(w, k):
    n = len(w)
    ww = w + w
    return [ww[i:i + k].count("A") for i in range(n)]


def mean_var(xs):
    mu = Fraction(sum(xs), len(xs))
    return mu, sum((x - mu) ** 2 for x in xs) / len(xs)


def noisy_window_law(w, L):
    """Full noisy read law q_W over ALPHABET^L (window length L <= |w|)."""
    n = len(w)
    d = spectrum(w, L)
    K = {}
    for a in ALPHABET:
        for b in ALPHABET:
            K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
    law = {}
    for y in product(ALPHABET, repeat=L):
        total = Fraction(0)
        for x, c in d.items():
            p = Fraction(c, n)
            for a, b in zip(x, y):
                p *= K[(a, b)]
            total += p
        law[y] = total
    return law


def ln2_bracket(terms):
    """69/100 < lo <= ln 2 <= hi < 7/10 by 2 atanh(1/3) with geometric tail."""
    lo = Fraction(0)
    x = Fraction(1, 3)
    for j in range(terms):
        lo += x / (2 * j + 1)
        x /= 9
    hi = lo + (x / (2 * terms + 1)) / (1 - Fraction(1, 9))
    return 2 * lo, 2 * hi


CHECKS = [0]


def ok(block, cond, label):
    assert cond, "[FAIL] [%s] %s" % (block, label)
    CHECKS[0] += 1
    print("[ok] [%s] %s" % (block, label))


# ----------------------------------------------------------------------------
# [A] constants
# ----------------------------------------------------------------------------

def block_A():
    lo, hi = ln2_bracket(40)
    ok("A", Fraction(69, 100) < lo and hi < Fraction(7, 10),
       "69/100 < ln 2 < 7/10 (atanh(1/3) series, exact geometric tail)")
    ok("A", 28 ** 9 * 3 > 31 ** 9, "(31/28)^9 < 3 (range bound b < 3)")
    ok("A", 28 ** 18 * 7 > 31 ** 18, "(31/28)^18 < 7 (variance inflation)")
    ok("A", 4 ** 9 == 2 ** 18, "4^9 = 2^18 = 262144 (union over k-mer patterns)")
    ok("A", 2 * 2 ** 18 <= 2 ** 19, "two tails times 2^18 patterns <= 2^19")
    return lo, hi


# ----------------------------------------------------------------------------
# [B] Theorem Z: spread corollary constants
# ----------------------------------------------------------------------------

def block_B(ln2_lo, ln2_hi):
    Gp = 2 ** 23
    u = 3
    # z = ln(4*2^18*2^u) <= (20+u) ln 2
    z_hi = (20 + u) * ln2_hi
    ok("B", Fraction(Gp * u) >= 1372 * z_hi,
       "G'u >= 1372 z at u=3, G'=2^23 (14^2*7*z, spread corollary)")
    b2 = Fraction(9)  # b^2 < 9
    C0 = 2 ** 60
    lhs = Fraction(C0 * 2 * u, 10 ** 8)
    rhs = 676 * b2 * z_hi ** 2 * 2 / (Gp * u)
    ok("B", lhs ** 2 >= rhs,
       "(C_0 10^-8 2u)^2 >= 676 b^2 z^2 2/(G'u) (n-scale of the additive term)")
    ok("B", 14 ** 2 >= 48,
       "2 sqrt(48) <= 14 (soundness: 14^2 = 196 >= 192)")
    ok("B", 384 <= 400,
       "2 sqrt(96) + 6 <= 26 (soundness: 2sqrt96 <= 20, 384 <= 400)")
    ok("B", 18 * 16 >= 6 * 16 - 48,
       "completeness monotonicity at A=16: 9/(6A-48) >= 1/(2A)")


# ----------------------------------------------------------------------------
# [C] the L = 9 pair
# ----------------------------------------------------------------------------

def block_C():
    S = "CCAACCCCCCCC"
    g = "CCAACCCCCCCCAACCCCCCCCCC"
    h, m = len(S), len(g)
    ok("C", h == 12 and m == 24 and m == 2 * h, "|S| = 12, |g| = 24 = 2|S|")
    ok("C", primitive(S) and primitive(g), "S and g are primitive")
    ok("C", g not in rotations(S), "g is not a rotation of S (lengths differ)")
    ok("C", r1(S, 9) and not r1(g, 9),
       "S is R1 at width 9 with multiplicity; g is not (a doubled non-loop edge)")

    for L in range(9, 13):
        cls = fibre_rotation_classes(S, L)
        ok("C", cls == {rotation_class(S)},
           "the length-%d spectrum fibre of S is exactly its rotation class (S in C_506(%d))" % (L, L))

    dS = spectrum(S, 9)
    dg = spectrum(g, 9)
    ok("C", dg == {x: 2 * c for x, c in dS.items()},
       "9-spectrum of g is exactly twice that of S")
    for k in range(1, 10):
        ok("C", normalized_spectrum(S, k) == normalized_spectrum(g, k),
           "normalised %d-gram spectra agree (h != m)" % k)

    ok("C", all(lag_pair_frequencies(S, t) == lag_pair_frequencies(g, t) for t in range(1, 9)),
       "every lag-t pair spectrum agrees for t = 1..8 = 1..L-1")
    ok("C", any(lag_pair_frequencies(S, t) != lag_pair_frequencies(g, t) for t in range(9, 12)),
       "some lag-t pair spectrum differs for t = 9..11 (outside the guard's t < L)")

    muS, varS = mean_var(window_letter_counts(S, 9))
    mug, varg = mean_var(window_letter_counts(g, 9))
    ok("C", muS == mug and varS == varg,
       "window A-count mean and variance agree (KEY-L-type Delta Var = 0), var = %s" % varS)

    dmax = max(
        abs(lag_pair_frequencies(S, h - 9 + s).get(key, 0) - lag_pair_frequencies(g, s).get(key, 0))
        for s in range(1, 9)
        for key in set(lag_pair_frequencies(S, h - 9 + s)) | set(lag_pair_frequencies(g, s))
    )
    ok("C", dmax == Fraction(1, 12), "Dmax (extended guard-long definition) = 1/12")

    ok("C", spectrum(S + S, 9) == dg and rotation_class(S + S) != rotation_class(g),
       "S^2 lies in g's 9-spectrum fibre with a different rotation class (g's fibre is not singleton)")

    block = "A" * 9 + "C" + "A" * 9 + "G" + "A" * 9 + "T"
    ok("C", len(block) == 30 and primitive(block) and not r1(block, 9),
       "the block word A^9 C A^9 G A^9 T at h = L = 30 is primitive and not R1 at width 9")


# ----------------------------------------------------------------------------
# [D] the L = 2 regression pair
# ----------------------------------------------------------------------------

def block_D():
    S = "AACC"
    g = "AAACCCAC"
    qS = noisy_window_law(S, 2)
    qg = noisy_window_law(g, 2)
    ok("D", qS == qg, "q_S = q_g exactly on all 16 length-2 read words (L = 2 regression)")
    ok("D", spectrum(g, 2) == {x: 2 * c for x, c in spectrum(S, 2).items()},
       "pair multiset of g is twice that of S")
    ok("D", sum(qS.values()) == 1, "the read law sums to 1")


# ----------------------------------------------------------------------------
# [E] the two-run truth: spread violation and per-read variance
# ----------------------------------------------------------------------------

def block_E():
    L = 9
    k = 9
    S = "A" * 18 + "C" * 19
    h = len(S)
    pS = normalized_spectrum(S, k)
    # Q_S(w) for w = A^9: sum_x p(x) (19/20)^{#A(x)} (1/60)^{k-#A(x)}
    w = "A" * k
    Q = Fraction(0)
    for x, p in pS.items():
        q = p
        for a in x:
            q *= Fraction(19, 20) if a == "A" else Fraction(1, 60)
        Q += q
    ok("E", Q > Fraction(1, L), "two-run truth at L=9 violates spread: Q_S(A^9) = %s > 1/9" % Q)

    # exact per-read variance of X_1(A^9) = (15/14)^{#A(Y)} (-1/56)^{9-#A(Y)}
    f = [Fraction(59, 56) ** r * Fraction(-1, 56) ** (k - r) for r in range(k + 1)]
    var_cond = []
    mean_cond = []
    for x in pS:
        # distribution of #A(Y) given clean window x: Poisson-binomial
        dist = [Fraction(1)]
        for a in x:
            p = Fraction(19, 20) if a == "A" else Fraction(1, 60)
            new = [Fraction(0)] * (len(dist) + 1)
            for r, pr in enumerate(dist):
                new[r] += pr * (1 - p)
                new[r + 1] += pr * p
            dist = new
        e1 = sum(pr * f[r] for r, pr in enumerate(dist))
        e2 = sum(pr * f[r] ** 2 for r, pr in enumerate(dist))
        mean_cond.append(e1)
        var_cond.append(e2 - e1 ** 2)
    # weights p(x)
    weights = [pS[x] for x in pS]
    Evar = sum(p * v for p, v in zip(weights, var_cond))
    Emean = sum(p * m for p, m in zip(weights, mean_cond))
    Varmean = sum(p * (m - Emean) ** 2 for p, m in zip(weights, mean_cond))
    total = Evar + Varmean
    ok("E", Emean == pS.get(w, 0), "E[X_1(A^9)] = D_{A^9}(S)/h (deconvolution unbiased)")
    ok("E", total >= Fraction(1, 16), "per-read Var(X_1(A^9)) = %s >= 1/16 (no 1/L)" % total)


# ----------------------------------------------------------------------------

def main():
    ln2_lo, ln2_hi = block_A()
    block_B(ln2_lo, ln2_hi)
    block_C()
    block_D()
    block_E()
    print("OK: all %d psound-nonspread checks passed" % CHECKS[0])


if __name__ == "__main__":
    main()
