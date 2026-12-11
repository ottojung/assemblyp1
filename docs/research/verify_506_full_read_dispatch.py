#!/usr/bin/env python3
"""Bounded verifier for docs/research/full-read-dispatch-506.md.

Standard library only.  Exact Fraction/integer arithmetic except where a
line is explicitly labelled numeric.  It checks the finite arithmetic and
the finite instances of the note; the all-parameter statements are proofs.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, log

ALPHABET = "ACGT"


# ---------------------------------------------------------------- basics ---
def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def primitive(w):
    L = len(w)
    return all(w != w[t:] + w[:t] for t in range(1, L))


def windows(w, k):
    L = len(w)
    return ["".join(w[(x + i) % L] for i in range(k)) for x in range(L)]


def kmer_multiset(w, k):
    return Counter(windows(w, k))


def hamming_distance(w, g):
    L = len(w)
    return sum(w[x] != w[(x + g) % L] for x in range(L))


# ------------------------------------------------- de Bruijn graph tests ---
def debruijn_degrees(w, k):
    """(total out-degree, non-loop out-degree) per (k-1)-mer vertex."""
    D = kmer_multiset(w, k)
    out, nonloop = defaultdict(int), defaultdict(int)
    for c, m in D.items():
        v = c[:k - 1]
        out[v] += m
        if c[:k - 1] != c[1:]:          # a loop has prefix == suffix
            nonloop[v] += m
    return dict(out), dict(nonloop)


def cert_R0(w, k):
    out, _ = debruijn_degrees(w, k)
    return all(d == 1 for d in out.values())


def cert_R1(w, k):
    """At most one non-loop out-edge at every vertex."""
    out, nonloop = debruijn_degrees(w, k)
    return all(nonloop.get(v, 0) <= 1 for v in out)


# ------------------------------------------------------------ word count ---
def realization_classes(w, k, cap):
    """All rotation classes of words with the same cyclic k-mer multiset.

    Returns (classes, complete).  Enumerates word prefixes (not edge
    sequences: parallel equal edges are collapsed) and prunes a prefix when
    the unused edges are not all reachable from its endpoint (Hierholzer
    extendability), so every surviving prefix extends to a full circuit.
    Stops once more than `cap` classes are found.
    """
    D = kmer_multiset(w, k)
    labels = sorted(D)
    mult = [D[c] for c in labels]
    out_idx = defaultdict(list)
    for i, c in enumerate(labels):
        out_idx[c[:k - 1]].append(i)
    L = len(w)
    classes = set()
    path = []
    rem = mult[:]

    def remaining():
        return sum(rem)

    def extendable(vertex):
        total = remaining()
        if total == 0:
            return True
        seen = {vertex}
        stack = [vertex]
        reach = 0
        while stack:
            v = stack.pop()
            for i in out_idx.get(v, ()):
                if rem[i] > 0:
                    reach += rem[i]
                    nxt = labels[i][1:]
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
        return reach == total

    def dfs(cur, depth):
        if len(classes) > cap:
            return
        if depth == L:
            word = (path[0] + "".join(e[-1] for e in path[1:]))[:L]
            classes.add(min(word[t:] + word[:t] for t in range(L)))
            return
        for i in out_idx.get(cur[1:], ()):
            if rem[i] > 0:
                rem[i] -= 1
                path.append(labels[i])
                if extendable(labels[i][1:]):
                    dfs(labels[i], depth + 1)
                path.pop()
                rem[i] += 1

    # every rotation class has a representative starting with labels[0]
    rem[0] -= 1
    path.append(labels[0])
    dfs(labels[0], 1)
    return classes, len(classes) <= cap


# ------------------------------------------------ alignment profile (H) ---
def profile(S, d, k, beta):
    L = len(S)
    total = Fraction(0)
    for x in range(L):
        h = sum(S[(x + i) % L] != S[(x + d + i) % L] for i in range(k))
        total += beta ** h
    return total


def max_profile(S, k, beta):
    return max(profile(S, d, k, beta) for d in range(1, len(S)))


def is_H(S, k, beta):
    return max_profile(S, k, beta) <= Fraction(len(S), 10)


def k_spec(L):
    """Width of the exact k-mer spectrum used by the dispatch."""
    return min(9, L)


def k_align(L):
    """Width of the repeat profile in hypothesis (H)."""
    return max(1, ceil(log(L)))


# -------------------------------------------------------------- channel ---
def channel_constants():
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    mu = sum(K[0][b] ** 2 for b in range(4))
    p_ne = sum(K[0][b] * K[1][b] for b in range(4))
    p0 = 1 - mu
    beta = p_ne / mu
    lam2 = 1 - p_ne - p0
    return mu, p0, p_ne, beta, lam2


def main():
    mu, p0, p_ne, beta, lam2 = channel_constants()
    assert mu == Fraction(271, 300) and p0 == Fraction(29, 300)
    assert p_ne == Fraction(29, 900) and beta == Fraction(29, 813)
    assert lam2 == Fraction(196, 225)
    print("[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813, lambda^2=196/225 (exact)")

    # ---- 1. Bernstein constant and query count of the spectrum front end --
    alpha = Fraction(59, 56)
    V9 = 81 * alpha ** 18
    B1 = alpha ** 9
    C_B = 8 * V9 + Fraction(8, 3) * B1
    assert 8 * C_B <= 14000
    for L in range(2, 200):
        for k in range(1, 10):
            if k <= L:
                assert 4 ** k <= 9 * 4 ** 9 * L ** 8
    print(f"[ok] Bernstein constant: 8*C_B={float(8*C_B):.4f} <= 14000 (exact Fraction); query count 4^k <= 9*4^9*L^8")

    # ---- 2. R1 implies rigidity, exhaustively on small words --------------
    checked = 0
    for k, maxL in ((2, 11), (3, 10), (4, 9)):
        for L in range(k + 1, maxL + 1):
            for tup in product("AC", repeat=L):
                w = "".join(tup)
                if not primitive(w) or not cert_R1(w, k):
                    continue
                classes, complete = realization_classes(w, k, cap=8)
                assert complete and len(classes) == 1, (w, k, classes)
                checked += 1
    print(f"[ok] R1 => one rotation class: {checked} binary primitive R1 words, k=2..4, exhaustive Eulerian enumeration")

    # ---- 3. R1 strictly contains R0, and R1 is not necessary --------------
    for L in range(10, 41):
        S = "A" * (L - 1) + "C"
        k = k_spec(L)
        assert cert_R1(S, k) and not cert_R0(S, k)
        out, nonloop = debruijn_degrees(S, k)
        assert max(out.values()) == L - k + 1 and max(nonloop.values()) == 1
    S = "AAAAACAC"
    assert not cert_R1(S, 3)
    classes, complete = realization_classes(S, 3, cap=8)
    assert complete and len(classes) == 1
    print("[ok] A^(L-1)C is R1 but not R0 (max out-degree L-8) for L=10..40; AAAAACAC is rigid but not R1 (R1 not necessary)")

    # ---- 4. A^(L-1)C and A^(L-2)C^2 are R1, and fail (H) ------------------
    for L in range(12, 41):
        for S in ("A" * (L - 1) + "C", "A" * (L - 2) + "CC"):
            k = k_align(L)
            assert cert_R1(S, k), (L, S)
            assert not is_H(S, k, beta), (L, S, float(max_profile(S, k, beta)))
    print("[ok] A^(L-1)C and A^(L-2)C^2 are R1 and fail (H) for L=12..40 (exact)")

    # ---- 5. block family and run words: not R1, not (H), >=2 classes ------
    block = "A" * 9 + "B" + "A" * 9 + "C" + "A" * 9 + "D"
    assert len(block) == 30 and not cert_R1(block, 9) and not is_H(block, 9, beta)
    run_words = []
    for perm in ((2, 3, 4), (3, 4, 5)):
        words = {"".join("A" * m + b for m, b in zip(perm, "CGT"))}
        run_words.extend(words)
    for S in run_words:
        k = 2
        assert not cert_R1(S, k) and not is_H(S, k, beta)
        classes, complete = realization_classes(S, k, cap=64)
        assert len(classes) >= 2
        if complete:
            assert all(not is_H(c, k, beta) for c in classes)
    print("[ok] block family A^9 B A^9 C A^9 D and run words: not R1, not (H), >=2 rotation classes")

    # ---- 6. capped enumeration: exact rigidity decision on small words ----
    # for every binary primitive word with <= 4 classes the enumeration is
    # complete and agrees with a brute-force over all words with that spectrum
    agree = 0
    for k, maxL in ((2, 9), (3, 8)):
        for L in range(k + 1, maxL + 1):
            for tup in product("AC", repeat=L):
                w = "".join(tup)
                if not primitive(w):
                    continue
                classes, complete = realization_classes(w, k, cap=32)
                if not complete:
                    continue
                # brute force over all binary words of length L
                target = kmer_multiset(w, k)
                brute = {min(rotations(r)) for r in ("".join(u) for u in product("AC", repeat=L))
                         if kmer_multiset(r, k) == target}
                assert classes == brute, (w, k, classes, brute)
                agree += 1
    print(f"[ok] capped word enumeration agrees with brute force on {agree} small spectra")

    # ---- 7. D-test: beta^(1/4) > 1/10, Jensen bound, Hoeffding exponent ---
    assert 29 ** 1 * 10 ** 4 > 813 ** 1          # (29/813)^(1/4) > 1/10
    assert beta ** Fraction(1, 4) > Fraction(1, 10)
    for S in ("A" * 19 + "C", "A" * 17 + "CC", "A" * 9 + "B" + "A" * 9 + "C" + "A" * 9 + "D"):
        L = len(S)
        k = k_align(L)
        for g in range(1, L):
            Dg = hamming_distance(S, g)
            assert profile(S, g, k, beta) >= L * beta ** Fraction(k * Dg, L)
    exponent = 14000 * lam2 ** 2 * Fraction(67, 100) / 32
    assert exponent >= 222
    print(f"[ok] D-test: beta^(1/4)>1/10; W_g >= L beta^(k D_g/L); n lambda^4/(32k^2) >= 222u >= u ln 2 (exact)")

    # ---- 8. dispatch routing table --------------------------------------
    def route(S):
        L = len(S)
        k = k_spec(L)
        if cert_R1(S, k):
            return "E (R1)"
        classes, complete = realization_classes(S, k, cap=64)
        if complete and len(classes) == 1:
            return "E (unique realization)"
        if complete and all(not is_H(c, k, beta) for c in classes):
            return "U (certified not H)"
        if hamming_distance(S, 1) <= L // (4 * k):
            return "U (D-test)"
        return "A (promise H only)"

    table = [
        ("A^19 C", "A" * 19 + "C"),
        ("A^18 CC", "A" * 18 + "CC"),
        ("block A^9 B A^9 C A^9 D", block),
        ("run A^9 C A^9 G A^9 T", "A" * 9 + "C" + "A" * 9 + "G" + "A" * 9 + "T"),
        ("A^10 C A^10 C", "A" * 10 + "C" + "A" * 10 + "C"),
    ]
    expected = ["E", "E", "A", "A", "U"]
    for (name, S), exp in zip(table, expected):
        got = route(S)
        assert got.startswith(exp), (name, got, exp)
        print(f"[ok] dispatch {name}: {got}")

    # ---- 9. seeded end-to-end spectrum + dispatch at L=10 -----------------
    import random
    rng = random.Random(20261211)
    L, k = 10, 9
    S = "A" * (L - 1) + "C"
    n = 14000 * L * (3 + log(L))
    n = int(n)
    counts = Counter()
    for _ in range(n):
        R = rng.randrange(L)
        read = [S[(R + x) % L] for x in range(L)]
        read = "".join(
            (rng.choice([b for b in ALPHABET if b != c]) if rng.random() < 0.05 else c)
            for c in read)
        for x in range(L):
            counts["".join(read[(x + i) % L] for i in range(k))] += 1
    # separable inverse channel for k=9 (tensor pass), exact integers
    M = [[59 if a == b else -1 for b in range(4)] for a in range(4)]
    idx = {c: i for i, c in enumerate(ALPHABET)}
    vec = [[0] * 4 ** (k - 1) for _ in range(4)]
    # represent counts as a k-dimensional tensor and apply M along each axis
    tensor = defaultdict(int)
    for w, cnt in counts.items():
        tensor[w] += cnt
    # flat list over 4^k
    flat = [0] * (4 ** k)
    for w, cnt in tensor.items():
        code = 0
        for ch in w:
            code = 4 * code + idx[ch]
        flat[code] = cnt
    arr = flat
    for axis in range(k):
        stride = 4 ** (k - 1 - axis)
        new = [0] * len(arr)
        for base in range(0, len(arr), stride * 4):
            for off in range(stride):
                block = [arr[base + j * stride + off] for j in range(4)]
                for a in range(4):
                    new[base + a * stride + off] = sum(M[a][b] * block[b] for b in range(4))
        arr = new
    denom = 56 ** k
    hat = {}
    for code, val in enumerate(arr):
        w = "".join(ALPHABET[(code // 4 ** (k - 1 - i)) % 4] for i in range(k))
        q = Fraction(val, n * denom)
        # round to nearest integer
        r = (q.numerator + q.denominator // 2) // q.denominator
        if r > 0:
            hat[w] = r
    assert hat == kmer_multiset(S, k), (len(hat), sorted(hat.items())[:5])
    assert cert_R1(S, k)
    print(f"[ok] seeded end-to-end L=10, n={n}: exact 9-mer spectrum recovered and A^9 C is R1")

    print("OK: all full-read dispatch checks passed")


if __name__ == "__main__":
    main()
