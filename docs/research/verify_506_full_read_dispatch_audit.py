#!/usr/bin/env python3
"""Independent finite checks for docs/research/full-read-dispatch-audit-506.md.

Standard library only.  Exact integer/Fraction arithmetic.  Written from the
definitions; it does not import the audited verifier.  Finite computations
are evidence for the checked instances only; the all-parameter statements
are the proofs in the audit.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, log

ALPHABET = "ACGT"


# ---------------------------------------------------------------- words ---
def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def is_primitive(w):
    L = len(w)
    return all(w != w[t:] + w[:t] for t in range(1, L))


def cyclic_windows(w, k):
    L = len(w)
    return ["".join(w[(x + i) % L] for i in range(k)) for x in range(L)]


def spectrum(w, k):
    return Counter(cyclic_windows(w, k))


def degrees(w, k):
    D = spectrum(w, k)
    out, nonloop = defaultdict(int), defaultdict(int)
    for c, m in D.items():
        v = c[:k - 1]
        out[v] += m
        if c[:k - 1] != c[1:]:
            nonloop[v] += m
    return dict(out), dict(nonloop)


def R0(w, k):
    out, _ = degrees(w, k)
    return all(d == 1 for d in out.values())


def R1(w, k):
    out, nonloop = degrees(w, k)
    return all(nonloop.get(v, 0) <= 1 for v in out)


# -------------------------------------------------------------- Eulerian ---
def euler_classes(w, k, cap):
    """Rotation classes of words with the same cyclic k-spectrum.

    Independent implementation: multiplicity-aware DFS pruned by weak
    connectivity of the remaining positive edges (the audited script uses
    directed reachability).  Returns (classes, complete).
    """
    D = spectrum(w, k)
    labels = sorted(D)
    rem = [D[c] for c in labels]
    out_edges = defaultdict(list)
    for i, c in enumerate(labels):
        out_edges[c[:k - 1]].append(i)
    L = len(w)
    found = set()
    path = []

    def weakly_extendable(v):
        total = sum(rem)
        if total == 0:
            return True
        adj = defaultdict(set)
        for i, c in enumerate(labels):
            if rem[i] > 0:
                a, b = c[:k - 1], c[1:]
                adj[a].add(b)
                adj[b].add(a)
        seen = {v}
        stack = [v]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        for i, c in enumerate(labels):
            if rem[i] > 0 and (c[:k - 1] not in seen or c[1:] not in seen):
                return False
        return any(rem[i] > 0 for i in out_edges.get(v, ()))

    def dfs(v, depth):
        if len(found) > cap:
            return
        if depth == L:
            word = (path[0] + "".join(e[-1] for e in path[1:]))[:L]
            found.add(min(word[t:] + word[:t] for t in range(L)))
            return
        for i in out_edges.get(v, ()):
            if rem[i] == 0:
                continue
            rem[i] -= 1
            path.append(labels[i])
            if weakly_extendable(labels[i][1:]):
                dfs(labels[i][1:], depth + 1)
            path.pop()
            rem[i] += 1

    start = labels[0]
    rem[labels.index(start)] -= 1
    path.append(start)
    dfs(start[1:], 1)
    return found, len(found) <= cap


# --------------------------------------------------------------- profile ---
def max_W(S, k, beta):
    L = len(S)
    return max(sum(beta ** sum(S[(x + i) % L] != S[(x + d + i) % L]
                           for i in range(k)) for x in range(L))
               for d in range(1, L))


def has_H(S, k, beta):
    return max_W(S, k, beta) <= Fraction(len(S), 10)


def H_distances(S, g):
    L = len(S)
    return sum(S[x] != S[(x + g) % L] for x in range(L))


def k_spec(L):
    return min(9, L)


def k_align(L):
    return max(1, ceil(log(L)))


def route(S, cap, beta):
    """The dispatch of the audited note, with (H) at its defined width k_a."""
    L = len(S)
    ks, ka = k_spec(L), k_align(L)
    if R1(S, ks):
        return "E (R1)"
    classes, complete = euler_classes(S, ks, cap)
    if complete and len(classes) == 1:
        return "E (unique realization)"
    if complete and all(not has_H(c, ka, beta) for c in classes):
        return "U (certified not H)"
    if H_distances(S, 1) <= L // (4 * ka):
        return "U (D-test)"
    return "A (promise H only)"


def main():
    beta = Fraction(29, 813)

    # ---- channel constants ------------------------------------------------
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    mu = sum(K[0][b] ** 2 for b in range(4))
    p_ne = sum(K[0][b] * K[1][b] for b in range(4))
    p0 = 1 - mu
    lam2 = 1 - p_ne - p0
    assert mu == Fraction(271, 300) and p0 == Fraction(29, 300)
    assert p_ne == Fraction(29, 900) and p_ne / mu == beta
    assert lam2 == Fraction(196, 225) == (Fraction(14, 15)) ** 2
    print("[ok] channel constants: mu=271/300 p0=29/300 p_ne=29/900 "
          "beta=29/813 lambda^2=196/225 (exact)")

    # ---- Lemma 3.1: loops are exactly the constant k-mers -----------------
    for k in range(2, 6):
        for tup in product("AC", repeat=k):
            c = "".join(tup)
            assert (c[:k - 1] == c[1:]) == (len(set(c)) == 1)
    print("[ok] Lemma 3.1: a k-mer is a loop iff it is a^k (binary k=2..5)")

    # ---- Theorem A: R1 => one rotation class, exhaustively ----------------
    checked = 0
    for k, maxL in ((2, 10), (3, 9), (4, 8)):
        for L in range(k + 1, maxL + 1):
            for tup in product("AC", repeat=L):
                w = "".join(tup)
                if is_primitive(w) and R1(w, k):
                    classes, complete = euler_classes(w, k, cap=8)
                    assert complete and len(classes) == 1, (w, k)
                    checked += 1
    for k, maxL in ((2, 7), (3, 6)):
        for L in range(k + 1, maxL + 1):
            for tup in product("ACG", repeat=L):
                w = "".join(tup)
                if is_primitive(w) and R1(w, k):
                    classes, complete = euler_classes(w, k, cap=8)
                    assert complete and len(classes) == 1, (w, k)
                    checked += 1
    print(f"[ok] R1 => one rotation class on {checked} exhaustive small words "
          "(binary k=2..4, ternary k=2..3)")

    # the audited verifier's own R1 census, reproduced independently
    census = 0
    for k, maxL in ((2, 11), (3, 10), (4, 9)):
        for L in range(k + 1, maxL + 1):
            for tup in product("AC", repeat=L):
                w = "".join(tup)
                if is_primitive(w) and R1(w, k):
                    census += 1
    assert census == 1140
    print("[ok] the audited census 1140 binary primitive R1 words is reproduced")

    # ---- R1 strictly contains R0; the two named words --------------------
    for L in range(10, 2001):
        assert R1("A" * (L - 1) + "C", k_spec(L))
        assert R1("A" * (L - 2) + "CC", k_spec(L))
    for L in range(10, 81):
        S = "A" * (L - 1) + "C"
        assert not R0(S, k_spec(L))
        assert max(degrees(S, k_spec(L))[0].values()) == L - 8
        for W in (S, "A" * (L - 2) + "CC"):
            assert not has_H(W, k_align(L), beta)
    print("[ok] A^(L-1)C and A^(L-2)C^2 are R1 for L=10..2000 (audit note: "
          "12..40); A^(L-1)C is not R0 with max out-degree L-8; both fail (H)")

    # ---- R1 is not necessary ---------------------------------------------
    S = "AAAAACAC"
    assert not R1(S, 3)
    classes, complete = euler_classes(S, 3, cap=8)
    assert complete and len(classes) == 1
    print("[ok] AAAAACAC is rigid but not R1 (R1 is sufficient, not necessary)")

    # ---- block and run words: the width issue ----------------------------
    block = "A" * 9 + "B" + "A" * 9 + "C" + "A" * 9 + "D"
    run = "A" * 9 + "C" + "A" * 9 + "G" + "A" * 9 + "T"
    for name, W in (("block A^9 B A^9 C A^9 D", block),
                    ("run A^9 C A^9 G A^9 T", run)):
        L = len(W)
        ka = k_align(L)
        assert is_primitive(W) and not R1(W, k_spec(L))
        assert not has_H(W, ka, beta)
        classes, complete = euler_classes(W, k_spec(L), cap=64)
        assert complete and len(classes) == 20
        in_H_ka = sum(1 for c in classes if has_H(c, ka, beta))
        in_H_9 = sum(1 for c in classes if has_H(c, 9, beta))
        assert in_H_ka == 0 and in_H_9 == 18
        print(f"[ok] {name}: not R1, not (H) at k_a={ka}; 20 classes; "
              f"18/20 in (H) only at k=9, 0/20 at k_a")

    # routing with the defined (H) width: depends on the enumeration cap
    assert route(block, 64, beta) == "U (certified not H)"
    assert route(block, 8, beta) == "A (promise H only)"
    assert route(run, 64, beta) == "U (certified not H)"
    print("[ok] block/run route to U (certified not H) for cap>=20, to A only "
          "for cap<20; the audited table prints A using k=9 in (H)")

    S = "A" * 10 + "C" + "A" * 10 + "C"
    assert not R1(S, k_spec(len(S))) and not has_H(S, k_align(len(S)), beta)
    classes, complete = euler_classes(S, k_spec(len(S)), cap=64)
    assert complete and len(classes) == 3
    assert all(not has_H(c, k_align(len(S)), beta) for c in classes)
    print("[ok] A^10 C A^10 C (L=22): not R1, not (H), 3 classes all failing (H)")

    # ---- L <= 9: every primitive truth is R0 -----------------------------
    cnt = 0
    for L in range(2, 7):
        for tup in product(ALPHABET, repeat=L):
            w = "".join(tup)
            if is_primitive(w):
                assert R0(w, L)
                cnt += 1
    print(f"[ok] L<=9: every primitive truth is R0 (all {cnt} DNA words L=2..6; "
          "the all-L argument is a proof)")

    # ---- the exact complement of C_cov for L<100 -------------------------
    S = "CGGACTTCATCGGTGAACGGTTACACCATACAGTGATACAGTGCCATACAA"
    assert len(S) == 51 and is_primitive(S)
    assert not R1(S, k_spec(51)) and has_H(S, k_align(51), beta)
    print("[ok] L=51 example: primitive, not R1, satisfies (H), so it is "
          "uncovered but is not in the note's C_un={not R1 and not (H)}")

    # ---- Jensen profile bound -------------------------------------------
    for W in ("A" * 19 + "C", "A" * 17 + "CC", block, run):
        L = len(W)
        k = k_align(L)
        for g in range(1, L):
            Dg = H_distances(W, g)
            Wg = sum(beta ** sum(W[(x + i) % L] != W[(x + g + i) % L]
                                 for i in range(k)) for x in range(L))
            assert Wg >= L * beta ** Fraction(k * Dg, L)
    print("[ok] Jensen: W_g >= L beta^(k D_g/L) on the named words, all shifts")

    # ---- Hoeffding exponent and constants -------------------------------
    assert 29 * 10 ** 4 > 813                      # beta^(1/4) > 1/10
    exponent = 14000 * lam2 ** 2 * Fraction(67, 100) / 32
    assert exponent >= 222
    m = min(L / (log(L) + 1) ** 2 for L in range(2, 200000))
    assert m > 0.67
    alpha = Fraction(59, 56)
    CB = 8 * 81 * alpha ** 18 + Fraction(8, 3) * alpha ** 9
    assert 8 * CB <= 14000
    print(f"[ok] Hoeffding exponent 14000 (196/225)^2 (67/100)/32 = "
          f"{float(exponent):.3f} >= 222; min L/(ln L+1)^2 = {m:.4f} > 0.67; "
          f"8 C_B = {float(8*CB):.4f} <= 14000")

    # ---- enumeration against brute force --------------------------------
    agree = 0
    for k, maxL in ((2, 9), (3, 8)):
        for L in range(k + 1, maxL + 1):
            for tup in product("AC", repeat=L):
                w = "".join(tup)
                if not is_primitive(w):
                    continue
                classes, complete = euler_classes(w, k, cap=32)
                if not complete:
                    continue
                target = spectrum(w, k)
                brute = {min(rotations(r)) for r in
                         ("".join(u) for u in product("AC", repeat=L))
                         if spectrum(r, k) == target}
                assert classes == brute, (w, k)
                agree += 1
    assert agree == 1434
    print(f"[ok] independent Eulerian enumeration agrees with brute force on "
          f"{agree} small spectra (the audited count)")

    print("OK: all full-read dispatch audit checks passed")


if __name__ == "__main__":
    main()
