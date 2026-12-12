#!/usr/bin/env python3
"""Finite exact checks for r2-open-wspec-506.md (#506, X8', L >= 400).

Standard library only; exact int/Fraction arithmetic; no floating point in any
assertion; no randomness.  These are checks of finite instances and arithmetic,
not of the analytical proofs in the note.
"""

from __future__ import annotations

import collections
from fractions import Fraction
from itertools import product
from math import gcd

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


DNA = "ACGT"


# --------------------------------------------------------------------------
# circular-word utilities
# --------------------------------------------------------------------------

def window(word: str, L: int, x: int) -> str:
    h = len(word)
    return "".join(word[(x + i) % h] for i in range(L))


def cyclic_spectrum(word: str, k: int) -> collections.Counter:
    h = len(word)
    return collections.Counter(window(word, k, x) for x in range(h))


def spectrum(word: str, L: int) -> collections.Counter:
    return cyclic_spectrum(word, L)


def is_primitive(word: str) -> bool:
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and word == word[:p] * (h // p):
            return False
    return True


def canon(word: str) -> str:
    return min(word[i:] + word[:i] for i in range(len(word)))


def euler_classes(edge_mult: collections.Counter) -> set[str]:
    """Distinct rotation classes of Eulerian circuits of a window multiset."""
    edges: list[tuple[str, str]] = []
    for label, mult in edge_mult.items():
        u, v = label[:-1], label[1:]
        for _ in range(mult):
            edges.append((u, v))
    if not edges:
        return set()
    adj: dict[str, list[int]] = collections.defaultdict(list)
    for idx, (u, _) in enumerate(edges):
        adj[u].append(idx)
    used = [False] * len(edges)
    classes: set[str] = set()

    def dfs(vertex: str, word: str, depth: int) -> None:
        if depth == len(edges):
            if vertex == start:
                classes.add(canon(word[: len(edges)]))
            return
        for idx in adj[vertex]:
            if not used[idx]:
                used[idx] = True
                _, nxt = edges[idx]
                dfs(nxt, word + nxt[-1], depth + 1)
                used[idx] = False

    for start in {u for u, _ in edges}:
        dfs(start, start, 0)
    return classes


def dist_int(x: Fraction) -> Fraction:
    """Distance from x to the nearest integer, exact."""
    r = x - (x.numerator // x.denominator)
    if r > Fraction(1, 2):
        r = 1 - r
    return r


def round_half_up(x: Fraction) -> int:
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def minimal_multiple_accepts(counts: dict[str, Fraction], n: int, Bcap: int) -> list[int]:
    accepted = []
    for hp in range(1, Bcap + 1):
        if all(dist_int(counts[w] * hp / n) < Fraction(1, 2 * Bcap) for w in counts):
            accepted.append(hp)
    return accepted


# --------------------------------------------------------------------------
# A. channel constants
# --------------------------------------------------------------------------

def block_a() -> None:
    lam = Fraction(14, 15)
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in DNA] for a in DNA]
    for a in range(4):
        check(sum(K[a]) == 1, "K row sums to one")
        for b in range(4):
            check(K[a][b] == (lam if a == b else Fraction(0)) + (1 - lam) / 4,
                  "K = lambda I + (1-lambda) J/4")
    # constant eigenvector eigenvalue 1
    for a in range(4):
        check(sum(K[a][b] for b in range(4)) == 1, "K 1 = 1")
    # mean-zero eigenvectors eigenvalue lambda
    for v in ([1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1]):
        for a in range(4):
            check(sum(K[a][b] * v[b] for b in range(4)) == lam * v[a],
                  "K v = lambda v")
    check(lam ** 2 == Fraction(196, 225), "lambda^2")
    check(lam ** 400 == Fraction(14, 15) ** 400, "lambda^400 exact")
    check(lam ** 400 < 1, "smallest tensor eigenvalue < 1")


# --------------------------------------------------------------------------
# B. Lemma 3.1: a singleton-fibre truth has primitive spectrum
# --------------------------------------------------------------------------

def block_b() -> None:
    for L in (2, 3):
        for h in range(L, 7):
            for tup in product(DNA, repeat=h):
                word = "".join(tup)
                m = spectrum(word, L)
                g = 0
                for value in m.values():
                    g = gcd(g, value)
                if g >= 2 and is_primitive(word):
                    classes = euler_classes(m)
                    check(len(classes) >= 2,
                          f"primitive gcd >= 2 must mean non-singleton fibre: {word}")
    # the explicit non-C_506 witness: primitive, gcd 2, non-singleton fibre
    word = "AAACAC"
    m = spectrum(word, 2)
    check(is_primitive(word), "AAACAC primitive")
    check(gcd(*m.values()) == 2, "AAACAC spectrum gcd 2")
    check(len(euler_classes(m)) >= 2, "AAACAC fibre not singleton")
    # a C_506 instance with primitive spectrum
    word = "AACA"
    m = spectrum(word, 2)
    check(is_primitive(word) and len(euler_classes(m)) == 1, "AACA singleton")
    check(gcd(*m.values()) == 1, "AACA spectrum primitive")


# --------------------------------------------------------------------------
# C. Lemma 3.2: cyclic front-end bias L/h
# --------------------------------------------------------------------------

def block_c() -> None:
    for h in range(2, 6):
        for tup in product(DNA, repeat=h):
            S = "".join(tup)
            for L in range(1, h + 1):
                for k in range(1, L + 1):
                    linear: collections.Counter = collections.Counter()
                    cyclic: collections.Counter = collections.Counter()
                    for x in range(h):
                        R = window(S, L, x)
                        for j in range(L - k + 1):
                            linear[R[j:j + k]] += Fraction(1, h)
                        for j in range(L):
                            c = "".join(R[(j + i) % L] for i in range(k))
                            cyclic[c] += Fraction(1, h)
                    D = cyclic_spectrum(S, k)
                    for c in set(linear) | set(D):
                        check(linear[c] == Fraction(L - k + 1, h) * D[c],
                              f"linear bias {S} L={L} k={k} c={c}")
                    for c in set(cyclic) | set(D):
                        predicted = Fraction(L - k + 1, h) * D[c]
                        for j in range(L - k + 1, L):
                            r = j + k - L
                            u = c[L - j:k]      # first segment, length L-j
                            v = c[0:L - j]      # second segment, length r
                            # N_c(j) = #{x : S[x+j..x+L-1] = v and
                            #               S[x..x+r-1] = u}
                            count = 0
                            for x in range(h):
                                if "".join(S[(x + j + i) % h] for i in range(L - j)) != v:
                                    continue
                                if "".join(S[(x + i) % h] for i in range(r)) != u:
                                    continue
                                count += 1
                            predicted += Fraction(count, h)
                        check(cyclic[c] == predicted,
                              f"cyclic formula {S} L={L} k={k} c={c}")
                    if h == L:
                        for c in set(cyclic) | set(D):
                            check(cyclic[c] == D[c], f"cyclic exact at h=L {S} {k} {c}")


# --------------------------------------------------------------------------
# D. Lemma 3.3: minimal-multiple scale recovery
# --------------------------------------------------------------------------

def block_d() -> None:
    instances = [
        [1, 1, 2], [1, 1, 1], [2, 3], [1, 2, 3], [1, 1, 1, 1, 2],
        [1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 5],
    ]
    n = 2520
    errors = [Fraction(1, 3), Fraction(-2, 7), Fraction(1, 11),
              Fraction(-1, 13), Fraction(2, 17), Fraction(-3, 19),
              Fraction(5, 23), Fraction(-4, 29)]
    for m in instances:
        h = sum(m)
        Bcap = h + 3
        eta_bound = Fraction(n, 2 * h * Bcap)
        keys = [f"w{i}" for i in range(len(m))]
        counts = {}
        for i, mi in enumerate(m):
            e = errors[i % len(errors)] * eta_bound / 2
            counts[keys[i]] = Fraction(n, h) * mi + e
        accepted = minimal_multiple_accepts(counts, n, Bcap)
        check(accepted and min(accepted) == h, f"minimal rule recovers h for {m}")
        rounded = [round_half_up(counts[w] * h / n) for w in keys]
        check(rounded == m, f"minimal rule rounds to m for {m}")
    # above the error bound the rule can accept a smaller scale: m = (2,1,1)
    h = 4
    Bcap = 5
    n = 40
    counts = {"a": Fraction(20) + Fraction(20, 3),
              "b": Fraction(10) + Fraction(10, 3),
              "c": Fraction(10) + Fraction(10, 3)}
    accepted = minimal_multiple_accepts(counts, n, Bcap)
    check(3 in accepted and min(accepted) < h,
          "above the error bound the minimal rule can fail")


# --------------------------------------------------------------------------
# E. Proposition 3.4: the naive gcd/sum/balance rule is not a theorem
# --------------------------------------------------------------------------

def block_e() -> None:
    S, L = "AACA", 2
    m = spectrum(S, L)
    h = len(S)
    check(is_primitive(S) and len(euler_classes(m)) == 1, "AACA in the fibre sense")
    check(gcd(*m.values()) == 1, "AACA spectrum gcd 1")
    n = 40
    counts = {w: Fraction(n, h) * m[w] for w in m}
    hp = 5
    cand = {w: round_half_up(counts[w] * hp / n) for w in counts}
    check(sum(cand.values()) == hp, "naive candidate sums to 5")
    check(gcd(*cand.values()) == 1, "naive candidate gcd 1")
    balance = collections.Counter()
    for w, mult in cand.items():
        balance[w[:-1]] += mult
        balance[w[1:]] -= mult
    check(all(v == 0 for v in balance.values()), "naive candidate balanced")
    accepted = minimal_multiple_accepts(counts, n, hp)
    check(hp not in accepted and min(accepted) == h,
          "minimal rule rejects the naive candidate")


# --------------------------------------------------------------------------
# F. h = 2L all-equal spectrum: minimal rule keeps 2L, not L
# --------------------------------------------------------------------------

def block_f() -> None:
    S, L = "AAACGT", 3
    h = len(S)
    check(h == 2 * L, "h = 2L")
    m = spectrum(S, L)
    check(len(m) == h and all(v == 1 for v in m.values()),
          "all 2L windows distinct")
    check(is_primitive(S), "primitive")
    n = 600
    counts = {w: Fraction(n, h) for w in m}
    Bcap = h
    accepted = minimal_multiple_accepts(counts, n, Bcap)
    check(min(accepted) == h, "scale 2L accepted first")
    check(L not in accepted, "scale L rejected (1/2 has no margin)")
    check(all(dist_int(counts[w] * L / n) == Fraction(1, 2) for w in m),
          "exactly half-integer at scale L")


# --------------------------------------------------------------------------
# G. h = 2L two-close-start structure
# --------------------------------------------------------------------------

def block_g() -> None:
    L = 3
    X = "AAC"
    Xp = "AGC"
    S = X + Xp
    h = len(S)
    check(h == 2 * L, "h = 2L")
    pairs = []
    for i in range(L):
        a, b = window(S, L, i), window(S, L, i + L)
        d = sum(1 for p, q in zip(a, b) if p != q)
        check(d == 1, "antipodal windows differ in one position")
        pairs.append(frozenset((a, b)))
    check(len(set(pairs)) == L, "merged support has L entries")


# --------------------------------------------------------------------------
# H. constants and bookkeeping
# --------------------------------------------------------------------------

def block_h() -> None:
    cB = Fraction(1, 52500)
    c_eq = Fraction(1, 10 ** 8)
    lam = Fraction(14, 15)
    C = 2 ** 4149
    check(lam == Fraction(14, 15), "lambda")
    check(C * cB >= 1, "C c_B >= 1")
    check(C * c_eq >= 1, "C c_eq >= 1")
    # per-window mean at B > L: n/h >= C c_B t B^3/L; coverage nL/h >= C c_B B^3 t
    check(C * cB * Fraction(8 ** 3, 4) >= 1,
          "C c_B t B^3/L >= 1 at B = 8, L = 4, t = 1")
    check(C * cB * 8 ** 3 >= 1, "C c_B t B^3 >= 1 at B = 8, t = 1")
    # anchor numerals
    L = 400
    check(Fraction(L - 8, L + 1) == Fraction(392, 401), "anchor fraction")
    margin = Fraction(383, 802)
    check(0 < margin < Fraction(1, 2), "anchor rounding margin")
    check(2 ** 4148 > 125 * 2 ** 4140, "SHORT dominates the envelope")
    check(2 ** 4149 == 2 * 2 ** 4148, "final constant")
    check((2 ** 4148 + 1) <= 2 ** 4149, "ceiling step")


# --------------------------------------------------------------------------
# I. Lemma 4.1 corrected count, the gcd remark, and the guard construction
# --------------------------------------------------------------------------

def block_i() -> None:
    # window count vs coverage: n/h >= C cB t B^4/(L h) = (C cB t B^3/L) B/h
    for L in range(2, 8):
        for h in range(L, 11):
            for B in range(h, 11):
                factor = Fraction(B ** 4, L * h)
                check(factor == Fraction(B ** 3, L) * Fraction(B, h),
                      "B^4/(Lh) = (B^3/L)(B/h)")
                check(factor >= Fraction(B ** 3, L), "h <= B: window >= B^3/L")
                check(factor * L == Fraction(B ** 4, h), "coverage factor")
                check(Fraction(B ** 4, h) >= B ** 3, "h <= B: coverage >= B^3")
    # exact at h = B = 2L (an X8' instance): B^3/L per window, B^3 coverage
    L = 400
    B = 2 * L
    check(Fraction(B ** 4, L * B) == Fraction(B ** 3, L), "h=B: exactly B^3/L")
    check(Fraction(B ** 3, L) == 1_280_000, "800^3/400 = 1280000")
    check(Fraction(B ** 3, L) * L == B ** 3, "window is a factor L below B^3")
    # gcd 1 does not force an entry 1
    m = (2, 3, 5)
    check(gcd(*m) == 1, "gcd(2,3,5) = 1")
    check(all(value != 1 for value in m), "(2,3,5) has no entry 1")
    # guard construction at L = 400: S = A^a C A^b C with 8 <= b < (L-2)/2
    b = 8
    a = 2 * L - 2 - b
    check(8 <= b < (L - 2) // 2, "guard range at L = 400")
    check(a == 790, "guard a = 2L-2-b")
    S = "A" * a + "C" + "A" * b + "C"
    check(len(S) == 2 * L, "guard h = 2L")
    check(is_primitive(S), "guard word primitive")
    check(b + 1 != L and 2 * (b + 1) != 2 * L, "guard period obstruction")
    check(2 * L >= 6 * L // 5, "2L in the R2 lower range")
    check(Fraction(3307, 3136) ** L > 4, "V^L > 4 so K > 2L")


def main() -> None:
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    print(f"OK: {CHECKS} exact checks passed (r2-open-wspec-506)")


if __name__ == "__main__":
    main()
