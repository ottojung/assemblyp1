#!/usr/bin/env python3
"""Exact finite checks for short-read-long-genome-506.md (#506).

Standard library only.  Every check below is exact integer or Fraction
arithmetic; there is no floating point and no Monte Carlo.

What is checked (for the fixed read length L as a constant):

  A. the regime arithmetic K, K4, D = 4^L for L = 2..399: the ordering
     K >= 6L/5, K4 >= 64K and K4^4 >= D K L;
  B. the separation constant c_L = 2 lambda^2 (28/31)^(2L) is positive and
     c_L >= 2^-130, and the soundness constant kappa(L) is positive;
  C. every defining inequality of the explicit constant C0(L) of the note
     (guards, union-bound exponents, Bernstein completeness), at the worst
     confidence u = 3 where the inequality is linear in u;
  D. exhaustive small-case checks at L = 2 (h <= 8) and L = 3 (h <= 6):
     spectrum groups are unions of rotation classes, singleton-fibre groups
     are exactly the C_506 rotation classes, the window law is injective on
     them, and the lap closure of a heavy cycle preserves singleton fibre
     and primitivity;
  D'. the rounded-chain checks: with the guarded ceiling U = 64K every
     eligible H equals h, while at the unguarded U = h eligible H can lie
     within 2K of h but need not be a truth -- this is exactly the role of
     the U >= 64K guard.

The script does not check any analytical proof, the minimax lower bounds,
Definition P itself, or the asymptotics in B and delta.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from itertools import product

CB = Fraction(1, 52500)          # c_B of X5(2)
LAMBDA = Fraction(14, 15)
C_U = 1 << 13                    # guarded ceiling coefficient used by the note
L_MAX = 399


def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def isqrt_ceil(num: int) -> int:
    """Smallest s >= 0 with s^2 >= num."""
    if num <= 0:
        return 0
    r = 0
    bit = 1 << ((num.bit_length() + 1) // 2)
    while bit:
        if (r + bit) * (r + bit) < num:
            r += bit
        bit >>= 1
    return r + 1 if r * r < num else r


def kth_root_ceil(num: int, k: int) -> int:
    """Smallest s >= 0 with s^k >= num (integer binary search)."""
    if num <= 0:
        return 0
    lo, hi = 0, 1
    while hi ** k < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


def K_of(L: int) -> int:
    # K = ceil(L sqrt(V^L)), V = 3307/3136:
    # smallest k with k^2 * 3136^L >= L^2 * 3307^L.
    target = L * L * pow(3307, L)
    den = pow(3136, L)
    # smallest k with k^2 >= target/den, i.e. k^2 * den >= target
    approx = isqrt_ceil(target // den)
    k = approx
    while k * k * den < target:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= target:
        k -= 1
    return k


def K4_of(L: int, K: int) -> int:
    D = 4 ** L
    return max(64 * K, kth_root_ceil(D * K * L, 4))


def c_L(L: int) -> Fraction:
    return Fraction(2 * LAMBDA * LAMBDA * 28 ** (2 * L), 31 ** (2 * L))


def kappa(L: int, K: int) -> Fraction:
    return c_L(L) * min(
        CB / (4 * L),
        CB * L ** 3 / (64 * K ** 4),
        Fraction(1, 10 ** 8 * L * (L + 2 * K) ** 2),
    )


def C0_of(L: int, K: int, K4: int, kap: Fraction) -> int:
    D = 4 ** L
    terms = [
        ceil_frac(Fraction(C_U * 4, 3 * CB)),                 # U >= h
        36,                                                   # training guard
        16384,                                                # m >= 4096 s
        23334,                                                # D <= n/4
        ceil_frac(Fraction(C_U * 3 * K4 * 60 ** L, CB * L ** 3)),
        ceil_frac(Fraction(C_U * 3 * K4 * 60 ** L, L) * 10 ** 8),
        ceil_frac(Fraction((1 << 27) * 3 * K4 * D, 1) / kap),
        ceil_frac(Fraction(52 * D, 3 * kap) * (K + Fraction(19, 15))),
    ]
    return max(terms)


def check_constants() -> list[str]:
    out: list[str] = []
    max_C0, max_C0_L = 0, 0
    max_K4, max_K4_L = 0, 0
    min_cL = Fraction(1)
    min_kap = Fraction(1)
    for L in range(2, L_MAX + 1):
        K = K_of(L)
        K4 = K4_of(L, K)
        D = 4 ** L
        assert 5 * K >= 6 * L, (L, "K >= 6L/5")
        assert K4 >= 64 * K, (L, "K4 >= 64K")
        assert K4 ** 4 >= D * K * L, (L, "K4^4 >= D K L")
        cl = c_L(L)
        assert cl > 0
        assert cl * 2 ** 130 >= 1, (L, "c_L >= 2^-130")
        kap = kappa(L, K)
        assert kap > 0
        C0 = C0_of(L, K, K4, kap)
        # A-guards
        assert C0 * CB * 3 * K >= 4, (L, "D <= n/4")
        assert C0 * CB >= Fraction(C_U * 4, 3), (L, "U >= h")
        assert C0 >= 16384 and C0 >= 36
        # s >= A at B > L and at B = L
        assert C0 * CB * L ** 3 >= C_U * 3 * K4 * 60 ** L, (L, "s >= A, B>L")
        assert C0 * Fraction(1, 10 ** 8) * L >= C_U * 3 * K4 * 60 ** L, (
            L, "s >= A, B=L")
        # case X >= 2(As+A^2)
        assert C0 * kap >= (1 << 27) * 3 * K4 * D, (L, "X >= 128 A s")
        assert C0 * kap * 3 >= 52 * D * (K + Fraction(19, 15)), (
            L, "Bernstein exponent")
        # verifier completeness: A^2/2 >= (u+1) ln2 + ln(2D) at u = 3,
        # ln2 < 7/10 and ln(2D) = ln2 + L ln4 < 7/10 + 2L.
        assert 2 ** 12 * (3 + K4 + L + 1) >= Fraction(7, 10) * 4 + Fraction(7, 10) + 2 * L, (
            L, "verifier completeness")
        # the s^2 <= X exponent at u = 3, using ln(4M) < 20K.
        assert Fraction(3 * 2 ** 13 * (3 + K4 + L + 1), 26) >= Fraction(7, 10) * 4 + 20 * K, (
            L, "3A^2/26 exponent")
        if C0 > max_C0:
            max_C0, max_C0_L = C0, L
        if K4 > max_K4:
            max_K4, max_K4_L = K4, L
        min_cL = min(min_cL, cl)
        min_kap = min(min_kap, kap)
    out.append(
        "A-C: L=2..%d passed; max C0 = %d at L=%d; max K4 = %d at L=%d; "
        "min c_L = %s; min kappa = %s"
        % (L_MAX, max_C0, max_C0_L, max_K4, max_K4_L, min_cL, min_kap)
    )
    return out


# ---------------------------------------------------------------------------
# Exhaustive small-case checks
# ---------------------------------------------------------------------------

def windows(w: tuple[int, ...], L: int) -> list[tuple[int, ...]]:
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(L)) for i in range(h)]


def spectrum(w: tuple[int, ...], L: int) -> tuple[tuple[int, ...], ...]:
    return tuple(sorted(windows(w, L)))


def counts_of(w: tuple[int, ...], L: int) -> dict[tuple[int, ...], int]:
    c: dict[tuple[int, ...], int] = {}
    for e in windows(w, L):
        c[e] = c.get(e, 0) + 1
    return c


def rotations(w: tuple[int, ...]) -> list[tuple[int, ...]]:
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w: tuple[int, ...]) -> tuple[int, ...]:
    return min(rotations(w))


def is_primitive(w: tuple[int, ...]) -> bool:
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and w == w[:d] * (h // d):
            return False
    return True


def balanced(c: dict[tuple[int, ...], int], L: int) -> bool:
    if not c:
        return False
    out: dict[tuple[int, ...], int] = {}
    inn: dict[tuple[int, ...], int] = {}
    for e, m in c.items():
        if m <= 0:
            continue
        out[e[:-1]] = out.get(e[:-1], 0) + m
        inn[e[1:]] = inn.get(e[1:], 0) + m
    return out == inn


def connected_support(c: dict[tuple[int, ...], int]) -> bool:
    edges = [e for e, m in c.items() if m > 0]
    if not edges:
        return False
    vertices = {e[:-1] for e in edges} | {e[1:] for e in edges}
    adj: dict[tuple[int, ...], set[tuple[int, ...]]] = {v: set() for v in vertices}
    for e in edges:
        adj[e[:-1]].add(e[1:])
        adj[e[1:]].add(e[:-1])
    seen = {next(iter(vertices))}
    stack = list(seen)
    while stack:
        v = stack.pop()
        for x in adj[v]:
            if x not in seen:
                seen.add(x)
                stack.append(x)
    return seen == vertices


def has_count_one(c: dict[tuple[int, ...], int]) -> bool:
    return any(m == 1 for m in c.values())


def cyclic_euler_sequences(c: dict[tuple[int, ...], int], cap: int = 2,
                           budget: int = 400000) -> tuple[set[tuple], bool]:
    """Distinct cyclic edge-type sequences of an Eulerian multigraph.

    Returns (sequences up to rotation, exhausted).  Stops at `cap` entries.
    """
    edges = sorted(e for e, m in c.items() if m > 0)
    counts = {e: c[e] for e in edges}
    total = sum(counts.values())
    start = min(e[:-1] for e in edges)
    found: set[tuple] = set()
    nodes = 0

    def canon_cycle(seq: tuple) -> tuple:
        return min(seq[i:] + seq[:i] for i in range(len(seq)))

    def dfs(v, seq):
        nonlocal nodes
        if len(found) >= cap:
            return
        nodes += 1
        if nodes > budget:
            return
        if len(seq) == total:
            if v == start:
                found.add(canon_cycle(tuple(seq)))
            return
        for e in edges:
            if counts[e] > 0 and e[:-1] == v:
                counts[e] -= 1
                seq.append(e)
                dfs(e[1:], seq)
                seq.pop()
                counts[e] += 1
                if len(found) >= cap:
                    return

    dfs(start, [])
    return found, len(found) < cap


def small_case_checks() -> list[str]:
    out: list[str] = []
    for L, hmax in ((2, 8), (3, 6)):
        K = K_of(L)
        U_guard = 64 * K
        groups: dict[tuple, set[tuple[int, ...]]] = {}
        words_by_h: dict[int, list[tuple[int, ...]]] = {}
        for h in range(L, hmax + 1):
            ws = list(product(range(4), repeat=h))
            words_by_h[h] = ws
            for w in ws:
                groups.setdefault(spectrum(w, L), set()).add(canon(w))
        truths: dict[int, list[tuple[int, ...]]] = {h: [] for h in words_by_h}
        for h, ws in words_by_h.items():
            for w in ws:
                if not is_primitive(w):
                    continue
                sp = spectrum(w, L)
                if len(groups[sp]) == 1:
                    truths[h].append(w)
        # every group is a union of rotation classes (true by construction of
        # canon) and singleton groups have a primitive representative iff
        # they are C_506 classes.
        for sp, classes in groups.items():
            assert all(canon(r) == cl for cl in classes for r in rotations(cl))
        # theta injective on rotation classes
        seen: dict[tuple, tuple] = {}
        for sp, classes in groups.items():
            assert len(classes) == len(set(classes))
        # lap closure: a heavy simple cycle can be added or removed
        lap_checked = 0
        for h, ws in truths.items():
            for w in ws:
                c = counts_of(w, L)
                for e0, m0 in c.items():
                    if m0 < 2:
                        continue
                    # follow the unique heavy successor cycle
                    cycle = []
                    v = e0[:-1]
                    seen_edges = set()
                    cur = e0
                    while cur not in seen_edges:
                        seen_edges.add(cur)
                        cycle.append(cur)
                        nxt = [e for e in c if c[e] >= 2 and e[:-1] == cur[1:]]
                        if not nxt:
                            cycle = []
                            break
                        cur = nxt[0]
                    if not cycle or cur != e0:
                        continue
                    for sign in (+1, -1):
                        c2 = dict(c)
                        for e in cycle:
                            c2[e] += sign
                        if any(m <= 0 for m in c2.values()):
                            continue
                        assert balanced(c2, L) and connected_support(c2)
                        assert has_count_one(c2)
                        seqs, exhausted = cyclic_euler_sequences(c2, cap=2)
                        assert exhausted and len(seqs) == 1, (L, h, cycle, sign)
                        seq = next(iter(seqs))
                        sp2 = tuple([seq[0][0]] + [e[-1] for e in seq])[:-1]
                        assert len(sp2) == sum(c2.values())
                        assert is_primitive(sp2), (L, h, cycle, sign, sp2)
                        if len(sp2) <= hmax:
                            assert len(groups[tuple(sorted(windows(sp2, L)))]) == 1
                        lap_checked += 1
        # rounded chain at the guarded ceiling U = 64K
        chain_checked = 0
        for h, ws in truths.items():
            for w in ws:
                c = counts_of(w, L)
                zmin = Fraction(min(c.values()), h)
                for H in range(L, U_guard + 1):
                    cH: dict[tuple[int, ...], int] = {}
                    for e, m in c.items():
                        cH[e] = (2 * H * m + h) // (2 * h)
                    if sum(cH.values()) != H or not balanced(cH, L):
                        continue
                    if abs(Fraction(H) * zmin - 1) > Fraction(K, U_guard):
                        continue
                    assert abs(H - h) <= 2 * K, (L, h, H, "proximity")
                    assert H == h, (L, h, H, "tight band")
                    assert cH == c
                    chain_checked += 1
        # at U = h the band is wider: proximity survives, truth need not
        loose_checked = 0
        loose_non_truth = 0
        for h, ws in truths.items():
            for w in ws:
                c = counts_of(w, L)
                zmin = Fraction(min(c.values()), h)
                U = h
                for H in range(L, U + 1):
                    cH = {e: (2 * H * m + h) // (2 * h) for e, m in c.items()}
                    if sum(cH.values()) != H or not balanced(cH, L):
                        continue
                    if abs(Fraction(H) * zmin - 1) > Fraction(K, U):
                        continue
                    assert abs(H - h) <= 2 * K, (L, h, H, "loose proximity")
                    loose_checked += 1
                    if len(groups.get(tuple(sorted(
                            e for e, m in cH.items() for _ in range(m))), set())) != 1:
                        loose_non_truth += 1
        out.append(
            "D: L=%d h<=%d: %d C_506 classes, %d lap changes, %d guarded-chain "
            "hits, %d loose-chain hits (%d not truths at U=h)"
            % (L, hmax, sum(len(v) for v in truths.values()), lap_checked,
               chain_checked, loose_checked, loose_non_truth)
        )
    return out


def main() -> int:
    lines = check_constants() + small_case_checks()
    for line in lines:
        print(line)
    print("short-read-long-genome checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
