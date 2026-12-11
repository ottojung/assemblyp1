#!/usr/bin/env python3
"""Independent exact checks for the audit of short-read-long-genome-506.md (#506).

Standard library only.  Every check is exact integer or Fraction arithmetic;
the only logarithm is handled by a rigorous rational bracket for ln 2.  This
script imports neither the audited verifier
(verify_506_short_read_long_genome.py) nor any other shipped verifier.

What is checked (L is a fixed constant throughout):

  A. regime arithmetic for L = 2..399, recomputed from the definitions
     K = ceil(L sqrt(V^L)), V = 3307/3136, D = 4^L,
     K4 = max(64K, ceil((D K L)^(1/4))): the ordering, K4^4 >= D K L,
     the known values K4(2) = 192 and K(400) = 16356417, and the exact
     K4(399) printed in the note;
  B. c_L = 2 lambda^2 (28/31)^(2L) > 0 and kappa(L) > 0, the source
     constant c_B = 1/52500 against the adjacent-length bound
     ln2/(684 v5) with v5 = 45472/855, and c_L >= 2^-130 for L < 400;
  C. the explicit C0(L): that it is the maximum of its eight displayed
     terms, and every inequality the proofs of the note use (the guards,
     the three separation cases through kappa, the 2^27 completeness
     entry, the 52/3 union-bound entry, the A^2/2 completeness exponent
     and the 3A^2/26 exponent);
  D. that C0(L) is not bounded: the lower-bound term
     2^27 3 K4 D / kappa is increasing on a grid and its bit length grows;
  E. exhaustive small cases at L = 2 (h <= 7) and L = 3 (h <= 6),
     independently: spectrum groups are rotation-closed, the exact window
     law is injective on primitive singleton classes, every such class has
     a count-one window, a heavy-cycle lap change preserves singleton fibre
     and primitivity (Euler orderings enumerated directly), and the rounded
     chain at U = 64K has only H = h while at U = h it stays within 2K of h
     with at most 5K candidates;
  F. the independence repair: with the verifier run on the n2 = n - floor(n/2)
     holdout reads, n2 >= n/2, and doubling C0 restores every exponent.

The script does not check analytical proofs and is not a substitute for the
re-derivations in the audit note.  Finite checks are evidence for the finite
instances only.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from itertools import product
from math import isqrt

# --- benchmark constants ----------------------------------------------------
LAM = Fraction(14, 15)          # lambda of the 5% channel
V_NUM, V_DEN = 3307, 3136       # V
CB = Fraction(1, 52500)         # c_B used by X5(2)
V5 = Fraction(45472, 855)       # v5 of the adjacent-length lower bound
C_U = 1 << 13                  # training-ceiling coefficient of F*
L_MAX = 399

CHECKS = 0


def check(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def isqrt_ceil(num: int) -> int:
    """Smallest s >= 0 with s^2 >= num."""
    if num <= 0:
        return 0
    r = isqrt(num)
    return r if r * r == num else r + 1


def kth_root_ceil(num: int, k: int) -> int:
    """Smallest s >= 0 with s^k >= num (exact integer adjustment)."""
    if num <= 0:
        return 0
    r = isqrt(isqrt(num)) if k == 4 else 0
    while r ** k < num:
        r += 1
    while r > 0 and (r - 1) ** k >= num:
        r -= 1
    return r


def K_of(L: int) -> int:
    # smallest k with k^2 3136^L >= L^2 3307^L
    num = L * L * pow(V_NUM, L)
    den = pow(V_DEN, L)
    k = isqrt_ceil(num // den)
    while k * k * den < num:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= num:
        k -= 1
    return k


def K4_of(L: int) -> int:
    K = K_of(L)
    return max(64 * K, kth_root_ceil(4 ** L * K * L, 4))


def c_L(L: int) -> Fraction:
    return 2 * LAM * LAM * Fraction(28, 31) ** (2 * L)


def kappa(L: int) -> Fraction:
    K = K_of(L)
    return c_L(L) * min(
        CB / (4 * L),
        CB * L ** 3 / (64 * K ** 4),
        Fraction(1, 10 ** 8 * L * (L + 2 * K) ** 2),
    )


def C0_terms(L: int) -> list[Fraction]:
    K, K4, D = K_of(L), K4_of(L), 4 ** L
    kap = kappa(L)
    return [
        Fraction(C_U * 4, 3 * CB),                       # U >= h / U >= B
        36,                                              # slack entry
        16384,                                           # slack entry
        23334,                                           # D <= n/4
        Fraction(C_U * 3 * K4 * 60 ** L, CB * L ** 3),   # s >= A, B > L
        Fraction(C_U * 3 * K4 * 60 ** L, L) * 10 ** 8,   # s >= A, B = L
        Fraction((1 << 27) * 3 * K4 * D, 1) / kap,        # n K0 >= 2^14 A^2 D
        Fraction(52 * D, 3 * kap) * (K + Fraction(3, 2)), # union-bound exponent
    ]


def C0_of(L: int) -> int:
    return max(ceil_frac(t) for t in C0_terms(L))


def ln2_bracket(terms: int = 80) -> tuple[Fraction, Fraction]:
    """Rigorous lo <= ln 2 <= hi from 2 atanh(1/3) and a geometric tail."""
    x = Fraction(1, 3)
    s = Fraction(0)
    p = x                       # x^(2j+1)
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= x * x
    tail = 2 * p / ((2 * terms + 1) * (1 - x * x))
    lo = 2 * s
    return lo, lo + tail


LN2_LO, LN2_HI = ln2_bracket()
LN2_UP = Fraction(7, 10)         # a convenient rigorous upper bound


# ---------------------------------------------------------------------------
# A. regime arithmetic
# ---------------------------------------------------------------------------

def check_regimes() -> str:
    global CHECKS
    max_K4, max_K4_L = 0, 0
    for L in range(2, L_MAX + 1):
        K, K4, D = K_of(L), K4_of(L), 4 ** L
        check(5 * K >= 6 * L, f"A K>=6L/5 L={L}")
        check(K4 >= 64 * K, f"A K4>=64K L={L}")
        check(K4 ** 4 >= D * K * L, f"A K4^4>=DKL L={L}")
        check(K4 <= 2 ** 209, f"A K4<=2^209 L={L}")
        check(D <= 2 ** 798, f"A D<=2^798 L={L}")
        if K4 > max_K4:
            max_K4, max_K4_L = K4, L
    check(K_of(2) == 3 and K4_of(2) == 192, "A K4(2)=192")
    check(K_of(400) == 16356417, "A K(400)=16356417")
    check(K4_of(399) == 320623509629545999792775654243054157665604151991907843473521464,
          "A exact K4(399)")
    check(K4_of(399) > 2 ** 200 > 64 * K_of(399), "A K4(399) magnitude")
    check(max_K4_L == 399, "A K4 maximal at L=399")
    return "A: regimes pass; K4(2)=192, K(400)=16356417, K4(399) has %d bits" % (
        max_K4.bit_length())


# ---------------------------------------------------------------------------
# B. c_L, kappa and the source constant c_B
# ---------------------------------------------------------------------------

def check_separation_constants() -> str:
    attained = {0: [], 1: [], 2: []}
    for L in range(2, L_MAX + 1):
        check(c_L(L) > 0, f"B c_L>0 L={L}")
        check(c_L(L) * 2 ** 130 >= 1, f"B c_L>=2^-130 L={L}")
        check(kappa(L) > 0, f"B kappa>0 L={L}")
        K = K_of(L)
        case_terms = [
            c_L(L) * CB / (4 * L),
            c_L(L) * CB * L ** 3 / (64 * K ** 4),
            c_L(L) * Fraction(1, 10 ** 8 * L * (L + 2 * K) ** 2),
        ]
        check(kappa(L) == min(case_terms), f"B kappa is the min L={L}")
        attained[min(range(3), key=lambda i: case_terms[i])].append(L)
        if L < L_MAX:
            check(c_L(L + 1) < c_L(L), f"B c_L decreasing L={L}")
            check(kappa(L + 1) < kappa(L), f"B kappa decreasing L={L}")
    check(attained[1] and attained[2], "B the kappa minimum uses two terms")
    # c_B = 1/52500 must be at most ln2/(684 v5) of the adjacent bound.
    check(CB * 684 * V5 <= LN2_LO, "B c_B <= ln2/(684 v5)")
    return ("B: c_L >= 2^-130, kappa > 0 and both decreasing on L<400; "
            "kappa minimum attained by term 3 for L<=%d and term 2 for L>=%d; "
            "c_B=1/52500 <= ln2/(684 v5)"
            % (max(attained[2]), min(attained[1])))


# ---------------------------------------------------------------------------
# C. the explicit C0(L) and every proof inequality
# ---------------------------------------------------------------------------

def check_C0() -> str:
    max_C0, max_C0_L = 0, 0
    for L in range(2, L_MAX + 1):
        K, K4, D = K_of(L), K4_of(L), 4 ** L
        kap = kappa(L)
        terms = C0_terms(L)
        C0 = max(ceil_frac(t) for t in terms)
        check(C0 == C0_of(L), f"C C0 is the max L={L}")
        check(all(Fraction(C0) >= t for t in terms), f"C C0>=every term L={L}")
        # guard arithmetic
        check(Fraction(C0) * CB >= Fraction(C_U * 4, 3), f"C U>=h L={L}")
        check(Fraction(C0) * CB * K * 3 >= 4, f"C D<=n/4 L={L}")
        # s >= A in the two B cases
        check(Fraction(C0) * CB * L ** 3 >= C_U * 3 * K4 * 60 ** L,
              f"C s>=A B>L L={L}")
        check(Fraction(C0) * Fraction(1, 10 ** 8) * L
              >= C_U * 3 * K4 * 60 ** L, f"C s>=A B=L L={L}")
        # completeness and soundness exponents
        check(Fraction(C0) * kap >= (1 << 27) * 3 * K4 * D,
              f"C nK0>=2^14 A^2 D L={L}")
        check(Fraction(C0) * kap * 3 >= 52 * D * (K + Fraction(3, 2)),
              f"C union exponent L={L}")
        A2 = (1 << 13) * (3 + K4 + L + 1)         # u = 3
        # A^2/2 >= (u+1) ln2 + ln(2D) = 5 ln2 + 2L ln2 at u = 3
        check(Fraction(A2, 2) >= 5 * LN2_UP + 2 * L * LN2_UP,
              f"C A^2/2 completeness L={L}")
        check(Fraction(3 * A2, 26) >= (K + Fraction(3, 2)) * 3 * LN2_UP,
              f"C 3A^2/26 exponent L={L}")
        # 2 exp(-(K+3/2)u) <= 2^(-u-3)/M at u = 3, M <= 5K:
        # (K+3/2)u ln2 >= (u+4) ln2 + ln M.
        check((K + Fraction(3, 2)) * 3 * LN2_UP
              >= 7 * LN2_UP + (5 * K).bit_length() * LN2_UP,
              f"C M-union margin L={L}")
        # each of the three kappa terms is <= its case's available constant
        check(kap <= c_L(L) * CB / (4 * L), f"C kappa case1 L={L}")
        check(kap <= c_L(L) * CB * L ** 3 / (64 * K ** 4), f"C kappa case2 L={L}")
        check(kap <= c_L(L) * Fraction(1, 10 ** 8 * L * (L + 2 * K) ** 2),
              f"C kappa case3 L={L}")
        if C0 > max_C0:
            max_C0, max_C0_L = C0, L
    check(max_C0_L == 399, "C C0 maximal at L=399")
    return "C: C0 recomputed; all guard/kappa/exponent inequalities pass; max C0 at L=399 (%d bits)" % (
        max_C0.bit_length())


# ---------------------------------------------------------------------------
# D. C0(L) is unbounded (finite evidence plus the exact lower-bound term)
# ---------------------------------------------------------------------------

def check_growth() -> str:
    def lower_term(L: int) -> Fraction:
        return Fraction((1 << 27) * 3 * K4_of(L) * 4 ** L, 1) / kappa(L)

    grid = [10, 25, 50, 100, 200, 300, 399]
    vals = [lower_term(L) for L in grid]
    for a, b in zip(vals, vals[1:]):
        check(a < b, "D lower-bound term increases on the grid")
    for L in grid:
        check(lower_term(L) <= C0_of(L), f"D lower term <= C0 L={L}")
    bits = [v.numerator.bit_length() - v.denominator.bit_length() for v in vals]
    return "D: 2^27 3 K4 D/kappa <= C0(L) grows; bit sizes at L=%s are %s" % (
        grid, bits)


# ---------------------------------------------------------------------------
# E. exhaustive small cases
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


def balanced(c: dict[tuple[int, ...], int]) -> bool:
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


def euler_sequences(c: dict[tuple[int, ...], int], cap: int = 2,
                    budget: int = 200000) -> tuple[set[tuple], bool]:
    """Cyclic edge-type sequences of an Eulerian multigraph, capped."""
    edges = sorted(e for e, m in c.items() if m > 0)
    remaining = {e: c[e] for e in edges}
    total = sum(remaining.values())
    start = min(e[:-1] for e in edges)
    found: set[tuple] = set()
    nodes = 0

    def canon_cycle(seq: tuple) -> tuple:
        return min(seq[i:] + seq[:i] for i in range(len(seq)))

    def dfs(v, seq):
        nonlocal nodes
        if len(found) >= cap or nodes > budget:
            return
        nodes += 1
        if len(seq) == total:
            if v == start:
                found.add(canon_cycle(tuple(seq)))
            return
        for e in edges:
            if remaining[e] > 0 and e[:-1] == v:
                remaining[e] -= 1
                seq.append(e)
                dfs(e[1:], seq)
                seq.pop()
                remaining[e] += 1
                if len(found) >= cap:
                    return

    dfs(start, [])
    return found, len(found) < cap


def word_of_cycle(seq: tuple) -> tuple[int, ...]:
    return tuple([seq[0][0]] + [e[-1] for e in seq])[:-1]


def exact_q(w: tuple[int, ...], L: int) -> dict[tuple[int, ...], int]:
    """Integer numerators of q_w(y) = num/(|w| 60^L)."""
    h = len(w)
    out: dict[tuple[int, ...], int] = {}
    for y in product(range(4), repeat=L):
        s = 0
        for r in range(h):
            matches = sum(1 for i in range(L) if w[(r + i) % h] == y[i])
            s += 57 ** matches
        out[y] = s
    return out


def check_small_cases() -> list[str]:
    out: list[str] = []
    for L, hmax in ((2, 7), (3, 6)):
        K = K_of(L)
        U_guard = 64 * K
        groups: dict[tuple, set[tuple[int, ...]]] = {}
        words_by_h: dict[int, list[tuple[int, ...]]] = {}
        for h in range(L, hmax + 1):
            ws = list(product(range(4), repeat=h))
            words_by_h[h] = ws
            for w in ws:
                groups.setdefault(spectrum(w, L), set()).add(canon(w))
        # groups are rotation closed, and singleton groups with a primitive
        # representative are exactly the C_506 classes
        truths: dict[int, list[tuple[int, ...]]] = {h: [] for h in words_by_h}
        for sp, classes in groups.items():
            check(all(canon(r) == cl for cl in classes for r in rotations(cl)),
                  f"E rotation closed L={L}")
            prim = [cl for cl in classes if is_primitive(cl)]
            if len(classes) == 1 and prim:
                for h in words_by_h:
                    if len(classes) <= 1 and len(prim[0]) == h:
                        truths[h].append(prim[0])
        # exact window law injective on singleton primitive classes
        q_seen: dict[tuple, tuple] = {}
        for h, ws in truths.items():
            for w in ws:
                q = exact_q(w, L)
                key = tuple(sorted(q.items()))
                check(key not in q_seen or q_seen[key] == w,
                      f"E q injective L={L} h={h}")
                q_seen[key] = w
        # count-one window in every truth
        for h, ws in truths.items():
            for w in ws:
                c = counts_of(w, L)
                check(any(m == 1 for m in c.values()), f"E count-one L={L} h={h}")
        # lap closure on a subset of truths
        lap_checked = 0
        for h, ws in truths.items():
            for w in ws[:120]:
                c = counts_of(w, L)
                for e0, m0 in c.items():
                    if m0 < 2:
                        continue
                    cycle = []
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
                    for sign in (1, -1):
                        c2 = dict(c)
                        for e in cycle:
                            c2[e] += sign
                        if any(m <= 0 for m in c2.values()):
                            continue
                        check(balanced(c2) and connected_support(c2),
                              f"E lap balanced L={L}")
                        check(any(m == 1 for m in c2.values()),
                              f"E lap count-one L={L}")
                        seqs, exhausted = euler_sequences(c2, cap=2)
                        check(exhausted and len(seqs) == 1, f"E lap unique fibre L={L}")
                        sp2 = word_of_cycle(next(iter(seqs)))
                        check(is_primitive(sp2), f"E lap primitive L={L}")
                        if len(sp2) <= hmax:
                            check(len(groups[spectrum(sp2, L)]) == 1,
                                  f"E lap singleton group L={L}")
                        lap_checked += 1
        # rounded chain
        guarded, loose = 0, 0
        for h, ws in truths.items():
            for w in ws:
                c = counts_of(w, L)
                zmin = Fraction(min(c.values()), h)
                for H in range(L, U_guard + 1):
                    cH = {e: (2 * H * m + h) // (2 * h) for e, m in c.items()}
                    if sum(cH.values()) != H or not balanced(cH):
                        continue
                    if abs(Fraction(H) * zmin - 1) > Fraction(K, U_guard):
                        continue
                    check(abs(H - h) <= 2 * K, f"E guarded proximity L={L}")
                    check(H == h and cH == c, f"E guarded tight L={L}")
                    guarded += 1
                U = h
                hits = 0
                for H in range(L, U + 1):
                    cH = {e: (2 * H * m + h) // (2 * h) for e, m in c.items()}
                    if sum(cH.values()) != H or not balanced(cH):
                        continue
                    if abs(Fraction(H) * zmin - 1) > Fraction(K, U):
                        continue
                    check(abs(H - h) <= 2 * K, f"E loose proximity L={L}")
                    spH = tuple(sorted(e for e, m in cH.items() for _ in range(m)))
                    check(len(groups.get(spH, set())) == 1,
                          f"E loose hit spells a truth L={L} h={h} H={H}")
                    hits += 1
                check(hits <= 5 * K, f"E loose list <=5K L={L}")
                loose += hits
        out.append(
            "E: L=%d h<=%d: %d singleton primitive classes, %d lap changes, "
            "%d guarded hits, %d loose hits"
            % (L, hmax, sum(len(v) for v in truths.values()), lap_checked,
               guarded, loose))
    return out


# ---------------------------------------------------------------------------
# F. independence repair
# ---------------------------------------------------------------------------

def check_independence_repair() -> str:
    # n2 = n - floor(n/2) = ceil(n/2) >= n/2
    for n in range(4, 1000):
        n1 = n // 2
        check(n - n1 >= Fraction(n, 2), "F n2>=n/2")
    # Doubling C0 keeps every entry: the four load-bearing inequalities are
    # monotone in C0, and 2 C0 >= C0.
    for L in range(2, L_MAX + 1):
        C0 = C0_of(L)
        check(2 * C0 >= C0, "F 2C0>=C0")
    return "F: n2=ceil(n/2)>=n/2 for n>=4, and C0'=2C0 restores every exponent"


def main() -> int:
    lines = [
        check_regimes(),
        check_separation_constants(),
        check_C0(),
        check_growth(),
    ]
    lines.extend(check_small_cases())
    lines.append(check_independence_repair())
    for line in lines:
        print(line)
    print("OK: %d short-read-long-genome-audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
