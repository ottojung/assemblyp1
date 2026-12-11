#!/usr/bin/env python3
"""Finite checks for docs/research/composition3-audit-506.md (#506).

Standard library only.  Exact integer and Fraction arithmetic; every
logarithm used in a load-bearing comparison is bracketed by rational
atanh series with a positive remainder, and ln 2 comes from the all-positive
series ln 2 = sum_{j>=1} 1/(j 2^j) (a different series from the audited
verifier's 2 atanh(1/3)).

The script checks finite and exact claims only.  It does not check any
analytical proof, minimax statement, documentary label or open branch lemma.
It imports neither the audited verifier nor any other branch verifier.
"""

from __future__ import annotations

from fractions import Fraction as Fr
from itertools import product
from math import isqrt

CHECKS = 0


def ok(condition: bool, message: str) -> None:
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1


# --------------------------------------------------------------- logarithms

def _ln2_bracket(terms: int) -> tuple[Fr, Fr]:
    """ln 2 = sum_{j>=1} 1/(j 2^j): all terms positive, tail bounded."""
    lo = sum(Fr(1, j * 2 ** j) for j in range(1, terms + 1))
    # sum_{j>terms} 1/(j 2^j) <= (1/(terms+1)) * sum_{j>terms} 2^-j
    hi = lo + Fr(1, (terms + 1) * 2 ** terms)
    return lo, hi


LN2_LO, LN2_HI = _ln2_bracket(220)


def _atanh_ln2_bracket(terms: int = 40) -> tuple[Fr, Fr]:
    """Reproduce the audited verifier's formula 2 atanh(1/3), from its text."""
    z = Fr(1, 3)
    partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * partial, 2 * (partial + tail)


def _old_ln2_bracket(m: int = 60) -> tuple[Fr, Fr]:
    """The composition2 alternating-series bracket, reproduced from its text."""
    partial = sum(Fr((-1) ** (j + 1), j) for j in range(1, 2 * m + 1))
    return partial - Fr(1, 2 * m + 1), partial


def ln_bounds(x: Fr, terms: int = 60) -> tuple[Fr, Fr]:
    """Rigorous [lo, hi] with lo <= ln(x) <= hi for a positive Fraction."""
    if x <= 0:
        raise ValueError("log of nonpositive")
    if x == 1:
        return Fr(0), Fr(0)
    if x < 1:
        lo, hi = ln_bounds(1 / x, terms)
        return -hi, -lo
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fr(2) ** e
    while y >= 2:
        y /= 2
        e += 1
    while y < 1:
        y *= 2
        e -= 1
    z = (y - 1) / (y + 1)
    partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    lo, hi = 2 * partial, 2 * (partial + tail)
    if e >= 0:
        return lo + e * LN2_LO, hi + e * LN2_HI
    return lo + e * LN2_HI, hi + e * LN2_LO


def kl_bounds(p: dict, q: dict) -> tuple[Fr, Fr]:
    lo = hi = Fr(0)
    for key, pi in p.items():
        if pi == 0:
            continue
        a, b = ln_bounds(pi / q[key])
        lo += pi * a
        hi += pi * b
    return lo, hi


def entropy_bounds(p: dict) -> tuple[Fr, Fr]:
    lo = hi = Fr(0)
    for v in p.values():
        if v == 0:
            continue
        a, b = ln_bounds(v)
        lo -= v * b
        hi -= v * a
    return lo, hi


# --------------------------------------------------------------- thresholds

def dense_threshold(L: int) -> int:
    """K = min{k >= L : k^2 3136^L >= L^2 3307^L}, by exact integer search."""
    need = -((-L * L * 3307 ** L) // 3136 ** L)
    k = L
    while k * k < need:
        k += 1
    return k


def ceil_fourth_root(x: int) -> int:
    q = isqrt(isqrt(x))
    while q ** 4 < x:
        q += 1
    while q > 0 and (q - 1) ** 4 >= x:
        q -= 1
    return q


def dense_prefix_threshold(L: int) -> int:
    K = dense_threshold(L)
    return max(64 * K, ceil_fourth_root(4 ** L * K * L))


def check_partition() -> None:
    print("[A] thresholds, ordering and regime partition")
    for L in range(2, 201):
        K, K4 = dense_threshold(L), dense_prefix_threshold(L)
        ok(K * K * 3136 ** L >= L * L * 3307 ** L, f"K feasible L={L}")
        ok((K - 1) ** 2 * 3136 ** L < L * L * 3307 ** L, f"K minimal L={L}")
        ok(K > L and 5 * K >= 6 * L and K4 >= 64 * K > K, f"ordering L={L}")
        probes = {L, L + 1, K - 1, K, K + 1, K4 - 1, K4, K4 + 1,
                  (6 * L) // 5 - 1, (6 * L) // 5, (6 * L) // 5 + 1}
        for h in probes:
            if h < L:
                continue
            labels = [name for name, cond in (
                ("R0", h == L),
                ("R1", L < h and 5 * h < 6 * L),
                ("R2", 5 * h >= 6 * L and h < K),
                ("R3", K <= h < K4),
                ("R4", h >= K4),
            ) if cond]
            ok(len(labels) == 1, f"partition L={L} h={h} {labels}")
    ok(dense_threshold(5) == 6, "L=5: K=6=6L/5")

    def widths(L: int) -> tuple[int, int, int]:
        K, K4 = dense_threshold(L), dense_prefix_threshold(L)
        r1 = max(0, (6 * L - 1) // 5 - L)
        r2 = max(0, K - -((-6 * L) // 5))
        return r1, r2, K4 - K

    ok(widths(30) == (5, 31, 219340), f"widths L=30 {widths(30)}")
    ok(widths(100) == (19, 1303, 21867594310228968), f"widths L=100 {widths(100)}")


# --------------------------------------------------------------- dispatch

def dispatch_ceiling(L: int, n: int, exponent: Fr, G: int) -> int:
    U = 0
    for u in range(0, n + L + 2):
        if G * u ** 4 * exponent <= n * L:
            U = u
    return U


def check_dispatch() -> None:
    print("[B] dispatch at an integer exponent, and the 4/3 repair")
    for L in (2, 3, 5, 10):
        for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10)):
            ti = max(3, -((-t.numerator) // t.denominator))
            for G in (1, 2):
                for B in range(L, L + 5):
                    n = -((-G * B ** 4 * ti) // L)
                    ok(dispatch_ceiling(L, n, Fr(ti), G) >= B,
                       f"X1'(1) L={L} t={t} G={G} B={B}")
    L, B, G, t, n = 2, 3, 1, Fr(31, 10), 126
    ok(n * L >= G * B ** 4 * t, "counterexample: real-t budget met")
    ok(G * B ** 4 * 4 > n * L, "counterexample: integer budget missed")
    ok(dispatch_ceiling(L, n, Fr(4), G) == 2 < B, "counterexample: U_ti < B")
    ok(dispatch_ceiling(L, n, Fr(3), G) == 3, "counterexample: U_t = 3")
    for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10)):
        ti = max(3, -((-t.numerator) // t.denominator))
        ok(Fr(ti) <= Fr(4, 3) * t, f"ti <= 4t/3 at t={t}")


# --------------------------------------------------------------- confidence

def check_confidence() -> None:
    print("[C] confidence conversion, union bound, stability factor")
    for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10), Fr(64)):
        ti = max(3, -((-t.numerator) // t.denominator))
        ok(Fr(ti) >= t, f"2^-ti <= 2^-t via ti >= t, t={t}")
        ok(Fr(ti) <= Fr(4, 3) * t, f"ti <= 4t/3, t={t}")
    for k in range(1, 17):
        s = 0
        while 2 ** s < k + 1:
            s += 1
        ok(2 ** s >= k + 1 and s <= 5, f"s(k={k})")
        for t in range(3, 65):
            ok(Fr(k + 1) / 2 ** (t + s) <= Fr(1, 2 ** t), f"union k={k} t={t}")
            ok(Fr(t + 6, t) <= 3, f"(t+6)/t <= 3, t={t}")
            ok(Fr(10) / 2 ** (3 * t) <= Fr(1, 2 ** (t + 2)),
               f"majority 10*2^-3t <= 2^-(t+2), t={t}")
    ok(5 ** 3 == 125, "5^3 = 125")


# --------------------------------------------------------------- guards

def check_guards() -> None:
    print("[D] Lemma G guard-inactivity arithmetic")
    cB, c_eq, G, G_eq = Fr(1, 52500), Fr(1, 10 ** 8), Fr(1), Fr(1)
    C = max(Fr(1), Fr(10 ** 8), Fr(4, 3) * G / cB, 4 * G_eq / c_eq)
    for L in range(2, 201):
        for t in (Fr(3), Fr(7, 2), Fr(10), Fr(64)):
            # B > L: N* >= cB B^4 t/L >= cB L^3 t
            ok(C * cB * L ** 3 * t >= L, f"B>L: n>=L L={L} t={t}")
            ok(C * cB * L ** 3 * t >= t, f"B>L: n>=t L={L} t={t}")
            # B = L: N* >= 1e-8 L(t+ln L) >= 1e-8 L t
            ok(C * c_eq * L * t >= L, f"B=L: n>=L L={L} t={t}")
            ok(C * c_eq * L * t >= t, f"B=L: n>=t L={L} t={t}")


# --------------------------------------------------------------- ln 2

def check_ln2() -> None:
    print("[E] ln 2 bracket repair")
    new_lo, new_hi = _atanh_ln2_bracket(40)
    old_lo, old_hi = _old_ln2_bracket(60)
    ok(old_hi < LN2_LO, "old alternating-series upper bound is below ln 2")
    ok(new_lo <= LN2_LO and LN2_HI <= new_hi,
       "new atanh bracket contains the independent all-positive bracket")
    ok(Fr(693147, 10 ** 6) < new_lo and new_hi < Fr(693148, 10 ** 6),
       "new bracket lies in (0.693147, 0.693148)")
    ok(new_hi - new_lo < Fr(1, 10 ** 12), "new bracket width < 1e-12")


# --------------------------------------------------------------- read laws

K_MATCH, K_MIS = Fr(19, 20), Fr(1, 60)


def read_law(word: str, L: int) -> dict[tuple, Fr]:
    h = len(word)
    out = {}
    for y in product("ACGT", repeat=L):
        total = Fr(0)
        for x in range(h):
            p = Fr(1)
            for i, ch in enumerate(y):
                p *= K_MATCH if word[(x + i) % h] == ch else K_MIS
            total += p
        out[y] = total / h
    return out


def kmer_counts(word: str, k: int) -> dict[str, int]:
    n = len(word)
    counts: dict[str, int] = {}
    for x in range(n):
        c = (word[x:] + word[:x])[:k]
        counts[c] = counts.get(c, 0) + 1
    return counts


def canon(word: str) -> str:
    return min(word[i:] + word[:i] for i in range(len(word)))


def rotation_classes_with_spectrum(word: str, k: int) -> set[str]:
    """All rotation classes of Eulerian words with the k-mer spectrum of word."""
    h = len(word)
    edges: dict[tuple[str, str], int] = {}
    for c, m in kmer_counts(word, k).items():
        edges[(c[:-1], c[1:])] = edges.get((c[:-1], c[1:]), 0) + m
    start = next(iter(edges))[0]
    remaining = dict(edges)
    vertices = [start]
    found: set[str] = set()

    def dfs(v: str) -> None:
        if len(vertices) == h + 1:
            if v == start:
                found.add(canon("".join(x[0] for x in vertices[:h])))
            return
        for edge, m in list(remaining.items()):
            a, b = edge
            if a == v and m > 0:
                remaining[edge] -= 1
                vertices.append(b)
                dfs(b)
                vertices.pop()
                remaining[edge] += 1

    dfs(start)
    return found


def is_primitive(word: str) -> bool:
    h = len(word)
    return all(word != word[d:] + word[:d] for d in range(1, h))


# --------------------------------------------------------------- witnesses

def check_silent_witness() -> None:
    print("[F] silent-mis-decode witness A^198 C / A^199 C at L = 3, B = 200")
    L, B = 3, 200
    S, g = "A" * (B - 2) + "C", "A" * (B - 1) + "C"
    for w in (S, g):
        ok(len(w) <= B, f"length <= B: {len(w)}")
        ok(is_primitive(w), f"primitive {len(w)}")
        classes = rotation_classes_with_spectrum(w, L)
        ok(len(classes) == 1 and classes == {canon(w)},
           f"singleton 3-spectrum fibre {len(w)}")
    qS, qg = read_law(S, L), read_law(g, L)
    kl = kl_bounds(qS, qg)
    Hs, Hg = entropy_bounds(qS), entropy_bounds(qg)
    gap_lo = kl[0] + Hs[0] - Hg[1]
    gap_hi = kl[1] + Hs[1] - Hg[0]
    print(f"    KL in [{float(kl[0]):.3e}, {float(kl[1]):.3e}]")
    print(f"    mean gap in [{float(gap_lo):.3e}, {float(gap_hi):.3e}]")
    ok(kl[1] < Fr(1, 10 ** 6), "KL < 1e-6")
    ok(gap_hi < Fr(1, 8), "mean gap < 1/8")
    ok(gap_lo > 0, "mean gap > 0")
    ok(Fr(26, 100000) < gap_lo and gap_hi < Fr(27, 100000),
       "mean gap is about 2.67e-4")


def check_same_length_constant() -> None:
    print("[G] same-length k* = 1: nstar6 gives 2 lambda^2/h^2, not 8 lambda^4 L/B^4")
    lam = Fr(14, 15)
    h = L = B = 3
    m1_bound = 2 * lam ** 2 / (h * h)
    claimed = 8 * lam ** 4 * Fr(L, B ** 4)
    ok(m1_bound < claimed,
       f"m=1 bound {float(m1_bound)} < claimed {float(claimed)}")
    # the k*=1 bound does prove (US) with c = 2 lambda^2
    for hh in range(2, 30):
        for LL in range(2, hh + 1):
            ok(2 * lam ** 2 / (hh * hh) >= 2 * lam ** 2 * Fr(LL, hh ** 4),
               f"2lambda^2/h^2 >= 2lambda^2 L/B^4 at h={hh} L={LL}")
    # an actual primitive pair at (h,L,B) = (3,3,3) with m = 1 has KL far above
    S, T = "AAC", "ACG"
    ok(is_primitive(S) and is_primitive(T), "AAC, ACG primitive")
    kl = kl_bounds(read_law(S, 3), read_law(T, 3))
    print(f"    KL(AAC||ACG) in [{float(kl[0]):.4f}, {float(kl[1]):.4f}]")
    ok(kl[0] > claimed, "actual KL exceeds the claimed constant in this instance")


def check_union_bound() -> None:
    print("[H] the 4^B union bound costs 2B in the exponent, not B")
    for B in range(1, 41):
        ok(4 ** B == 2 ** (2 * B), f"4^B = 2^(2B), B={B}")
        for t in (3, 10):
            ok(4 ** B * Fr(1, 2 ** (t + 2 * B)) == Fr(1, 2 ** t),
               f"union at t+2B closes, B={B} t={t}")
            ok(4 ** B * Fr(1, 2 ** (t + B)) > Fr(1, 2 ** t),
               f"union at t+B does not close, B={B} t={t}")


def check_constants() -> None:
    print("[I] Theorem 3.1'' constant bookkeeping")
    cB, c_eq, G, G_eq, C0, cq = Fr(1, 52500), Fr(1, 10 ** 8), Fr(1), Fr(1), Fr(1), Fr(1)
    C = max([Fr(1), Fr(10 ** 8), 125 * C0, 125 * cq,
             Fr(4, 3) * G / cB, 4 * G_eq / c_eq])
    ok(C >= Fr(10 ** 8) and C * cB >= Fr(4, 3) * G, "guard and dispatch constants")
    ok(C * c_eq >= 4 * G_eq, "FULLREAD constant")
    ok(C >= 125 * cq and C >= 125 * C0, "branch constants")
    print(f"    sample C = {C} = {float(C):.3e}")


def main() -> int:
    check_partition()
    check_dispatch()
    check_confidence()
    check_guards()
    check_ln2()
    check_silent_witness()
    check_same_length_constant()
    check_union_bound()
    check_constants()
    print(f"OK: {CHECKS} composition3-audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
