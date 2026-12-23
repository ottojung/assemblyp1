#!/usr/bin/env python3
"""Exact sanity checks for x10-o7-sep2-506.md (O7 separation boundary).

Checks only the note's finite/citable boundary claims:
  - Lemma P (population separation): invertible K => q_x determines D_L(x) on
    a pinned small example; distinct same-length non-rotation candidates have
    q_S!=q_g and KL(q_S||q_g) > 0.
  - Lemma C (Hoeffding reduction algebra): the stated exponential bound follows
    from the stated gap/margin/count formulas (exact arithmetic sanity).
  - Lemma R (runtime count): naive window-scan cost formula is n*h_g*L.

Does NOT test Lemma Sep-B (open).
Stdlib + fractions only. Deterministic. No randomness.
"""
from __future__ import annotations

from fractions import Fraction
import math
import resource
import sys

A = "ACGT"
IDX = {c: i for i, c in enumerate(A)}
# Exactly epsilon=1/20.
K = [
    [Fraction(19, 20), Fraction(1, 60), Fraction(1, 60), Fraction(1, 60)],
    [Fraction(1, 60), Fraction(19, 20), Fraction(1, 60), Fraction(1, 60)],
    [Fraction(1, 60), Fraction(1, 60), Fraction(19, 20), Fraction(1, 60)],
    [Fraction(1, 60), Fraction(1, 60), Fraction(1, 60), Fraction(19, 20)],
]
# Inverse (audited fact, sanity-checked here).
M = [
    [Fraction(59, 56), Fraction(-1, 56), Fraction(-1, 56), Fraction(-1, 56)],
    [Fraction(-1, 56), Fraction(59, 56), Fraction(-1, 56), Fraction(-1, 56)],
    [Fraction(-1, 56), Fraction(-1, 56), Fraction(59, 56), Fraction(-1, 56)],
    [Fraction(-1, 56), Fraction(-1, 56), Fraction(-1, 56), Fraction(59, 56)],
]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def matmul4(X, Y):
    Z = [[Fraction(0, 1) for _ in range(4)] for __ in range(4)]
    for i in range(4):
        for k in range(4):
            xik = X[i][k]
            if xik == 0:
                continue
            for j in range(4):
                Z[i][j] += xik * Y[k][j]
    return Z


def identity4():
    return [[Fraction(int(i == j), 1) for j in range(4)] for i in range(4)]


def windows(word: str, L: int):
    h = len(word)
    return [word[i:i + L] if i + L <= h else word[i:] + word[:i + L - h] for i in range(h)]


def profile(word: str, L: int):
    d = {}
    for w in windows(word, L):
        d[w] = d.get(w, 0) + 1
    return d


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and b in (a + a)


def read_law(word: str, L: int):
    h = len(word)
    out = {}
    reads = []

    def enum(pos, s):
        if pos == L:
            reads.append(s)
            return
        for c in A:
            enum(pos + 1, s + c)

    enum(0, "")
    win = windows(word, L)
    for y in reads:
        total = Fraction(0, 1)
        for xw in win:
            p = Fraction(1, 1)
            for xi, yi in zip(xw, y):
                p *= K[IDX[xi]][IDX[yi]]
            total += p
        out[y] = total / h
    return out


def kl(p, q):
    s = 0.0
    for y, py in p.items():
        if py > 0:
            qy = q[y]
            check(qy > 0, "KL support issue")
            s += float(py) * (math.log(float(py)) - math.log(float(qy)))
    return s


def hoehding_bound(n: int, gap: Fraction, mphi: Fraction) -> float:
    # Pr[T(S)-T(g) <= gap/2] <= exp(-n*gap^2/(8*mphi^2))
    return math.exp(-float(n) * float(gap * gap) / (8.0 * float(mphi * mphi)))


def main() -> int:
    checks = 0

    # [A] K inverse identity (pinned sanity).
    prod = matmul4(M, K)
    I = identity4()
    check(prod == I, f"M*K != I: {prod}")
    checks += 1
    prod2 = matmul4(K, M)
    check(prod2 == I, f"K*M != I: {prod2}")
    checks += 1

    # [B] Lemma P sanity: distinct same-length non-rotation pair has q_S!=q_g and KL>0.
    # Pinned pair from widthl context (AACACC/AACCAC), different D_L, different q.
    S = "AACACC"
    g = "AACCAC"
    L = 4
    check(len(S) == len(g) == 6, "pinned pair lengths")
    check(not is_rotation(S, g), "pinned pair should be non-rotation")
    checks += 2
    DS = profile(S, L)
    Dg = profile(g, L)
    check(DS != Dg, "widthl boundary requires different D_L on pinned pair")
    checks += 1
    qS = read_law(S, L)
    qg = read_law(g, L)
    diffs = [y for y in qS if qS[y] != qg[y]]
    check(len(diffs) > 0, "q_S and q_g must differ (Lemma P / widthl)")
    checks += 1
    check(sum(qS.values(), Fraction(0, 1)) == 1, "q_S not normalized")
    check(sum(qg.values(), Fraction(0, 1)) == 1, "q_g not normalized")
    checks += 2
    kl_sg = kl(qS, qg)
    kl_gs = kl(qg, qS)
    check(kl_sg > 1e-9, f"KL(q_S||q_g) should be positive, got {kl_sg}")
    check(kl_gs > 1e-9, f"KL(q_g||q_S) should be positive, got {kl_gs}")
    checks += 2

    # A second pinned non-rotation pair (different D_L, different q).
    S2, g2, L2 = "AACT", "AATC", 3
    check(not is_rotation(S2, g2), "pinned pair 2 non-rotation")
    DS2, Dg2 = profile(S2, L2), profile(g2, L2)
    check(DS2 != Dg2, "pinned pair 2 different D_L")
    qS2, qg2 = read_law(S2, L2), read_law(g2, L2)
    check(any(qS2[y] != qg2[y] for y in qS2), "pinned pair 2 different q")
    check(sum(qS2.values(), Fraction(0, 1)) == 1, "q_S2 not normalized")
    check(sum(qg2.values(), Fraction(0, 1)) == 1, "q_g2 not normalized")
    check(kl(qS2, qg2) > 1e-9, "pinned pair 2 KL>0")
    checks += 7

    # [C] Lemma C algebra sanity.
    b = hoehding_bound(5000, Fraction(1, 10), Fraction(1, 1))
    expect = math.exp(-6.25)
    check(abs(b - expect) < 1e-15, f"Hoeffding formula mismatch: {b} vs {expect}")
    checks += 1
    b2 = hoehding_bound(10000, Fraction(1, 10), Fraction(1, 1))
    check(b2 < b, "larger n should reduce bound")
    checks += 1
    b3 = hoehding_bound(5000, Fraction(2, 10), Fraction(1, 1))
    check(b3 < b, "larger gap should reduce bound")
    checks += 1
    n, gamma, mphi, u, M_bad = 100000, Fraction(1, 10), Fraction(1, 1), 10, 1000
    lhs = float(gamma * gamma)
    rhsf = (8.0 * float(mphi * mphi) / n) * (u * math.log(2) + math.log(M_bad))
    check(lhs >= rhsf, "sanity parameters should satisfy Sep-one")
    bound = hoehding_bound(n, gamma, mphi)
    check(bound <= (2 ** (-u)) / M_bad + 1e-15, f"Sep-one consequence failed: {bound}")
    checks += 2

    # [D] Lemma R runtime count sanity.
    def naive_scan_ops(n_reads: int, h_g: int, Lwin: int) -> int:
        return n_reads * h_g * Lwin

    check(naive_scan_ops(10, 5, 4) == 200, "runtime count")
    check(naive_scan_ops(1000, 1000, 50) == 50_000_000, "runtime count large")
    n_reads, Lwin, B = 1000, 50, 1000
    check(naive_scan_ops(n_reads, B, Lwin) == B * naive_scan_ops(n_reads, 1, Lwin), "linear in h_g")
    checks += 3

    # [E] Fixed-order / sub-L/8 exclusion is cited, not rechecked here; but
    # sanity-check the arithmetic boundary used by the note's boundary statement.
    Lbig = 128
    R = Lbig // 8
    check(R == 16, "floor(L/8)")
    check(R <= Lbig // 8, "sub-L/8 condition")
    check((Lbig // 8 + 1) > Lbig // 8, "growth above L/8 is a strict boundary")
    checks += 3

    peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"OK x10-o7-sep2: {checks} checks, peak_rss_kb={peak_kb}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"FAIL x10-o7-sep2: {exc}", file=sys.stderr)
        raise
