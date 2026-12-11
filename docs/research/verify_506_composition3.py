#!/usr/bin/env python3
"""Finite checks for docs/research/composition3-promise-506.md (#506).

Standard library only. Exact integer/Fraction arithmetic; every read-law KL or
entropy bracket uses rigorous rational bounds on logarithms (atanh series with
range reduction to [1,2), and the corrected ln 2 = 2 atanh(1/3) bracket with a
positive remainder).  The composition2 alternating-series ln 2 bracket is
reproduced only to exhibit that it excluded ln 2.

The script checks finite and exact claims only. It does not check any
analytical proof, minimax statement or open branch lemma.
"""

from __future__ import annotations

from fractions import Fraction as Fr
from itertools import product
from math import gcd, isqrt

CHECKS = 0


def ok(condition: bool, message: str) -> None:
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1


def frac_ceil(x: Fr) -> int:
    return -((-x.numerator) // x.denominator)


# ---------------------------------------------------------------- logarithms

def _ln2_bracket(terms: int = 40) -> tuple[Fr, Fr]:
    """Rigorous bracket for ln 2 = 2 atanh(1/3), positive tail."""
    z = Fr(1, 3)
    partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * partial, 2 * (partial + tail)


LN2_LO, LN2_HI = _ln2_bracket()


def _old_ln2_bracket() -> tuple[Fr, Fr]:
    """The composition2 bracket: alternating harmonic partial sum as upper."""
    m = 60
    partial = sum(Fr((-1) ** (j + 1), j) for j in range(1, 2 * m + 1))
    return partial - Fr(1, 2 * m + 1), partial


def log_bounds(x: Fr) -> tuple[Fr, Fr]:
    """Rigorous [lo, hi] with lo <= ln(x) <= hi for a positive Fraction."""
    if x <= 0:
        raise ValueError("log of nonpositive")
    if x == 1:
        return Fr(0), Fr(0)
    if x < 1:
        lo, hi = log_bounds(1 / x)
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
    m = 40
    partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(m))
    tail = z ** (2 * m + 1) / ((2 * m + 1) * (1 - z * z))
    ly_lo, ly_hi = 2 * partial, 2 * (partial + tail)
    if e >= 0:
        return ly_lo + e * LN2_LO, ly_hi + e * LN2_HI
    return ly_lo + e * LN2_HI, ly_hi + e * LN2_LO


def kl_bounds(p: dict, q: dict) -> tuple[Fr, Fr]:
    lo, hi = Fr(0), Fr(0)
    for key, pi in p.items():
        if pi == 0:
            continue
        a, b = log_bounds(pi / q[key])
        lo += pi * a
        hi += pi * b
    return lo, hi


def entropy_bounds(p: dict) -> tuple[Fr, Fr]:
    lo, hi = Fr(0), Fr(0)
    for v in p.values():
        if v == 0:
            continue
        a, b = log_bounds(v)
        lo -= v * b
        hi -= v * a
    return lo, hi


# ---------------------------------------------------------------- thresholds

def dense_threshold(L: int) -> int:
    """K = ceil(L sqrt(V^L)) as the minimal k with k^2 3136^L >= L^2 3307^L."""
    need = -((-L * L * 3307 ** L) // 3136 ** L)
    k = isqrt(need)
    if k * k < need:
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


def classify(L: int, h: int) -> str:
    K = dense_threshold(L)
    K4 = dense_prefix_threshold(L)
    if h == L:
        return "R0"
    if 5 * h < 6 * L:
        return "R1"
    if h < K:
        return "R2"
    if h < K4:
        return "R3"
    return "R4"


def check_thresholds() -> None:
    print("[A] regime thresholds, partition and widths")
    for L in range(2, 301):
        K = dense_threshold(L)
        K4 = dense_prefix_threshold(L)
        ok(K * K * 3136 ** L >= L * L * 3307 ** L, f"K feasible L={L}")
        ok((K - 1) ** 2 * 3136 ** L < L * L * 3307 ** L, f"K minimal L={L}")
        ok(K > L, f"K>L L={L}")
        ok(5 * K >= 6 * L, f"5K>=6L L={L}")
        ok(K4 >= 64 * K and K4 > K, f"K4>K L={L}")
        ok(K4 ** 4 >= 4 ** L * K * L, f"K4 fourth root L={L}")
        probes = {L - 1, L, L + 1, K - 1, K, K + 1, K4 - 1, K4, K4 + 1,
                  (6 * L) // 5 - 1, (6 * L) // 5, (6 * L) // 5 + 1, (6 * L + 4) // 5}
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
            ok(len(labels) == 1 and labels[0] == classify(L, h),
               f"partition L={L} h={h} {labels}")
    ok(dense_threshold(5) == 6 and 6 * 5 == 5 * 6, "L=5 K=6=6L/5")

    def widths(L: int) -> tuple[int, int, int]:
        K = dense_threshold(L)
        K4 = dense_prefix_threshold(L)
        r1_hi = (6 * L - 1) // 5
        r2_lo = -((-6 * L) // 5)
        return max(0, r1_hi - L), max(0, K - r2_lo), K4 - K

    ok(widths(30) == (5, 31, 219340), f"widths L=30 {widths(30)}")
    ok(widths(100) == (19, 1303, 21867594310228968), f"widths L=100 {widths(100)}")


# ---------------------------------------------------------------- dispatch

def dispatch_ceiling(L: int, n: int, ti: int, G: int) -> int:
    lo, hi = 0, n + L + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if G * mid ** 4 * ti <= n * L:
            lo = mid
        else:
            hi = mid - 1
    return lo


def check_dispatch() -> None:
    print("[B] dispatch at an integer exponent")
    for L in (2, 3, 5, 10):
        for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10)):
            ti = max(3, frac_ceil(t))
            for G in (1, 2):
                for B in range(L, L + 6):
                    need = G * B ** 4 * ti
                    n = -((-need) // L)
                    ok(dispatch_ceiling(L, n, ti, G) >= B,
                       f"dispatch L={L} t={t} G={G} B={B}")
    L, B, G, t, n = 2, 3, 1, Fr(31, 10), 126
    ti = 4
    ok(n * L >= G * B ** 4 * t, "counterexample: real-t budget met")
    ok(G * B ** 4 * ti > n * L, "counterexample: integer budget missed")
    ok(dispatch_ceiling(L, n, ti, G) == 2 < B, "counterexample: U_ti < B")
    ok(dispatch_ceiling(L, n, 3, G) == 3, "counterexample: U_t = 3")
    for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10)):
        ok(Fr(max(3, frac_ceil(t))) <= Fr(4, 3) * t, "ti <= 4t/3")


# ---------------------------------------------------------------- confidence

def check_confidence() -> None:
    print("[C] confidence conversion, union bound, stability factor")
    for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10), Fr(64)):
        ti = max(3, frac_ceil(t))
        ok(ti <= Fr(4, 3) * t, f"ti<=4t/3 t={t}")
        # exact integer form: 2^-ti <= 2^-t iff ti >= t (no floating point)
        ok(Fr(ti) >= t, f"2^-ti<=2^-t via ti>=t t={t}")
    for k in range(1, 17):
        s = 0
        while 2 ** s < k + 1:
            s += 1
        ok(2 ** s >= k + 1 and s <= 5, f"s(k={k})={s}")
        for t in range(3, 65):
            ok(Fr(k + 1) * Fr(1, 2 ** (t + s)) <= Fr(1, 2 ** t),
               f"union k={k} t={t}")
            ok(Fr(t + 6, t) <= 3, f"(t+6)/t<=3 t={t}")
            ok(Fr(10) * Fr(1, 2 ** (3 * t)) <= Fr(1, 2 ** (t + 2)),
               f"majority 10*2^-3t <= 2^-(t+2) t={t}")
    ok(5 ** 3 == 125, "5^3")


# ---------------------------------------------------------------- guards

def check_guards() -> None:
    print("[D] guard inactivity (Lemma G) arithmetic")
    cB = Fr(1, 52500)
    c_eq = Fr(1, 10 ** 8)
    G = Fr(1)
    C = max(Fr(4, 3) * G / cB, Fr(10 ** 8))
    for L in range(2, 201):
        for t in (Fr(3), Fr(7, 2), Fr(10), Fr(64)):
            # B > L: N* >= cB L^3 t
            ok(C * cB * L ** 3 * t >= L, f"B>L guard n>=L L={L} t={t}")
            ok(C * cB * L ** 3 * t >= t, f"B>L guard n>=t L={L} t={t}")
            # B = L: N* >= 1e-8 L (t + ln L) >= 1e-8 L t
            ok(C * c_eq * L * t >= L, f"B=L guard n>=L L={L} t={t}")
            ok(C * c_eq * L * t >= t, f"B=L guard n>=t L={L} t={t}")


# ---------------------------------------------------------------- X5 scales

def check_yardstick() -> None:
    print("[E] X5 sample-scale comparisons")
    for L in range(2, 1001):
        b = 0
        while 2 ** b < L:
            b += 1
        ok(2 ** b < 2 * L, f"2^b<2L L={L}")
        ok(2 ** b < L * L, f"2^b<L^2 L={L}")
        for B in (L, L + 1, L + 3):
            ok(B ** 4 // L >= L ** 3, f"B^4/L>=L^3 L={L} B={B}")
    ok(14000 <= 15000, "14000<=15000")
    ok(Fr(14000) / Fr(1, 10 ** 8) == Fr(14 * 10 ** 11), "14000/1e-8 = 1.4e12")


# ---------------------------------------------------------------- dense

def check_dense() -> None:
    print("[F] dense/de Bruijn arithmetic")
    for L in range(6, 121):
        h = 4 ** (L - 1)
        K = dense_threshold(L)
        K4 = dense_prefix_threshold(L)
        ok(h >= 64 * K, f"h>=64K L={L}")
        ok(h ** 4 >= 4 ** L * K * L, f"h^4>=D K L L={L}")
        ok(h >= K4, f"4^(L-1)>=K4 L={L}")
    for L in range(11, 80):
        ok(2 ** (L - 1) >= dense_prefix_threshold(L), f"2^(L-1)>=K4 L={L}")


# ---------------------------------------------------------------- nstar6

def check_nstar6() -> None:
    print("[G] nstar6 same-length constants")
    lam = Fr(14, 15)
    ok(4 * lam ** 2 == Fr(784, 225), "4 lambda^2")
    ok(8 * lam ** 4 == Fr(307328, 50625), "8 lambda^4")
    for m in range(2, 61):
        ok(Fr(1, 2) * (4 * lam ** 2) ** m >= 8 * lam ** 4,
           f"(1/2)(4lambda^2)^m >= 8lambda^4 m={m}")
    for h in range(2, 40):
        for L in range(2, h + 1):
            B = h
            ok(Fr(1, h * h) >= Fr(L, B ** 4), f"1/h^2 >= L/B^4 h={h} L={L}")


# ---------------------------------------------------------------- nstar7

def check_nstar7() -> None:
    print("[H] nstar7 cross-length constants")
    lam = Fr(14, 15)
    ok(lam * Fr(30, 31) == Fr(28, 31), "lambda*30/31 = 28/31")
    dominance = 4 * lam ** 4 * (Fr(31, 28)) ** 4
    ok(dominance > 4, f"dominance {dominance} > 4")
    ok(Fr(456, 100) <= dominance <= Fr(457, 100), f"dominance ~ 4.56: {dominance}")
    norm = 32 * lam ** 4 * Fr(28, 31) ** 2
    ok(Fr(1981, 100) <= norm < Fr(1982, 100), f"32lambda^4(28/31)^2 ~ 19.81: {norm}")
    g3 = 8 * lam ** 4 * Fr(28, 31) ** 2 / 9
    ok(Fr(549, 1000) <= g3 <= Fr(551, 1000), f"g=3 constant ~ 0.550: {g3}")


# ---------------------------------------------------------------- bldecode4

def kmer_counts(word: str, k: int) -> dict[str, int]:
    L = len(word)
    counts: dict[str, int] = {}
    for x in range(L):
        c = "".join(word[(x + i) % L] for i in range(k))
        counts[c] = counts.get(c, 0) + 1
    return counts


def euler_rotation_classes(word: str, k: int) -> tuple[set[str], int]:
    """All rotation classes of Eulerian words with the k-mer spectrum of word."""
    L = len(word)
    counts = kmer_counts(word, k)
    edges: dict[tuple[str, str], int] = {}
    for c, m in counts.items():
        edges[(c[:-1], c[1:])] = edges.get((c[:-1], c[1:]), 0) + m
    start = next(iter(edges))[0]
    outdeg_start = sum(m for (a, _b), m in edges.items() if a == start)
    results: set[str] = set()

    def canon(w: str) -> str:
        return min(w[i:] + w[:i] for i in range(len(w)))

    remaining = dict(edges)
    verts = [start]

    def dfs(v: str) -> None:
        if len(verts) == L + 1:
            if v == start:
                results.add(canon("".join(x[0] for x in verts[:L])))
            return
        for (a, b) in list(remaining):
            if a == v and remaining[(a, b)] > 0:
                remaining[(a, b)] -= 1
                verts.append(b)
                dfs(b)
                verts.pop()
                remaining[(a, b)] += 1

    dfs(start)
    return results, outdeg_start


def check_bldecode4() -> None:
    print("[I] bldecode4 dispatch witness")
    for L in range(10, 14):
        word = "A" * (L - 1) + "C"
        classes, outdeg = euler_rotation_classes(word, 9)
        ok(len(classes) == 1 and classes == {word}, f"9-mer rigid L={L}")
        ok(outdeg == L - 8 >= 2, f"out-degree L-8 at A^8, L={L}: {outdeg}")


# ---------------------------------------------------------------- Prop 5.4

def read_probability(g: str, L: int, y: str) -> Fr:
    h = len(g)
    tot = Fr(0)
    for x in range(h):
        p = Fr(1)
        for i, ch in enumerate(y):
            a = g[(x + i) % h]
            p *= Fr(19, 20) if a == ch else Fr(1, 60)
        tot += p
    return tot / h


def check_prop54() -> None:
    print("[J] Proposition 5.4 range counterexample")
    g = "A" * 99 + "C"
    val = read_probability(g, 3, "AAA")
    ok(val == Fr(166421, 200000), f"q_A99C(AAA)={val}")
    ok(val > Fr(1, 100), "range bound q_g <= 1/h_g is false")


# ---------------------------------------------------------------- silent mis-decode

def read_law(word: str, L: int) -> dict[tuple, Fr]:
    letters = "ACGT"
    h = len(word)
    out = {}
    for y in product(letters, repeat=L):
        tot = Fr(0)
        for x in range(h):
            p = Fr(1)
            for i, ch in enumerate(y):
                a = word[(x + i) % h]
                p *= Fr(19, 20) if a == ch else Fr(1, 60)
            tot += p
        out[y] = tot / h
    return out


def check_silent_misdecode() -> None:
    print("[K] silent-mis-decode witness: A^198 C vs A^199 C at L=3")
    L, B = 3, 200
    S = "A" * (B - 2) + "C"
    g = "A" * (B - 1) + "C"
    for w in (S, g):
        classes, _ = euler_rotation_classes(w, L)
        ok(len(classes) == 1 and classes == {w}, f"singleton 3-spectrum fibre {len(w)}")
        ok(len(set(w[i:] + w[:i] for i in range(len(w)))) == len(w),
           f"primitive {len(w)}")
    qS = read_law(S, L)
    qg = read_law(g, L)
    kl_lo, kl_hi = kl_bounds(qS, qg)
    ok(kl_hi < Fr(1, 10 ** 6), f"KL < 1e-6: [{float(kl_lo)}, {float(kl_hi)}]")
    Hs = entropy_bounds(qS)
    Hg = entropy_bounds(qg)
    # gap = E_qg s_g - E_qS s_g = KL(qS||qg) + H(qS) - H(qg)
    gap_lo = kl_lo + Hs[0] - Hg[1]
    gap_hi = kl_hi + Hs[1] - Hg[0]
    ok(gap_hi < Fr(1, 8), f"mean gap < 1/8: [{float(gap_lo)}, {float(gap_hi)}]")
    ok(gap_lo > 0, f"mean gap > 0: [{float(gap_lo)}, {float(gap_hi)}]")


# ---------------------------------------------------------------- constants

def check_constants() -> None:
    print("[L] Theorem 3.1'' constant bookkeeping")
    cB = Fr(1, 52500)
    c_eq = Fr(1, 10 ** 8)
    G, G_eq, C0, cq = Fr(1), Fr(1), Fr(1), Fr(1)
    C = max([Fr(1), Fr(10 ** 8), 125 * C0, 125 * cq,
             Fr(4, 3) * G / cB, 4 * G_eq / c_eq])
    ok(C * cB >= Fr(4, 3) * G, "C c_B >= (4/3) G")
    ok(C * c_eq >= 4 * G_eq, "C c_= >= 4 G_=")
    ok(C >= 125 * cq and C >= 125 * C0, "branch constants")
    ok(C >= Fr(10 ** 8), "guard constant")
    print(f"    sample C = {C} = {float(C):.3e}")


# ---------------------------------------------------------------- k-mer decoder

def check_kmer_decoder() -> None:
    print("[M] B=L L-mer decoder finite instances")
    letters = "ACGT"
    for L in range(2, 6):
        groups: dict[tuple, list[str]] = {}
        for w in product(letters, repeat=L):
            word = "".join(w)
            key = tuple(sorted(kmer_counts(word, L).items()))
            groups.setdefault(key, []).append(word)
        for key, words in groups.items():
            first = words[0]
            rotations = {first[i:] + first[:i] for i in range(L)}
            ok(set(words) == rotations, f"L={L} group not a rotation class")


# ---------------------------------------------------------------- ln 2 repair

def check_ln2() -> None:
    print("[N] ln 2 bracket repair")
    old_lo, old_hi = _old_ln2_bracket()
    ok(old_hi < LN2_LO, f"old upper {float(old_hi)} < new lower {float(LN2_LO)}")
    ok(Fr(693147, 10 ** 6) < LN2_LO and LN2_HI < Fr(693148, 10 ** 6),
       "new bracket lies inside (0.693147, 0.693148)")
    ok(LN2_HI - LN2_LO < Fr(1, 10 ** 12), "new bracket width < 1e-12")


def main() -> int:
    check_thresholds()
    check_dispatch()
    check_confidence()
    check_guards()
    check_yardstick()
    check_dense()
    check_nstar6()
    check_nstar7()
    check_bldecode4()
    check_prop54()
    check_silent_misdecode()
    check_constants()
    check_kmer_decoder()
    check_ln2()
    print(f"OK: {CHECKS} composition3 checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
