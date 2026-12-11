#!/usr/bin/env python3
"""Finite checks for docs/research/composition2-promise-506.md (#506).

Standard library only. Exact integer/Fraction arithmetic; the two read-law
KL brackets use rigorous rational bounds on logarithms (atanh series with
range reduction to [1,2) and an alternating-series bracket for ln 2), never
floating point.

The script checks finite and exact claims only. It does not check any
analytical proof, minimax statement or open branch lemma.
"""

from __future__ import annotations

from fractions import Fraction as Fr
from itertools import product
from math import gcd

CHECKS = 0


def ok(condition: bool, message: str) -> None:
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1


# ---------------------------------------------------------------- logarithms

def _ln2_bracket() -> tuple[Fr, Fr]:
    """Rigorous bracket for ln 2 from the alternating harmonic series."""
    m = 60
    partial = sum(Fr((-1) ** (j + 1), j) for j in range(1, 2 * m + 1))
    # next term: (-1)^(2m+1)/(2m+1) = -1/(2m+1), so partial is an upper bound
    upper = partial
    lower = partial - Fr(1, 2 * m + 1)
    return lower, upper


LN2_LO, LN2_HI = _ln2_bracket()


def log_bounds(x: Fr) -> tuple[Fr, Fr]:
    """Rigorous [lo, hi] with lo <= ln(x) <= hi for a positive Fraction."""
    if x <= 0:
        raise ValueError("log of nonpositive")
    if x == 1:
        return Fr(0), Fr(0)
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    # range reduction x = y * 2^e with y in [1, 2)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fr(2) ** e
    while y >= 2:
        y /= 2
        e += 1
    while y < 1:
        y *= 2
        e -= 1
    z = (y - 1) / (y + 1)          # 0 <= z < 1/3
    m = 40
    partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(m))
    tail = z ** (2 * m + 1) / ((2 * m + 1) * (1 - z * z))
    ly_lo = 2 * partial
    ly_hi = 2 * (partial + tail)
    if e >= 0:
        return ly_lo + e * LN2_LO, ly_hi + e * LN2_HI
    return ly_lo + e * LN2_HI, ly_hi + e * LN2_LO


def kl_bounds(p: list[Fr], q: list[Fr]) -> tuple[Fr, Fr]:
    """Rigorous bounds for sum_i p_i ln(p_i/q_i)."""
    lo, hi = Fr(0), Fr(0)
    for pi, qi in zip(p, q):
        if pi == 0:
            continue
        a, b = log_bounds(pi / qi)
        lo += pi * a
        hi += pi * b
    return lo, hi


# ---------------------------------------------------------------- thresholds

from math import isqrt


def dense_threshold(L: int) -> int:
    """K = ceil(L sqrt(V^L)) as the minimal integer k with k^2 3136^L >= L^2 3307^L."""
    need = -((-L * L * 3307 ** L) // 3136 ** L)  # ceil(L^2 3307^L / 3136^L)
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
    print("[1] regime thresholds and partition")
    for L in range(2, 301):
        K = dense_threshold(L)
        K4 = dense_prefix_threshold(L)
        ok(K * K * 3136 ** L >= L * L * 3307 ** L, f"K feasible L={L}")
        ok((K - 1) ** 2 * 3136 ** L < L * L * 3307 ** L, f"K minimal L={L}")
        ok(K > L, f"K>L L={L}")
        ok(5 * K >= 6 * L, f"5K>=6L L={L}")
        ok(K4 >= 64 * K and K4 > K, f"K4>K L={L}")
        ok(K4 ** 4 >= 4 ** L * K * L, f"K4 fourth root L={L}")
        ok((K4 - 1) ** 4 < 4 ** L * K * L or K4 == 64 * K, f"K4 minimal-ish L={L}")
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
    # the L=5 coincidence
    ok(dense_threshold(5) == 6 and 6 * 5 == 5 * 6, "L=5 K=6=6L/5")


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
    print("[2] dispatch at an integer exponent")
    for L in (2, 3, 5, 10):
        for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10)):
            ti = max(3, -((-t.numerator) // t.denominator))  # ceil
            for G in (1, 2):
                for B in range(L, L + 6):
                    need = G * B ** 4 * ti
                    # choose n so that nL >= need, then U >= B
                    n = -((-need) // L)  # ceil(need/L)
                    U = dispatch_ceiling(L, n, ti, G)
                    ok(U >= B, f"dispatch L={L} t={t} G={G} B={B} n={n} U={U}")
    # the audited ti/t counterexample
    L, B, G, t, n = 2, 3, 1, Fr(31, 10), 126
    ti = 4
    ok(n * L >= G * B ** 4 * t, "counterexample: real-t budget met")
    ok(G * B ** 4 * ti > n * L, "counterexample: integer budget missed")
    ok(dispatch_ceiling(L, n, ti, G) == 2 < B, "counterexample: U_ti < B")
    ok(dispatch_ceiling(L, n, 3, G) == 3, "counterexample: U_t = 3")
    # the 4/3 repair
    for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10)):
        ti = max(3, -((-t.numerator) // t.denominator))
        ok(ti <= Fr(4, 3) * t, "ti <= 4t/3")


# ---------------------------------------------------------------- confidence

def check_confidence() -> None:
    print("[3] confidence conversion, union bound, stability factor")
    for t in (Fr(3), Fr(31, 10), Fr(7), Fr(10), Fr(64)):
        ti = max(3, -((-t.numerator) // t.denominator))
        ok(ti <= Fr(4, 3) * t, f"ti<=4t/3 t={t}")
        ok(2 ** (-ti) <= 2 ** (-t) or 2 ** (-ti) <= 2 ** (-t), "2^-ti<=2^-t")
    for k in range(1, 17):
        s = 0
        while 2 ** s < k + 1:
            s += 1
        ok(2 ** s >= k + 1 and s <= 5, f"s(k={k})={s}")
        for t in range(3, 65):
            ok(Fr(k + 1, 1) * Fr(1, 2 ** (t + s)) <= Fr(1, 2 ** t),
               f"union k={k} t={t}")
            ok(Fr(t + 6, t) <= 3, f"(t+6)/t<=3 t={t}")
    ok(5 ** 3 == 125, "5^3")


# ---------------------------------------------------------------- X5 scales

def check_yardstick() -> None:
    print("[4] X5 sample-scale comparisons")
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
    print("[5] dense/de Bruijn arithmetic")
    for L in range(6, 121):
        h = 4 ** (L - 1)
        K = dense_threshold(L)
        ok(h >= 64 * K, f"h>=64K L={L}")
        ok(h ** 4 >= 4 ** L * K * L, f"h^4>=D K L L={L}")


# ---------------------------------------------------------------- widths

def regime_widths(L: int) -> tuple[int, int, int]:
    K = dense_threshold(L)
    K4 = dense_prefix_threshold(L)
    # R1: L < h and 5h < 6L, i.e. h <= ceil(6L/5)-1 when 6L/5 is an integer? use direct bounds
    r1_hi = (6 * L - 1) // 5  # largest h with 5h < 6L is floor((6L-1)/5)
    r1 = max(0, r1_hi - L)
    r2_lo = -((-6 * L) // 5)  # ceil(6L/5); R2 = {r2_lo <= h < K}
    r2 = max(0, K - r2_lo)
    r3 = K4 - K
    return r1, r2, r3


def check_widths() -> None:
    print("[6] ranking width counts")
    for L, expected in ((30, (5, 31, 219340)),
                        (100, (19, 1303, 21867594310228968))):
        got = regime_widths(L)
        ok(got == expected, f"widths L={L}: {got} != {expected}")


# ---------------------------------------------------------------- nstar4

def check_nstar4() -> None:
    print("[7] nstar4 repairs")
    lam = Fr(14, 15)
    ok(2 * lam ** 4 == Fr(76832, 50625), "2 lambda^4")
    ok(8 * lam ** 4 >= lam ** 2, "8 lambda^4 >= lambda^2")
    ok(2 * lam ** 5 <= Fr(1417, 1000) <= 2 * lam ** 4, "1.417 lies between 2lambda^5 and 2lambda^4")
    # abstract counterexample to the bridge step
    p1, p2 = {0: Fr(1)}, {1: Fr(1)}
    q1, q2 = {1: Fr(1)}, {0: Fr(1)}
    w = Fr(1, 2)
    mix_p = {0: w, 1: w}
    mix_q = {0: w, 1: w}
    lo, hi = kl_bounds([mix_p[0], mix_p[1]], [mix_q[0], mix_q[1]])
    ok(lo == 0 and hi == 0, "mixtures coincide")
    # claimed lower bound 2 sum w (1 - rho); rho(delta_0, delta_1) = 0
    ok(2 * (w * 1 + w * 1) == 2, "claimed RHS is 2")


# ---------------------------------------------------------------- nstar5

def window_law(word: str, k: int) -> dict[str, Fr]:
    h = len(word)
    counts: dict[str, int] = {}
    for x in range(h):
        c = "".join(word[(x + i) % h] for i in range(k))
        counts[c] = counts.get(c, 0) + 1
    return {c: Fr(m, h) for c, m in counts.items()}


def read_law(word: str, L: int) -> list[Fr]:
    """Read law over all 4^L DNA words, exact."""
    letters = "ACGT"
    h = len(word)
    out = []
    for y in product(letters, repeat=L):
        tot = Fr(0)
        for x in range(h):
            p = Fr(1)
            for i, ch in enumerate(y):
                a = word[(x + i) % h]
                p *= Fr(19, 20) if a == ch else Fr(1, 60)
            tot += p
        out.append(tot / h)
    return out


def check_nstar5() -> None:
    print("[8] nstar5 cross-length witness")
    S, T, L = "000111", "00001111", 2
    h, hp = len(S), len(T)
    g = gcd(h, hp)
    ok(g == 2, "g=2")
    pS = window_law(S, L)
    pT = window_law(T, L)
    keys = sorted(set(pS) | set(pT))
    D = [pT.get(w, Fr(0)) - pS.get(w, Fr(0)) for w in keys]
    l1 = sum(abs(d) for d in D)
    ok(l1 == Fr(4 * g, h * hp) == Fr(1, 6), f"||D||_1={l1}")
    lam = Fr(14, 15)
    ok(8 * lam ** 4 * g ** 2 / (h ** 2 * hp ** 2) < 2 * lam ** 4 / hp ** 2,
       "corrected k*=2 bound is weaker than the refuted one")
    ok(2 * lam ** 2 / (h ** 2 * hp ** 2) < 8 * lam ** 4 * g ** 2 / (h ** 2 * hp ** 2),
       "non-proportional bound below proportional one")
    ok(2 * (Fr(28, 31)) ** (2 * L) * g ** 2 / (h ** 2 * hp ** 2)
       < 8 * (Fr(28, 31)) ** (2 * L) * g ** 2 / (h ** 2 * hp ** 2),
       "repaired general constant below claimed")
    tr = str.maketrans("01", "AC")
    qS = read_law(S.translate(tr), L)
    qT = read_law(T.translate(tr), L)
    lo, hi = kl_bounds(qS, qT)
    print(f"    KL bracket [{float(lo):.9f}, {float(hi):.9f}]")
    ok(hi < 2 * lam ** 4 / hp ** 2, "certified KL < 2 lambda^4/h'^2")
    ok(lo > 8 * lam ** 4 * g ** 2 / (h ** 2 * hp ** 2), "certified KL > 8 lambda^4 g^2/(h^2 h'^2)")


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
    outdeg_start = sum(m for (a, b), m in edges.items() if a == start)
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
    print("[9] bldecode4 dispatch witness")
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
    print("[10] Proposition 5.4 range counterexample")
    g = "A" * 99 + "C"
    val = read_probability(g, 3, "AAA")
    ok(val == Fr(166421, 200000), f"q_A99C(AAA)={val}")
    ok(val > Fr(1, 100), "range bound q_g <= 1/h_g is false")


# ---------------------------------------------------------------- promise

def check_promise_arithmetic() -> None:
    print("[11] obstruction and promise arithmetic")
    # Lemma 5.2': C_0 c_B t 8 l 2^t h^3 <= L fails for h >= 7 at L=2, t=3, l=2
    prod = Fr(1, 52500) * 3 * 8 * 2 * 8 * 7 ** 3
    ok(prod > 2, f"large-k exclusion product {prod} > L=2")
    # coupling: h_k >= 8 l n 2^t gives 2 l n / h_k <= 2^-(t+2) <= 2^-(t+1)
    for t in range(3, 33):
        ok(Fr(2, 8 * 2 ** t) <= Fr(1, 2 ** (t + 1)), f"coupling t={t}")
    # Theorem 3.3' success probability
    for t in range(3, 65):
        ok(1 - Fr(2, 2 ** t) - Fr(1, 2 ** (t + 1)) >= Fr(1, 2 ** t), f"coupling success t={t}")


def check_constants() -> None:
    print("[12] Theorem 3.1' constant bookkeeping")
    cB = Fr(1, 52500)
    c_eq = Fr(1, 10 ** 8)
    G, G_eq, C0, cq = Fr(1), Fr(1), Fr(1), Fr(1)
    C = max([Fr(1), 125 * C0, 125 * cq, Fr(4, 3) * G / cB, 4 * G_eq / c_eq])
    ok(C * cB >= Fr(4, 3) * G, "C c_B >= (4/3) G")
    ok(C * c_eq >= 4 * G_eq, "C c_= >= 4 G_=")
    ok(C >= 125 * cq and C >= 125 * C0, "branch constants")
    print(f"    sample C = {C} = {float(C):.3e}")


# ---------------------------------------------------------------- k-mer decoder

def check_kmer_decoder() -> None:
    print("[13] B=L L-mer decoder finite instances")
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


def main() -> int:
    check_thresholds()
    check_dispatch()
    check_confidence()
    check_yardstick()
    check_dense()
    check_widths()
    check_nstar4()
    check_nstar5()
    check_bldecode4()
    check_prop54()
    check_promise_arithmetic()
    check_constants()
    check_kmer_decoder()
    print(f"OK: {CHECKS} composition2 checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
