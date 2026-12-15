#!/usr/bin/env python3
"""Exact finite checks for docs/research/r2-open-506.md.

Standard library only; exact integers and Fractions; no floating point in any
decision; no randomness.  The checks are finite instances and exact
arithmetic only: they do not check any analytical proof.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


# ---------------------------------------------------------------- channel K
LETTERS = "ACGT"
EPS = Fraction(1, 20)


def channel(a: str, b: str) -> Fraction:
    return 1 - EPS if a == b else EPS / 3


def window_law(word: str, start: int, length: int) -> dict[str, Fraction]:
    h = len(word)
    out: dict[str, Fraction] = {}
    for y in product(LETTERS, repeat=length):
        prob = Fraction(1)
        for j in range(length):
            prob *= channel(word[(start + j) % h], y[j])
        if prob:
            out["".join(y)] = prob
    return out


def read_law(word: str, length: int) -> dict[str, Fraction]:
    """Law of one noisy length-`length` read of circular `word`."""
    h = len(word)
    out: dict[str, Fraction] = {}
    for i in range(h):
        for y, p in window_law(word, i, length).items():
            out[y] = out.get(y, Fraction(0)) + p / h
    return out


def cyclic_windows(word: str, length: int) -> list[str]:
    doubled = word + word
    return [doubled[i : i + length] for i in range(len(word))]


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(word: str) -> bool:
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and word == word[:p] * (h // p):
            return False
    return True


def dmin_exact_with_bound(word: str, length: int, bound: int) -> int:
    """Minimum pairwise circular-window Hamming distance, with early exit at
    `bound`: returns the exact minimum if it is < `bound`, else `bound`."""
    windows = cyclic_windows(word, length)
    h = len(windows)
    best = bound
    for i in range(h):
        wi = windows[i]
        for j in range(i + 1, h):
            wj = windows[j]
            d = 0
            for x, y in zip(wi, wj):
                if x != y:
                    d += 1
                    if d >= best:
                        break
            if d < best:
                best = d
                if best == 0:
                    return 0
    return best


# ================================================================ Block A
# The explicit pair of r2-mass-506.md Theorem 4.2 at L = 400, h = 3L.
print("[A] the explicit pair, the multiplicity difference and TV")

L = 400
H = 3 * L
V = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
Q1, Q2, Q3 = "AC", "GT", "CA"
S = V + Q1 + V + Q2 + V + Q3
T = V + Q2 + V + Q1 + V + Q3
check(len(V) == L - 2, "v is an (L-2)-mer")
check(len(S) == H and len(T) == H, "h = 3L")

N_Lm1_S = Counter(cyclic_windows(S, L - 1))
N_Lm1_T = Counter(cyclic_windows(T, L - 1))
check(N_Lm1_S == N_Lm1_T, "N_{L-1}(S) = N_{L-1}(T)")
check(sum(N_Lm1_S.values()) == H, "h windows at length L-1")

N_L_S = Counter(cyclic_windows(S, L))
N_L_T = Counter(cyclic_windows(T, L))
diff = N_L_S - N_L_T
neg = N_L_T - N_L_S
check(all(v == 1 for v in diff.values()), "each positive multiplicity gap is 1")
check(all(v == 1 for v in neg.values()), "each negative multiplicity gap is 1")
check(len(diff) == 3, "three positive windows")
terms = []  # (first letter, last letter, sign)
for w in diff:
    check(w[1:-1] == V, "a differing window has middle v")
    terms.append((w[0], w[-1], 1))
for w in neg:
    check(w[1:-1] == V, "a differing window has middle v")
    terms.append((w[0], w[-1], -1))

# R(x,y) = sum_j eps_j p_{a_j}(x) p_{b_j}(y); q_S - q_T = (1/h) R (x) P_v.
R = {
    (x, y): sum(sign * channel(a, x) * channel(b, y) for a, b, sign in terms)
    for x in LETTERS
    for y in LETTERS
}
l1_R = sum(abs(v) for v in R.values())
check(l1_R == Fraction(392, 75), "||R||_1 = 392/75")
TV = l1_R / (2 * H)
check(TV == Fraction(49, 22500), "TV(q_S, q_T) = 49/22500")

# The quantitative frontier m * TV < 1 - 2^{1-u}.
for u, least_m in ((3, 345), (4, 402), (5, 431)):
    need = 1 - Fraction(2) ** (1 - u)
    check((least_m - 1) * TV < need, f"u={u}: m={least_m - 1} is obstructed")
    check(least_m * TV >= need, f"u={u}: m={least_m} is not excluded by the bound")

# ================================================================ Block B
# The pair lies in R2_open: dmin = 2 < 8L/25 - 1, primitive, singleton fibre.
print("[B] R2_open membership of the pair")

check(dmin_exact_with_bound(S, L, 3) == 2, "dmin(S) = 2")
check(dmin_exact_with_bound(T, L, 3) == 2, "dmin(T) = 2")
check(8 * L // 25 - 1 == 127 and 2 < 127, "dmin < 8L/25 - 1 (tier A threshold)")
check(is_primitive(S) and is_primitive(T), "S and T are primitive")
check(len(set(cyclic_windows(S, L - 1))) == H, "every (L-1)-mer of S occurs once")
check(len(set(cyclic_windows(T, L - 1))) == H, "every (L-1)-mer of T occurs once")
check(6 * L <= 5 * H, "6L/5 <= h")
check(H * H * 3136**L < L * L * 3307**L, "h < K (exact integers)")

# ================================================================ Block C
# Small case: direct enumeration of the blindness and of the TV identity.
print("[C] small-case enumeration")

Ls, Hs = 6, 18
Vs = "AGTC"
Ss = Vs + Q1 + Vs + Q2 + Vs + Q3
Ts = Vs + Q2 + Vs + Q1 + Vs + Q3
check(len(Vs) == Ls - 2 and len(Ss) == Hs, "small pair sizes")
check(Counter(cyclic_windows(Ss, Ls - 1)) == Counter(cyclic_windows(Ts, Ls - 1)),
      "small pair: N_{L-1} equal")

# Every position family of extent <= L-1 has the same joint law.
for span in range(0, Ls - 1):          # span = p_s - p_1, extent = span + 1
    positions_sets = [tuple(range(0, span + 1))]
    if span >= 1:
        positions_sets += [
            (0,) + inner + (span,)
            for size in range(0, span)
            for inner in combinations(range(1, span), size)
        ]
    for positions in positions_sets:
        law_S: dict[str, Fraction] = {}
        law_T: dict[str, Fraction] = {}
        for word, law in ((Ss, law_S), (Ts, law_T)):
            h = len(word)
            for i in range(h):
                for y in product(LETTERS, repeat=len(positions)):
                    p = Fraction(1)
                    for j, pos in enumerate(positions):
                        p *= channel(word[(i + pos) % h], y[j])
                    key = "".join(y)
                    law[key] = law.get(key, Fraction(0)) + p / h
        check(law_S == law_T, f"small pair: extent {span + 1} law equal")

# Extent L separates: positions 0 and L-1.
sep_S: dict[str, Fraction] = {}
sep_T: dict[str, Fraction] = {}
for word, law in ((Ss, sep_S), (Ts, sep_T)):
    h = len(word)
    for i in range(h):
        for y in product(LETTERS, repeat=2):
            p = channel(word[i], y[0]) * channel(word[(i + Ls - 1) % h], y[1])
            key = "".join(y)
            law[key] = law.get(key, Fraction(0)) + p / h
check(sep_S != sep_T, "small pair: extent L separates")

# Brute-force TV equals ||R||_1/(2h).
qS = read_law(Ss, Ls)
qT = read_law(Ts, Ls)
TV_small = sum(abs(qS.get(y, Fraction(0)) - qT.get(y, Fraction(0)))
              for y in set(qS) | set(qT)) / 2
diff_s = Counter(cyclic_windows(Ss, Ls)) - Counter(cyclic_windows(Ts, Ls))
neg_s = Counter(cyclic_windows(Ts, Ls)) - Counter(cyclic_windows(Ss, Ls))
terms_s = [(w[0], w[-1], 1) for w in diff_s] + [(w[0], w[-1], -1) for w in neg_s]
for w in list(diff_s) + list(neg_s):
    check(w[1:-1] == Vs, "small pair: a differing window has middle v")
R_s = {
    (x, y): sum(sign * channel(a, x) * channel(b, y) for a, b, sign in terms_s)
    for x in LETTERS
    for y in LETTERS
}
TV_formula = sum(abs(v) for v in R_s.values()) / (2 * Hs)
check(TV_small == TV_formula, "small pair: brute-force TV = ||R||_1/(2h)")

# ================================================================ Block D
# The family A^{h-1}C: primitive, singleton L-spectrum fibre, dmin = 1.
print("[D] the family A^{h-1}C")


def euler_circuits_up_to_rotation(edges: Counter, start: str, total: int) -> set[tuple[str, ...]]:
    """All Eulerian circuits (edge-label sequences) up to rotation, by DFS."""
    out: set[tuple[str, ...]] = set()
    edge_list = sorted(edges)

    def dfs(vertex: str, remaining: Counter, trail: tuple[str, ...]) -> None:
        if len(trail) == total:
            out.add(min(trail[i:] + trail[:i] for i in range(total)))
            return
        for e in edge_list:
            if remaining[e] and e[:-1] == vertex:
                remaining[e] -= 1
                dfs(e[1:], remaining, trail + (e,))
                remaining[e] += 1

    dfs(start, Counter(edges), ())
    return out


Lf, Hf = 9, 11
Af = "A" * (Hf - 1) + "C"
wins = Counter(cyclic_windows(Af, Lf))
expected = Counter({"A" * Lf: Hf - Lf})
for k in range(Lf):
    expected["A" * (Lf - 1 - k) + "C" + "A" * k] += 1
check(wins == expected, "A^{h-1}C: L-spectrum multiplicities")
check(is_primitive(Af), "A^{h-1}C is primitive")
circuits = euler_circuits_up_to_rotation(wins, "A" * (Lf - 1), Hf)
check(len(circuits) == 1, "A^{h-1}C: a unique Eulerian circuit up to rotation")
check(dmin_exact_with_bound(Af, Lf, 3) == 0, "A^{h-1}C: dmin = 0 (A^L occurs h-L times)")

# The same family at L = 400, h = 6L/5.
Lbig, Hbig = 400, 480
check(6 * Lbig <= 5 * Hbig, "6L/5 <= h for h = 6L/5")
check(Hbig * Hbig * 3136**Lbig < Lbig * Lbig * 3307**Lbig, "h < K for h = 6L/5")

print(f"all {CHECKS} exact checks passed")
