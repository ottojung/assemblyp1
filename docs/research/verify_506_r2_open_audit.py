#!/usr/bin/env python3
"""Exact finite checks for docs/research/r2-open-audit-506.md.

Independent re-computation of the finite and exact claims of
docs/research/r2-open-506.md: the explicit pair, the signed mixture and the
total variation, the frontier arithmetic, the family A^{h-1}C on real R2
instances, and the two-block instance that separates the per-query definition
of "sub-read" from the interval definition.

Standard library only; exact integers and Fractions; no floating point in any
decision; no randomness.  Finite instances and exact arithmetic only: this
script checks no analytical proof.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product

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


def windows(word: str, length: int) -> list[str]:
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


def dmin_with_bound(word: str, length: int, bound: int) -> int:
    """Exact minimum pairwise window Hamming distance if it is < `bound`,
    else `bound` (early exit)."""
    wins = windows(word, length)
    best = bound
    for i in range(len(wins)):
        for j in range(i + 1, len(wins)):
            d = 0
            for x, y in zip(wins[i], wins[j]):
                if x != y:
                    d += 1
                    if d >= best:
                        break
            if d < best:
                best = d
                if best == 0:
                    return 0
    return best


def interval_law(word: str, positions: tuple[int, ...]) -> dict[str, Fraction]:
    """Law of the noisy letters at `positions` of one uniform-start read."""
    h = len(word)
    out: dict[str, Fraction] = {}
    for i in range(h):
        for y in product(LETTERS, repeat=len(positions)):
            p = Fraction(1)
            for j, pos in enumerate(positions):
                p *= channel(word[(i + pos) % h], y[j])
            if p:
                key = "".join(y)
                out[key] = out.get(key, Fraction(0)) + p / h
    return out


def read_law(word: str, length: int) -> dict[str, Fraction]:
    h = len(word)
    out: dict[str, Fraction] = {}
    for i in range(h):
        for j in range(length):
            pass
        for y in product(LETTERS, repeat=length):
            p = Fraction(1)
            for j in range(length):
                p *= channel(word[(i + j) % h], y[j])
                if not p:
                    break
            if p:
                out[y] = out.get(y, Fraction(0)) + p / h
    return out


def ceil_sqrt_scaled(L: int) -> int:
    """K = ceil(L sqrt(V^L)) with V = 3307/3136, computed by exact integers."""
    # K is the least integer with K^2 >= L^2 V^L, i.e. K^2 3136^L >= L^2 3307^L.
    target_num = L * L * 3307**L
    target_den = 3136**L
    K = 1
    while K * K * target_den < target_num:
        K += 1
    return K


# ================================================================ Block A
# The explicit pair at L = 400: structure, R2 membership, R2_open membership.
print("[A] the explicit pair at L = 400 and R2_open membership")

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
S = V + "AC" + V + "GT" + V + "CA"
T = V + "GT" + V + "AC" + V + "CA"
check(len(V) == L - 2, "v is an (L-2)-mer")
check(len(S) == H and len(T) == H, "h = 3L")

# The connector argument: for every i in [0, L-2) the windows at i and i+L
# differ in exactly the two connector letters.
connector_ok = True
for i in range(L - 2):
    connector_ok &= hamming(windows(S, L)[i], windows(S, L)[i + L]) == 2
    connector_ok &= hamming(windows(T, L)[i], windows(T, L)[i + L]) == 2
check(connector_ok, "windows at i and i+L differ in exactly 2 letters, all i")
check(8 * L // 25 - 1 == 127, "8L/25 - 1 = 127 at L = 400")
check(dmin_with_bound(S, L, 3) == 2, "dmin(S) = 2 exactly")
check(dmin_with_bound(T, L, 3) == 2, "dmin(T) = 2 exactly")
check(dmin_with_bound(S, L, 3) < 8 * L // 25 - 1, "dmin(S) below tier-A threshold")
check(dmin_with_bound(T, L, 3) < 8 * L // 25 - 1, "dmin(T) below tier-A threshold")

# R2 membership: 6L/5 <= h < K, exact integers.
check(6 * L <= 5 * H, "6L/5 <= h")
check(H * H * 3136**L < L * L * 3307**L, "h < K (exact integers)")
check(ceil_sqrt_scaled(L) > H, "K computed from L^2 V^L exceeds h")

# C_506 membership: primitive and every (L-1)-mer once (unique Euler circuit).
check(is_primitive(S) and is_primitive(T), "S and T primitive")
check(len(set(windows(S, L - 1))) == H, "every (L-1)-mer of S occurs once")
check(len(set(windows(T, L - 1))) == H, "every (L-1)-mer of T occurs once")
check(Counter(windows(S, L - 1)) == Counter(windows(T, L - 1)), "N_{L-1}(S) = N_{L-1}(T)")
check(Counter(windows(S, L)) != Counter(windows(T, L)), "the L-spectra differ")
check(all(S != T[i:] + T[:i] for i in range(H)), "S is not a rotation of T")

# W_band is contained in H_gamma3: 2/5 - 1/L exceeds every tier threshold.
for Lx, tier in ((400, Fraction(8, 25)), (999, Fraction(8, 25)),
                (1000, Fraction(29, 100)), (3999, Fraction(29, 100)),
                (4000, Fraction(13, 50)), (10**6, Fraction(13, 50))):
    check(Fraction(2, 5) - Fraction(1, Lx) > tier, f"2/5-1/L > tier at L={Lx}")
check(Fraction(8, 25) < Fraction(2, 5), "tier A below WinSep threshold")

# ================================================================ Block B
# The signed mixture and TV, derived from the six structural windows only.
print("[B] signed mixture and total variation, from the structural windows")

mS = Counter(windows(S, L))
mT = Counter(windows(T, L))
pos = mS - mT
neg = mT - mS
check(len(pos) == 3 and all(v == 1 for v in pos.values()), "three +1 windows")
check(len(neg) == 3 and all(v == 1 for v in neg.values()), "three -1 windows")

# The six windows must be exactly the ones starting at kL-1, k = 1, 2, 3.
struct_terms = []
for k in (1, 2, 3):
    a = S[(k * L - 1) % H]
    b = S[((k + 1) * L - 2) % H]
    struct_terms.append((a, b, 1))
    a = T[(k * L - 1) % H]
    b = T[((k + 1) * L - 2) % H]
    struct_terms.append((a, b, -1))
check(sorted(pos) == sorted(windows(S, L)[k * L - 1] for k in (1, 2, 3)),
      "positive windows are the starts kL-1 of S")
check(sorted(neg) == sorted(windows(T, L)[k * L - 1] for k in (1, 2, 3)),
      "negative windows are the starts kL-1 of T")
check(all(w[1:-1] == V for w in list(pos) + list(neg)),
      "each differing window has middle v")

R = {}
for x in LETTERS:
    for y in LETTERS:
        R[(x, y)] = sum(e * channel(a, x) * channel(b, y) for a, b, e in struct_terms)
check(sum(1 for v in R.values() if v != 0) == 6, "R has exactly six nonzero entries")
check(all(abs(v) == Fraction(196, 225) for v in R.values() if v),
      "each nonzero entry of R is +-196/225")
l1_R = sum(abs(v) for v in R.values())
check(l1_R == Fraction(392, 75), "||R||_1 = 392/75")
TV = l1_R / (2 * H)
check(TV == Fraction(49, 22500), "TV = 49/22500 at L = 400")
check(TV == Fraction(196, 225 * L), "TV = 196/(225L) in general")

# The identity q_S - q_T = (1/h) R (x) P_v at L = 400, checked exactly as a
# function of the two end letters for a middle word m, without enumerating
# 4^400.  Write K(a,b) = c(a,b)/60 with c = 57 or 1.  Then
# q_S(x m y) - q_T(x m y) = (1/(h 60^L)) sum_i sign_i 57^{matches_i(m)} ex ey
# and R(x,y) 57^{m0} 3600 / (h 60^L) is the claimed value (m0 = matches(v,m)).
pow57 = [1] * (L + 1)
for _i in range(1, L + 1):
    pow57[_i] = pow57[_i - 1] * 57
wS_list = windows(S, L)
wT_list = windows(T, L)
for m in (V, "A" * (L - 2)):
    m0 = sum(a == b for a, b in zip(V, m))
    counts = [(w[0], w[-1], sum(a == b for a, b in zip(w[1:-1], m)), sgn)
              for w, sgn in ((ws, 1) for ws in wS_list)]
    counts += [(w[0], w[-1], sum(a == b for a, b in zip(w[1:-1], m)), -1)
               for w in wT_list]
    for x in LETTERS:
        for y in LETTERS:
            num = sum(sgn * pow57[mt] * (57 if a == x else 1) * (57 if b == y else 1)
                      for a, b, mt, sgn in counts)
            check(num == R[(x, y)] * pow57[m0] * 3600,
                  "q_S - q_T = (1/h) R (x) P_v at L = 400")

# ================================================================ Block C
# The two-block instance: per-query sub-read but not blind.
print("[C] per-query sub-read is not blind: the two-block statistic")

for Lx in (5, 6):
    hx = 3 * Lx
    Vx = "ACG" if Lx == 5 else "AGTC"
    Sx = Vx + "AC" + Vx + "GT" + Vx + "CA"
    Tx = Vx + "GT" + Vx + "AC" + Vx + "CA"
    check(Counter(windows(Sx, Lx - 1)) == Counter(windows(Tx, Lx - 1)),
          f"L={Lx}: N_(L-1) equal")
    check(interval_law(Sx, (0,)) == interval_law(Tx, (0,)),
          f"L={Lx}: position 0 blind (extent 1)")
    check(interval_law(Sx, (Lx - 1,)) == interval_law(Tx, (Lx - 1,)),
          f"L={Lx}: position L-1 blind (extent 1)")
    check(interval_law(Sx, (0, Lx - 1)) != interval_law(Tx, (0, Lx - 1)),
          f"L={Lx}: the two extent-1 positions jointly separate (extent L)")
    # Every position family of extent <= L-1 is blind.
    for span in range(1, Lx):
        for subset in range(1, 2 ** span):
            inner = tuple(j for j in range(span) if (subset >> j) & 1)
            positions = (0,) + inner
            check(interval_law(Sx, positions) == interval_law(Tx, positions),
                  f"L={Lx}: extent {span + 1} family blind")

# The same two statements at the real pair, L = 400.
check(interval_law(S, (0,)) == interval_law(T, (0,)), "L=400: position 0 blind")
check(interval_law(S, (L - 1,)) == interval_law(T, (L - 1,)), "L=400: position L-1 blind")
check(interval_law(S, (0, L - 1)) != interval_law(T, (0, L - 1)),
      "L=400: positions 0 and L-1 jointly separate (extent L)")

# Small-instance brute force: TV of the full read law equals ||R||_1/(2h).
Ls, Hs = 5, 15
Vs = "ACG"
Ss = Vs + "AC" + Vs + "GT" + Vs + "CA"
Ts = Vs + "GT" + Vs + "AC" + Vs + "CA"
qS = read_law(Ss, Ls)
qT = read_law(Ts, Ls)
TV_brute = sum(abs(qS.get(y, Fraction(0)) - qT.get(y, Fraction(0)))
              for y in set(qS) | set(qT)) / 2
ps = Counter(windows(Ss, Ls)) - Counter(windows(Ts, Ls))
ns = Counter(windows(Ts, Ls)) - Counter(windows(Ss, Ls))
terms_s = [(w[0], w[-1], 1) for w in ps] + [(w[0], w[-1], -1) for w in ns]
Rs = {(x, y): sum(e * channel(a, x) * channel(b, y) for a, b, e in terms_s)
      for x in LETTERS for y in LETTERS}
check(TV_brute == sum(abs(v) for v in Rs.values()) / (2 * Hs),
      "small instance: brute-force TV = ||R||_1/(2h)")

# ================================================================ Block D
# The frontier arithmetic m * TV < 1 - 2^(1-u).
print("[D] frontier arithmetic")

for u, least_m in ((3, 345), (4, 402), (5, 431)):
    need = 1 - Fraction(2) ** (1 - u)
    check((least_m - 1) * TV < need, f"u={u}: m={least_m - 1} is obstructed")
    check(least_m * TV >= need, f"u={u}: m={least_m} is not obstructed")
    check(Fraction(1, 2 ** u) + (least_m - 1) * TV < 1 - Fraction(1, 2 ** u),
          f"u={u}: the contradiction holds at m={least_m - 1}")

# ================================================================ Block E
# The family A^{h-1}C on real R2 instances.
print("[E] the family A^{h-1}C on real R2 instances")


def euler_circuits_up_to_rotation(edges: Counter, start: str, total: int) -> set[tuple[str, ...]]:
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


real_instances = 0
for Lf in range(6, 12):
    Kf = ceil_sqrt_scaled(Lf)
    for hf in range(Lf, Kf + 1):
        if 5 * hf < 6 * Lf or hf >= Kf:
            continue
        real_instances += 1
        check(hf - Lf >= 2, f"L={Lf} h={hf}: h-L >= 2")
        w = "A" * (hf - 1) + "C"
        spec = Counter(windows(w, Lf))
        expected = Counter({"A" * Lf: hf - Lf})
        for k in range(Lf):
            expected["A" * (Lf - 1 - k) + "C" + "A" * k] += 1
        check(spec == expected, f"L={Lf} h={hf}: L-spectrum multiplicities")
        check(is_primitive(w), f"L={Lf} h={hf}: primitive")
        check(len(euler_circuits_up_to_rotation(spec, "A" * (Lf - 1), hf)) == 1,
              f"L={Lf} h={hf}: a unique Eulerian circuit up to rotation")
        check(dmin_with_bound(w, Lf, 3) == 0, f"L={Lf} h={hf}: dmin = 0")
check(real_instances >= 4, "several real R2 instances of the family were checked")
for Lx in range(2, 9):
    Kx = ceil_sqrt_scaled(Lx)
    check(not any(5 * h >= 6 * Lx for h in range(Lx, Kx)),
          f"R2 is empty at L={Lx}")

# The same at L = 400, h = 480 (an R2 instance).
Lbig, Hbig = 400, 480
wbig = "A" * (Hbig - 1) + "C"
check(6 * Lbig <= 5 * Hbig, "h = 480 satisfies 6L/5 <= h")
check(Hbig * Hbig * 3136**Lbig < Lbig * Lbig * 3307**Lbig, "h = 480 < K at L = 400")
spec_big = Counter(windows(wbig, Lbig))
check(spec_big["A" * Lbig] == Hbig - Lbig, "A^L occurs h-L = 80 times: dmin = 0")
vertices = {w[:-1] for w in spec_big}
out_deg = Counter(w[:-1] for w in spec_big.elements())
in_deg = Counter(w[1:] for w in spec_big.elements())
check(all(out_deg[v] == 1 for v in vertices if v != "A" * (Lbig - 1)),
      "every vertex except A^(L-1) has out-degree 1")
check(all(in_deg[v] == 1 for v in vertices if v != "A" * (Lbig - 1)),
      "every vertex except A^(L-1) has in-degree 1")
check(out_deg["A" * (Lbig - 1)] == Hbig - Lbig + 1, "A^(L-1) has 80 loops + 1 path edge")
check(is_primitive(wbig), "A^(h-1)C primitive at L = 400")

print(f"all {CHECKS} exact checks passed")
