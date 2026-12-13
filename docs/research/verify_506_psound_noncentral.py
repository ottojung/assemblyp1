#!/usr/bin/env python3
"""Exact finite checks for psound-noncentral-506.md (#506, milestone 2, leaf O7).

Standard library only; integers and Fraction only; no randomness; no
floating point in any decision.

Blocks:
  [A] the L = 10 counterexample pair S = A^15 C, g = A^22 C A^8 C:
      primitivity, C_506(10) membership by Parikh-fibre enumeration,
      identical normalised 9-spectra, different 10-spectra,
      non-spread of S (exact Q_S(A^9)), K invertible, U-threshold arithmetic
  [B] the general identical-read-law two-run family (grid of t, L):
      normalised L-spectra equal, D(g) = 2 D(S) = D(S^2), primitivity,
      a unique L-mer in S, direct q_S = q_g for small L,
      C_506 membership of S for small instances by Parikh enumeration
  [C] exact census (binary alphabet {A,C} primitive necklaces, h <= 12,
      L = 2..5): cross-length identical-L-spectrum pairs, shorter/longer
      in C_506(L), both-in-class counts
  [D] the identical-9-spectrum scaling family A^a C vs
      A^(a+7) C A^(a-7) C (finite grid a >= 15)
  [E] regression pair at L = 2 (AACC vs AAACCCAC)
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


# ----------------------------------------------------------------------------
# exact helpers
# ----------------------------------------------------------------------------

def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w[:d] * (n // d) == w:
            return False
    return True


def cyclic_kmers(w, k):
    n = len(w)
    ww = w + w[:k - 1] if k > 1 else w
    return [ww[i:i + k] for i in range(n)]


def spectrum(w, k):
    return Counter(cyclic_kmers(w, k))


def normalized_eq(a, b, k):
    sa, sb = spectrum(a, k), spectrum(b, k)
    return all(sb[w] * len(a) == sa[w] * len(b) for w in set(sa) | set(sb))


def parikh_fibre_classes(w, L):
    """Rotation classes of binary (A/C) words with w's Parikh vector and
    the same cyclic L-spectrum.  (Any DNA word in the width-L fibre has
    the same Parikh vector: summing letter counts over all L-windows
    gives L times the word letter counts.)"""
    assert set(w) <= set("AC")
    n = len(w)
    target = spectrum(w, L)
    classes = set()
    for cpos in combinations(range(n), w.count("C")):
        x = ["A"] * n
        for p in cpos:
            x[p] = "C"
        x = "".join(x)
        if spectrum(x, L) == target:
            classes.add(canon(x))
    return classes


def euler_fibre_singleton(w, L, cap=2):
    """True iff the width-L spectrum graph of w has exactly one Eulerian
    circuit rotation class (exhaustive backtracking, capped at `cap`
    classes; the first edge type is fixed to break rotation)."""
    n = len(w)
    edges = cyclic_kmers(w, L)
    cnt = Counter(edges)
    adj = {}
    for e in cnt:
        adj.setdefault(e[:-1], []).append(e)
    start = w[:L - 1]
    first = edges[0]
    rem = dict(cnt)
    classes = set()

    def dfs(cur, path):
        if len(classes) >= cap:
            return
        if len(path) == n:
            if cur == start:
                word = (start + "".join(e[-1] for e in path))[:n]
                classes.add(canon(word))
            return
        for e in adj.get(cur, []):
            if rem.get(e, 0) > 0:
                rem[e] -= 1
                path.append(e)
                dfs(e[1:], path)
                path.pop()
                rem[e] += 1
                if len(classes) >= cap:
                    return

    rem[first] -= 1
    dfs(first[1:], [first])
    return len(classes) == 1


def exact_Q(W, y):
    """Exact noisy k-mer probability Q_W(y) for y over ACGT, W over ACGT."""
    k = len(y)
    tot = Fraction(0)
    for x, c in spectrum(W, k).items():
        d = sum(1 for a, b in zip(x, y) if a != b)
        tot += Fraction(c, len(W)) * Fraction(19, 20) ** (k - d) * Fraction(1, 60) ** d
    return tot


def ceil_frac(fr):
    return -(-fr.numerator // fr.denominator)


def ceil_fourth_root(fr):
    """Least integer B >= 0 with B^4 >= fr (fr a non-negative Fraction)."""
    lo, hi = 0, 1
    while Fraction(hi ** 4) < fr:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid ** 4) >= fr:
            hi = mid
        else:
            lo = mid + 1
    return lo


# ----------------------------------------------------------------------------
# [A] the L = 10 counterexample pair
# ----------------------------------------------------------------------------

print("== [A] L=10 pair S=A^15 C, g=A^22 C A^8 C ==")
S10 = "A" * 15 + "C"
G10 = "A" * 22 + "C" + "A" * 8 + "C"
check(len(S10) == 16 and len(G10) == 32 and primitive(S10) and primitive(G10),
      "A1 lengths 16 != 32, both primitive")
check(normalized_eq(S10, G10, 9),
      "A2 normalised 9-spectra identical (D(g) = 2 D(S) at width 9)")
sA10 = spectrum(S10, 10)["A" * 10]
gA10 = spectrum(G10, 10)["A" * 10]
check(sA10 == 6 and gA10 == 13 and Fraction(sA10, 16) != Fraction(gA10, 32),
      "A3 normalised 10-spectra differ at A^10: 6/16 != 13/32 (read laws differ)")
check(not normalized_eq(S10, G10, 10),
      "A4 normalised 10-spectra not proportional")
# Parikh letter sums determine the fibre search space.
for w, name in [(S10, "S"), (G10, "g")]:
    tot = Counter()
    for mer in cyclic_kmers(w, 10):
        tot.update(mer)
    check(tot["A"] == 10 * w.count("A") and tot["C"] == 10 * w.count("C")
          and tot["G"] == 0 and tot["T"] == 0,
          f"A5 {name}: 10-spectrum letter totals give Parikh vector of {name}")
check(parikh_fibre_classes(S10, 10) == {canon(S10)},
      "A6 S in C_506(10): Parikh fibre (16 words) is exactly [S]")
check(parikh_fibre_classes(G10, 10) == {canon(G10)},
      "A7 g in C_506(10): Parikh fibre (496 words) is exactly [g]")
qA9 = exact_Q(S10, "A" * 9)
check(qA9 > Fraction(1, 10),
      f"A8 S non-spread at L=10: Q_S(A^9) = {qA9} > 1/10 (exact)")
lb = Fraction(7, 16) * Fraction(19, 20) ** 9
check(lb > Fraction(1, 10) and qA9 >= lb,
      "A9 clean-term lower bound (7/16)(19/20)^9 <= Q_S(A^9) and > 1/10")
# K invertible (4x4 exact): K^{-1} = (15/14) I - (1/56) J.
K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)] for i in range(4)]
Kinv = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)] for i in range(4)]
prod = [[sum(K[i][t] * Kinv[t][j] for t in range(4)) for j in range(4)] for i in range(4)]
check(all(prod[i][j] == (1 if i == j else 0) for i in range(4) for j in range(4)),
      "A10 K K^{-1} = I exactly (so p differ => q differ at width 10)")
check(4 * 2 ** 18 * 8 > 1,
      "A11 z = ln(4*2^18/eps) > 0 at eps = 1/8 (argument > 1); gap 0 never exceeds threshold")
# U threshold: at L=10, u=3, X5(2) gives N* >= B^4/175000; need v=32 with
# G' v^4 u <= n L for n >= C N*.  Finite sample thresholds for two C values.
Gp = 2 ** 23
for C in [Fraction(1), Fraction(1, 10 ** 6)]:
    need = Fraction(17500 * Gp * 32 ** 4 * 3, 1) / C  # B^4 >= need
    B = ceil_fourth_root(need)
    n = ceil_frac(C * Fraction(B ** 4, 175000))
    check(B >= 32 and Gp * 32 ** 4 * 3 <= n * 10 and 32 <= n + 10 + 1,
          f"A12 U>=32 attainable at C={C} with B={B} (finite sample; proof is Archimedean in C)")

# ----------------------------------------------------------------------------
# [B] general identical-read-law family
# ----------------------------------------------------------------------------

print("== [B] two-run identical-read-law family ==")
grid_ok = True
for t in range(3, 11):
    Sf = "A" * t + "C" * (t + 1)
    gf = "A" * (t + 1) + "C" * t + "A" * (t - 1) + "C" * (t + 2)
    if not (len(gf) == 2 * len(Sf) and primitive(gf) and primitive(Sf)):
        grid_ok = False
    for L in range(2, t):  # L <= t-1: all runs >= L
        if not normalized_eq(Sf, gf, L):
            grid_ok = False
        if spectrum(gf, L) != Counter({k: 2 * v for k, v in spectrum(Sf, L).items()}):
            grid_ok = False
        if spectrum(Sf + Sf, L) != spectrum(gf, L):
            grid_ok = False
        if canon(Sf + Sf) == canon(gf):
            grid_ok = False
        if spectrum(Sf, L)["A" * (L - 1) + "C"] != 1:
            grid_ok = False
check(grid_ok,
      "B1 for t=3..10, 2<=L<=t-1: primitive, D_L(g)=2D_L(S)=D_L(S^2), "
      "normalised L-spectra equal, [S^2] != [g], unique A^(L-1)C in S")
# direct q equality for small L (integer weights over all 4^L reads)
q_ok = True
for t, L in [(5, 2), (5, 3), (6, 3), (6, 4), (7, 4)]:
    Sf = "A" * t + "C" * (t + 1)
    gf = "A" * (t + 1) + "C" * t + "A" * (t - 1) + "C" * (t + 2)
    cs, cg = spectrum(Sf, L), spectrum(gf, L)
    for tup in product("ACGT", repeat=L):
        y = "".join(tup)
        ws = sum(c * 57 ** sum(1 for a, b in zip(x, y) if a == b) for x, c in cs.items())
        wg = sum(c * 57 ** sum(1 for a, b in zip(x, y) if a == b) for x, c in cg.items())
        if ws * len(gf) != wg * len(Sf):
            q_ok = False
check(q_ok, "B2 direct q_S = q_g over all 4^L reads for (t,L) in sample grid, L <= 4")
cls_ok = True
for t in range(3, 8):
    Sf = "A" * t + "C" * (t + 1)
    if parikh_fibre_classes(Sf, t - 1) != {canon(Sf)}:
        cls_ok = False
check(cls_ok, "B3 S=A^t C^(t+1) in C_506(t-1) for t=3..7 (Parikh fibres; general case is import OB)")

# ----------------------------------------------------------------------------
# [C] census: binary primitive necklaces h <= 12, identical L-spectra
# ----------------------------------------------------------------------------

print("== [C] census ==")


def necklaces(n):
    seen, out = set(), []
    for tup in product("AC", repeat=n):
        w = "".join(tup)
        if not primitive(w):
            continue
        c = canon(w)
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


by_len = {h: necklaces(h) for h in range(2, 13)}
check(sum(len(v) for v in by_len.values()) == 745,
      "C1 census universe: 745 binary primitive necklaces with 2 <= h <= 12")
EXPECTED = {2: (433, 147, 0, 0), 3: (60, 38, 0, 0), 4: (12, 12, 0, 0), 5: (2, 2, 0, 0)}
for L in [2, 3, 4, 5]:
    groups = {}
    for h in range(L, 13):
        for w in by_len[h]:
            key = tuple(sorted((mer, Fraction(c, h)) for mer, c in spectrum(w, L).items()))
            groups.setdefault(key, []).append(w)
    cache = {}

    def inclass(w, L=L):
        if w not in cache:
            cache[w] = euler_fibre_singleton(w, L)
        return cache[w]

    pairs = shorter = longer = both = 0
    for ws in groups.values():
        wss = sorted(ws, key=len)
        for i, a in enumerate(wss):
            for b in wss[i + 1:]:
                if len(a) == len(b):
                    continue
                pairs += 1
                ia, ib = inclass(a), inclass(b)
                shorter += ia
                longer += ib
                both += (ia and ib)
    check((pairs, shorter, longer, both) == EXPECTED[L],
          f"C{L}: L={L} cross-length identical-L-spectrum pairs={pairs}, "
          f"shorter-in={shorter}, longer-in={longer}, both-in={both}")

census_ex_ok = True
for L, a_w, b_w in [
    (2, "AAC", "AAACAC"),
    (3, "AAAC", "AAAACAAC"),
    (4, "AAAAC", "AAAAACAAAC"),
    (5, "AAAAAC", "AAAAAACAAAAC"),
]:
    if not (primitive(a_w) and primitive(b_w) and normalized_eq(a_w, b_w, L)):
        census_ex_ok = False
    if not euler_fibre_singleton(a_w, L) or euler_fibre_singleton(b_w, L):
        census_ex_ok = False
check(census_ex_ok, "C6 census shorter-in-class examples (one per L=2..5): "
                    "identical L-spectra, shorter in C_506(L), longer not")

# ----------------------------------------------------------------------------
# [D] identical-9 scaling family (concrete L=10 pair is a=15)
# ----------------------------------------------------------------------------

print("== [D] identical-9 family ==")
d_ok = True
for a in [15, 16, 20, 30]:
    Sf = "A" * a + "C"
    gf = "A" * (a + 7) + "C" + "A" * (a - 7) + "C"
    if not (primitive(Sf) and primitive(gf)):
        d_ok = False
    if not normalized_eq(Sf, gf, 9):
        d_ok = False
    if exact_Q(Sf, "A" * 9) <= Fraction(1, 10):
        d_ok = False
check(d_ok, "D1 a in {15,16,20,30}: primitive, identical normalised 9-spectra, "
            "Q_S(A^9) > 1/10 (for a >= 16 the 10-spectra also agree; only a=15 differs)")
check(not normalized_eq("A" * 15 + "C", "A" * 22 + "C" + "A" * 8 + "C", 10),
      "D2 a=15 (short run 8): normalised 10-spectra differ")

# ----------------------------------------------------------------------------
# [E] L = 2 regression pair
# ----------------------------------------------------------------------------

print("== [E] regression ==")
S2 = "AACC"
G2 = "AAACCCAC"
check(primitive(S2) and primitive(G2) and normalized_eq(S2, G2, 2)
      and spectrum(G2, 2) == Counter({k: 2 * v for k, v in spectrum(S2, 2).items()}),
      "E1 L=2: AACC ~ AAACCCAC identical normalised 2-spectra, both primitive")
check(euler_fibre_singleton(S2, 2) and not euler_fibre_singleton(G2, 2),
      "E2 L=2: S in C_506(2), g not in C_506(2) (Euler fibre enumeration)")

print(f"OK: all {CHECKS} psound-noncentral checks passed")
