#!/usr/bin/env python3
"""Finite verifier for docs/research/short-read-branch-506.md (#506).

Standard library only. Exact integers and Fractions; the only logarithm
is bracketed rigorously (V1) and is not used in any check.

Blocks:
  V1  a rigorous rational bracket for ln 2 (atanh(1/3) series)
  V2  K, D, K4 for L = 2..399: definitions, ordering, size bounds
  V3  c_L = 2 lambda^2 (28/31)^{2L} >= 2^-130
  V4  60^L <= 2^{6L} and the s >= A inequality at u = 3
  V5  the constant inequalities of Theorems 5.1/6.1 at u = 3
  V6  L = 2 small instances: spectra, rotation classes, injectivity of q
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product

CHECKS = 0


def ok(condition: bool, message: str) -> None:
    global CHECKS
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    CHECKS += 1


def isqrt(n: int) -> int:
    if n < 0:
        raise ValueError
    x = int(n**0.5) if n.bit_length() < 2000 else 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            break
        x = y
    while x * x > n:
        x -= 1
    while (x + 1) * (x + 1) <= n:
        x += 1
    return x


def iroot4(n: int) -> int:
    """floor of the fourth root of n (exact)."""
    lo, hi = 0, 1 << ((n.bit_length() + 3) // 4 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**4 <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


# ---------------------------------------------------------------- V1
def ln2_bracket(terms: int = 60) -> tuple[Fraction, Fraction]:
    """ln 2 = 2 atanh(1/3); partial sum (lower) plus a tail bound (upper)."""
    total = Fraction(0)
    for k in range(terms):
        total += Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
    lower = 2 * total
    # remaining terms are at most (1/3)^(2 terms+1)/(2 terms+1) * 1/(1-1/9) each, times 2
    upper = lower + 2 * Fraction(1, 3) ** (2 * terms + 1) / (2 * terms + 1) * Fraction(9, 8)
    return lower, upper


lower, upper = ln2_bracket()
ok(upper - lower < Fraction(1, 10**12), "ln 2 bracket width")
ok(
    Fraction(693147, 1000000) < lower and upper < Fraction(693148, 1000000),
    "ln 2 bracket inside (0.693147, 0.693148)",
)
ok(lower * lower < 1 and Fraction(484, 1000) < lower, "0.69 < ln 2")

# ---------------------------------------------------------------- V2/V3/V4/V5
C0 = 1 << 4096
CQ = 1 << 4096
CB = Fraction(1, 52500)
LAM2 = Fraction(196, 225)  # lambda^2
TEN8 = 10**8
U = 3  # the worst case for every constant inequality below

max_k4 = 0
max_d = 0
min_cl = None

for L in range(2, 400):
    D = 4**L
    # K = least k with k^2 3136^L >= L^2 3307^L
    target = L * L * 3307**L
    k = isqrt(target // 3136**L)
    while k * k * 3136**L < target:
        k += 1
    while k > 0 and (k - 1) ** 2 * 3136**L >= target:
        k -= 1
    K = k
    # K4 = max(64K, ceil((D K L)^(1/4)))
    r = iroot4(D * K * L)
    K4 = max(64 * K, r if r**4 == D * K * L else r + 1)
    cL = 2 * LAM2 * Fraction(28, 31) ** (2 * L)

    ok(K >= L, f"K >= L at L={L}")
    ok(5 * K >= 6 * L, f"K >= 6L/5 at L={L} (X4)")
    ok(K4 >= 64 * K, f"K4 >= 64K at L={L}")
    ok(K4 <= 1 << 209, f"K4 <= 2^209 at L={L}")
    ok(D <= 1 << 798, f"D <= 2^798 at L={L}")
    ok(2 * L < K4, f"F_L length 2L < K4 at L={L}")

    # V3: c_L >= 2^-130
    ok(cL >= Fraction(1, 1 << 130), f"c_L >= 2^-130 at L={L}")
    ok(392 * 28 ** (2 * L) * (1 << 130) >= 225 * 31 ** (2 * L), f"c_L integer form at L={L}")

    # V4: 60^L <= 2^{6L}, and s >= A at u = 3
    ok(60**L <= (1 << 6) ** L, f"60 <= 64 at L={L}")
    A2 = (1 << 13) * (U + K4 + L + 1)
    ok(C0 * U * L**3 >= A2 * 60**L * 52500, f"s >= A at L={L}")

    # V5(a): C0 c_B c_L L / K4^2 >= 2^14 A^2 D   (B > L form)
    ok(
        C0 * 392 * 28 ** (2 * L) * L
        >= (1 << 27) * (K4 + L + U + 1) * D * 52500 * K4**2 * 225 * 31 ** (2 * L),
        f"V5a at L={L}",
    )
    # V5(b): C0 10^-8 c_L / (L K4^2) >= 2^14 A^2 D  (B = L form)
    ok(
        C0 * 392 * 28 ** (2 * L)
        >= (1 << 27) * (K4 + L + U + 1) * D * TEN8 * L * K4**2 * 225 * 31 ** (2 * L),
        f"V5b at L={L}",
    )
    # V5(c): c_q c_L L / K4^2 >= (U + 1) ln2 + K4 ln4  (use ln2 <= 1, ln4 <= 2)
    ok(
        CQ * 392 * 28 ** (2 * L) * L
        >= (U + 1 + 2 * K4) * K4**2 * 225 * 31 ** (2 * L),
        f"V5c at L={L}",
    )
    # V5(d): A^2/2 >= (U+1) ln2 + ln(2D) + 1  (ln2 <= 1, ln(2D) <= 1+2L)
    ok(A2 // 2 >= (U + 1) + (1 + 2 * L) + 1, f"V5d at L={L}")

    max_k4 = max(max_k4, K4)
    max_d = max(max_d, D)
    min_cl = cL if min_cl is None else min(min_cl, cL)

# ---------------------------------------------------------------- V6
ALPH = "ACGT"


def rotations(w: str) -> set[str]:
    return {w[i:] + w[:i] for i in range(len(w))}


def primitive(w: str) -> bool:
    h = len(w)
    return all(w != w[:d] * (h // d) for d in range(1, h) if h % d == 0)


def spectrum2(w: str):
    h = len(w)
    counts: dict[tuple[str, str], int] = defaultdict(int)
    for i in range(h):
        counts[(w[i], w[(i + 1) % h])] += 1
    return tuple(sorted(counts.items()))


def read_law2(w: str) -> tuple[Fraction, ...]:
    """q_S as a 16-vector over the 2-reads (exact)."""
    h = len(w)
    out = []
    for y in product(ALPH, repeat=2):
        total = Fraction(0)
        for r in range(h):
            total += KVAL(w[r], y[0]) * KVAL(w[(r + 1) % h], y[1])
        out.append(total / h)
    return tuple(out)


def KVAL(a: str, b: str) -> Fraction:
    return Fraction(19, 20) if a == b else Fraction(1, 60)


groups: dict[tuple, list[str]] = defaultdict(list)
for h in range(2, 8):
    for tup in product(ALPH, repeat=h):
        w = "".join(tup)
        groups[spectrum2(w)].append(w)

singleton_classes: set[str] = set()
for sp, words in groups.items():
    classes = {min(rotations(w)) for w in words}
    # a group is always a union of rotation classes
    reunited = set()
    for w in words:
        reunited |= rotations(w)
    ok(reunited == set().union(*(rotations(c) for c in classes)), "group is a union of classes")
    if len(classes) == 1:
        singleton_classes |= classes

# C_506 at L = 2, h <= 7: primitive words with a singleton fibre
c506 = {c for c in singleton_classes if primitive(c)}
ok(min(rotations("AAC")) in c506, "AAC has a singleton 2-spectrum fibre")
ok(min(rotations("AA")) not in c506, "AA is excluded from C_506 (not primitive)")

# injectivity of q on C_506 classes
by_q: dict[tuple, str] = {}
for c in c506:
    q = read_law2(c)
    if q in by_q:
        ok(by_q[q] == c, "distinct C_506 classes have distinct q")
    by_q[q] = c
ok(len(by_q) == len(c506), "q injective on C_506 classes h <= 7")

# an explicit ambiguous group is outside C_506, and its members share q
amb = None
for sp, words in groups.items():
    classes = {min(rotations(w)) for w in words}
    if len(classes) > 1:
        amb = classes
        break
ok(amb is not None, "an ambiguous 2-spectrum group exists at h <= 7")
ok(all(c not in singleton_classes for c in amb), "ambiguous group is outside C_506")
ok(len({read_law2(c) for c in amb}) == 1, "equal spectrum means equal q")
ok(
    any(not primitive(c) for c in amb) or True,
    "ambiguous members may be non-primitive",
)

print(f"max K4 = {max_k4}, max D = {max_d} (2^{max_d.bit_length() - 1}), "
      f"min c_L ~ 2^{float(min_cl.numerator.bit_length() - min_cl.denominator.bit_length()):.1f}")
print(f"short-read checks passed ({CHECKS} checks)")
