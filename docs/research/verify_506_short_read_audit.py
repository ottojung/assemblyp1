#!/usr/bin/env python3
"""Independent finite verifier for docs/research/short-read-branch-audit-506.md (#506).

Standard library only; exact integers and Fractions.  It imports neither the
audited verifier (verify_506_short_read.py) nor any shipped verifier.

Blocks:
  A  thresholds K, K4, the regime partition, and the K4 magnitude remark
  B  the 5% channel identity, lambda, c_L and the separation-case constants
  C  the ML Chernoff step of the audited Theorem 5.1 is FALSE (exact counterexample)
  D  C0 and c_q are distinct constants (2^4096 vs 2^4140 at most)
  E  the repaired completeness constants at n = N_q(B,L,u)
  F  small-instance check of the injectivity Lemma 1.1(iii) at L = 2
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, isqrt

CHECKS = 0


def ok(condition: bool, message: str) -> None:
    global CHECKS
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    CHECKS += 1


def iroot4(n: int) -> int:
    """floor of the fourth root of n, exact."""
    lo, hi = 0, 1 << ((n.bit_length() + 3) // 4 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**4 <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def K_of(L: int) -> int:
    target = L * L * 3307**L
    k = isqrt(target // 3136**L)
    while k * k * 3136**L < target:
        k += 1
    while k > 0 and (k - 1) ** 2 * 3136**L >= target:
        k -= 1
    return k


def K4_of(L: int) -> int:
    K = K_of(L)
    D = 4**L
    r = iroot4(D * K * L)
    return max(64 * K, r if r**4 == D * K * L else r + 1)


# ------------------------------------------------------------------ A
max_k4 = 0
for L in range(2, 400):
    K = K_of(L)
    D = 4**L
    K4 = K4_of(L)
    ok(K >= L, f"K >= L at L={L}")
    ok(5 * K >= 6 * L, f"K >= 6L/5 at L={L}")
    ok(K4 >= 64 * K, f"K4 >= 64K at L={L}")
    ok(K4 > K, f"K4 > K at L={L}")
    ok(K4 <= 1 << 209, f"K4 <= 2^209 at L={L}")
    ok(D <= 1 << 798, f"D <= 2^798 at L={L}")
    # R0..R3 as integer length intervals (never materialize huge ranges):
    # R0 = [L,L], R1 = [L+1, ceil(6L/5)-1], R2 = [ceil(6L/5), K-1],
    # R3 = [K, K4-1], and R4 = [K4, infinity).
    c65 = (6 * L + 4) // 5
    ok(c65 >= L + 1 and K >= c65 and K4 >= K + 1,
       f"interval endpoints give R0..R3 = [L,K4-1] at L={L}")
    ok(K4 >= 64 * K >= 64 * c65 > c65, f"K4 > K >= 6L/5 at L={L}")
    max_k4 = max(max_k4, K4)

ok(K4_of(2) == 192, "K4(2) = 192")
ok(max_k4 == K4_of(399), "K4 is maximal at L = 399")
ok(K4_of(399) > 1 << 200, "K4(399) is far above 64K (which is < 2^30)")
ok(K4_of(399) > 64 * K_of(399), "the fourth-root term dominates 64K at L = 399")
ok(K_of(400) == 16356417, "16356417 is K(400), not K4(399)")
# Lemma 2.1 count bound at L = 2: sum_{h=2}^{K4-1} 4^h < 4^K4
ok((4 ** K4_of(2) - 16) // 3 < 4 ** K4_of(2), "home-class count < 4^K4 at L = 2")

# ------------------------------------------------------------------ B
ALPH = "ACGT"
KVAL = {(a, b): Fraction(19, 20) if a == b else Fraction(1, 60)
        for a in ALPH for b in ALPH}
LAM = Fraction(14, 15)
for a in ALPH:
    for b in ALPH:
        pi = Fraction(1, 4)
        ok(KVAL[(a, b)] == LAM * (1 if a == b else 0) + (1 - LAM) * pi,
           f"K = lambda I + (1-lambda) Pi at {(a, b)}")
ok(sum(KVAL[("A", b)] for b in ALPH) == 1, "K rows sum to one")
# eigenvector (3,-1,-1,-1) on the complement has eigenvalue lambda
v = {"A": Fraction(3), "C": Fraction(-1), "G": Fraction(-1), "T": Fraction(-1)}
for a in ALPH:
    kv = sum(KVAL[(a, b)] * v[b] for b in ALPH)
    ok(kv == LAM * v[a], f"K v = lambda v at {a}")
ok(sum(v.values()) == 0, "v is orthogonal to the constants")
ok(LAM**2 == Fraction(196, 225), "lambda^2 = 196/225")
ok(4 * LAM**2 == Fraction(784, 225), "4 lambda^2 = 784/225")
ok(4 * LAM**2 * Fraction(31, 28) ** 4 > 1, "cross-length comparison 4 lambda^2 (31/28)^4 > 1")
min_cl = None
for L in range(2, 400):
    cL = 2 * LAM**2 * Fraction(28, 31) ** (2 * L)
    ok(cL >= Fraction(1, 1 << 130), f"c_L >= 2^-130 at L={L}")
    ok(2 * LAM**2 >= cL, f"same-length constant 2 lambda^2 >= c_L at L={L}")
    ok(8 * LAM**4 * Fraction(28, 31) ** (2 * L - 4) >= cL,
       f"cross-length k*>=2 constant >= c_L at L={L}")
    min_cl = cL if min_cl is None else min(min_cl, cL)

# ------------------------------------------------------------------ C
# p = (1/2,1/2), q = (3/4,1/4), n = 20.
# KL(p||q) = (1/2) ln((1/2)/(3/4)) + (1/2) ln((1/2)/(1/4)) = (1/2) ln(4/3),
# hence exp(-n KL) = exp(-10 ln(4/3)) = (3/4)^10 exactly.
# The event q(Y) >= p(Y) for Y ~ p^n is 3^k >= 2^20 for k successes, i.e. k >= 13.
n = 20
ok(3**12 < 2**n <= 3**13, "the likelihood-ratio event is exactly k >= 13")
tail = Fraction(sum(comb(n, k) for k in range(13, n + 1)), 2**n)
bound = Fraction(3, 4) ** 10
ok(tail == Fraction(137980, 1048576), "exact binomial tail at n = 20")
ok(bound == Fraction(59049, 1048576), "exp(-20 KL) = (3/4)^10 exactly")
ok(tail > bound, "the audited Chernoff inequality fails at n = 20")
# control: it does hold at n = 10 (so the failure is a large-n statement)
n10 = 10
ok(3**6 < 2**n10 <= 3**7, "n = 10 event is k >= 7")
tail10 = Fraction(sum(comb(n10, k) for k in range(7, n10 + 1)), 2**n10)
ok(tail10 <= Fraction(3, 4) ** 5, "the inequality happens to hold at n = 10")

# ------------------------------------------------------------------ D
C0 = 1 << 4096
CQ_SCALE = 1 << 4096
CQ_CMP = CQ_SCALE * max(52500, 10**8 * 400**2)
ok(CQ_CMP > CQ_SCALE, "the completeness constant c_q is not 2^4096")
ok(CQ_CMP <= 1 << 4140, "c_q' = 2^4140 is a valid upper bound")
ok((1 << 4140) == (1 << 4096) * (1 << 44), "2^4140 = 2^4096 2^44")
ok(max(52500, 10**8 * 400**2) < 1 << 44, "max(52500, 10^8 400^2) < 2^44")

# ------------------------------------------------------------------ E
U = 3
for L in range(2, 400):
    K4 = K4_of(L)
    D = 4**L
    cL = 2 * LAM**2 * Fraction(28, 31) ** (2 * L)
    A2 = (1 << 13) * (U + K4 + L + 1)
    # repaired (P-complete): at n = N_q = c_q B^4 u/L, no wrong home g
    # passes the coordinate certificate; the needed exponent inequality is
    # c_q c_L L / K4^2 >= 2^14 A^2 D.
    ok(CQ_SCALE * cL * L / K4**2 >= (1 << 14) * A2 * D,
       f"repaired completeness constant at L={L}")
    # the audited ML route's comparison A^2 D <= 2^1022 u at u = 3
    ok(A2 * D <= (1 << 1022) * U, f"A^2 D <= 2^1022 u at L={L}")
    # the B = L form of s >= A, with 10^-8 instead of c_B
    ok(C0 * U * L >= A2 * 60**L * 10**8, f"B=L s >= A at L={L}")
    # V4's c_B form (stronger)
    ok(C0 * U * L**3 >= A2 * 60**L * 52500, f"V4 s >= A at L={L}")

# ------------------------------------------------------------------ F
def rotations(w: str) -> set[str]:
    return {w[i:] + w[:i] for i in range(len(w))}


def primitive(w: str) -> bool:
    h = len(w)
    return all(w != w[:d] * (h // d) for d in range(1, h) if h % d == 0)


def spectrum2(w: str):
    counts = defaultdict(int)
    for i in range(len(w)):
        counts[(w[i], w[(i + 1) % len(w)])] += 1
    return tuple(sorted(counts.items()))


def read_law2(w: str):
    h = len(w)
    out = []
    for y in product(ALPH, repeat=2):
        total = Fraction(0)
        for r in range(h):
            total += KVAL[(w[r], y[0])] * KVAL[(w[(r + 1) % h], y[1])]
        out.append(total / h)
    return tuple(out)


groups = defaultdict(list)
for h in range(2, 7):
    for tup in product(ALPH, repeat=h):
        w = "".join(tup)
        groups[spectrum2(w)].append(w)

singleton = set()
for sp, words in groups.items():
    classes = {min(rotations(w)) for w in words}
    reunited = set()
    for w in words:
        reunited |= rotations(w)
    ok(reunited == set().union(*(rotations(c) for c in classes)),
       "a spectrum group is a union of rotation classes")
    if len(classes) == 1:
        singleton |= classes

c506 = {c for c in singleton if primitive(c)}
ok(min(rotations("AAC")) in c506, "AAC has a singleton 2-spectrum fibre")
ok(min(rotations("AA")) not in c506, "AA is not primitive")
by_q = {}
for c in c506:
    q = read_law2(c)
    ok(q not in by_q or by_q[q] == c, "q is injective on C_506 classes, h <= 6")
    by_q[q] = c
ok(len(by_q) == len(c506), "q injective on all C_506 classes, h <= 6")
amb = next(classes for sp, words in groups.items()
           if len(classes := {min(rotations(w)) for w in words}) > 1)
ok(all(c not in singleton for c in amb), "an ambiguous group is outside C_506")

print(f"A: max K4 = {max_k4} (2^{max_k4.bit_length() - 1} scale), K4(399) bit length {K4_of(399).bit_length()}")
print(f"B: min c_L ~ 2^{float(min_cl.numerator.bit_length() - min_cl.denominator.bit_length()):.1f}")
print(f"C: at n = 20, P[tail] = {float(tail):.6f} > exp(-n KL) = {float(bound):.6f}")
print(f"D: C0 = 2^4096, c_q <= 2^4140 = 2^4096 * 2^44")
print(f"E: repaired completeness constants hold for L = 2..399")
print(f"F: L = 2, h <= 6: {len(c506)} C_506 rotation classes, q injective")
print(f"OK: {CHECKS} short-read-audit checks passed")
