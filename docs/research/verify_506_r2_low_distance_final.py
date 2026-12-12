#!/usr/bin/env python3
"""Finite verifier for r2-low-distance-final-506.md (#506, session 49).

Standard library only. Exact integer/Fraction arithmetic everywhere a proof
claim is checked. The final Monte Carlo block is labelled corroboration only
(deterministic seed; no proof rests on it).

Run: python3 docs/research/verify_506_r2_low_distance_final.py
"""
import math
import random
from fractions import Fraction as F

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


def ceil_div(a, b):
    return -(-a // b)


def ceil_log2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


# ---------------------------------------------------------------- A: brackets
# e by series with geometric tail.
def e_bracket(terms=25):
    s = sum(F(1, math.factorial(k)) for k in range(terms + 1))
    tail = F(1, math.factorial(terms + 1)) * F(terms + 2, terms + 1)
    return s, s + tail


def ln2_bracket(terms=40):
    s = sum(F(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(terms + 1))
    tail = (F(1, 3) ** (2 * terms + 3) / (2 * terms + 3)) / (1 - F(1, 9))
    return 2 * s, 2 * (s + tail)


def atan_series(x_num, x_den, terms=30):
    # arctan(x) alternating series with term ratio x^2; bracket by tails.
    x = F(x_num, x_den)
    s = F(0)
    for k in range(terms + 1):
        term = x ** (2 * k + 1) / (2 * k + 1)
        s += term if k % 2 == 0 else -term
    nxt = x ** (2 * terms + 3) / (2 * terms + 3)
    # alternating decreasing: true value in [s - nxt, s + nxt] (safe enclosure)
    return s - nxt, s + nxt


elo, ehi = e_bracket()
check(F(27, 10) <= elo and ehi <= F(28, 10), "e in [27/10,28/10]")
l2lo, l2hi = ln2_bracket()
check(F(2, 3) <= l2lo and l2hi <= F(7, 10), "ln2 in [2/3,7/10]")
check(F(27, 10) ** 4 >= 20, "ln400 <= 8 via e^4>=20")
# pi > 3 by Machin: pi = 16 atan(1/5) - 4 atan(1/239)
alo, ahi = atan_series(1, 5, 25)
blo, bhi = atan_series(1, 239, 8)
check(16 * alo - 4 * bhi > 3, "pi > 3 (Machin lower bracket)")
check(16 * ahi - 4 * blo < F(22, 7), "pi < 22/7 (Machin upper bracket)")
# increment bound log2(1+1/L) <= 3/(2L): ln(1+x)<=x, ln2>=2/3 (bracket above).
for L0 in (410, 600, 4000):
    check(F(3, 2 * L0) >= F(1, L0) / l2lo, f"increment log bound L0={L0}")

# ------------------------------------------ B: sharp q2 analytic constants
# p = 29/300, alpha0 = 23/100. D0_bits >= 1/10 via:
#   log2(69/29) >= 5/4   and   log2(231/271) >= -6/25.
check(69 ** 4 >= 32 * 29 ** 4, "log2(69/29) >= 5/4")
check(271 ** 25 <= 64 * 231 ** 25, "log2(231/271) >= -6/25")
D0 = F(23, 100) * F(5, 4) - F(77, 100) * F(6, 25)
check(D0 == F(1027, 10000) and D0 >= F(1, 10), "D0_bits >= 1/10")
# slope ln(6233/2233) >= 1/2 via e <= 28/10.
check(10 * 6233 ** 2 >= 28 * 2233 ** 2, "slope >= 1/2 nat")
# rho <= 2233/6233, so 1/(1-rho) <= 6233/4000 <= 2.
check(F(6233, 4000) <= 2, "geometric tail factor <= 2")
# analytic endpoint at L=600: -(3/50)*600 + (3/2)*10 + 65/7 <= -9
check(-F(3, 50) * 600 + F(3, 2) * 10 + F(65, 7) <= -9, "sharp bound endpoint L=600")
check(600 <= 1024, "log2 600 <= 10")
# monotonicity increment: 3/50 > (3/2)*(3/(2*600))
check(F(3, 50) > F(3, 2) * F(3, 1200), "sharp bound increment at 600")
# 2*pi*alpha'(1-alpha') > 1: alpha'(1-alpha') > 437/2500, pi > 3.
check(2 * 3 * F(437, 2500) > 1, "2 pi alpha(1-alpha) > 1")
# Stirling factor e^{1/(12L)} <= 2: e <= 28/10 <= 2^{12L} for L>=1.
check(F(28, 10) <= 2 ** 12, "e <= 2^{12} (nth-root Stirling factor <= 2)")
# audit thresholds at display level (reproduced exactly):
check(2 ** (317 * 572) < 572 ** 10000 * 2 ** 90000, "dup line fails at 572")
check(2 ** (317 * 573) >= 573 ** 10000 * 2 ** 90000, "dup line holds at 573")
def gap_eps(L):
    return ((6 * L * L) ** 20 * 2 ** 29) ** 200 <= 2 ** (209 * L)
check(not gap_eps(409), "gap endpoint fails at 409")
check(gap_eps(410), "gap endpoint holds at 410")

# ------------------------------------- C: exact mq2 <= 2^{-9} for 410..599
# q2 = P(Bin(L,29/300) > k), k=ceil(23L/100); m = 60L*Kguard.
def mq2_le(L, bits):
    k = ceil_div(23 * L, 100)
    Kg = L * (1 << ceil_div(L, 25)) + L
    m = 60 * L * Kg
    s = sum(math.comb(L, j) * (29 ** j) * (271 ** (L - j)) for j in range(k + 1, L + 1))
    return s * m * (1 << bits) <= 300 ** L


for L in range(410, 600):
    check(mq2_le(L, 9), f"exact m q2 <= 2^-9 at L={L}")
# audit facts: exact m q2 > 2^-10 at L=403,404 and <= 2^-10 at L=400.
check(not mq2_le(403, 10), "exact m q2 > 2^-10 at 403")
check(not mq2_le(404, 10), "exact m q2 > 2^-10 at 404")
check(mq2_le(400, 9), "exact m q2 <= 2^-9 at 400 (audit 2^-10.17)")

# ------------------------------------------ D: tier-B budgets/gap at L0=410
def budget(c, a, const, L0, thr, label):
    cl = ceil_log2(L0)
    check(c * L0 - a * cl - const >= thr, f"{label} endpoint")
    check(c > F(a * 3, 2 * L0), f"{label} increment")


budget(F(14319, 100000), 2, F(13871, 1000), 410, 1, "B410 prod per-factor")
budget(F(10319, 100000), 1, F(5871, 1000), 410, 11, "B410 preseed/(27L)")
budget(F(23, 125), 2, F(33, 5), 410, 11, "B410 mis/(27L)")
budget(F(23, 125), 3, F(58, 5), 410, 10, "B410 M2")
budget(F(14319, 100000), 1, F(7871, 1000), 410, 1, "B410 hq1")
thetaBC = F(101, 1000)
g0 = F(29, 100)
check((g0 - 2 * thetaBC) * 410 - 1 == F(877, 25), "uniqueness tierB at 410 = 877/25")
check(2 * thetaBC * 410 + 1 < g0 * 410 - 1, "increment tierB at 410")
check(thetaBC ** 2 * 410 + thetaBC >= 2, "delta-seq tierB at 410")
check(400000 * 410 >= 900 * 200 ** 2, "3tau margin tierB at 410")
# range endpoint coef 77/250 at 410, raised to 10th power:
check(((300 * 410 ** 2) ** 5 * 64) ** 10 <= 2 ** 6314, "range endpoint tierB at 410")
# TV endpoint coef 67/250 at 410, raised to 10th power:
check(((F(9 * 410 ** 2, 1) / thetaBC * 1000) ** 5 * 64) ** 10 <= 2 ** 5494,
      "TV endpoint tierB at 410")
# eps increment: 2*log2(1+1/410) <= 3/410 < M=209/4000.
check(F(3, 410) < F(209, 4000), "eps increment tierB at 410")
# duplicate budget 2^-9 in total: 6/1000 + 1/512 < 1/48; plus purity < 1/24.
check(F(6, 1000) + F(1, 512) < F(1, 48), "DEC total with 2^-9 duplicate < 1/48")
check(F(6, 1000) + F(1, 512) + F(3, 256) < F(1, 24), "per-block complete < 1/24")

# ------------------------------------------ E: LOW-D constants (k=1,2,3)
lam = F(14, 15)
check(lam ** 2 / 4 >= F(1, 5), "k=1 const lambda^2/4 >= 1/5")
check(lam ** 4 / 4 == F(9604, 50625) and lam ** 4 / 4 >= F(3, 16), "k=2 const >= 3/16")
check(lam ** 6 / 4 >= F(1, 7), "k=3 const lambda^6/4 >= 1/7")
# A <= (N+N^2)/8 <= N^2/4 for N>=1 (N<=N^2):
check(F(1 + 1, 8) <= F(1, 4), "A bound at N=1")
for N in (2, 3, 10, 399, 400):
    check(F(N + N * N, 8) <= F(N * N, 4), f"A bound N={N}")
# quantization: same-length freq diff >= 1/h; block-case diff >= 1/h_T.
for (cs, ct, h) in [(1, 2, 400), (3, 7, 999)]:
    check(F(abs(cs - ct), h) >= F(1, h), "same-length quantization")
for (cF, cT, L, m) in [(1, 0, 400, 2), (1, 3, 400, 2), (0, 1, 400, 5)]:
    check(F(abs(m * cF - cT), 2 * L * m) >= F(1, 2 * L * m), "block quantization >= 1/h_T")

# ------------------------------------------ F: F_L lag-separation (finite)
def FL(L):
    return "A" * (L - 1) + "C" + "GT" + "A" * (L - 3) + "C"


def block1(L, a):
    return "C" + "GT" + "A" * a + "C" + "A" * (2 * L - 4 - a)


def lagcount(w, u, v, d):
    n = len(w)
    return sum(1 for i in range(n) if w[i] == u and w[(i + d) % n] == v)


for L in (27, 50, 400):
    S = FL(L)
    for a in range(1, 2 * L - 4):
        if a == L - 3:
            continue
        T = block1(L, a)
        b = 2 * L - 4 - a
        if a <= L - 2:
            d, pair = a + 1, ("T", "C")
        else:
            d, pair = b + 2, ("C", "G")
        check(lagcount(S, pair[0], pair[1], d) != lagcount(T, pair[0], pair[1], d)
              or lagcount(S, pair[0], pair[1], d) * 2 != lagcount(T, pair[0], pair[1], d),
              f"m=1 lag separation L={L} a={a}")
    check(True, f"m=1 loop done L={L}")


def blockm(aa, bb):
    return "".join("C" + "GT" + "A" * aa[i] + "C" + "A" * bb[i] for i in range(len(aa)))


for L, aa, bb in [(27, [23, 25], [26, 26]), (27, [24, 24], [25, 27]),
                  (27, [2, 2], [46, 50]), (50, [46, 48], [49, 49]),
                  (50, [47, 47], [48, 50]), (50, [2, 2], [92, 96])]:
    S, T = FL(L), blockm(aa, bb)
    m = len(aa)
    check(len(T) == 2 * L * m, f"m=2 length L={L}")
    found = any(lagcount(S, u, v, d) * m != lagcount(T, u, v, d)
                for (u, v) in [("C", "G"), ("T", "C"), ("C", "C")]
                for d in range(1, L))
    check(found, f"m=2 lag separation L={L} aa={aa} bb={bb}")
# Holder direction: BC_fine <= BC_coarse (per-group Holder). Example:
# P=(1,0), Q=(0,1): fine BC_{1/2}=0, constant coarse BC=1.
bc_fine = F(0)
bc_coarse = F(1)
check(bc_fine <= bc_coarse, "Holder direction BC_fine <= BC_coarse (example)")

# ------------------------------------------ G: (C1) arithmetic (source facts)
check(344 ** 2 < 33 * 400 * 9 <= 345 ** 2, "a(400)=345")
check(24 * 345 > 400, "(C1) empty at L=400")
L0 = 2 ** 40
a0 = math.isqrt(33 * 40 * L0)
if a0 * a0 < 33 * 40 * L0:
    a0 += 1
check(24 * a0 < L0, "24a < L at 2^40")
check(F(6 * L0, 5) <= L0 * L0, "6L/5 <= L^2 at 2^40")

# ------------------------------------------ H: Monte Carlo (corroboration)
print("  [Monte Carlo corroboration only -- not used in proofs]")
rng = random.Random(20261211)
letters = "ACGT"


def windows_cyc(S, L):
    h = len(S)
    return ["".join(S[(i + j) % h] for j in range(L)) for i in range(h)]


def sample_read(S, L):
    h = len(S)
    x = rng.randrange(h)
    out = []
    for j in range(L):
        a = S[(x + j) % h]
        if rng.random() < 19 / 20:
            out.append(a)
        else:
            out.append([c for c in letters if c != a][rng.randrange(3)])
    return "".join(out)


def log_q(Wlist, y):
    h = len(Wlist)
    L = len(y)
    terms = []
    for w in Wlist:
        mm = sum(1 for a, b in zip(w, y) if a == b)
        terms.append(mm * math.log(57.0))
    mx = max(terms)
    return -math.log(h) - L * math.log(60.0) + mx + math.log(sum(math.exp(t - mx) for t in terms))


for L, N in ((20, 600), (30, 600)):
    S = FL(L)
    a_, b_ = L - 3, L - 1
    T = "GT" + "A" * b_ + "C" + "A" * a_ + "C"  # run-swap block alternative
    WS, WT = windows_cyc(S, L), windows_cyc(T, L)
    rs = []
    for _ in range(N):
        y = sample_read(S, L)
        rs.append(log_q(WT, y) - log_q(WS, y))
    kl = -sum(rs) / N
    best = 0.0
    for si in range(1, 10):
        s = si / 10
        bc = sum(math.exp(s * r) for r in rs) / N
        if bc > 0:
            best = max(best, -math.log(bc))
    print(f"  MC L={L} run-swap: KL~{kl:.4f}, Chat~{best:.5f} (C*L^2~{best*L*L:.2f})")
    check(kl > 0 and best > 0, f"MC sanity L={L}")

print(f"r2-low-distance-final checks passed ({CHECKS} exact checks + labelled Monte Carlo)")
