#!/usr/bin/env python3
"""Independent finite checks for the audit of
long-read-branches-shared-verify-506.md (#506, milestone 2).

Standard library only; exact integers and Fractions; no floating point,
no randomness, no import of the audited verifier or of any shipped verifier.

The checks are the finite arithmetic and small exact instances named in
long-read-branches-shared-verify-audit-506.md; the analytical claims are
re-derived in the audit note from the audited sources, not checked here.
"""

from fractions import Fraction
from math import isqrt

checks = 0


def ok(cond, label):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(label)


def ceil_div(p, q):
    return -(-p // q)


def K_of(L):
    # K = ceil(L sqrt((3307/3136)^L)) = least k with k^2 3136^L >= L^2 3307^L.
    target = L * L * pow(3307, L)
    unit = pow(3136, L)
    lo, hi = L, L * pow(2, L) + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * unit >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def K4_of(L):
    K = K_of(L)
    n = pow(4, L) * K * L
    r = isqrt(isqrt(n))
    while pow(r + 1, 4) <= n:
        r += 1
    while pow(r, 4) > n:
        r -= 1
    root = r if pow(r, 4) == n else r + 1
    return max(64 * K, root)


def ceil_fourth_root(n):
    r = isqrt(isqrt(n))
    while pow(r + 1, 4) <= n:
        r += 1
    while pow(r, 4) > n:
        r -= 1
    return r if pow(r, 4) == n else r + 1


cB_inv = 52500  # X5(2): N* >= B^4 u / (52500 L) for B > L

# ---------------------------------------------------------------- [A] X8'
print("[A] X8' on W_band: B* constants and tier inclusions")

c8 = 4096 * cB_inv
ok(c8 == 215040000, "A1 c8 = 4096*52500 = 215040000")
ok(2 * 1536 * 4 * cB_inv == 3 * c8, "A1 2*1536*4*52500 = 3*c8")
ok(Fraction(4, 3) * 1536 * 2 * cB_inv == 215040000, "A1 exact Fraction")
ok(1536 * 2 * 4 // 3 == 4096, "A1 factor 4096")

# W_band (gamma = 2/5) implies each H_gamma3 tier threshold.
chain = [Fraction(13, 50), Fraction(29, 100), Fraction(8, 25),
         Fraction(7, 20), Fraction(2, 5)]
ok(all(chain[i] < chain[i + 1] for i in range(4)), "A2 tier chain strict")
for gamma in chain:
    ok(gamma <= Fraction(2, 5), f"A2 {gamma} <= 2/5")

# B_gamma3 / B_gamma2 interface constants quoted by the note.
ok(Fraction(10**13, 52500 * 10**8) == Fraction(40, 21), "A3 B_gamma3 ratio 40/21")
ok(2 * 10**8 * 4 * cB_inv // 3 == 14 * 10**12, "A3 B_gamma3 c_q = 1.4e13")
ok(Fraction(10**10, 52500 * 30000) == Fraction(400, 63), "A3 B_gamma2 ratio 400/63")
ok(Fraction(10**8, 1) <= 10**13 and 14 * 10**12 < 2**4148, "A3 envelope")

# ---------------------------------------------------------------- [B] X7'
print("[B] X7' on (D)+(A)-(E): Q=1 constants for the monotone-lap fit")

Q = 1
R = 2 ** (2 * Q)
KQ = 8 * Q * Q * R * R + 2
ok((Q, R, KQ) == (1, 4, 130), "B1 Q=1, R=4, K_Q=130")

CQ = 2**25
ok(CQ == 33554432, "B2 C_Q = 2^25")
ok(CQ >= 9 * 16384, "B2 C_Q >= 9*16384")
# Fine-stage group size condition: C_Q >= 2^14 K_Q * 28/3.
need = Fraction(2**14 * KQ * 28, 3)
ok(need == Fraction(59637760, 3), "B3 correct sufficient value 59637760/3")
ok(need != 19899904, "B3 note's displayed numeral 19899904 is not the value")
ok(Fraction(CQ) >= need, "B3 C_Q >= 2^14 K_Q * 28/3")
ok(2**14 * KQ == 2129920, "B3 2^14*K_Q = 2129920")
ok(2**14 * KQ >= 1024, "B3 pattern-m dominates gap-m")
ok(CQ < 10**9, "B4 C_Q < G = 10^9")
# C_Q u <= G ti for ti >= 3, so the branch-internal ceiling is at least the
# dispatch ceiling (both are maxima of the same monotone form).
for ti in range(3, 500):
    ok(CQ * (ti + 4) <= 10**9 * ti, f"B4 C_Q u <= G ti at ti={ti}")

# Failure budget 2^{-u-7} + 2^{-u-4} < 2^-u.
ok(Fraction(1, 128) + Fraction(1, 16) < 1, "B5 1/128+1/16 < 1")
C07 = CQ * cB_inv
c7 = 2 * CQ * cB_inv
ok(C07 == 1761607680000, "B5 C_0,7 = 2^25*52500")
ok(c7 == 3523215360000, "B5 c_7 = 2^26*52500")
ok(c7 < 14 * 10**12, "B5 c_7 < 1.4e13")
ok(C07 <= c7, "B5 C_0,7 <= c_7")

# Bernstein constants of source Sec. 2.
ok(Fraction(16384, 3 * 4096) == Fraction(4, 3), "B6 Bernstein factor 4/3")
ok(Fraction(1, 64) <= Fraction(1, 64), "B6 u0 endpoint")
ok(2 * Fraction(1 + Fraction(2, 192)) <= 3, "B6 variance factor")
ok(all(u + 4 <= Fraction(7, 3) * u for u in range(3, 2000)), "B7 g <= 7u/3")

# (D) second clause h^2 >= L^2 V^L is exactly h >= K (integer h).
for L in list(range(2, 60)) + [400, 401, 1000]:
    K = K_of(L)
    for h in [max(1, K - 2), K - 1, K, K + 1, K + 2]:
        lhs = h * h * pow(3136, L) >= L * L * pow(3307, L)
        ok(lhs == (h >= K), f"B8 (D2) iff h>=K at L={L} h={h}")

# Group-size guard is at least 2 on the home class (U >= L >= 2).
for L in [2, 3, 400, 1000]:
    for U in [L, 2 * L]:
        ok(Fraction(2**14 * KQ * U**4, L) >= 2, f"B9 group guard >= 2 L={L} U={U}")

# ---------------------------------------------------------------- [C] X9'
print("[C] X9' subclasses: sample-scale constants (B > L homes)")

# Bounded ambiguity: m = C_Q L^3, C_Q = 2^28 (Q0+1)^2, worst case Q0 = 6.
CQ6 = 2**28 * 7 * 7
ok(CQ6 == 49 * 2**28, "C1 C_Q(Q0=6) = 49*2^28")
ok(Fraction((49 * 2**28 + 1) * 5, 3) <= 2**37, "C1 length-cert scale <= 2^38 L^3 u")
ok(2**36 * cB_inv < 2**4140 // 125, "C1 bounded-amb c_q << SHORT envelope")
lam = Fraction(14, 15)
for Q0 in range(1, 7):
    ok(12 * (Q0 + 1) * lam * lam - lam > 8 * Q0 + 7, f"C2 threshold sep Q0={Q0}")
    ok(Fraction(2**17 * (Q0 + 1) ** 2, 2**28 * (Q0 + 1) ** 2) <= Fraction(1, 64),
       f"C2 Chebyshev Q0={Q0}")
ok(Fraction(6, 6) == Fraction(7, 7), "C2 Q=7 collision")

# Separated: m = 2^18 L^3, g = u+2; 2(m+1)g <= 2^21 L^3 u.
for u in [3, 4, 10, 100, 1000]:
    ok(Fraction(2 * (2**18 + 1) * (u + 2), u) <= 2**21, f"C3 separated ratio u={u}")
ok(2**21 * cB_inv < 2**4140 // 125, "C3 separated c_q << SHORT envelope")

# Gap markers: m_j = 32768 L^2 (u+j+8), g*m = (u+4)*2^14*5860 L^3,
# m_rec = 131072 L^2 (u + ceil(log2(8L)) + 8).
ok(2**14 * 5860 == 96010240, "C4 gap m = 2^14*5860 L^3")
ok(512 * 64 == 32768 and 512 * 256 == 131072, "C4 selection/rec constants")
for u in [3, 4, 10, 100, 1000, 10000]:
    ok((u + 4) * 2**14 * 5860 <= 2**30 * u, f"C4 gap g*m <= 2^30 L^3 u at u={u}")
for L in range(2, 5001):
    b = (L - 1).bit_length()
    ok(b * b <= 8 * L, f"C4 (ceil log2 L)^2 <= 8L at L={L}")
ok(2**30 * cB_inv < 2**4140 // 125, "C4 gap c_q << SHORT envelope")

# ---------------------------------------------------------------- [D] alias
print("[D] X9' (P-sound) obstruction arithmetic (exact aliasing)")

# Separated: close-set size m_a >= 2 gives h/m_a < 3L/5 < L in the band.
for L in [10, 100, 400, 1000, 5000]:
    ok(Fraction(6 * L, 5) / 2 < L, f"D1 (6L/5)/2 < L at L={L}")
    ok(Fraction(4 * L, 3) / 2 < L, f"D2 (4L/3)/2 < L at L={L}")

# Bounded ambiguity: off-premise mass 7/h aliases exactly to 6/hhat.
ok(Fraction(7, 1190) == Fraction(6, 1020), "D3 7/1190 = 6/1020")
ok(6 * 1190 % 7 == 0 and 6 * 1190 // 7 == 1020, "D3 hhat = 6h/7 integral")
ok(1020 >= 1000 and 5 * 1190 < 6 * 1000, "D3 both lengths in the L=1000 band")
ok(Fraction(1, 4 * 1000 * 1000) < Fraction(1, 119 * 119), "D3 distinctness margin shape")
# Band rationals c/h with c <= 6 are pairwise distinct.
for L in range(2, 120):
    seen = {}
    for h in range(L, ceil_div(6 * L - 1, 5) + 1):
        if 5 * h >= 6 * L:
            continue
        for c in range(1, 7):
            v = Fraction(c, h)
            ok(v not in seen or seen[v] == (c, h), f"D3 distinct c/h L={L} {(c,h)}")
            seen[v] = (c, h)

# Gap markers: in-band c >= 2 gives h/c < 2L/3 < L; outside, h=2L, c=2 gives L.
ok(Fraction(2 * 100, 2) == 100, "D4 h=2L, c=2 gives h/c=L")

# ---------------------------------------------------------------- [E] comp
print("[E] Restated composition constants")

branches = {
    "G*": (2**42, 2**42),
    "B_R1*": (10**8, 215040000),
    "B*": (10**8, 215040000),
    "B_gamma3": (10**13, 14 * 10**12),
    "out_7": (C07, c7),
    "SHORT": (2**4096, 2**4140),
}
for name, (C0, cq) in branches.items():
    ok(125 * C0 < 2**4148, f"E1 125*C0 < 2^4148 for {name}")
    ok(125 * cq < 2**4148, f"E1 125*c_q < 2^4148 for {name}")
ok(125 * 2**4140 < 2**4147 < 2**4148, "E1 SHORT is the binding term")
for k in [2, 5]:
    ok(2**4 >= k + 1, f"E2 16 >= k+1 for k={k}")
    ok((k + 1) * Fraction(1, 16) <= 1, f"E2 (k+1)/16 <= 1 for k={k}")
ok(2**4148 + 1 <= 2**4149, "E3 ceiling step")
ok(Fraction(4, 3) * 10**9 * cB_inv == 7 * 10**13, "E4 (4/3)G/c_B exact")
ok(4 * 10**5 * 10**8 == 4 * 10**13, "E4 4G_=/c_= exact")
ok(7 * 10**13 < 2**4148 and 4 * 10**13 < 2**4148, "E4 dispatch terms")

for L in list(range(2, 200)) + [400, 401, 402, 403, 404, 405, 1000]:
    K = K_of(L)
    ok(5 * K >= 6 * L, f"E5 K >= 6L/5 at L={L}")
for L in range(2, 13):
    K, K4 = K_of(L), K4_of(L)
    ok(K < K4 and K4 >= 64 * K, f"E5 K < K4 at L={L}")

# Nonemptiness of H7^0 at L = 400, hence strict growth of the unconditional
# set in Corollary 5.2': S = A^{h-1}C has its only heavy edge the loop A^L,
# so P(S) is empty or {1} (condition (A) or (B)); pick h with (D) and h in R3.
L = 400
K, K4 = K_of(L), K4_of(L)
h = ceil_fourth_root(L * 4**L)
ok(L <= h <= 4**L, "E6 witness h in [L, 4^L]")
ok(K <= h < K4, "E6 witness h in R3")
ok(h**4 >= L * 4**L, "E6 witness h^4 >= L D")
ok(h * h * 3136**L >= L * L * 3307**L, "E6 witness h^2 >= L^2 V^L")

print(f"OK: {checks} long-read-branches-shared-verify audit checks passed")
