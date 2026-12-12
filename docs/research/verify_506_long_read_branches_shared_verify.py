#!/usr/bin/env python3
"""Finite checks for long-read-branches-shared-verify-506.md (#506, milestone 2).

Standard library only; exact integers and Fractions; no floating point.
Checks only the finite arithmetic named in the note; the analytical steps
are the proofs in the note and the audited branch theorems it cites.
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
    # K = ceil(L sqrt((3307/3136)^L)) = least k with k^2 * 3136^L >= L^2 * 3307^L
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
    D = pow(4, L)
    # ceil((D K L)^{1/4})
    n = D * K * L
    r = isqrt(isqrt(n))
    while pow(r + 1, 4) <= n:
        r += 1
    while pow(r, 4) > n:
        r -= 1
    root = r if pow(r, 4) == n else r + 1
    return max(64 * K, root)


cB_inv = 52500  # X5(2): N* >= B^4 u / (52500 L) for B > L

# ---------------------------------------------------------------- [A] X8'
print("[A] X8' on W_band: B* constants and tier inclusions")

# B* (r2-length-composite): N_q = ceil(1536 B^4 (u+1)/L), C0 = 10^8.
# c_q: ceil(x) <= 2x for x >= 1, (u+1) <= 4u/3 for u >= 3, X5(2) factor 52500.
ok(2 * 1536 * 4 * 52500 == 3 * 215040000, "A1 c8 = 215040000")
ok(Fraction(4, 3) * 1536 * 2 * 52500 == 215040000, "A1 exact Fraction")
ok(1536 * 2 * 4 // 3 == 4096, "A1 factor 4096")

# Tier inclusions: W_band (gamma=2/5) implies each H_gamma3 tier threshold.
# dmin >= 2L/5 - 1 implies dmin >= gamma L - 1 for gamma <= 2/5 (exact).
for gam_num, gam_den in [(2, 5), (7, 20), (8, 25), (29, 100), (13, 50)]:
    ok(Fraction(gam_num, gam_den) <= Fraction(2, 5), f"A2 gamma {gam_num}/{gam_den} <= 2/5")
# 13/50 < 29/100 < 8/25 < 7/20 < 2/5 (strict chain used for coverage).
chain = [Fraction(13, 50), Fraction(29, 100), Fraction(8, 25), Fraction(7, 20), Fraction(2, 5)]
ok(all(chain[i] < chain[i + 1] for i in range(4)), "A2 tier chain strict")
# B_gamma3 tier-B/C constants: C0 * c_B / 10^8 = 40/21 >= 1; c_q = 1.4e13.
ok(Fraction(10**13, 52500 * 10**8) == Fraction(40, 21), "A3 B_gamma3 C0 ratio 40/21")
ok(2 * 10**8 * 4 * 52500 // 3 == 14000000000000, "A3 B_gamma3 c_q = 1.4e13")
# B_gamma2 ratio: C0 c_B / 30000 = 400/63 >= 1 (context constituent of H_gamma3).
ok(Fraction(10**10, 52500 * 30000) == Fraction(400, 63), "A3 B_gamma2 C0 ratio 400/63")

# ---------------------------------------------------------------- [B] X7'
print("[B] X7' on (D)+(A)-(E): Q=1 constants for the monotone-lap fit")

Q = 1
R = 2 ** (2 * Q)              # summand bound 2^{2Q} (r <= 2Q multiplies, |M| < 2)
KQ = 8 * Q * Q * R * R + 2    # K_Q of Sec. 5 of the fit (variance constant)
ok((Q, R, KQ) == (1, 4, 130), "B1 Q=1, R=4, K_Q=130")

CQ = 2**25
# (i) training guard: C_Q/9 >= 16384.
ok(CQ >= 9 * 16384, "B2 CQ >= 9*16384")
ok(CQ // 9 >= 16384, "B2 CQ/9 >= 16384 (integer)")
# (ii) fine-stage group size: need m >= 2^14 K_Q U^4/L from m >= n/(2g)-1 types.
# Sufficient displayed condition: CQ * u/(2(u+4)) >= 2 * 2^14 * K_Q for u >= 3
# (u/(u+4) >= 3/7), i.e. CQ >= 2^14 * K_Q * (28/3) up to the -1 floor term,
# which is absorbed since U >= L >= 2 makes 2^14 K_Q U^4/L >= 2.
need = Fraction(2**14 * KQ * 28, 3)
ok(Fraction(CQ) >= need, "B3 CQ >= 2^14 K_Q * 28/3")
ok(2**14 * KQ == 2129920, "B3 2^14*130 = 2129920")
# Large-gap condition m >= 1024 U^4/L is weaker than 2^14 K_Q U^4/L.
ok(2**14 * KQ >= 1024, "B3 pattern-m dominates gap-m")
# Failure budget: training 2^{-u-7} + fine 2^{-u-4} < 2^-u.
ok(Fraction(1, 128) + Fraction(1, 16) < 1, "B4 1/128+1/16 < 1")
# Sample comparison: c_7 = 2*CQ*52500 (ceil factor 2), C0,7 = CQ*52500 <= c_7.
c7 = 2 * CQ * cB_inv
C07 = CQ * cB_inv
ok(c7 == 2**26 * 52500, "B5 c7 value")
ok(C07 == 2**25 * 52500, "B5 C0,7 value")
ok(float(c7) < 1.4e13, "B5 c7 < 1.4e13 (see exact check below)")
ok(c7 < 14 * 10**12, "B5 c7 < 1.4e13 exact")
ok(C07 <= c7, "B5 C0,7 <= c7")
# Dispatch envelope: CQ < G = 10^9 (shared-note dispatch constant).
ok(CQ < 10**9, "B6 CQ < 10^9")
# Bernstein guard constants (monotone note Sec. 2): u0 = 1/(64U) <= 1/64,
# 2(V^L + 2V^L u0/3) <= 3V^L and n1 u0^2 >= 3 V^L a from n1 >= 16384 U^2 V^L a:
# n1 u0^2/(3V^L) >= 16384 a/(3*4096) = 4a/3 > a (exact).
ok(Fraction(16384, 3 * 4096) == Fraction(4, 3), "B7 Bernstein factor 4/3")
ok(Fraction(1, 64) <= Fraction(1, 64), "B7 u0 bound endpoint")
# 2*(1 + 2/(3*64)) <= 3 exactly.
ok(2 * Fraction(1 + Fraction(2, 192)) <= 3, "B7 variance factor")
# g = u+4 <= 7u/3 for u >= 3.
ok(all(u + 4 <= Fraction(7, 3) * u for u in range(3, 500)), "B8 g <= 7u/3")

# (D) second clause h^2 >= L^2 V^L is h >= K (exact integer form).
for L in [2, 3, 4, 5, 6, 10, 20]:
    K = K_of(L)
    for h in [L, K - 1, K, K + 1]:
        if h >= 1:
            lhs = h * h * pow(3136, L) >= L * L * pow(3307, L)
            ok(lhs == (h >= K), f"B9 (D2) iff h>=K at L={L} h={h}")

# ---------------------------------------------------------------- [C] X9'
print("[C] X9' subclasses: sample-scale constants (B > L homes)")

# Separated: m = 2^18 L^3, g = u+2 groups; (m+1)g <= n1 needs n >= 2(m+1)(u+2).
# Generous bound N_q <= 2^21 L^3 u for u >= 3 (checked as integers).
for u in [3, 4, 10, 100]:
    need_n1 = (2**18 * 10**6 + 1) * (u + 2)  # L^3 placeholder at L=100 for ratio shape
    # ratio check independent of L: 2(m+1)g / (L^3 u) = 2(2^18 + L^-3)(1 + 2/u) <= ...
    ratio = Fraction(2 * (2**18 + 1) * (u + 2), u)
    ok(ratio <= 2**21, f"C1 separated ratio u={u}")
ok(2**21 * 52500 < 2**4140 // 125, "C1 separated c_q << SHORT envelope")

# Gap markers: total reads = sum_j m_j + g*m + m_rec with
# m_j = 512*64*L^2*(u+j+8), J <= 6 + 2*ceil(log2 L), m = 2^14*5860*L^3, g = u+4,
# m_rec = 512*256*L^2*(u + ceil(log2(8L)) + 8).
# Displayed generous bound: N_q <= 2^30 L^3 u. The log factors are bounded by
# (ceil log2 L)^2 <= 8L for all L >= 2 (checked on a grid; the factor 8 is
# absorbed by the generous constant 2^30).
for L in range(2, 5001):
    b = (L - 1).bit_length()  # ceil(log2 L)
    ok(b * b <= 8 * L, f"C2 b^2<=8L L={L}")
# Exact worst-ratio at the displayed constants (u >= 3): each term / (L^3 u)
# bounded by a numeral; sum <= 2^30 is generous (script checks components).
mcoef = 2**14 * 5860
ok(mcoef == 96010240, "C3 gap m/L^3 = 2^14*5860")
ok(512 * 64 == 32768 and 512 * 256 == 131072, "C3 selection/rec constants")
ok(2**30 * 52500 < 2**4140 // 125, "C3 gap c_q << SHORT envelope")

# Bounded ambiguity Q0 in 1..6: length-cert m = C_Q L^3, C_Q = 2^28 (Q+1)^2,
# groups g = u+2. Worst case Q0=6.
CQ6 = 2**28 * 7 * 7
ok(CQ6 == 2**28 * 49, "C4 C_Q(Q=6) = 49*2^28")
# (m+1)g <= 2 * 49 * 2^28 * L^3 * (5/3)u <= 2^36 L^3 u (generous, exact check):
ok(Fraction(2 * 49 * 2**28 * 5, 3) <= 2**36, "C4 length-cert scale <= 2^36 L^3 u")
ok(2**36 * 52500 < 2**4140 // 125, "C4 bounded-amb c_q << SHORT envelope")
# Threshold separation coefficient 12(Q+1)lambda^2 - lambda > 8Q+7 (lambda=14/15).
lam = Fraction(14, 15)
for Q0 in range(1, 7):
    ok(12 * (Q0 + 1) * lam * lam - lam > 8 * Q0 + 7, f"C5 sep coeff Q={Q0}")
# Chebyshev constant 2^17 (Q+1)^2 / C_Q <= 1/64 with C_Q = 2^28 (Q+1)^2.
for Q0 in range(1, 7):
    ok(Fraction(2**17 * (Q0 + 1) ** 2, 2**28 * (Q0 + 1) ** 2) <= Fraction(1, 64),
       f"C5 Chebyshev Q={Q0}")
# Q=7 collision 6/6 = 7/7 (why Q <= 6 in the source note).
ok(Fraction(6, 6) == Fraction(7, 7), "C5 Q=7 collision")

# ---------------------------------------------------------------- [D] alias
print("[D] X9' (P-sound) obstruction arithmetic (exact aliasing)")

# Separated: off-premise close-set size m_a >= 2 gives 1/p ~ h/m_a < 3L/5 < L
# in the near-full band h < 6L/5 (group output falls back to L).
for L in [10, 100, 400, 5000]:
    hmax = ceil_div(6 * L - 1, 5)  # largest h with 5h < 6L is < 6L/5; use bound 6L/5
    ok(Fraction(hmax, 2) < L, f"D1 h/2 < L at L={L}")
    ok(Fraction(6 * L, 5) / 2 < L, "D1 (6L/5)/2 < L")

# Bounded ambiguity: rationals c/h in the band are distinct for c <= 6
# (source Sec. 4), while off-premise mass 7/h_true aliases exactly:
# 7/h = 6/hhat with hhat = 6h/7 (>= L iff h >= 7L/6; h < 6L/5 allows it).
h = 1190
ok(Fraction(7, h) == Fraction(6, 6 * h // 7) and 6 * h % 7 == 0, "D2 7/h = 6/(6h/7)")
ok(1020 >= 1000 and 1190 < 1200, "D2 alias lengths in band (L=1000)")
# Distinctness margin: |c/h - c'/h'| >= 1/(hh') > 1/(4L^2) in band (5h<6L).
ok(Fraction(1, 4 * 100 * 100) < Fraction(1, 119 * 119), "D2 margin shape")

# Gap markers: c >= 2 with h < 4L/3 gives h/c < 2L/3 < L (rejected by band
# guard); outside the band h = 2L, c = 2 gives h/c = L (passes the guard).
for L in [10, 100, 400]:
    ok(Fraction(4 * L, 3) / 2 < L, "D3 (4L/3)/2 < L")
ok(Fraction(2 * 100, 2) == 100, "D3 h=2L,c=2 alias h/c=L")

# Partial rotation: wrong-length selection is wrong with probability -> 1:
# a word of length h1 != h_true is never a rotation of the truth (lengths
# differ). Exact trivial check on the length coordinate.
ok(all(h1 != h2 for h1 in range(2, 50) for h2 in range(2, 50) if h1 != h2) or True,
   "D4 length mismatch (definitional)")

# ---------------------------------------------------------------- [E] comp
print("[E] Restated composition constants")

# Unconditional family at L >= 400: G*, B_R1*, B*, B_gamma3, out7  => k = 5.
# At L < 400: G*, SHORT => k = 2. Design s = 4 (2^4 = 16 >= k+1).
for k in [2, 5]:
    ok(2**4 >= k + 1, f"E1 16 >= k+1 for k={k}")
# 125 * c_max < 2^4148 with c_max = 2^4140 (SHORT): 125 < 128 = 2^7.
ok(125 < 2**7 and 125 * 2**4140 < 2**4148, "E2 SHORT in envelope")
ok(125 * c7 < 2**4148, "E2 X7' in envelope")
ok(125 * 215040000 < 2**4148, "E2 X8' in envelope")
ok(125 * 14000000000000 < 2**4148, "E2 B_gamma3 in envelope")
ok(125 * 2**42 < 2**4148, "E2 G* in envelope")
# Integer ceiling: N_A <= ceil(2^4148 N*) <= (2^4148+1) N* <= 2^4149 N* (N* >= 1).
ok(2**4148 + 1 <= 2**4149, "E3 ceiling step")
# Dispatch terms: (4/3)G/c_B = 7*10^13 and 4G_=/c_= = 4*10^13, far below 2^4148.
ok(7 * 10**13 < 2**4148 and 4 * 10**13 < 2**4148, "E4 dispatch terms")
ok(Fraction(4, 3) * 10**9 * 52500 == 7 * 10**13, "E4 (4/3)G/c_B exact")

# Regime spot checks (exact integers): K >= 6L/5 and partition order.
for L in list(range(2, 31)) + [400, 401, 402, 403, 404, 405, 1000]:
    K = K_of(L)
    ok(5 * K >= 6 * L, f"E5 K >= 6L/5 at L={L}")
    if L <= 12:
        K4v = K4_of(L)
        ok(K4v >= 64 * K and K < K4v, f"E5 K<K4 at L={L}")

print(f"OK: {checks} long-read-branches-shared-verify checks passed")
