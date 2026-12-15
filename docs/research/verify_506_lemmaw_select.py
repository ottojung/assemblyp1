#!/usr/bin/env python3
"""Exact verifier for lemmaw-select-506.md (O(nL) read-dependent selector
for Lemma W, or a model-precise impossibility; #506 milestone 2, leaf O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision. Blocks:

[A] DNA/binary order-<=4 coordinate counts and the polynomial bound
    N_tot(L) <= 45 L^3 (L >= 32 instance range).
[B] Threshold induction: 2^(L-1) > 45 L^4 for L >= 32 (base case, finite
    range, and the expansion 2L^4-(L+1)^4 = (L-6)^4+20(L-6)^3+138(L-6)^2
    +356(L-6)+191 with positive coefficients).
[C] Prime-length instances: for L=6..32 a prime h with
    2^(L-2) < h < 2^(L-1) (deterministic trial division), the union-bound
    inequality 2*C(h,2) < 4^(L-1), and at L=32 the exponent inequality
    2^(L-1)+2 > L+(L-1)N_tot(32).
[D] Finite simple-word instance at h=5, L=3: window-equality counts
    4^(5-2)=64 (the prime-length rank argument), and a word with distinct
    cyclic 2-windows whose D_3 fibre is its rotation set (exhaustive).
[E] Batch-2 threshold algebra: ln2 < 7/10 integer form, the tau_2 exponent
    linear form in ti>=3, and acceptance lower bound > soundness bound.
[F] Oracle-query counting bounds (binary simple pool, m=L^2): coordinate
    counts, product bound N_c(m+1) <= 2^(5 ell+12), the exponent inequality
    (5 ell+12)Q'+4 ell+6 < L^2 for Q'=L ell+16 (finite grid), the induction
    P(ell)=5 ell^2+17 ell+13 <= 2^ell (ell>=12), and the OBS condition (i)
    form 8 ell+11 <= 2^ell.
[G] Dispatch ceiling U finite instances (integer fourth root): the
    sufficient condition G B^4 ti <= nL and B <= n+L+1 gives U >= B.
"""
from fractions import Fraction
from math import comb, isqrt
from itertools import product

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


def n_shapes(L):
    return sum(comb(L - 1, s - 1) for s in range(1, 5))


def n_tot_dna(L):
    return sum(comb(L - 1, s - 1) * 4 ** s for s in range(1, 5))


def n_coord_bin(L):
    return sum(comb(L - 1, s - 1) * 2 ** s for s in range(1, 5))


# ---------- [A] coordinate counts and polynomial bound ----------
ok(n_shapes(32) == 4992, "N_sh(32)=4992")
ok(n_tot_dna(32) == 1180980, "N_tot(32)=1180980")
ok(n_coord_bin(32) == 75766, "N_coord_bin(32)=75766")
for L in range(32, 201):
    # termwise proof in the note: s=4 term <= (128/3)L^3, s=3 term <= L^3,
    # s<=2 terms <= L^3 (L>=32); finite instances here.
    ok(3 * n_tot_dna(L) <= 135 * L ** 3, f"N_tot({L})<=45L^3")
    ok(n_coord_bin(L) <= 64 * L ** 3, f"N_coord_bin({L})<=64L^3")
    ok(n_shapes(L) <= 4 * L ** 3, f"N_sh({L})<=4L^3")
# coefficient arithmetic for the termwise bound (exact Fractions)
ok(Fraction(128, 3) + 2 <= 45, "128/3+2<=45")
for L in (32, 33, 100):
    ok(32 * L * L <= L ** 3, f"32L^2<=L^3 at L={L}")
    ok(16 * L + 4 <= L ** 3, f"16L+4<=L^3 at L={L}")

# ---------- [B] threshold induction ----------
ok(2 ** 31 > 45 * 32 ** 4, "base 2^31>45*32^4")
for L in range(32, 201):
    ok(2 ** (L - 1) > 45 * L ** 4, f"2^(L-1)>45L^4 at L={L}")
# expansion of 2L^4-(L+1)^4 in t=L-6: coefficients for t^0..t^4
def poly_pow4(a):
    # coefficients of t^k in (t+a)^4
    return [comb(4, k) * a ** (4 - k) for k in range(5)]


c6 = poly_pow4(6)
c7 = poly_pow4(7)
diff = [2 * c6[k] - c7[k] for k in range(5)]
ok(diff == [191, 356, 138, 20, 1], "2L^4-(L+1)^4 expansion coefficients")
ok(all(c > 0 for c in diff), "expansion coefficients positive")
for L in range(32, 201):
    ok(2 * L ** 4 > (L + 1) ** 4, f"2L^4>(L+1)^4 at L={L}")

# ---------- [C] prime instances ----------
def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:n + 1:step] = b"\x00" * ((n - start) // step + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


SMALL_PRIMES = primes_upto(40000)


def is_prime_trial(n):
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    # n up to 2^31 in this block; sqrt(n) <= 46341 < 40000? No: 40000<46341.
    # Continue trial division by odd integers to be fully deterministic.
    d = 40001
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def first_prime_above(n):
    c = n + 1
    if c % 2 == 0:
        c += 1
    while not is_prime_trial(c):
        c += 2
    return c


for L in range(6, 33):
    h = first_prime_above(2 ** (L - 2))
    ok(is_prime_trial(h), f"h prime at L={L}")
    ok(2 ** (L - 2) < h < 2 ** (L - 1), f"prime in interval at L={L}")
    ok(h > L - 1, f"h>L-1 at L={L}")
    # union bound: C(h,2) * 4^-(L-1) < 1/2 in integer form
    ok(2 * (h * (h - 1) // 2) < 4 ** (L - 1), f"union bound at L={L}")
# direct exponent sufficient condition at the threshold L=32 (exact N_tot)
ok(2 ** 31 + 2 > 32 + 31 * n_tot_dna(32), "exponent condition at L=32")
ok(not (2 ** 23 >= 24 + 23 * n_tot_dna(24)), "exponent cond fails at L=24")
for L in range(25, 61):
    ok(2 ** (L - 1) >= L + (L - 1) * n_tot_dna(L), f"exponent cond L={L}")

# ---------- [D] finite simple instance h=5, L=3 ----------
SIGMA = (0, 1, 2, 3)


def cyc_windows(w, k):
    h = len(w)
    return [tuple(w[(t + i) % h] for i in range(k)) for t in range(h)]


for shift in (1, 2):
    cnt = 0
    for w in product(SIGMA, repeat=5):
        wins = cyc_windows(w, 2)
        if wins[0] == wins[shift]:
            cnt += 1
    ok(cnt == 64, f"words with W0=W{shift} count 64 (=4^(5-2))")
example = (0, 0, 1, 2, 3)
wins2 = cyc_windows(example, 2)
ok(len(set(wins2)) == 5, "example has 5 distinct cyclic 2-windows")
spec = tuple(sorted(cyc_windows(example, 3)))
fibre = set()
for w in product(SIGMA, repeat=5):
    if tuple(sorted(cyc_windows(w, 3))) == spec:
        fibre.add(w)
rots = {tuple(example[i:] + example[:i]) for i in range(5)}
ok(fibre == rots, "example D_3 fibre is its rotation set")
ok(len(rots) == 5, "example primitive (5 rotations)")

# ---------- [E] batch-2 threshold algebra ----------
ok(65 ** 7 > 1024 * 24 ** 7, "ln2<7/10 integer form (65/24)^7>2^10")
for ti in range(3, 501):
    # 3(ti+6) >= (ti+2) ln2 suffices via ln2<=7/10: 30(ti+6)>=7(ti+2)
    ok(30 * (ti + 6) >= 7 * (ti + 2), f"tau2 exponent form ti={ti}")
    # 1-2^(-ti-1) > 2^(-ti)  <=>  2^(ti+1)-1 > 2
    ok(2 ** (ti + 1) - 1 > 2, f"acceptance lower bound > soundness ti={ti}")
for ti in (3, 4, 10, 100):
    for n2 in (1000000, 7 * 10 ** 12):
        tau2sq = Fraction(10 * (ti + 6), n2)
        ok(Fraction(3, 10) * n2 * tau2sq == 3 * (ti + 6),
           f"Bernstein exponent identity ti={ti}")

# ---------- [F] oracle-query counting bounds ----------
def P_ell(ell):
    return 5 * ell * ell + 17 * ell + 13


ok(P_ell(12) == 937 and P_ell(12) <= 2 ** 12, "P(12)=937<=4096")
for ell in range(12, 201):
    ok(P_ell(ell) <= 2 ** ell, f"P({ell})<=2^ell")
    ok(2 * P_ell(ell) - P_ell(ell + 1) == 5 * ell * ell + 7 * ell - 9,
       f"2P-Pnext identity ell={ell}")
    ok(2 * P_ell(ell) - P_ell(ell + 1) > 0, f"2P>Pnext ell={ell}")
    ok(8 * ell + 11 <= 2 ** ell, f"OBS cond(i) ell-form ell={ell}")

grid = list(range(4096, 20001, 997)) + [4096, 8192, 16384, 100000]
for L in grid:
    ell = L.bit_length() - 1
    ok(2 ** ell <= L < 2 ** (ell + 1), f"ell=floor log2 L at L={L}")
    m = L * L
    ok(n_coord_bin(L) <= 64 * L ** 3, f"N_coord<=64L^3 at L={L}")
    ok(n_coord_bin(L) * (m + 1) <= 2 ** (5 * ell + 12),
       f"N_c(m+1)<=2^(5ell+12) at L={L}")
    Qp = L * ell + 16
    ok((5 * ell + 12) * Qp + 4 * ell + 6 < L * L,
       f"query exponent inequality at L={L}")
    ok(L * ell + 17 <= 2 ** (2 * ell + 3), f"Q'+1 bound at L={L}")
    ok(L ** 8 <= 2 ** (L - 3), f"OBS condition (i) at L={L}")
    ok(Qp <= L * (ell + 1), f"Q'<=L(ell+1) at L={L}")

# ---------- [G] dispatch ceiling instances ----------
def fourth_root_floor(x):
    lo, hi = 0, 1
    while hi ** 4 <= x:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 4 <= x:
            lo = mid
        else:
            hi = mid
    return lo


G = 10 ** 9
for (L, ti, B, n) in [(32, 3, 100, 10 ** 18), (32, 3, 32, 10 ** 15),
                     (100, 5, 200, 10 ** 20)]:
    U = fourth_root_floor(n * L // (G * ti))
    U = min(U, n + L + 1)
    cond = (G * B ** 4 * ti <= n * L) and (B <= n + L + 1)
    ok(not cond or U >= B, f"U>=B instance L={L} B={B}")
    ok(cond, f"dispatch condition holds instance L={L} B={B}")

print(f"OK ({CHECKS} exact checks)")
