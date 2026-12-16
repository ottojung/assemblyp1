#!/usr/bin/env python3
"""Independent audit verifier for lemmaw-select-506.md (#506 milestone 2,
leaf O7). Written from scratch for the audit; it shares no code with
verify_506_lemmaw_select.py.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision. Blocks:

[A] Prime-length window collisions: exhaustive rank counts
    Pr[W_i = W_j] = q^-(L-1) for prime h (binary and DNA), and a composite
    h instance showing the primality hypothesis is not vacuous.
[B] Lemma Simple: on words with distinct cyclic (L-1)-windows the own-length
    L-spectrum fibre is exactly the rotation set (exhaustive small h).
[C] Order-<=4 coordinate counts, the termwise polynomial bound and the
    threshold induction (exact finite range plus the exact expansion).
[D] Prime existence in (2^(L-2), 2^(L-1)) and the union-bound inequality;
    the exponent-inequality threshold instance L=32, failure at L=24 and
    the finite range 25..60.
[E] Batch-2 threshold algebra: ln 2 < 7/10, the Bernstein exponent form,
    the union bound over q coordinates and the acceptance/soundness
    comparison.
[F] Oracle coordinate-query counting: N_c by direct enumeration, the
    product inequalities, the exponent chain, and the full integer
    comparison (Q'+1)(2m)[N_c(m+1)]^Q' < 2^m at L=4096.
[G] Dispatch ceiling: exhaustive small analogue of the max, and exact
    fourth-root instances.
[H] L4D finite instances at L <= 4: both-in-class DNA classes have
    distinct normalised D_L profiles, and the order-<=4 profile determines
    the D_L profile for L <= 4.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb

CHECKS = 0


def ck(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)


# ---------------------------------------------------------------- helpers
def cyc_windows(w, k):
    n = len(w)
    return [tuple(w[(t + i) % n] for i in range(k)) for t in range(n)]


def rot_min(w):
    n = len(w)
    return min(tuple(w[i:] + w[:i]) for i in range(n))


def counts(w, k):
    d = {}
    for t in cyc_windows(w, k):
        d[t] = d.get(t, 0) + 1
    return d


def shapes(L, max_order=4):
    out = []
    for s in range(1, max_order + 1):
        for tail in combinations(range(1, L), s - 1):
            out.append((0,) + tail)
    return out


def is_prime_mr(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (bases below)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def first_prime_above(n):
    c = n + 1
    if c % 2 == 0:
        c += 1
    while not is_prime_mr(c):
        c += 2
    return c


# ------------------------------------------------- [A] prime-window rank
def equal_window_count(h, L, i, j, q):
    k = L - 1
    total = 0
    for w in product(range(q), repeat=h):
        if all(w[(i + t) % h] == w[(j + t) % h] for t in range(k)):
            total += 1
    return total


# binary, prime h: exact q^-(L-1) fraction for every pair
for (h, L) in [(5, 2), (5, 3), (5, 4), (7, 3), (7, 4), (7, 5), (7, 6),
               (11, 3), (11, 6)]:
    ck(is_prime_mr(h) and h > L - 1, f"[A] prime h>{L-1} at h={h},L={L}")
    for i in range(h):
        for j in range(i + 1, h):
            ck(equal_window_count(h, L, i, j, 2) == 2 ** (h - (L - 1)),
               f"[A] binary rank h={h} L={L} pair=({i},{j})")
# DNA, h=5: the alphabet used by the note
for L in (2, 3, 4):
    for i in range(5):
        for j in range(i + 1, 5):
            ck(equal_window_count(5, L, i, j, 4) == 4 ** (5 - (L - 1)),
               f"[A] DNA rank h=5 L={L} pair=({i},{j})")
# composite h, L close to h: the clean h-(L-1) rank claim can fail, so the
# primality hypothesis in the note is doing real work.
ck(equal_window_count(6, 6, 0, 3, 2) == 2 ** (6 - 3),
   "[A] composite h=6,L=6,d=3 has rank 3, not L-1=5 (primality not vacuous)")
ck(equal_window_count(6, 6, 0, 3, 2) != 2 ** (6 - (6 - 1)),
   "[A] composite counterexample differs from q^(h-(L-1))")


# ------------------------------------------------- [B] Lemma Simple fibre
def fibre_words(w, L, alphabet, max_len):
    spec = tuple(sorted(cyc_windows(w, L)))
    n = len(w)
    fib = []
    for x in product(range(alphabet), repeat=n):
        if tuple(sorted(cyc_windows(x, L))) == spec:
            fib.append(x)
    return set(fib)


for (h, L) in [(4, 2), (5, 3), (6, 3), (7, 3), (7, 4)]:
    # find a DNA word with pairwise distinct cyclic (L-1)-windows
    witness = None
    for w in product(range(4), repeat=h):
        wins = cyc_windows(w, L - 1)
        if len(set(wins)) == h:
            witness = w
            break
    ck(witness is not None, f"[B] simple witness exists h={h} L={L}")
    if witness is None:
        continue
    fib = fibre_words(witness, L, 4, h)
    rots = {tuple(witness[i:] + witness[:i]) for i in range(h)}
    ck(fib == rots, f"[B] D_{L} fibre is the rotation set h={h} L={L}")
    ck(len(rots) == h, f"[B] witness primitive h={h} L={L}")


# ------------------------------- [C] coordinate counts and threshold bound
def n_shapes(L):
    return sum(comb(L - 1, s - 1) for s in range(1, 5))


def n_tot_dna(L):
    return sum(comb(L - 1, s - 1) * 4 ** s for s in range(1, 5))


def n_coord_bin(L):
    return sum(comb(L - 1, s - 1) * 2 ** s for s in range(1, 5))


ck(n_shapes(32) == 4992, "[C] N_sh(32)")
ck(n_tot_dna(32) == 1180980, "[C] N_tot(32)")
ck(n_coord_bin(32) == 75766, "[C] N_coord_bin(32)")
# direct shape/pattern enumeration agrees with the closed sums at small L
for L in (2, 3, 4, 5):
    ck(len(shapes(L)) == n_shapes(L), f"[C] shape enumeration L={L}")
    ck(sum(4 ** len(J) for J in shapes(L)) == n_tot_dna(L),
       f"[C] DNA coordinate enumeration L={L}")
    ck(sum(2 ** len(J) for J in shapes(L)) == n_coord_bin(L),
       f"[C] binary coordinate enumeration L={L}")
# termwise bound: N_tot <= (128/3)L^3 + L^3 + L^3 <= 45 L^3 for L >= 32
ck(Fraction(128, 3) + 2 <= 45, "[C] 128/3+2 <= 45")
for L in range(32, 401):
    t4 = 256 * comb(L - 1, 3)
    t3 = 64 * comb(L - 1, 2)
    t12 = 16 * (L - 1) + 4
    ck(Fraction(t4, L ** 3) <= Fraction(128, 3), f"[C] s=4 term L={L}")
    ck(t3 <= L ** 3, f"[C] s=3 term L={L}")
    ck(t12 <= L ** 3, f"[C] s<=2 term L={L}")
    ck(t4 + t3 + t12 == n_tot_dna(L), f"[C] term decomposition L={L}")
    ck(n_tot_dna(L) <= 45 * L ** 3, f"[C] N_tot<=45L^3 L={L}")
    ck(n_coord_bin(L) <= 64 * L ** 3, f"[C] N_coord<=64L^3 L={L}")
    ck(n_shapes(L) <= 4 * L ** 3, f"[C] N_sh<=4L^3 L={L}")
# induction 2^(L-1) > 45 L^4
ck(2 ** 31 > 45 * 32 ** 4, "[C] induction base L=32")
for L in range(32, 401):
    ck(2 ** (L - 1) > 45 * L ** 4, f"[C] induction statement L={L}")
# expansion 2L^4-(L+1)^4 = t^4+20t^3+138t^2+356t+191 at t=L-6
for L in range(6, 200):
    t = L - 6
    ck(2 * L ** 4 - (L + 1) ** 4
       == t ** 4 + 20 * t ** 3 + 138 * t ** 2 + 356 * t + 191,
       f"[C] expansion L={L}")
    ck(2 * L ** 4 > (L + 1) ** 4, f"[C] doubling step L={L}")


# ------------------------------------ [D] primes, union bound, threshold
for L in range(6, 81):
    h = first_prime_above(2 ** (L - 2))
    ck(is_prime_mr(h), f"[D] h prime L={L}")
    ck(2 ** (L - 2) < h < 2 ** (L - 1), f"[D] Bertrand interval L={L}")
    ck(h > L - 1, f"[D] h>L-1 L={L}")
    ck(2 * (h * (h - 1) // 2) < 4 ** (L - 1), f"[D] union bound L={L}")
ck(2 ** 31 + 2 > 32 + 31 * n_tot_dna(32), "[D] exponent at L=32")
ck(not (2 ** 23 >= 24 + 23 * n_tot_dna(24)), "[D] exponent fails L=24")
for L in range(25, 61):
    ck(2 ** (L - 1) >= L + (L - 1) * n_tot_dna(L), f"[D] exponent L={L}")


# ------------------------------------------- [E] batch-2 threshold algebra
ck(65 ** 7 > 2 ** 10 * 24 ** 7, "[E] ln 2 < 7/10 (65/24)^7 > 2^10")
for ti in range(3, 1001):
    # 3(ti+6) >= (ti+2) ln 2 follows from 30(ti+6) >= 7(ti+2)
    ck(30 * (ti + 6) >= 7 * (ti + 2), f"[E] Bernstein exponent ti={ti}")
    # 3(ti+6) >= (ti+1) ln 2 (completeness form)
    ck(30 * (ti + 6) >= 7 * (ti + 1), f"[E] completeness exponent ti={ti}")
    # union bound over q coordinates: q*(2^-(ti+1)/q) = 2^-(ti+1)
    for q in (1, 2, 3, 7, 100):
        ck(q * (Fraction(1, 2 ** (ti + 1)) / q) == Fraction(1, 2 ** (ti + 1)),
           f"[E] union bound ti={ti} q={q}")
    ck(1 - Fraction(1, 2 ** (ti + 1)) > Fraction(1, 2 ** ti),
       f"[E] acceptance > soundness ti={ti}")
    # Bernstein exponent identity at tau_2^2 = 10(ti+6)/n2
    for n2 in (10 ** 6, 7 * 10 ** 12):
        tau2sq = Fraction(10 * (ti + 6), n2)
        ck(Fraction(3, 10) * n2 * tau2sq == 3 * (ti + 6),
           f"[E] exponent identity ti={ti} n2={n2}")


# --------------------------------- [F] oracle coordinate-query counting
def P_ell(ell):
    return 5 * ell * ell + 17 * ell + 13


ck(P_ell(12) == 937, "[F] P(12)=937")
for ell in range(12, 301):
    ck(P_ell(ell) <= 2 ** ell, f"[F] P(ell)<=2^ell ell={ell}")
    ck(2 * P_ell(ell) - P_ell(ell + 1) == 5 * ell * ell + 7 * ell - 9,
       f"[F] 2P-Pnext identity ell={ell}")
    ck(2 * P_ell(ell) - P_ell(ell + 1) > 0, f"[F] 2P>Pnext ell={ell}")
    ck(8 * ell + 11 <= 2 ** ell, f"[F] OBS condition (i) ell={ell}")

grid = list(range(4096, 30001, 991)) + [4096, 8192, 16384, 30000]
for L in grid:
    ell = L.bit_length() - 1
    ck(2 ** ell <= L < 2 ** (ell + 1), f"[F] floor log2 L={L}")
    m = L * L
    nc = n_coord_bin(L)
    ck(nc <= 64 * L ** 3, f"[F] N_c<=64L^3 L={L}")
    ck(nc * (m + 1) <= 2 ** (5 * ell + 12), f"[F] N_c(m+1) bound L={L}")
    ck(2 * m < 2 ** (2 * ell + 3), f"[F] 2m bound L={L}")
    Qp = L * ell + 16
    ck(Qp + 1 <= 2 ** (2 * ell + 3), f"[F] Q'+1 bound L={L}")
    ck(Qp <= L * (ell + 1), f"[F] Q'<=L(ell+1) L={L}")
    ck(4 * ell + 6 < L, f"[F] 4ell+6<L L={L}")
    ck((5 * ell + 12) * Qp + 4 * ell + 6 < L * P_ell(ell),
       f"[F] exponent chain L={L}")
    ck(L * P_ell(ell) <= L * 2 ** ell, f"[F] L P <= L 2^ell L={L}")
    ck(L * 2 ** ell <= m, f"[F] L 2^ell <= m L={L}")
    ck(L ** 8 <= 2 ** (L - 3), f"[F] OBS condition (i) L={L}")
# full integer comparison at the theorem's threshold, no floating point
L = 4096
ell = L.bit_length() - 1
m = L * L
nc = n_coord_bin(L)
Qp = L * ell + 16
lhs = (Qp + 1) * (2 * m) * (nc * (m + 1)) ** Qp
ck(lhs < 2 ** m, "[F] full product inequality at L=4096")
ck(lhs.bit_length() <= m, "[F] full product bit length at L=4096")


# --------------------------------------------- [G] dispatch ceiling U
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


# exhaustive small analogue: U is the maximum feasible u0 in [0, n+L+1]
for G in (7, 13):
    for L in range(2, 8):
        for ti in range(1, 4):
            for n in range(1, 30):
                cap = n + L + 1
                feas = [u for u in range(cap + 1) if G * u ** 4 * ti <= n * L]
                U = max(feas) if feas else 0
                for B in range(1, cap + 1):
                    if G * B ** 4 * ti <= n * L:
                        ck(U >= B, f"[G] max property G={G} L={L} ti={ti} n={n} B={B}")
G = 10 ** 9
for (L, ti, B, n) in [(32, 3, 100, 10 ** 18), (32, 3, 32, 10 ** 15),
                     (100, 5, 200, 10 ** 20), (4096, 12, 10 ** 6, 10 ** 33)]:
    x = n * L // (G * ti)
    U = min(fourth_root_floor(x), n + L + 1)
    ck(fourth_root_floor(x) ** 4 <= x < (fourth_root_floor(x) + 1) ** 4,
       f"[G] fourth root exact L={L}")
    cond = (G * B ** 4 * ti <= n * L) and (B <= n + L + 1)
    ck(cond, f"[G] condition holds L={L} B={B}")
    ck(U >= B, f"[G] U>=B L={L} B={B}")


# ------------------------------- [H] L4D finite instances at L <= 4
for h in range(2, 7):
    words = list(product(range(4), repeat=h))
    for L in range(2, min(4, h) + 1):
        fm = {}
        for w in words:
            fm.setdefault(tuple(sorted(cyc_windows(w, L))), []).append(w)
        inclass = []
        for w in words:
            fib = fm[tuple(sorted(cyc_windows(w, L)))]
            rots = {tuple(w[i:] + w[:i]) for i in range(h)}
            if set(fib) == rots:
                inclass.append(w)
        seen = {}
        for w in inclass:
            c = rot_min(w)
            cc = counts(w, L)
            prof = tuple(sorted((p, Fraction(k, h)) for p, k in cc.items()))
            if c in seen:
                ck(seen[c] == prof, f"[H] class profile well defined h={h} L={L}")
            else:
                seen[c] = prof
        ck(len(set(seen.values())) == len(seen),
           f"[H] L4D injective on both-in-class pairs h={h} L={L}")
        # for L <= 4 the contiguous full shape is an order-<=4 shape, so an
        # equal order-<=4 profile forces an equal D_L profile
        ck((0,) + tuple(range(1, L)) in shapes(L), f"[H] full shape in family L={L}")


print(f"OK ({CHECKS} exact checks)")
