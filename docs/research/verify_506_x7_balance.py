#!/usr/bin/env python3
"""Exact verifier for docs/research/x7-balance-506.md (#506 milestone 2, leaf O1).

Standard library only; integers and Fractions only; no floating point in any
decision.  Letters are small integers; byte words use values 0/1 (or 0/1/2
in block [F]).

Blocks:
[A] Case (b) constants: improved variance bound Var <= r^2 alpha^{2r}/q + 1/4,
    the majority bound at per-group failure 1/15, the guard m N^2 >= 60 Var U^4,
    the pure threshold 560 Var L/C' and its exact cutoffs (general patterns,
    letters, pairs with t <= L/2), and unchanged scheduling (Qmax = 1021).
[B] Divisibility strengthening of Theorem 5.1 of x7-multi-506.md: whenever
    pair balance holds, p' = p/gcd(p,w) divides every entry of M_t(C),
    t < L, and the support of each M_t(C) has at most g = gcd(p,w) entries.
    (Checked on every pair-balanced word of block [E].)
[C] Obstruction to the subgroup-invariance route: a binary word of length 14
    all of whose lag pair counts are even (so the prime q = 2 divides p' =
    p/gcd hypotheses in the form of Theorem 5.1's divisibility) but which is
    not invariant under the shift by p/q = 7; exhaustive count of such subsets.
[D] Template class at L = 400: the explicit word S = C W with C = X rot_1(X),
    X = A^400 T, W = rot_1(X) (p = 802, w = 401) is pair-balanced at every
    lag t < 400, and (A^400 T)^3 is a second, imprimitive, word with the same
    length-400 spectrum, so S does not have singleton fibre.
[E] Extended census: the small-L census of x7-multi-506.md Sec. 5.3 rerun
    (697690 primitive ring words, 216 pair-balanced, all at L = 3), with the
    singleton-fibre check (capped Euler-circuit count) and the template
    classification added: no pair-balanced word found has singleton fibre;
    156 are template words (both C and S), 60 are not.
[F] Case (c) ingredients: the growth constant rho = V^3 (19/20)^2 > 1, the
    base-case bound at L = 400, and the ring family at L = 400, p = 201
    (999 distinct clean windows, counts >= 2 heavy, not (D), D > n0, and the
    exact-observation bound n0 p_w > 100 * 999).

Finite checks are evidence for the listed instances and constants only; the
all-parameter statements are proved in the note.
"""

import math
from collections import Counter
from fractions import Fraction
from itertools import product

FAILURES = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        print(f"[FAIL] {msg}")
        FAILURES.append(msg)


def ceil_div(a, b):
    return -(-a // b)


def popcnt(x):
    return x.bit_count() if hasattr(x, "bit_count") else bin(x).count("1")


def is_primitive(b):
    n = len(b)
    for d in range(1, n):
        if n % d == 0 and b[:d] * (n // d) == b:
            return False
    return True


def ceil_fourth_root(n):
    lo, hi = 0, 1
    while hi ** 4 < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_K(L):
    """least K with K^2 * 3136^L >= L^2 * 3307^L."""
    num = L * L * (3307 ** L)
    den = 3136 ** L
    lo, hi = 0, 1
    while hi * hi * den < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * den >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


# --------------------------------------------------------------------------
# [A] case (b) constants
# --------------------------------------------------------------------------
print("== [A] case (b) constants ==")

C_prime = ceil_div(56 * (2 ** 14) * (2 ** 14) + 7, 12)
check(C_prime == 1252698796, "[A] C' = 1252698796")
alpha2 = Fraction(59 * 59, 56 * 56)
alpha4 = alpha2 * alpha2

# improved variance bound: Var(Z_P) <= r^2 alpha^{2r}/q + 1/4 (see note Sec. 4)
Vmax = 4 * alpha4 + Fraction(1, 4)
check(Vmax == Fraction(12732017, 2458624), "[A] Var supremum 4 alpha^4 + 1/4 = 12732017/2458624")
ok = all(Fraction(1) * alpha2 / q + Fraction(1, 4) <= Vmax for q in range(1, 3001))
ok &= all(Fraction(4) * alpha4 / q + Fraction(1, 4) <= Vmax for q in range(1, 3001))
check(ok, "[A] Var_P <= 4 alpha^4 + 1/4 for r <= 2, q >= 1")

# majority at per-group failure q = 1/15: (4q(1-q))^{g/2} <= 2^{-g}
check(Fraction(4) * Fraction(1, 15) * Fraction(14, 15) == Fraction(56, 225)
      and Fraction(56, 225) < Fraction(1, 4),
      "[A] 4*(1/15)*(14/15) = 56/225 < 1/4, so majority of u+4 groups <= 2^{-(u+4)}")

# guard algebra: per-group Chebyshev 4 Var U^4/(m N^2) <= 1/15 iff m N^2 >= 60 Var U^4
ok = True
for m in (1, 7, 64, 10 ** 6):
    for Var in (Fraction(1, 4), Fraction(6), Fraction(119, 20)):
        for N in (1, 3, 123456):
            bound = Fraction(4) * Var / (m * N * N) <= Fraction(1, 15)
            ok &= (bound == (m * N * N >= 60 * Var))
check(ok, "[A] guard algebra: Chebyshev <= 1/15 iff m N^2 >= 60 Var U^4 (U factored out)")

# pure threshold: from m >= 3 C_eff U^4/(28L), sufficient N^2 >= 560 Var L/C'
# (60*28/3 = 560, so the coefficient is 560/C_eff, and C_eff >= C' gives 560/C')
K0 = 560 * Vmax
check(K0 == Fraction(63660085, 21952), "[A] general threshold coefficient 560*Vmax = 63660085/21952")


def max_L_below(bound):
    """largest integer L with L < bound (bound a Fraction)."""
    f = bound.numerator // bound.denominator
    return f - 1 if bound.denominator == 1 else f


maxL = max_L_below(Fraction(C_prime, 1) / K0)
check(maxL == 431969 and K0 * maxL < C_prime and C_prime < K0 * (maxL + 1),
      "[A] general-pattern cutoff: threshold < 1 exactly for L <= 431969")

# letters: Var = alpha^2/L + 1/4, threshold 560 (alpha^2 + L/4)/C' < 1
bound_letter = Fraction(C_prime, 140) - 4 * alpha2
maxLl = max_L_below(bound_letter)
check(maxLl == 8947844
      and Fraction(560) * (alpha2 + Fraction(maxLl, 4)) < C_prime
      and C_prime < Fraction(560) * (alpha2 + Fraction(maxLl + 1, 4)),
      "[A] letter cutoff: letter threshold < 1 exactly for L <= 8947844")

# pairs with t <= L/2 (q >= L/2): Var <= 8 alpha^4/L + 1/4
bound_pair = Fraction(C_prime, 140) - 32 * alpha4
maxLp = max_L_below(bound_pair)
check(maxLp == 8947809
      and Fraction(560) * (8 * alpha4 + Fraction(maxLp, 4)) < C_prime
      and C_prime < Fraction(560) * (8 * alpha4 + Fraction(maxLp + 1, 4)),
      "[A] pair (t <= L/2) cutoff: threshold < 1 exactly for L <= 8947809")

check(14336 * 87381 < C_prime < 14336 * 87382,
      "[A] old cutoff for comparison: 14336 L/C' < 1 exactly for L <= 87381")


def KQ(Q):
    return 8 * Q * Q * 16 ** Q + 2


def CQ(Q):
    return ceil_div(56 * (2 ** 14) * KQ(Q) + 7, 12)


check(125 * 105000 * C_prime < 2 ** 4148, "[A] scheduling unchanged at Q=2: 125 c_eff < 2^4148")
check(125 * 105000 * CQ(1021) <= 2 ** 4148 < 125 * 105000 * CQ(1022),
      "[A] exact scheduling boundary Qmax = 1021")


# --------------------------------------------------------------------------
# [C] subgroup-invariance obstruction at p = 14, q = 2 (done before census)
# --------------------------------------------------------------------------
print("== [C] subgroup route obstruction (p=14, q=2) ==")


def rot_mask(mask, t, n):
    full = (1 << n) - 1
    t %= n
    if t == 0:
        return mask
    return ((mask >> t) | ((mask << (n - t)) & full))


def pair_counts_mask(mask, t, n):
    full = (1 << n) - 1
    r = rot_mask(mask, t, n)
    c11 = popcnt(mask & r)
    c10 = popcnt(mask & ~r & full)
    c01 = popcnt(~mask & full & r)
    return [c00_of(c11, c10, c01, n), c01, c10, c11]


def c00_of(c11, c10, c01, n):
    return n - c11 - c10 - c01


A14 = {0, 1, 2, 3, 6, 7}   # mask 207
w14 = bytes(1 if i in A14 else 0 for i in range(14))
mask14 = sum(1 << i for i in A14)
check(mask14 == 207, "[C] counterexample set is {0,1,2,3,6,7} (mask 207)")
check(all(all(c % 2 == 0 for c in pair_counts_mask(mask14, t, 14)) for t in range(14)),
      "[C] all lag pair counts of the length-14 word are even")
check(any(w14[i] != w14[(i + 7) % 14] for i in range(14)),
      "[C] word is not invariant under shift by 7 (= p/q)")
check(is_primitive(w14), "[C] word is primitive of period 14")

div_count = 0
inv_count = 0
for mask in range(1 << 14):
    if rot_mask(mask, 7, 14) == mask:
        inv_count += 1
    if all(all(c % 2 == 0 for c in pair_counts_mask(mask, t, 14)) for t in range(14)):
        div_count += 1
check(div_count == 352 and inv_count == 128,
      f"[C] exhaustive: {div_count} subsets of Z_14 have all-even lag counts, "
      f"only {inv_count} are invariant under +7")


# --------------------------------------------------------------------------
# [D] template example at L = 400
# --------------------------------------------------------------------------
print("== [D] template example at L=400 ==")
L400 = 400
X = bytes([0] * 400 + [1])            # A^400 T (T written as 1)
rot1 = X[1:] + X[:1]
C400 = X + rot1
W400 = rot1
S400 = C400 + W400
Sp400 = X * 3                          # (A^400 T)^3
p400, w400, h400 = len(C400), len(W400), len(S400)
check((p400, w400, h400, math.gcd(p400, w400)) == (802, 401, 1203, 401),
      "[D] p = 802, w = 401, h = 1203, gcd(p,w) = 401 (p' = 2)")
check(is_primitive(S400), "[D] S is primitive")


def pair_counts_bytes(wd, t):
    n = len(wd)
    c = [0, 0, 0, 0]
    for x in range(n):
        c[wd[x] * 2 + wd[(x + t) % n]] += 1
    return c


ok = True
for t in range(400):
    CS = pair_counts_bytes(S400, t)
    CC = pair_counts_bytes(C400, t)
    if any(CS[i] * p400 != CC[i] * h400 for i in range(4)):
        ok = False
        break
check(ok, "[D] S is pair-balanced against C at every lag t < 400")


def circ_gaps(wd, marker):
    pos = [i for i, ch in enumerate(wd) if ch == marker]
    n = len(wd)
    return [((pos[(i + 1) % len(pos)] - pos[i]) % n) or n for i in range(len(pos))]


check(min(circ_gaps(S400, 1)) >= 400 and min(circ_gaps(C400, 1)) >= 400,
      "[D] template: marker gaps >= L in both S and C")


def window_counter(wd, L):
    n = len(wd)
    ext = wd + wd[:L - 1] if n >= L - 1 else wd * 2
    ext = (wd * 2)[:n + L - 1]
    return Counter(ext[i:i + L] for i in range(n))


check(window_counter(S400, 400) == window_counter(Sp400, 400),
      "[D] (A^400 T)^3 has the same length-400 spectrum as S")
check(all(Sp400[i] == Sp400[(i + 401) % h400] for i in range(h400))
      and any(S400[i] != S400[(i + 401) % h400] for i in range(h400)),
      "[D] S' is 401-periodic and S is not, so they are distinct fibre elements")


# --------------------------------------------------------------------------
# [E] census with singleton-fibre and template checks (also supplies [B])
# --------------------------------------------------------------------------
print("== [E] census (with [B] divisibility checks) ==")


def mask_of(b):
    m = 0
    for i, ch in enumerate(b):
        if ch:
            m |= 1 << i
    return m


def fibre_routes_capped(Sb, L):
    """Number of Euler circuits starting at the first (L-1)-mer, capped at
    outdeg+1.  Equals outdeg iff the fibre is a singleton (S primitive)."""
    h = len(Sb)
    edges = Counter()
    ext = (Sb * 2)[:h + L - 1]
    for i in range(h):
        edges[ext[i:i + L]] += 1
    adj = {}
    for wd, c in edges.items():
        adj.setdefault(wd[:-1], Counter())[wd] += c
    v0 = Sb[:L - 1]
    outdeg = sum(adj.get(v0, {}).values())
    cnt = dict(edges)
    routes = [0]

    def dfs(v, rem):
        if routes[0] > outdeg:
            return
        if rem == 0:
            if v == v0:
                routes[0] += 1
            return
        for wd in adj.get(v, {}):
            if cnt[wd] > 0:
                cnt[wd] -= 1
                dfs(wd[1:], rem - 1)
                cnt[wd] += 1
                if routes[0] > outdeg:
                    return

    dfs(v0, h)
    return routes[0], outdeg


def is_template_pair(Cb, Sb, L):
    for marker in (0, 1):
        if circ_gaps(Sb, marker) and circ_gaps(Cb, marker) \
                and min(circ_gaps(Sb, marker)) >= L and min(circ_gaps(Cb, marker)) >= L:
            return True
    return False


found = []
checked = 0
for L in range(3, 7):
    for p in range(L, 11):
        for Ct in product(range(2), repeat=p):
            Cb = bytes(Ct)
            if not is_primitive(Cb):
                continue
            maskC = mask_of(Cb)
            CC = [pair_counts_mask(maskC, t, p) for t in range(L)]
            for wl in range(1, 5):
                g = math.gcd(p, wl)
                for Wt in product(range(2), repeat=wl):
                    Wb = bytes(Wt)
                    maskW = mask_of(Wb)
                    for m in range(1, 4):
                        Sb = Cb * m + Wb
                        if not is_primitive(Sb):
                            continue
                        checked += 1
                        h = len(Sb)
                        maskS = 0
                        for j in range(m):
                            maskS |= maskC << (j * p)
                        maskS |= maskW << (m * p)
                        ok = True
                        for t in range(L):
                            CS = pair_counts_mask(maskS, t, h)
                            if any(CS[i] * p != CC[t][i] * h for i in range(4)):
                                ok = False
                                break
                        if ok:
                            found.append((L, p, Cb, Wb, m, Sb, g))
    print(f"   L={L}: checked {checked}, found {len(found)}")

check(checked == 697690, f"[E] census covered {checked} primitive ring words")
check(len(found) == 216, "[E] exactly 216 pair-balanced words")
check(all(f[0] == 3 for f in found), "[E] all found words are at L = 3")
dist = Counter((f[1], len(f[3])) for f in found)
check(dist == Counter({(4, 4): 36, (8, 4): 180}),
      f"[E] (p,w) distribution {dict(dist)}")

# [B] divisibility + support on every found word
ok = True
for (L, p, Cb, Wb, m, Sb, g) in found:
    pp = p // g
    maskC = mask_of(Cb)
    for t in range(L):
        CCt = pair_counts_mask(maskC, t, p)
        if any(c % pp for c in CCt):
            ok = False
        if sum(1 for c in CCt if c > 0) > g:
            ok = False
check(ok, "[B] every pair-balanced census word has p' | M_t(C) entries and support <= g")

tmpl = sum(1 for (L, p, Cb, Wb, m, Sb, g) in found if is_template_pair(Cb, Sb, L))
check(tmpl == 156, f"[E] template classification: {tmpl} template, {216 - tmpl} non-template")

sing = 0
for (L, p, Cb, Wb, m, Sb, g) in found:
    routes, outdeg = fibre_routes_capped(Sb, L)
    if routes == outdeg:
        sing += 1
check(sing == 0, "[E] singleton-fibre check: 0 of the 216 pair-balanced words is singleton")


# --------------------------------------------------------------------------
# [F] case (c) ingredients
# --------------------------------------------------------------------------
print("== [F] case (c) ingredients ==")
V = Fraction(3307, 3136)
rho = V ** 3 * Fraction(19, 20) ** 2
check(rho > 1, "[F] rho = V^3 (19/20)^2 > 1")
check(3 * C_prime * 400 * rho ** 199 > 300,
      "[F] base case: 3 C' * 400 * rho^199 > 300 (induction start for np_w >= 300 L)")

L = 400
K = ceil_K(L)
check(K == 16356417, "[F] K(400) = 16356417")
p201, w399 = 201, 399
mK = ceil_div(K - w399, p201)
h201 = p201 * mK + w399
check(mK == 81374 and h201 == 16356573, "[F] m_K = 81374, h = 16356573 for the p=201 family")
K4 = max(64 * K, ceil_fourth_root((4 ** L) * K * L))
check(K <= h201 < K4, "[F] h in R3 band [K, K4)")
check(h201 ** 4 < L * 4 ** L, "[F] not (D): h^4 < L 4^L")
n0 = ceil_div(C_prime * h201 ** 4 * 3, L)
check(4 ** L > n0, "[F] D > n0 at n0 = ceil(C' h^4 3/L) (dense guard fails)")

# distinct clean windows: B windows (201) and junction windows (798), brute local
B201 = bytes([0] * 200 + [1])          # A^200 C  (letters: A=0, C=1, G=2)
W399 = bytes([2] * 399)
Bext = B201 * 3
Bwindows = {Bext[s:s + 400] for s in range(201)}
check(len(Bwindows) == 201, "[F] 201 distinct B windows")
Z = B201 * 2 + W399 + B201 * 2
junc = set()
for i in range(len(Z) - 399):
    wd = Z[i:i + 400]
    if 2 in wd:
        junc.add(wd)
check(len(junc) == 798, f"[F] {len(junc)} distinct junction windows")
check(not (junc & Bwindows), "[F] junction windows disjoint from B windows")
check(len(Bwindows) + len(junc) == 999, "[F] 999 distinct clean windows in total")

# heavy counts: each B window occurs m_K - occ[s] times, occ[s] <= 2
occ = Counter()
for x in range(201 * mK - 399, 201 * mK):
    occ[x % 201] += 1
check(max(occ.values()) <= 2 and mK - 2 >= 2,
      "[F] heavy counts >= m_K - 2 >= 2")

# exact observation: n0 * (1/h) * (19/20)^400 > 100 * 999 (light windows, count 1)
lhs = Fraction(C_prime * h201 ** 3 * 3, 400) * Fraction(19 ** 400, 20 ** 400)
check(lhs > 100 * 999, "[F] n0 * p_w > 100 * 999 for count-one windows at L=400")

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURE(S)")
    raise SystemExit(1)
print("all checks passed")
