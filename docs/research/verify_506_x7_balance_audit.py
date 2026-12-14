#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x7-balance-506.md
(#506 milestone 2, leaf O1 parts (iii)/(iv)).

Standard library only; integers and Fractions only; no floating point in any
decision (the float() calls are display only, and appear nowhere in a check).

This verifier is written from the definitions, not from the note's verifier:
the census is re-implemented with explicit counters (no bitmasks), the template
search enumerates all words (no formula from the note), the field checks of
[x7-balance-506.md] Sec. 2.4 use full lag matrices, and the case-(b)/(c)
constants are recomputed by bisection/inequality rather than by the note's
closed-form helpers.

Blocks
[A] Case (b): C', alpha, Var supremum, the threshold coefficient 560*Vmax, the
    three exact cutoffs (general / letter / pair t<=L/2) by exact bisection,
    the old 14336 cutoff, the majority algebra at q = 1/15 and the exact
    location of q* = (2-sqrt 3)/4, the guard algebra, the (P-sound) budget,
    the adjacent-mean identity, and the exact scheduling boundary Qmax = 1021.
[B] The length-14 obstruction: all lag pair counts even, not +7-invariant,
    primitive, and the exhaustive count 352 vs 128.
[C] The L = 400 template word of Sec. 2.4: p, w, h, gcd, primitivity of S and
    C, template gaps, marker densities, pair balance at all 400 lags, the
    direct Lambda, Theorem 2.1's conclusions, spectrum equality with
    (A^400 T)^3, its 401-periodicity and S's non-periodicity.
[D] The flower-graph case analysis of Theorem 2.5: for every template,
    pair-balanced S in several exhaustive ranges (binary/ternary/4-letter),
    h > p, S primitive, the two arrangements of the applicable case are
    constructed explicitly and checked to have S's spectrum and to be
    distinct rotation classes; and a capped Euler-circuit count confirms
    that no such S is singleton.  This is a break attempt, not a proof.
[E] The census (independent re-implementation): 697690 (C,W,m) tuples,
    exactly 216 pair-balanced, all L = 3, (p,w) = (4,4):36 + (8,4):180,
    gcd = 4, 156 template / 60 non-template, 0 singleton, and Theorem 2.1's
    divisibility/support conclusions on every one.
[F] Case (c): rho = V^3 (19/20)^2 > 1, the L = 400 base bound at the 300 and
    900 constants, K(400), m_K, h, R3, not-(D), the 999 distinct windows by
    brute enumeration, heavy counts, n0 < 4^L at the C' scale, the n1 = n/3
    factor (the note's union bound is over the training reads), and the
    Q-dependence of N_7 (at Q = 1021, N_7 > 4^L at L = 400, so the
    part-(iv) range at n >= N_7 is empty there).

The all-parameter statements of the note are proofs; this verifier checks their
finite instances and their arithmetic, and it checks the one analytical step of
Theorem 2.5's case analysis constructively.  It is evidence, not a proof, for
the exhaustive-search claims.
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


# --------------------------------------------------------------------------
# shared word utilities (independent implementations)
# --------------------------------------------------------------------------

def is_primitive(b):
    n = len(b)
    for d in range(1, n):
        if n % d == 0 and b[:d] * (n // d) == b:
            return False
    return True


def pair_counts(wd, t):
    n = len(wd)
    M = {}
    for x in range(n):
        key = (wd[x], wd[(x + t) % n])
        M[key] = M.get(key, 0) + 1
    return M


def pair_balanced(S, C, L):
    p, h = len(C), len(S)
    cS, cC = Counter(S), Counter(C)
    if any(cS.get(a, 0) * p != cC.get(a, 0) * h for a in set(cS) | set(cC)):
        return False
    for t in range(1, L):
        MS, MC = pair_counts(S, t), pair_counts(C, t)
        if any(MS.get(k, 0) * p != MC.get(k, 0) * h for k in set(MS) | set(MC)):
            return False
    return True


def rotations(wd):
    return [wd[i:] + wd[:i] for i in range(len(wd))]


def is_rotation(a, b):
    return len(a) == len(b) and a in rotations(b)


def spectrum(wd, L):
    n = len(wd)
    ext = (wd * 2)[:n + L - 1]
    return Counter(ext[i:i + L] for i in range(n))


def circ_gaps(wd, marker):
    pos = [i for i, c in enumerate(wd) if c == marker]
    n = len(wd)
    if not pos:
        return []
    return [((pos[(i + 1) % len(pos)] - pos[i]) % n) or n for i in range(len(pos))]


def is_A_template(wd, A, L):
    """all gaps between consecutive markers (letters != A) are >= L."""
    n = len(wd)
    marks = [i for i, c in enumerate(wd) if c != A]
    if not marks:
        return True, 0
    gaps = [((marks[(i + 1) % len(marks)] - marks[i]) % n) or n for i in range(len(marks))]
    return min(gaps) >= L, len(marks)


def fibre_routes_capped(wd, L):
    """Euler circuits from the first (L-1)-mer, capped at outdeg+1.
    Equals outdeg iff the fibre is a singleton (for wd primitive)."""
    h = len(wd)
    ext = (wd * 2)[:h + L - 1]
    edges = Counter(ext[i:i + L] for i in range(h))
    adj = {}
    for e, c in edges.items():
        adj.setdefault(e[:-1], Counter())[e] += c
    v0 = wd[:L - 1]
    outdeg = sum(adj.get(v0, {}).values())
    cnt = dict(edges)
    routes = [0]
    lim = outdeg + 1

    def dfs(v, rem):
        if routes[0] >= lim:
            return
        if rem == 0:
            if v == v0:
                routes[0] += 1
            return
        for e in adj.get(v, {}):
            if cnt[e] > 0:
                cnt[e] -= 1
                dfs(e[1:], rem - 1)
                cnt[e] += 1
                if routes[0] >= lim:
                    return

    dfs(v0, h)
    return routes[0], outdeg


# --------------------------------------------------------------------------
# [A] case (b) constants and algebra
# --------------------------------------------------------------------------
print("== [A] case (b) constants ==")

C_prime = ceil_div(56 * (2 ** 14) * (2 ** 14) + 7, 12)
check(C_prime == 1252698796, "[A] C' = ceil((56*2^14*2^14+7)/12) = 1252698796")

alpha = Fraction(59, 56)
alpha2, alpha4 = alpha ** 2, alpha ** 4
Vmax = 4 * alpha4 + Fraction(1, 4)
check(Vmax == Fraction(12732017, 2458624), "[A] 4 alpha^4 + 1/4 = 12732017/2458624")
check(Vmax < Fraction(518, 100), "[A] Vmax < 5.18")
# Var <= r^2 alpha^{2r}/q + 1/4 for r <= 2, all q >= 1
check(all(Fraction(r * r) * alpha ** (2 * r) / q + Fraction(1, 4) <= Vmax
          for r in (1, 2) for q in range(1, 5001)),
      "[A] r^2 alpha^(2r)/q + 1/4 <= Vmax for r <= 2, 1 <= q <= 5000")

K0 = 560 * Vmax
check(K0 == Fraction(63660085, 21952), "[A] 560*Vmax = 63660085/21952")


def exact_max_L(threshold):
    """largest L >= 0 with threshold(L) < C' (threshold increasing in L)."""
    hi = 1
    while threshold(hi) < C_prime:
        hi *= 2
    lo = 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if threshold(mid) < C_prime:
            lo = mid
        else:
            hi = mid - 1
    return lo


gen = exact_max_L(lambda L: K0 * L)
let = exact_max_L(lambda L: 560 * (alpha2 + Fraction(L, 4)))
pr2 = exact_max_L(lambda L: 560 * (8 * alpha4 + Fraction(L, 4)))
check(gen == 431969 and K0 * gen < C_prime < K0 * (gen + 1),
      "[A] general-pattern cutoff exactly L <= 431969")
check(let == 8947844 and 560 * (alpha2 + Fraction(let, 4)) < C_prime
      < 560 * (alpha2 + Fraction(let + 1, 4)),
      "[A] letter cutoff exactly L <= 8947844")
check(pr2 == 8947809 and 560 * (8 * alpha4 + Fraction(pr2, 4)) < C_prime
      < 560 * (8 * alpha4 + Fraction(pr2 + 1, 4)),
      "[A] pair (t <= L/2) cutoff exactly L <= 8947809")
check(exact_max_L(lambda L: 14336 * L) == 87381, "[A] old cutoff exactly L <= 87381")

# majority algebra
check(Fraction(4) * Fraction(1, 15) * Fraction(14, 15) == Fraction(56, 225)
      and Fraction(56, 225) < Fraction(1, 4),
      "[A] 4*(1/15)*(14/15) = 56/225 < 1/4")
# q* = (2-sqrt3)/4 is the smaller root of 16q^2 - 16q + 1 = 0; 1/15 < q*
check(16 * Fraction(1, 15) ** 2 - 16 * Fraction(1, 15) + 1 == Fraction(1, 225) > 0
      and Fraction(1, 15) < Fraction(1, 2),
      "[A] 1/15 < q* = (2-sqrt3)/4 (poly positive below the smaller root)")
check(4 * Fraction(66, 1000) * Fraction(934, 1000) < Fraction(1, 4)
      < 4 * Fraction(67, 1000) * Fraction(933, 1000),
      "[A] q* lies in (66/1000, 67/1000)")

# guard algebra: 4 Var U^4/(m N^2) <= 1/15  <=>  m N^2 >= 60 Var U^4
check(all((Fraction(4) * Var * U ** 4 / (m * N * N) <= Fraction(1, 15))
          == (m * N * N >= 60 * Var * U ** 4)
          for Var in (Fraction(1, 4), Fraction(6), Vmax)
          for U in (1, 7, 10 ** 5) for m in (1, 9, 10 ** 6) for N in (1, 11, 10 ** 4)),
      "[A] guard algebra m N^2 >= 60 Var U^4")
check(Fraction(112) == 3 * 560 * Fraction(1, 15) and 60 * 28 == 3 * 560,
      "[A] 112/(3*560) = 1/15 and 60*28/3 = 560")
check(Fraction(1, 2 ** 7) + Fraction(1, 2 ** 4) < 1, "[A] (P-sound) budget 2^-u-7 + 2^-u-4 < 2^-u")

# adjacent-mean identity: (d+ke)/(H+kp) - (d+(k+1)e)/(H+(k+1)p) = (pd - eH)/((H+kp)(H+(k+1)p))
ok = True
for H in (5, 17, 100):
    for p in (1, 3, 7):
        for d in (0, 4, 31):
            for e in (0, 2, 9):
                for k in (0, 1, 5):
                    lhs = Fraction(d + k * e, H + k * p) - Fraction(d + (k + 1) * e, H + (k + 1) * p)
                    rhs = Fraction(p * d - e * H, (H + k * p) * (H + (k + 1) * p))
                    ok &= lhs == rhs
check(ok, "[A] adjacent-mean identity N_P/(H(H+p)) exactly")


def KQ(Q):
    return 8 * Q * Q * 16 ** Q + 2


def CQ(Q):
    return ceil_div(56 * (2 ** 14) * KQ(Q) + 7, 12)


check(CQ(2) == 626502316, "[A] C_Q(2) = 626502316")
check(CQ(2) < C_prime, "[A] C_eff = C' at Q = 2")
Qmax = 0
for Q in range(1, 1100):
    if 125 * 105000 * max(CQ(Q), C_prime) <= 2 ** 4148:
        Qmax = Q
    else:
        break
check(Qmax == 1021 and 125 * 105000 * max(CQ(1022), C_prime) > 2 ** 4148,
      "[A] exact scheduling boundary Qmax = 1021 at 125*105000*C_eff <= 2^4148")

# --------------------------------------------------------------------------
# [B] length-14 obstruction
# --------------------------------------------------------------------------
print("== [B] length-14 obstruction ==")

w14 = bytes(1 if i in {0, 1, 2, 3, 6, 7} else 0 for i in range(14))
check(all(all(c % 2 == 0 for c in pair_counts(w14, t).values()) for t in range(14)),
      "[B] all lag pair counts of {0,1,2,3,6,7} are even")
check(any(w14[i] != w14[(i + 7) % 14] for i in range(14)), "[B] not invariant under +7")
check(is_primitive(w14), "[B] primitive")
div = inv = 0
for mask in range(1 << 14):
    wd = bytes((mask >> i) & 1 for i in range(14))
    if all(wd[i] == wd[(i + 7) % 14] for i in range(14)):
        inv += 1
    if all(all(c % 2 == 0 for c in pair_counts(wd, t).values()) for t in range(14)):
        div += 1
check((div, inv) == (352, 128), f"[B] exhaustive: {div} all-even vs {inv} +7-invariant")

# --------------------------------------------------------------------------
# [C] the L = 400 template word
# --------------------------------------------------------------------------
print("== [C] L = 400 template word ==")

L0 = 400
X = bytes([0] * 400 + [1])
C400 = X + X[1:] + X[:1]
W400 = X[1:] + X[:1]
S400 = C400 + W400
Sp400 = X * 3
p4, w4, h4 = len(C400), len(W400), len(S400)
g4 = math.gcd(p4, w4)
check((p4, w4, h4, g4) == (802, 401, 1203, 401), "[C] p = 802, w = 401, h = 1203, gcd = 401")
check(is_primitive(S400) and is_primitive(C400), "[C] S and C primitive")
tS, rS = is_A_template(S400, 0, L0)
tC, rC = is_A_template(C400, 0, L0)
check(tS and tC and rS == 3 and rC == 2,
      f"[C] template gaps: S {circ_gaps(S400, 1)}, C {circ_gaps(C400, 1)}")
check(Fraction(rS, h4) == Fraction(rC, p4) == Fraction(1, 401), "[C] marker densities 1/401")
bad = sum(1 for t in range(400) if not all(
    pair_counts(S400, t).get(k, 0) * p4 == pair_counts(C400, t).get(k, 0) * h4
    for k in set(pair_counts(S400, t)) | set(pair_counts(C400, t))))
check(bad == 0, "[C] pair-balanced at every lag t < 400 (full matrices)")
marks = [i for i, c in enumerate(S400) if c == 1]
runs = [((marks[j] - marks[j - 1]) % h4) - 1 for j in range(3)]
Lambda = sum(x - 399 for x in runs)
check(runs == [401, 399, 400] and Lambda == 3, f"[C] runs {runs}, Lambda = {Lambda} = 3")
# Theorem 2.1 on this word
pp = p4 // g4
ok = True
for t in range(400):
    MC = pair_counts(C400, t)
    ok &= all(v % pp == 0 for v in MC.values()) and sum(1 for v in MC.values() if v > 0) <= g4
check(ok and pp == 2, "[C] Theorem 2.1: p' = 2 divides M_t(C), support <= 401")
check(spectrum(S400, L0) == spectrum(Sp400, L0), "[C] (A^400 T)^3 has S's 400-spectrum")
check(all(Sp400[i] == Sp400[(i + 401) % h4] for i in range(h4))
      and not all(S400[i] == S400[(i + 401) % h4] for i in range(h4)),
      "[C] second fibre element 401-periodic, S not")
# the same formulas for every L >= 2 give a balanced template word with h > p
ok = True
for L in range(2, 9):
    XX = bytes([0] * L + [1])
    CC = XX + XX[1:] + XX[:1]
    WW = XX[1:] + XX[:1]
    SS = CC + WW
    ok &= len(SS) > len(CC) and pair_balanced(SS, CC, L)
    tS2, rS2 = is_A_template(SS, 0, L)
    tC2, rC2 = is_A_template(CC, 0, L)
    ok &= bool(tS2 and tC2)
check(ok, "[C] the construction is pair-balanced and template for L = 2..8")

# --------------------------------------------------------------------------
# [D] Theorem 2.5: constructive case analysis + exhaustive break attempt
# --------------------------------------------------------------------------
print("== [D] Theorem 2.5: flower case analysis and exhaustive search ==")


def runs_of(S, A=0):
    h = len(S)
    marks = [i for i, c in enumerate(S) if c != A]
    ell = [((marks[j] - marks[j - 1]) % h) - 1 for j in range(len(marks))]
    U = [S[marks[j]] for j in range(len(marks))]
    return ell, U


def make_word(U, a, A=0, base=None):
    """A-run of length base+a_j before marker U_j (base = L-1)."""
    out = []
    for j in range(len(U)):
        out += [A] * (base + a[j]) + [U[j]]
    return bytes(out)


def check_case_analysis(S, L):
    """Verify the two arrangements of Theorem 2.5's applicable case."""
    h = len(S)
    ell, U = runs_of(S)
    r = len(U)
    Lam = sum(x - (L - 1) for x in ell)
    if Lam >= 2:
        a1 = [Lam] + [0] * (r - 1)
        a2 = [Lam - 1, 1] + [0] * (r - 2)
        W1 = make_word(U, a1, base=L - 1)
        W2 = make_word(U, a2, base=L - 1)
        return (spectrum(W1, L) == spectrum(S, L) == spectrum(W2, L)
                and not is_rotation(W1, W2))
    if Lam == 0:
        types = sorted(set(U))
        if len(types) == 1:
            # S = (A^{L-1} U)^r is a proper power
            return r >= 2 and S == (bytes([0] * (L - 1) + [U[0]])) * r
        # grouped type sequence a a b b ..., then swap the middle two
        # excursions (second a and first b) at a group boundary
        order = sorted(U)
        idx = None
        for q in range(r):
            if order[(q + 1) % r] == order[q] and order[(q + 2) % r] != order[q] \
                    and order[(q + 3) % r] == order[(q + 2) % r]:
                idx = q
                break
        if idx is None:
            return False
        sw = list(order)
        sw[(idx + 1) % r], sw[(idx + 2) % r] = sw[(idx + 2) % r], sw[(idx + 1) % r]
        W1 = make_word(order, [0] * r, base=L - 1)
        W2 = make_word(sw, [0] * r, base=L - 1)
        return (spectrum(W1, L) == spectrum(S, L) == spectrum(W2, L)
                and not is_rotation(W1, W2))
    return None  # Lam == 1 is proved impossible


def template_test(Lmax, nalpha, pmax, wmax, mmax):
    cnt = 0
    cases = Counter()
    bad_sing = bad_case = 0
    for L in range(2, Lmax + 1):
        for p in range(L, pmax + 1):
            for Ct in product(range(nalpha), repeat=p):
                C = bytes(Ct)
                if not is_primitive(C):
                    continue
                tmplC, k = is_A_template(C, 0, L)
                if not tmplC or k == 0:
                    continue
                for wl in range(1, wmax + 1):
                    for Wt in product(range(nalpha), repeat=wl):
                        W = bytes(Wt)
                        for m in range(1, mmax + 1):
                            S = C * m + W
                            h = len(S)
                            if h <= p or not is_primitive(S):
                                continue
                            tmplS, r = is_A_template(S, 0, L)
                            if not tmplS or r == 0:
                                continue
                            if not pair_balanced(S, C, L):
                                continue
                            cnt += 1
                            ell, U = runs_of(S)
                            Lam = sum(x - (L - 1) for x in ell)
                            cases[Lam] += 1
                            routes, outdeg = fibre_routes_capped(S, L)
                            if routes == outdeg:
                                bad_sing += 1
                            if not check_case_analysis(S, L):
                                bad_case += 1
                                if bad_case <= 3:
                                    print("   case-analysis FAIL:", L, p, C, W, m, Lam)
    check(bad_sing == 0 and bad_case == 0,
          f"[D] alphabet {nalpha}, L <= {Lmax}, p <= {pmax}, w <= {wmax}, m <= {mmax}: "
          f"{cnt} template pair-balanced words, Lambda {dict(sorted(cases.items()))}, "
          f"{bad_sing} singleton, {bad_case} case-analysis failures")


template_test(3, 2, 9, 4, 3)
template_test(4, 2, 11, 4, 3)
template_test(2, 3, 7, 3, 3)
template_test(3, 3, 8, 4, 2)
template_test(3, 4, 8, 3, 2)

# --------------------------------------------------------------------------
# [E] independent census
# --------------------------------------------------------------------------
print("== [E] census ==")

found = []
checked = 0
distinct_S = set()
for L in range(3, 7):
    for p in range(L, 11):
        for Ct in product(range(2), repeat=p):
            C = bytes(Ct)
            if not is_primitive(C):
                continue
            for wl in range(1, 5):
                for Wt in product(range(2), repeat=wl):
                    W = bytes(Wt)
                    for m in range(1, 4):
                        S = C * m + W
                        if not is_primitive(S):
                            continue
                        checked += 1
                        distinct_S.add(S)
                        if pair_balanced(S, C, L):
                            found.append((L, p, C, W, m, S, math.gcd(p, wl)))
check(checked == 697690, f"[E] census enumerated {checked} primitive (C,W,m) tuples")
check(len(distinct_S) == 148058, f"[E] {len(distinct_S)} distinct S among the tuples")
check(len(found) == 216 and len({f[5] for f in found}) == 216,
      "[E] exactly 216 pair-balanced entries (216 distinct S)")
check(all(f[0] == 3 for f in found), "[E] all at L = 3")
check(Counter((f[1], len(f[3])) for f in found) == Counter({(4, 4): 36, (8, 4): 180}),
      "[E] (p,w) distribution (4,4):36, (8,4):180")
check(all(f[6] == 4 for f in found), "[E] gcd(p,|W|) = 4 for all")
tmpl = sum(1 for (L, p, C, W, m, S, g) in found
           if any(circ_gaps(C, v) and circ_gaps(S, v) and min(circ_gaps(C, v)) >= L
                  and min(circ_gaps(S, v)) >= L for v in (0, 1)))
check(tmpl == 156, f"[E] template classification: {tmpl} template, {216 - tmpl} non-template")
sing = 0
for (L, p, C, W, m, S, g) in found:
    routes, outdeg = fibre_routes_capped(S, L)
    if routes == outdeg:
        sing += 1
check(sing == 0, "[E] singleton-fibre check: 0 of 216")
ok = True
for (L, p, C, W, m, S, g) in found:
    pp = p // g
    for t in range(L):
        MC = pair_counts(C, t)
        ok &= all(v % pp == 0 for v in MC.values())
        ok &= sum(1 for v in MC.values() if v > 0) <= g
check(ok, "[E] Theorem 2.1 conclusions on every pair-balanced census entry")

# --------------------------------------------------------------------------
# [F] case (c)
# --------------------------------------------------------------------------
print("== [F] case (c) ==")

V = Fraction(3307, 3136)
rho = V ** 3 * Fraction(19, 20) ** 2
check(rho > 1, "[F] rho = V^3 (19/20)^2 > 1")
check(3 * C_prime * 400 * rho ** 199 > 300, "[F] base 3 C' 400 rho^199 > 300")
check(3 * C_prime * 400 * rho ** 199 > 900, "[F] base 3 C' 400 rho^199 > 900")

L = 400
K = 0
lo, hi = 0, 1
while hi * hi * 3136 ** L < L * L * 3307 ** L:
    hi *= 2
while lo < hi:
    mid = (lo + hi) // 2
    if mid * mid * 3136 ** L >= L * L * 3307 ** L:
        hi = mid
    else:
        lo = mid + 1
K = lo
check(K == 16356417, "[F] K(400) = 16356417")
p, w = 201, 399
mK = ceil_div(K - w, p)
h = p * mK + w
check((mK, h) == (81374, 16356573), "[F] m_K = 81374, h = 16356573")
def ceil_fourth(n):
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

K4 = max(64 * K, ceil_fourth((4 ** L) * K * L))
check(K <= h < K4, "[F] h in R3")
check(h ** 4 < L * 4 ** L, "[F] not-(D): h^4 < L 4^L")
n0 = ceil_div(C_prime * h ** 4 * 3, L)
check(n0 < 4 ** L, "[F] at the C' scale n0 < 4^L (part-(iv) range nonempty at Q = 2)")
N7 = ceil_div(CQ(1021) * h ** 4 * 3, L)
check(N7 > 4 ** L, "[F] at Q = 1021, N_7 > 4^L at L = 400 (range at n >= N_7 empty)")

Bw = bytes([0] * 200 + [1])
Wj = bytes([2] * 399)
Bwindows = {(Bw * 3)[s:s + 400] for s in range(201)}
Z = Bw * 2 + Wj + Bw * 2
junc = {Z[i:i + 400] for i in range(len(Z) - 399) if 2 in Z[i:i + 400]}
check(len(Bwindows) == 201 and len(junc) == 798 and not (junc & Bwindows),
      "[F] 201 B windows + 798 junction windows, disjoint, 999 total")
occ = Counter(x % 201 for x in range(201 * mK - 399, 201 * mK))
check(max(occ.values()) <= 2 and mK - 2 >= 2, "[F] heavy counts >= m_K - 2 >= 2")

# The reads forming Cobs are the n1 training reads with n1 >= n/3, so the
# note's union bound needs n1 * p_w >= 300 L (base check at 900), not n * p_w.
pw = Fraction(19, 20) ** 400 / h
check(n0 * pw > 300 * 999, "[F] n0 * p_w > 300 * 999 (base 900, n1 >= n/3)")
check(Fraction(n0, 3) * pw > 100 * 999, "[F] (n0/3) * p_w > 100 * 999 (n1 bound)")
check(n0 * pw > 100 * 999, "[F] n0 * p_w > 100 * 999")

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURE(S)")
    raise SystemExit(1)
print("all checks passed")
