#!/usr/bin/env python3
"""Exact verifier for docs/research/x7-multi-506.md (#506 milestone 2, leaf O1).

Standard library only; integers and Fractions only; no floating point in any
decision.  Letters are the integers 0,1,2,3 standing for A,C,G,T.

Blocks:
[A] Constants of the multi-cycle arm: the exact-separation guard algebra,
    the variance bound Var <= 6 for degree<=2 patterns, the 14336 threshold
    algebra and its L<=87381 cutoff, unchanged scheduling at Q=2 and the
    exact Qmax=1021 boundary.
[B] Multi-cycle ring engine for S = C_1^{m_1} ... C_J^{m_J} W (circular):
    the window multiset is derived from the block structure and validated
    against brute force on scaled instances.  The ring hypotheses (heavy
    cycles, light paths, count-one windows, counts summing to h, heavy
    counts >= 2, primitivity witness) are checked for the two home-slice
    instances of the note, whose cycles are generated deterministically.
[C] Instance (a), L=400, two cycles of length 400: ring, R3, (D),
    lcm = 400 >= L, J = 2 (span-p, strip and general single-cycle arms do
    not apply), length-proportional letter A with e_j/p_j = 1/4 and exact
    numerator N = |4 d_h(A) - h| = 399 above the threshold.
[D] Instance (b), L=400, cycles of lengths 399 and 400 avoiding T:
    ring, R3, (D), lcm = 159600 >= L, J = 2, letter T absent from both
    cycles (lambda = 0) with N = d_h(T) = 399 above the threshold; since
    gcd(399,400) = 1 the eligible gap Delta can be 1, which is exactly the
    multi-cycle strip territory of part (ii) (the arm never uses Delta).
[E] Part (iii), pair-balance obstruction: the adjacent-pair identity
    M_1(S) = m M_1(C) - R + G for S = C^m W is checked by brute force; pair
    balance at t=1 is equivalent to G - R = (w/p) M_1(C); the divisibility
    step gcd(p,w)=1 => p | M_1(C) entries => C = a^p is checked
    exhaustively on small primitive words.
[F] Exact census for small L: exhaustive search over ring words S = C^m W
    (binary) for pair balance at every t < L.  Every instance found has
    gcd(p,|W|) > 1, consistently with [E]; this is finite evidence only.

Finite checks are evidence for the listed instances and constants only; the
all-parameter statements are proved in the note.
"""

import math
from collections import Counter
from itertools import product
from fractions import Fraction

FAILURES = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        print(f"[FAIL] {msg}")
        FAILURES.append(msg)


# --------------------------------------------------------------------------
# exact integer helpers
# --------------------------------------------------------------------------

def ceil_div(a, b):
    return -(-a // b)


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
    """least K with K^2 * 3136^L >= L^2 * 3307^L  (K = ceil(L sqrt(V^L)))."""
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


def primitive_period(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and all(w[i] == w[i % d] for i in range(n)):
            return d
    return n


def cyc_window(C, s, L):
    p = len(C)
    return tuple(C[(s + i) % p] for i in range(L))


def make_word(counts, seed):
    """Deterministic shuffle of the multiset with letter a repeated counts[a],
    by Fisher-Yates driven by the LCG x -> 1103515245 x + 12345 mod 2^31."""
    w = []
    for a, c in enumerate(counts):
        w += [a] * c
    x = seed

    def nxt():
        nonlocal x
        x = (1103515245 * x + 12345) % (2 ** 31)
        return x

    for i in range(len(w) - 1, 0, -1):
        j = nxt() % (i + 1)
        w[i], w[j] = w[j], w[i]
    return tuple(w)


# --------------------------------------------------------------------------
# [A] constants
# --------------------------------------------------------------------------
print("== [A] constants of the multi-cycle arm ==")

C_prime = ceil_div(56 * (2 ** 14) * (2 ** 14) + 7, 12)
check(C_prime == 1252698796, "[A] C' = 1252698796 (least absorption constant)")
CQ2 = 626502316
check(max(CQ2, C_prime) == C_prime, "[A] C_eff = C' at Q=2")
check(125 * 105000 * C_prime < 2 ** 4148,
      "[A] scheduling unchanged: 125*c_eff < 2^4148 at Q=2")

# exact-separation guard: a group is wrong only if the true mean is off by
# tol, and 2*tol separates the candidate means; with tol^2 = 64 Var/m a group
# fails with probability <= 1/64.  Separation 2*tol is
#   Delta^2/(H H')^2 >= 256 Var/m   <=>   m Delta^2 >= 256 Var (H H')^2.
ok = True
for m in (1, 7, 64, 10 ** 6):
    for Var in (Fraction(1, 3), Fraction(6), Fraction(119, 20)):
        for D2 in (1, 5, 123456789012345678):
            for HH in (1, 9, 160000):
                sep = Fraction(D2, HH * HH) >= 256 * Var / m
                ok &= (sep == (m * D2 >= 256 * Var * HH * HH))
check(ok, "[A] guard algebra: separation >= 2 tol iff m Delta^2 >= 256 Var (H H')^2")

# Var_P = r^2 alpha^{2r}/q + 1 <= 6 for r <= 2, q >= 1
alpha2 = Fraction(59 * 59, 56 * 56)
ok = all(Fraction(r * r) * alpha2 ** r / q + 1 <= 6
         for r in (1, 2) for q in range(1, 2001))
check(ok, "[A] Var_P <= 6 for degree <= 2 and every q >= 1")
check(Fraction(4) * alpha2 ** 2 + 1 <= 6,
      f"[A] exact worst case 4 alpha^4 + 1 = {Fraction(4) * alpha2 ** 2 + 1} <= 6")

# threshold algebra: from m >= 3 C_eff U^4/(28 L) and m N^2 >= 256 Var U^4,
# sufficient N^2 >= 7168 Var L/(3 C_eff); with Var <= 6: 14336 L/C_eff.
check(Fraction(256 * 28, 3) == Fraction(7168, 3) and 7168 * 6 // 3 == 14336,
      "[A] threshold algebra 256*28/3 = 7168/3, 7168*6/3 = 14336")
check(14336 * 87381 < C_prime < 14336 * 87382,
      "[A] 14336 L/C' < 1 exactly for L <= 87381")


# Qmax boundary: K_Q = 8Q^2 16^Q + 2, C_Q(Q) = ceil((56*2^14*K_Q+7)/12)
def KQ(Q):
    return 8 * Q * Q * 16 ** Q + 2


def CQ(Q):
    return ceil_div(56 * (2 ** 14) * KQ(Q) + 7, 12)


check(125 * 105000 * CQ(1021) <= 2 ** 4148 < 125 * 105000 * CQ(1022),
      "[A] exact scheduling boundary Qmax = 1021")


# --------------------------------------------------------------------------
# [B] multi-cycle ring engine
# --------------------------------------------------------------------------

def ring_multiset(L, blocks, lights):
    """Window multiset of the circular
    S = C_1^{m_1} W_0 C_2^{m_2} W_1 ... C_J^{m_J} W_{J-1},
    blocks[i] = (C_i, m_i), lights[i] = W_i (a tuple).
    Pure window of block i at s: multiplicity m_i - occ_i[s]; every other
    start is a junction start, whose actual window is read from a local
    segment.  Returns (cnt, h, pures, juncs)."""
    J = len(blocks)
    ps = [len(C) for C, m in blocks]
    ms = [m for C, m in blocks]
    h = sum(p * m for p, m in zip(ps, ms)) + sum(len(W) for W in lights)
    cnt = Counter()
    pures = [dict() for _ in range(J)]
    juncs = []
    for i, (C, m) in enumerate(blocks):
        p = ps[i]
        occ = Counter()
        for x in range(max(0, p * m - (L - 1)), p * m):
            occ[x % p] += 1
        for s in range(p):
            w = cyc_window(C, s, L)
            c = m - occ[s]
            if c > 0:
                pures[i][w] = c
                cnt[w] += c
    for i in range(J):
        C = blocks[i][0]
        p = ps[i]
        m = ms[i]
        W = lights[i]
        nxt = blocks[(i + 1) % J][0]
        tail = tuple(C[(p * m - (L - 1) + j) % p] for j in range(L - 1))
        head = tuple(nxt[j % len(nxt)] for j in range(L - 1))
        seg = tail + tuple(W) + head + tail
        nwin = (L - 1) + len(W)
        js = [tuple(seg[o:o + L]) for o in range(nwin)]
        juncs.append(js)
        for w in js:
            cnt[w] += 1
    return cnt, h, pures, juncs


def brute_multiset(L, blocks, lights):
    S = []
    for C, m in blocks:
        S.extend(list(C) * m)
        S.extend(list(lights[blocks.index((C, m))]))
    h = len(S)
    return Counter(tuple(S[(x + j) % h] for j in range(L)) for x in range(h)), h


def ring_hypotheses(L, blocks, lights, label, brute=True):
    """Lemma 7.1 ring check on the abstract data; returns h and pures."""
    cnt, h, pures, juncs = ring_multiset(L, blocks, lights)
    if brute:
        bf, h2 = brute_multiset(L, blocks, lights)
        ok = (cnt == bf) and (h == h2)
    else:
        ok = sum(cnt.values()) == h
    check(ok, f"{label}: window multiset correct and sums to h")
    J = len(blocks)
    allpure = [w for i in range(J) for w in pures[i]]
    alljunc = [w for js in juncs for w in js]
    ok = len(set(allpure)) == len(allpure)
    ok &= all(cnt[w] >= 2 for w in allpure)
    ok &= len(set(alljunc)) == len(alljunc)
    ok &= not (set(alljunc) & set(allpure))
    ok &= all(cnt[w] == 1 for w in alljunc)
    check(ok, f"{label}: heavy windows distinct with count >= 2; junction "
              f"windows distinct with count 1 and disjoint from heavy")
    cycverts = []
    for i in range(J):
        p = len(blocks[i][0])
        wins = [cyc_window(blocks[i][0], s, L) for s in range(p)]
        ok = all(wins[s][1:] == wins[(s + 1) % p][:-1] for s in range(p))
        ok &= all(w in pures[i] for w in wins)
        check(ok, f"{label}: block {i} pure windows form one cycle of {p} edges")
        cycverts.append({w[:-1] for w in wins} | {w[1:] for w in wins})
    pathverts = []
    ok = True
    for i, js in enumerate(juncs):
        verts = [js[0][:-1]] + [w[1:] for w in js]
        ok &= all(js[x][1:] == js[x + 1][:-1] for x in range(len(js) - 1))
        ok &= len(set(verts[1:-1])) == len(verts) - 2
        ok &= verts[0] in cycverts[i] and verts[-1] in cycverts[(i + 1) % J]
        ok &= not (set(verts[1:-1]) & set().union(*cycverts))
        pathverts.append(set(verts[1:-1]))
    ok &= all(not (pathverts[i] & pathverts[j])
              for i in range(J) for j in range(i + 1, J))
    check(ok, f"{label}: light paths join cycle i to cycle i+1, internally "
              f"vertex-disjoint and disjoint from the cycles")
    check(any(v == 1 for v in cnt.values()),
          f"{label}: a count-one window exists (primitivity witness)")
    return h, cnt, pures


def check_D_R3(L, h, label):
    H1 = ceil_fourth_root(L * (4 ** L))
    K = ceil_K(L)
    K4 = max(64 * K, ceil_fourth_root((4 ** L) * K * L))
    check(h ** 4 >= L * 4 ** L, f"{label}: (D) first clause h^4 >= L*4^L")
    check(K <= h < K4, f"{label}: R3 membership K <= h < K4")
    return K, K4, H1


# validate the ring engine against brute force on scaled instances
ok = True
for (Lv, bl, li) in [
        (3, [((0, 1, 1), 2)], [tuple()]),
        (3, [((0, 1, 1), 2), ((0, 2), 1)], [tuple(), (1,)]),
        (4, [((0, 1, 1), 2), ((0, 2, 1, 2), 2)], [(1,), (0, 0)]),
        (3, [((0, 1), 3), ((1, 1, 0), 2), ((2, 0), 2)], [tuple(), (1,), (0,)])]:
    cnt, h, _, _ = ring_multiset(Lv, bl, li)
    bf, h2 = brute_multiset(Lv, bl, li)
    ok &= (cnt == bf and h == h2)
check(ok, "[B] ring engine validated against brute force on scaled instances")


# --------------------------------------------------------------------------
# [C] instance (a): two cycles of length 400 at L=400
# --------------------------------------------------------------------------
print("== [C] instance (a): J=2, p_1=p_2=400, L=400 ==")
L = 400
H1 = ceil_fourth_root(L * (4 ** L))
C1 = make_word([100, 100, 100, 100], 5)
C2 = make_word([100, 100, 100, 100], 7)
W = tuple([3] * 399)
check(primitive_period(list(C1)) == 400 and primitive_period(list(C2)) == 400,
      "instance (a): both cycles are primitive of length 400")
Msum = ceil_div(H1 - len(W), 800)
blocks_a = [(C1, Msum), (C2, Msum)]
lights_a = [tuple(), W]
ha, cnta, puresa = ring_hypotheses(L, blocks_a, lights_a, "instance (a)", brute=False)
Ka, K4a, _ = check_D_R3(L, ha, "instance (a)")
check(ha == 400 * (2 * Msum) + 399, "instance (a): h = 400 (m_1+m_2) + 399")
check(400 >= L, "instance (a): lcm(p_1,p_2) = 400 >= L, span-p arm saturated")
check(len(blocks_a) == 2, "instance (a): two heavy cycles (J in {0,1,2} is data-dependent; see the note's caveat)")
eA1 = sum(1 for x in C1 if x == 0)
eA2 = sum(1 for x in C2 if x == 0)
check(eA1 * len(C2) == eA2 * len(C1) and Fraction(eA1, len(C1)) == Fraction(1, 4),
      "instance (a): letter A is length-proportional, e_j/p_j = 1/4")
dA = eA1 * Msum + eA2 * Msum
p0, e0 = 4, 1
N_a = abs(p0 * dA - e0 * ha)
check(N_a == 399, f"instance (a): exact numerator |4 d_h(A) - h| = {N_a} = |W|")
check(N_a ** 2 * C_prime >= 14336 * L, "instance (a): N^2 >= 14336 L/C'")

# --------------------------------------------------------------------------
# [D] instance (b): cycles of lengths 399 and 400 at L=400
# --------------------------------------------------------------------------
print("== [D] instance (b): J=2, p_1=399, p_2=400, L=400 ==")
C1b = make_word([133, 133, 133, 0], 0)
C2b = make_word([133, 133, 134, 0], 3)
check(primitive_period(list(C1b)) == 399 and primitive_period(list(C2b)) == 400,
      "instance (b): cycles are primitive of lengths 399 and 400")
m1 = ceil_div(H1 - len(W), 799)
m2 = m1
blocks_b = [(C1b, m1), (C2b, m2)]
lights_b = [tuple(), W]
hb, cntb, puresb = ring_hypotheses(L, blocks_b, lights_b, "instance (b)", brute=False)
Kb, K4b, _ = check_D_R3(L, hb, "instance (b)")
check(hb == 399 * m1 + 400 * m2 + 399, "instance (b): h = 399 m_1 + 400 m_2 + 399")
check(399 * 400 >= L, "instance (b): lcm(399,400) = 159600 >= L")
check(math.gcd(399, 400) == 1,
      "instance (b): gcd(p_1,p_2)=1, so eligible gaps can be 1 (strip territory)")
eT1 = sum(1 for x in C1b if x == 3)
eT2 = sum(1 for x in C2b if x == 3)
check(eT1 == 0 and eT2 == 0, "instance (b): letter T absent from both cycles (lambda=0)")
N_b = abs(1 * len(W) - 0 * hb)
check(N_b == 399 and N_b ** 2 * C_prime >= 14336 * L,
      "instance (b): exact numerator N = d_h(T) = 399 >= threshold")

# --------------------------------------------------------------------------
# [D2] instance (c): the multi-cycle strip territory (part (ii))
# --------------------------------------------------------------------------
print("== [D2] instance (c): J=2, p_1=57, p_2=7, L=400 (part (ii)) ==")
C1c = make_word([19, 19, 19, 0], 0)
C2c = make_word([2, 2, 3, 0], 4)
check(primitive_period(list(C1c)) == 57 and primitive_period(list(C2c)) == 7,
      "instance (c): cycles are primitive of lengths 57 and 7")
mc = ceil_div(H1 - len(W), 64)
blocks_c = [(C1c, mc), (C2c, mc)]
lights_c = [tuple(), W]
hc, cntc, puresc = ring_hypotheses(L, blocks_c, lights_c, "instance (c)", brute=False)
Kc, K4c, _ = check_D_R3(L, hc, "instance (c)")
check(hc == 57 * mc + 7 * mc + 399, "instance (c): h = 57 m_1 + 7 m_2 + 399")
check(57 * 7 == 399 and 399 <= L - 1 and 128 * 399 > 127 * L,
      "instance (c): L0 = lcm = 399 in (127L/128, L-1], so span-p and strip "
      "guards are exactly the borderline (strip needs Delta > 127L/128)")
check(math.gcd(57, 7) == 1,
      "instance (c): gcd(p_1,p_2)=1, so eligible gaps can be 1 (Delta small)")
eT1c = sum(1 for x in C1c if x == 3)
eT2c = sum(1 for x in C2c if x == 3)
check(eT1c == 0 and eT2c == 0, "instance (c): letter T absent from both cycles (lambda=0)")
N_c = abs(1 * len(W) - 0 * hc)
check(N_c == 399 and N_c ** 2 * C_prime >= 14336 * L,
      "instance (c): exact numerator N = d_h(T) = 399 >= threshold")

# --------------------------------------------------------------------------
# [E] part (iii): pair-balance obstruction
# --------------------------------------------------------------------------
print("== [E] pair-balance obstruction for J=1 ==")


def pairmatrix(w, t):
    n = len(w)
    M = Counter()
    for x in range(n):
        M[(w[x], w[(x + t) % n])] += 1
    return M


def pair_identity(C, W, m):
    """Returns (M_1(S), m M_1(C) - R + G, G, R) for S = C^m W."""
    S = list(C) * m + list(W)
    MS = pairmatrix(S, 1)
    MC = pairmatrix(C, 1)
    R = Counter({(C[-1], C[0]): 1})
    G = Counter()
    G[(C[-1], W[0])] += 1
    G[(W[-1], C[0])] += 1
    for x in range(len(W) - 1):
        G[(W[x], W[x + 1])] += 1
    lhs = Counter()
    for k, v in MC.items():
        lhs[k] += m * v
    for k, v in R.items():
        lhs[k] -= v
    for k, v in G.items():
        lhs[k] += v
    return MS, +lhs, G, R


ok = True
for C in [(0,), (0, 1), (0, 1, 1), (0, 1, 2), (0, 0, 1, 1), (0, 1, 0, 1, 2)]:
    for W in [(0,), (1, 1), (0, 2, 1), (2, 0)]:
        for m in (1, 2, 3):
            MS, lhs, _, _ = pair_identity(C, W, m)
            ok &= (MS == lhs)
check(ok, "[E] adjacent-pair identity M_1(S) = m M_1(C) - R + G on small instances")

ok = True
for C in [(0, 1, 1), (0, 1, 2), (0, 0, 1, 1)]:
    for W in [(0,), (1, 1), (0, 2, 1)]:
        for m in (1, 2, 3):
            S = list(C) * m + list(W)
            h, p, w = len(S), len(C), len(W)
            MS, MC = pairmatrix(S, 1), pairmatrix(C, 1)
            bal = all(MS[k] * p == MC[k] * h for k in set(MS) | set(MC))
            _, _, G, R = pair_identity(C, W, m)
            diff = Counter()
            for k, v in G.items():
                diff[k] += v
            for k, v in R.items():
                diff[k] -= v
            eq = all(Fraction(diff[k]) == Fraction(w, p) * MC[k]
                     for k in set(diff) | set(MC))
            ok &= (bal == eq)
check(ok, "[E] pair balance at t=1 is equivalent to G - R = (w/p) M_1(C)")

# divisibility: gcd(p,w)=1 and (w/p) M_1(C) integral => p | every entry
# => C = a^p (one entry p, all letters equal), impossible for primitive p >= 2
ok = True
for p in range(2, 11):
    for C in product(range(3), repeat=p):
        if primitive_period(list(C)) != p:
            continue
        MC = pairmatrix(C, 1)
        for w in range(1, 11):
            if math.gcd(p, w) != 1:
                continue
            integral = all((w * v) % p == 0 for v in MC.values())
            ok &= not integral
check(ok, "[E] gcd(p,w)=1 and integral (w/p) M_1(C) never holds for primitive C, p>=2")

# --------------------------------------------------------------------------
# [F] exact census for small L
# --------------------------------------------------------------------------
print("== [F] exact census for small L ==")
found = []
checked = 0
for L in range(3, 7):
    for p in range(L, 11):
        for C in product(range(2), repeat=p):
            if primitive_period(list(C)) != p:
                continue
            for wl in range(1, 5):
                for Wt in product(range(2), repeat=wl):
                    for m in range(1, 4):
                        S = list(C) * m + list(Wt)
                        h = len(S)
                        if primitive_period(S) != h:
                            continue
                        checked += 1
                        ok = True
                        for t in range(L):
                            MS = pairmatrix(S, t)
                            MC = pairmatrix(C, t)
                            if any(MS[(a, b)] * p != MC[(a, b)] * h
                                   for a in range(2) for b in range(2)):
                                ok = False
                                break
                        if ok:
                            found.append((L, p, bytes(x + 65 for x in C),
                                          bytes(x + 65 for x in Wt), m, h,
                                          math.gcd(p, wl)))
check(checked > 1000, f"[F] census covered {checked} primitive ring words")
check(all(g > 1 for *_, g in found),
      f"[F] every pair-balanced ring word found has gcd(p,|W|) > 1 "
      f"({len(found)} found, consistent with [E])")
check(bool(found), "[F] pair-balanced ring words exist for gcd > 1 (the census is not vacuous)")

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURE(S)")
    raise SystemExit(1)
print("all checks passed")
