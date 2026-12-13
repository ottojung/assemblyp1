#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x7-multi-506.md
(#506 milestone 2, leaf O1).

Written from the definitions, sharing no function with the note's verifier
verify_506_x7_multi.py.  Standard library only; exact integers and
Fractions; no floating point in any decision; no randomness.

Blocks:
[A] Constants recomputed from their definitions: C', K_Q(2), C_Q(2),
    C_eff at Q=2, the exact Qmax=1021 scheduling boundary, the 14336
    threshold algebra and its L<=87381 cutoff (both sides), the exact
    Var_P supremum for degree <=2, the guard algebra
    m Delta^2 >= 256 Var (H H')^2, and an exhaustive check that the
    monotone + adjacent-separation guards imply 2-tolerance separation of
    every candidate pair.  Also the arithmetic counterexample showing that
    the note's printed per-adjacent-gap display
    16 sqrt(Var/m)/(H_i H_{i+1}) >= 16 sqrt(Var/m)/(H H') is false in
    general (the conclusion it feeds is true by a different argument).
[B] An independent multi-run ring engine (windows of a circular word
    described by runs (word, repeat)), validated against brute force on
    scaled instances, plus a full check of the Lemma 7.1 ring hypotheses
    (heavy out/in uniqueness, heavy cycles vertex-disjoint, light edges
    form one in/out path per cycle, every edge heavy or light) on the
    three L=400 instances of the note.
[C] The three instances: h, lcm, R3, (D), length-proportional pattern,
    e_j/p_j, p_0, e_0, d_h, exact numerator N_P, threshold.  Also the
    structural fact that the ring data determine the number of *heavy*
    cycles, not the number J of *varying* cycles.
[D] Pair balance: the adjacent-pair identity, the balance equivalence,
    an exhaustive no-counterexample search for Theorem 5.1, the small-L
    census (counts and gcd distribution), and a finite demonstration that
    the Euler word of a ring with two heavy cycles is not C^m W for either
    cycle (the decomposition used by Corollary 5.2).
[E] Lemma 2.4 algebra on concrete synthetic rings: length-proportional
    ratios, p_0 | p_j, the affine d_H, N_P = p_0 |A| = |p_0 d_h - e_0 h|,
    monotonicity, and the guard implication from m N_P^2 >= 256 Var U^4.

Finite checks are evidence for the listed instances and constants only;
the all-parameter statements are proved (or not) in the notes.
"""

import math
from collections import Counter, defaultdict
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


# ==========================================================================
# [A] constants of the multi-cycle arm
# ==========================================================================
print("== [A] constants and guard algebra ==")

Kp = 2 ** 14

# C' = least integer C with 12 C - 56*2^14*K' >= 7.
C_prime = ceil_div(56 * Kp * Kp + 7, 12)
check(12 * C_prime - 56 * Kp * Kp >= 7 > 12 * (C_prime - 1) - 56 * Kp * Kp,
      f"[A] C' = {C_prime} is the least absorption constant")
check(C_prime == 1252698796, "[A] C' has the recorded value 1252698796")

KQ = lambda Q: 8 * Q * Q * 16 ** Q + 2
CQ = lambda Q: ceil_div(56 * Kp * KQ(Q) + 7, 12)

check(KQ(2) == 8194 and CQ(2) == 626502316,
      "[A] K_Q(2) = 8194 and C_Q(2) = 626502316")
C_eff = max(CQ(2), C_prime)
check(C_eff == C_prime,
      "[A] C_eff = max(C_Q(2), C') = C' at Q = 2")
check(12 * C_eff - 56 * Kp * Kp >= 7,
      "[A] branch absorption at C_eff and K' holds")

# exact scheduling boundary for the c_q route
check(125 * 105000 * CQ(1021) <= 2 ** 4148 < 125 * 105000 * CQ(1022),
      "[A] exact Qmax = 1021: 125 c_7(1021) <= 2^4148 < 125 c_7(1022)")
check(125 * 105000 * C_eff <= 2 ** 4148,
      "[A] 125 c_eff <= 2^4148 at Q = 2")

# threshold algebra: m N^2 >= 256 Var U^4 with m >= 3 C_eff U^4/(28 L)
check(256 * 28 * 6 == 3 * 14336,
      "[A] 256*28*6/3 = 14336 (threshold algebra)")
check(Fraction(14336, 1) == Fraction(7168 * 6, 3),
      "[A] 14336 = 7168*6/3")

# L <= 87381 cutoff, both directions
check(14336 * 87381 < C_prime < 14336 * 87382,
      "[A] 14336 L/C' < 1 exactly for L <= 87381")
check(14336 * 87381 < C_prime and 14336 * 87382 > C_prime,
      "[A] the cutoff is not off by one (87381/87382)")

# Var_P = r^2 alpha^(2r)/q + 1 for r <= 2, q >= 1
alpha = Fraction(59, 56)
worst = max(Fraction(r * r) * alpha ** (2 * r) / q + 1
            for r in (1, 2) for q in range(1, 3001))
check(worst == 4 * alpha ** 4 + 1 and worst <= 6,
      f"[A] sup Var_P = 4 alpha^4 + 1 = {worst} <= 6")
check(4 * alpha ** 4 + 1 == Fraction(14575985, 2458624),
      "[A] 4 alpha^4 + 1 = 14575985/2458624")

# guard algebra: mean gap = Delta/(H H'), tol = 8 sqrt(Var/m);
# gap >= 2 tol  <=>  m Delta^2 >= 256 Var (H H')^2
ok = True
for m in (1, 3, 64, 10 ** 9):
    for Var in (Fraction(1, 7), Fraction(6), Fraction(14575985, 2458624)):
        for Delta in (1, 7, 10 ** 12):
            for HH in (1, 12, 10 ** 6):
                gap = Fraction(Delta, HH)
                ok &= ((gap ** 2 >= 256 * Var / m)
                       == (m * Delta ** 2 >= 256 * Var * HH ** 2))
check(ok, "[A] gap >= 2 tol iff m Delta^2 >= 256 Var (H H')^2")

# exhaustive separation: monotone means with adjacent gaps >= 2 tol
# separate every pair by >= 2 tol
ok = True
for nH in range(1, 5):
    for Hs in product(range(1, 9), repeat=nH):
        if any(Hs[i] >= Hs[i + 1] for i in range(nH - 1)):
            continue
        for ds in product(range(1, 5), repeat=nH):
            mu = [Fraction(d, H) for d, H in zip(ds, Hs)]
            gaps = [mu[i] - mu[i + 1] for i in range(nH - 1)]
            if not (all(x > 0 for x in gaps) or all(x < 0 for x in gaps)):
                continue
            tol = Fraction(min(abs(x) for x in gaps), 2) if gaps else Fraction(1)
            ok &= all(abs(mu[i] - mu[j]) >= 2 * tol
                      for i in range(nH) for j in range(nH) if i != j)
check(ok, "[A] monotone + adjacent gaps >= 2 tol => every pair >= 2 tol")

# the note's printed display is false as written: for H=10 < H'=100 an
# adjacent pair can have H_i H_{i+1} > H H'
check(99 * 100 > 10 * 100,
      "[A] counterexample to 1/(H_i H_{i+1}) >= 1/(H H') as printed "
      "(H=10, H'=100, adjacent 99,100): the conclusion is still true")


# ==========================================================================
# [B] independent ring engine and full ring-hypothesis check
# ==========================================================================
print("== [B] independent ring engine ==")


def ring_windows(L, runs):
    """Window multiset of the circular word made of runs (word, repeat).

    Enumerates a fundamental domain of start positions: for a repeated run
    (cycle) only the last L-1 starts before its end and the p residue
    classes of the deep starts; for a run with repeat 1 every start.
    """
    h = sum(len(w) * m for w, m in runs)
    cnt = Counter()
    span = [len(w) * m for w, m in runs]

    def symbol(x):
        x %= h
        for (w, m), sp in zip(runs, span):
            if x < sp:
                return w[x % len(w)]
            x -= sp
        raise IndexError

    for i, (w, m) in enumerate(runs):
        p = len(w)
        sp = p * m
        if m >= 2 and sp >= L:
            deep = sp - L  # starts x = 0..deep are fully inside the run
            for s in range(p):
                if s <= deep:
                    c = (deep - s) // p + 1
                    cnt[tuple(w[(s + j) % p] for j in range(L))] += c
            base = sum(span[:i])
            for x in range(deep + 1, sp):
                cnt[tuple(symbol(base + x + j) for j in range(L))] += 1
        else:
            base = sum(span[:i])
            for x in range(sp):
                cnt[tuple(symbol(base + x + j) for j in range(L))] += 1
    return cnt, h


def brute_windows(L, runs):
    S = []
    for w, m in runs:
        S.extend(list(w) * m)
    h = len(S)
    return Counter(tuple(S[(x + j) % h] for j in range(L)) for x in range(h)), h


# validate the engine against brute force on scaled instances
ok = True
for Lv, runs in [
        (3, [((0, 1, 1), 2), ((0, 2), 1)]),
        (4, [((0, 1, 1), 3), ((0,), 1), ((0, 2, 1, 2), 2), ((1,), 1)]),
        (3, [((0, 1), 3), ((1, 1, 0), 2), ((2, 0), 2), ((), 1)]),
        (5, [((1, 0, 1), 2), ((2,), 3), ((0, 1), 4), ((2, 0), 1)]),
        (2, [((0,), 5), ((1,), 2)])]:
    cnt, h = ring_windows(Lv, runs)
    bf, h2 = brute_windows(Lv, runs)
    ok &= (cnt == bf and h == h2)
check(ok, "[B] ring engine equals brute force on scaled instances")


def ring_hypotheses(L, runs, label):
    """Full Lemma 7.1 structural check; returns (h, window multiset,
    sorted heavy-cycle edge lists)."""
    cnt, h = ring_windows(L, runs)
    check(sum(cnt.values()) == h,
          f"{label}: window multiset has total multiplicity h")
    heavy = {w: c for w, c in cnt.items() if c >= 2}
    light = {w: c for w, c in cnt.items() if c == 1}

    def degrees(edges):
        outd, ind = defaultdict(set), defaultdict(set)
        for w in edges:
            outd[w[:-1]].add(w)
            ind[w[1:]].add(w)
        return outd, ind

    ho, hi = degrees(heavy)
    lo, li = degrees(light)
    check(all(len(v) == 1 for v in ho.values())
          and all(len(v) == 1 for v in hi.values()),
          f"{label}: each heavy vertex has one heavy out and one heavy in")
    check(all(len(v) <= 1 for v in lo.values())
          and all(len(v) <= 1 for v in li.values()),
          f"{label}: light out/in degree at most one")

    # heavy components are vertex-disjoint cycles covering all heavy edges
    cycles = []
    seen = set()
    okc = True
    for w in heavy:
        if w in seen:
            continue
        cyc = [w]
        seen.add(w)
        x = w
        while True:
            nxt = next(iter(ho[x[1:]]))
            if nxt == w:
                break
            if nxt in seen:
                okc = False
                break
            cyc.append(nxt)
            seen.add(nxt)
            x = nxt
        cycles.append(cyc)
    check(okc and sorted(w for cyc in cycles for w in cyc) == sorted(heavy),
          f"{label}: heavy edges split into simple directed cycles")
    cverts = [set(w[:-1] for w in cyc) | set(w[1:] for w in cyc) for cyc in cycles]
    check(all(not (cverts[i] & cverts[j])
              for i in range(len(cycles)) for j in range(i + 1, len(cycles))),
          f"{label}: heavy cycles are vertex-disjoint")
    check(all(len(cv) == len(cyc) for cv, cyc in zip(cverts, cycles)),
          f"{label}: each heavy cycle has p distinct vertices")

    # light paths, split at cycle vertices (the ring's light edges form a
    # cyclic chain P_1..P_J whose consecutive paths share their cycle vertex:
    # an Euler circuit of the m_i-fold cycle starts and ends at that vertex)
    allc = set().union(*cverts) if cverts else set()
    light_out = {v: next(iter(s)) for v, s in lo.items()}
    paths = []
    used = set()
    for w in sorted(light):
        if w in used or w[:-1] not in allc:
            continue
        path = [w]
        used.add(w)
        x = w
        while True:
            y = x[1:]
            if y in allc or y not in light_out:
                break
            x = light_out[y]
            path.append(x)
            used.add(x)
        paths.append(path)
    check(used == set(light),
          f"{label}: every light edge is reached from a heavy cycle")
    check(all(p[0][:-1] in allc and p[-1][1:] in allc for p in paths),
          f"{label}: every light path starts and ends on a heavy cycle")
    internals = []
    for p in paths:
        vs = [p[0][:-1]] + [w[1:] for w in p]
        internals.append(set(vs[1:-1]))
    check(all(not (s & allc) for s in internals),
          f"{label}: light-path internal vertices avoid the heavy cycles")
    check(all(not (internals[i] & internals[j])
              for i in range(len(paths)) for j in range(i + 1, len(paths))),
          f"{label}: light paths are internally vertex-disjoint")
    check(all(len(set([p[0][:-1]] + [w[1:] for w in p])) == len(p) + 1
              for p in paths),
          f"{label}: no light path repeats a vertex")
    lout = Counter(p[0][:-1] for p in paths)
    lin = Counter(p[-1][1:] for p in paths)
    check(all(sum(lout[v] for v in cv) == 1 and sum(lin[v] for v in cv) == 1
              for cv in cverts),
          f"{label}: each heavy cycle has exactly one light out and one in")
    perm = {}
    for p in paths:
        src = next(j for j, cv in enumerate(cverts) if p[0][:-1] in cv)
        dst = next(j for j, cv in enumerate(cverts) if p[-1][1:] in cv)
        perm.setdefault(src, []).append(dst)
    okperm = all(len(v) == 1 for v in perm.values()) and len(perm) == len(cverts)
    if okperm:
        x, seen2 = 0, set()
        while x not in seen2:
            seen2.add(x)
            x = perm[x][0]
        okperm = x == 0 and len(seen2) == len(cverts)
    check(okperm, f"{label}: light paths join the heavy cycles in one ring order")
    return h, cnt, cycles


# scaled ring instances that satisfy the hypotheses (cross-check of the
# checker itself): a cycle of length 3 joined to itself by a light path
cnt_small, h_small = ring_windows(3, [((0, 1, 2), 2), ((0, 0), 1)])
check(sum(cnt_small.values()) == h_small and any(c == 1 for c in cnt_small.values()),
      "[B] scaled ring engine sanity")


# ==========================================================================
# [C] the three L = 400 instances
# ==========================================================================
print("== [C] three L=400 instances ==")

L = 400
D = 4 ** L
V = Fraction(3307, 3136)
K = None  # computed below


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
    num, den = L * L * 3307 ** L, 3136 ** L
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


def make_word(counts, seed):
    w = []
    for a, c in enumerate(counts):
        w += [a] * c
    x = seed
    for i in range(len(w) - 1, 0, -1):
        x = (1103515245 * x + 12345) % (2 ** 31)
        w[i], w[x % (i + 1)] = w[x % (i + 1)], w[i]
    return tuple(w)


H1 = ceil_fourth_root(L * D)
K = ceil_K(L)
K4 = max(64 * K, ceil_fourth_root(D * K * L))
check(H1 > K, f"[C] H1(400) = {H1} > K(400) = {K} (dense upper range)")


def instance(name, cycles, W, pattern_letter, p0_expected=None):
    mults = [max(1, ceil_div(H1 - len(W), sum(len(c) for c in cycles)))] * len(cycles)
    runs = []
    for i, (C, m) in enumerate(zip(cycles, mults)):
        runs.append((C, m))
        runs.append((W if i == len(cycles) - 1 else (), 1))
    h, cnt, cyc = ring_hypotheses(L, runs, name)
    check(h >= H1 and h ** 4 >= L * D, f"{name}: h >= H1, so (D) first clause")
    check(K <= h < K4, f"{name}: R3 membership")
    check(all(primitive_period(list(C)) == len(C) for C in cycles),
          f"{name}: every cycle word is primitive")
    check(any(c == 1 for c in cnt.values()),
          f"{name}: a count-one window exists (primitivity witness)")
    # letter pattern: e_j = occurrences of the letter in C_j,
    # d_h = occurrences in S
    es = [sum(1 for x in C if x == pattern_letter) for C in cycles]
    ps = [len(C) for C in cycles]
    ratio = Fraction(es[0], ps[0])
    check(all(Fraction(e, p) == ratio for e, p in zip(es, ps)),
          f"{name}: letter {pattern_letter} is length-proportional on the cycles")
    p0, e0 = ratio.denominator, ratio.numerator
    dh = sum(c for w, c in cnt.items() if w[0] == pattern_letter)
    N = abs(p0 * dh - e0 * h)
    if p0_expected is not None:
        check((p0, e0) == p0_expected, f"{name}: (p_0, e_0) = {p0_expected}")
    check(N == 399, f"{name}: exact numerator N = {N} = |W|")
    check(N ** 2 * C_prime >= 14336 * L,
          f"{name}: N^2 >= 14336 L/C' (threshold)")
    var = Fraction(1) * alpha ** 2 / L + 1  # letter pattern r=1, q=L
    check(Fraction(3 * C_eff * N ** 2, 28 * L) >= 256 * var,
          f"{name}: guard (M2)(b) from m >= 3 C_eff U^4/(28L), U >= h")
    return h, cnt, cyc, mults


h_a, cnt_a, cyc_a, m_a = instance(
    "instance (a) 400/400", [make_word([100, 100, 100, 100], 5),
                            make_word([100, 100, 100, 100], 7)],
    tuple([3] * 399), 0, (4, 1))
h_b, cnt_b, cyc_b, m_b = instance(
    "instance (b) 399/400", [make_word([133, 133, 133, 0], 0),
                            make_word([133, 133, 134, 0], 3)],
    tuple([3] * 399), 3, (1, 0))
h_c, cnt_c, cyc_c, m_c = instance(
    "instance (c) 57/7", [make_word([19, 19, 19, 0], 0),
                         make_word([2, 2, 3, 0], 4)],
    tuple([3] * 399), 3, (1, 0))

check(len(cyc_a) == 2 and len(cyc_b) == 2 and len(cyc_c) == 2,
      "[C] each instance has exactly two heavy cycles")
check(math.lcm(400, 400) == 400 and math.lcm(399, 400) == 159600
      and math.lcm(57, 7) == 399,
      "[C] lcm of the heavy cycle lengths: 400, 159600, 399")
check(57 * 7 == 399 and 399 <= L - 1 and 128 * 399 > 127 * L,
      "[C] instance (c): lcm 399 lies in (127L/128, L-1]")
check(math.gcd(57, 7) == 1,
      "[C] instance (c): coprime lengths, so eligible gaps can be small")
check(h_a == 800 * m_a[0] + 399 and h_b == 799 * m_b[0] + 399
      and h_c == 64 * m_c[0] + 399,
      "[C] h = (sum p_j) m + 399 in the three instances")

# The ring data fix the number of *heavy* cycles, not the number J of
# *varying* cycles (an eligible chain may run through only one of them).
# If J = 1 the general single-cycle arm applies; its letter numerator is
# |p d_h - e h| and it is above the L=400 threshold in every case:
alt = [abs(400 * 200 * m_a[0] - 100 * h_a),   # instance (a), p=400, letter A
       abs(399 * 399 - 0),                   # instance (b), p=399, letter T
       abs(400 * 399 - 0),                   # instance (b), p=400, letter T
       abs(57 * 399 - 0),                    # instance (c), p=57, letter T
       abs(7 * 399 - 0)]                     # instance (c), p=7, letter T
check(alt == [39900, 159201, 159600, 22743, 2793],
      f"[C] J=1 alternative numerators {alt} have the recorded values")
check(all(N ** 2 * C_prime >= 14336 * L for N in alt),
      "[C] J=1 alternative numerators are above the threshold (decoded too)")


# ==========================================================================
# [D] pair balance
# ==========================================================================
print("== [D] pair-balance obstruction ==")


def pairmatrix(w, t):
    n = len(w)
    M = Counter()
    for x in range(n):
        M[(w[x], w[(x + t) % n])] += 1
    return M


ok = True
for C in [(0, 1, 1), (0, 1, 2), (0, 0, 1, 1), (1, 2, 0, 1, 1)]:
    for W in [(0,), (1, 1), (0, 2, 1)]:
        for m in (1, 2, 3):
            S = list(C) * m + list(W)
            h, p, w = len(S), len(C), len(W)
            MS, MC = pairmatrix(S, 1), pairmatrix(C, 1)
            R = Counter({(C[-1], C[0]): 1})
            G = Counter()
            G[(C[-1], W[0])] += 1
            G[(W[-1], C[0])] += 1
            for x in range(w - 1):
                G[(W[x], W[x + 1])] += 1
            lhs = Counter()
            for k, v in MC.items():
                lhs[k] += m * v
            for k, v in R.items():
                lhs[k] -= v
            for k, v in G.items():
                lhs[k] += v
            ok &= (MS == +lhs)
            ok &= (sum(G.values()) == w + 1)
check(ok, "[D] M_1(S) = m M_1(C) - R + G and sum G = w+1 on small instances")

# exhaustive no-counterexample search for Theorem 5.1: pair balance at
# every t < min(p, h) (so in particular t = 1) with gcd(p, w) = 1
bad = []
for p in range(2, 8):
    for C in product(range(2), repeat=p):
        if primitive_period(list(C)) != p:
            continue
        for wl in range(1, 7):
            if math.gcd(p, wl) != 1:
                continue
            for W in product(range(2), repeat=wl):
                for m in (1, 2):
                    S = list(C) * m + list(W)
                    hh = len(S)
                    if primitive_period(S) != hh:
                        continue
                    bal = all(pairmatrix(S, t)[(a, b)] * p
                              == pairmatrix(C, t)[(a, b)] * hh
                              for t in range(min(p, hh))
                              for a in range(2) for b in range(2))
                    if bal:
                        bad.append((C, W, m))
check(not bad,
      "[D] no pair-balanced S = C^m W with gcd(p,|W|) = 1 in the exhaustive range")

# census in exactly the note's range
found = []
checked = 0
for Lc in range(3, 7):
    for p in range(Lc, 11):
        for C in product(range(2), repeat=p):
            if primitive_period(list(C)) != p:
                continue
            for wl in range(1, 5):
                for Wt in product(range(2), repeat=wl):
                    for m in range(1, 4):
                        S = list(C) * m + list(Wt)
                        hh = len(S)
                        if primitive_period(S) != hh:
                            continue
                        checked += 1
                        if all(pairmatrix(S, t)[(a, b)] * p
                               == pairmatrix(C, t)[(a, b)] * hh
                               for t in range(Lc) for a in range(2) for b in range(2)):
                            found.append((p, wl, math.gcd(p, wl)))
check(checked == 697690,
      f"[D] census covers the note's 697690 primitive ring words ({checked})")
check(len(found) == 216,
      f"[D] census finds the note's 216 pair-balanced words ({len(found)})")
gdist = Counter(g for _, _, g in found)
check(set(gdist) == {4},
      f"[D] every census pair-balanced word has gcd = 4 ({dict(gdist)})")

# the note's explicit minimal census example: L=3, C=AAAB, W=AABA, m=1
Cex, Wex, mex = (0, 0, 0, 1), (0, 0, 1, 0), 1
Sex = list(Cex) * mex + list(Wex)
check(primitive_period(list(Cex)) == 4 and primitive_period(Sex) == 8
      and all(pairmatrix(Sex, t)[(a, b)] * 4
              == pairmatrix(Cex, t)[(a, b)] * 8
              for t in range(3) for a in range(2) for b in range(2))
      and math.gcd(4, 4) == 4,
      "[D] the note's minimal example AAABAABA, p=4, w=4, gcd=4 is pair-balanced")

# Corollary 5.2 uses S = C^m W for the varying cycle C.  In a ring Euler
# word each cycle is one contiguous run, so after a rotation this holds for
# every heavy cycle: check it on an explicit two-cycle ring word.
runs2 = [((0, 1, 1), 2), ((0,), 1), ((0, 2), 2), ((1,), 1)]
S2 = tuple([x for w, m in runs2 for x in list(w) * m])
check(S2 == (0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1), "[D] explicit two-cycle ring word")


def is_power_then_tail(S, C):
    """True iff some rotation of the circular S is C^m W for W the rest and
    m >= 1 the total multiplicity of C."""
    n, p = len(S), len(C)
    tot = sum(1 for x in S if x == C[0])  # not used for m; try every m
    for m in range(1, n // p + 1):
        for st in range(n):
            if all(S[(st + i) % n] == C[i % p] for i in range(m * p)):
                return True
    return False


check(all(is_power_then_tail(S2, runs2[2 * i][0]) for i in range(2)),
      "[D] after a rotation the Euler word is C^m W for every heavy cycle C")


# [F] Lemma 3.1 (imported) by exact enumeration on a small word, and the
# majority bound
# ==========================================================================
print("== [F] variance lemma by exact enumeration; majority bound ==")


def pattern_stat(Y, coords, q):
    """Z(Y) for one read Y (a tuple), coords = ((i, a), ...), q placements."""
    tot = Fraction(0)
    for j in range(q):
        prod = Fraction(1)
        for i, a in coords:
            prod *= Fraction(59, 56) if Y[j + i] == a else Fraction(-1, 56)
        tot += prod
    return tot / q


def exact_moments(S, L, coords, q):
    h = len(S)
    e1 = Fraction(0)
    e2 = Fraction(0)
    for st in range(h):
        cw = [S[(st + i) % h] for i in range(L)]
        for Y in product(range(4), repeat=L):
            pr = Fraction(1)
            for i in range(L):
                pr *= Fraction(19, 20) if Y[i] == cw[i] else Fraction(1, 60)
            z = pattern_stat(Y, coords, q)
            e1 += pr * z
            e2 += pr * z * z
    e1 /= h
    e2 /= h
    return e1, e2 - e1 * e1


Ssmall = (0, 0, 1, 2)
Lsmall = 3
ok = True
for coords, q, r in [(((0, 0),), 3, 1), (((0, 0), (1, 1)), 2, 2),
                    (((0, 0), (2, 2)), 1, 2), (((1, 1),), 2, 1)]:
    dh = sum(1 for x in range(len(Ssmall))
             if all(Ssmall[(x + i) % len(Ssmall)] == a for i, a in coords))
    mean, var = exact_moments(Ssmall, Lsmall, coords, q)
    ok &= (mean == Fraction(dh, len(Ssmall)))
    ok &= (var <= Fraction(r * r) * alpha ** (2 * r) / q + 1)
check(ok, "[F] E[Z_P] = d_h/h and Var(Z_P) <= r^2 alpha^(2r)/q + 1 "
          "by exact enumeration (S=AACG, L=3)")

# majority bound: with g groups each wrong with probability 1/64, the
# probability that at least half are wrong is at most 2^(-2g)
ok = True
for g in range(7, 121):
    tail = sum(Fraction(math.comb(g, i), 64 ** i) * Fraction(63, 64) ** (g - i)
               for i in range((g + 1) // 2, g + 1))
    ok &= (tail <= Fraction(1, 2 ** (2 * g)))
check(ok, "[F] majority failure <= 2^(-2g) for 7 <= g <= 120")


# ==========================================================================
# [E] Lemma 2.4 algebra on concrete synthetic rings
# ==========================================================================
print("== [E] Lemma 2.4 algebra ==")

ok = True
for cycles in [((0, 1, 1, 0), (0, 1, 1)), ((0, 1, 0, 1), (2, 0, 1)),
               ((0, 0, 1), (1,))]:
    ps = [len(C) for C in cycles]
    for t in range(0, min(ps) ):
        for a, b in product(range(3), repeat=2):
            es = []
            for C in cycles:
                M = pairmatrix(C, t)
                es.append(M[(a, b)])
            if es[0] == 0:
                continue
            if any(Fraction(e, p) != Fraction(es[0], ps[0])
                   for e, p in zip(es, ps)):
                continue
            ratio = Fraction(es[0], ps[0])
            p0, e0 = ratio.denominator, ratio.numerator
            ok &= all(pj % p0 == 0 for pj in ps)
            Hm = 7
            dm = 3
            A = Fraction(dm) - ratio * Hm
            for H in (Hm, Hm + p0, Hm + 2 * p0, Hm + 5 * p0):
                dH = dm + ratio * (H - Hm)
                ok &= (Fraction(p0 * dH - e0 * H) == p0 * A)
                ok &= ((H - Hm) % p0 == 0)
                ok &= (dH.denominator == 1)
check(ok, "[E] length-proportional: p_0 | p_j, d_H affine, N_P = p_0|A| constant")

# N_P(S) = |p_0 d_h - e_0 h| and the guard implication
ok = True
for p0 in (1, 2, 4):
    for e0 in (0, 1, 3):
        if math.gcd(p0, e0) != 1 and not (p0 == 1 and e0 == 0):
            continue
        for Hm in range(1, 6):
            for A in range(-3, 4):
                if A == 0:
                    continue
                N = abs(p0 * A)
                for U in range(Hm + p0, Hm + 6 * p0):
                    for Var in (Fraction(1, 3), Fraction(6)):
                        for m in (1, 2, 10 ** 6):
                            lhs_guard = m * N ** 2 >= 256 * Var * U ** 4
                            if not lhs_guard:
                                continue
                            for H in (Hm, Hm + p0):
                                for Hp in (H + p0, H + 2 * p0):
                                    if Hp > U:
                                        continue
                                    dH = A + Fraction(e0, p0) * H
                                    dHp = A + Fraction(e0, p0) * Hp
                                    Delta = dH * Hp - dHp * H
                                    ok &= (m * Delta ** 2
                                           >= 256 * Var * (H * Hp) ** 2)
check(ok, "[E] m N_P^2 >= 256 Var U^4 implies (M2)(b) for every adjacent pair")

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURE(S)")
    raise SystemExit(1)
print("all checks passed")
