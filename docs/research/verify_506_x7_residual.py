#!/usr/bin/env python3
"""Exact verifier for docs/research/x7-residual-506.md (#506 milestone 2, leaf O1).

Standard library only; integers and Fractions only; no floating point in any
decision.  Checks:

[A] The span-p arm constants: K' = 2^14, the least absorption constant
    C' = 1252698796, c_7' = 105000 C', the scheduling inequality
    125 c_7' < 2^4148, the variance factor at q >= L/128, the Chebyshev
    budget and the rounding margin.
[B] The explicit (D)-guard arithmetic: C = 122880 suffices for the training
    guard on R3 (h >= K), and D <= n/4 gives LD <= nL/4; C_Q(1) >= 122880.
[C] Pattern obstructions: for p > floor(L/2) every length-floor(L/2) word
    has period p vacuously (so the W-lemma hypothesis fails); the placement
    count q = L-p is < L/2; the full-window pattern variance 4^L is too large;
    the large-gap branch condition p^2 >= L V^L is exactly what the residual
    violates; and on finite instances the annihilation equivalence (a pattern
    kills every L-window of a p-periodic word at every placement iff it does
    not occur in the p-periodic word).
[D] The count-one-word pinning obstruction: u = 1/(64U) cannot resolve
    1/h from 1/(h+1); the sharp u = 1/(64U^2) forces C >= 12288 V^L L a / t.
[E] The L=400 single-period family: exact multiplicity formula, heavy/light
    masses, lap difference, the (D) instance and its not-(D) sibling, the
    R3/K4 checks, arm coverage (lcm 201 <= 127*400/128); and the full
    L=18 analogue: support, ring shape, mismatch pattern, constancy of d over
    every removable lap, d >= 1, no cycle match.
[F] Census: the merged (D) rows at a few (L,h), the not-(D) census at
    L = 2..6 (new), and the arm mechanism on every residual truth at L = 3,
    h = 9.

Finite checks are evidence for the listed instances and constants only; the
all-parameter statements are proved in the note.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd

FAILURES = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        print(f"[FAIL] {msg}")
        FAILURES.append(msg)


V = Fraction(3307, 3136)
A_, C_, G_, T_ = 0, 1, 2, 3

# ---------------------------------------------------------------------------
# [A] Span-p arm constants
# ---------------------------------------------------------------------------
print("== [A] span-p arm constants ==")

Kp = 2 ** 14


def least_abs(K):
    need = 56 * (2 ** 14) * K + 7
    return -(-need // 12)


Cp = least_abs(Kp)
check(Cp == 1252698796, f"[A] C' = least C with 12C - 56*2^14*K' >= 7 is {Cp}")
check(12 * Cp - 56 * (2 ** 14) * Kp >= 7, "[A] absorption holds at C'")
check(12 * (Cp - 1) - 56 * (2 ** 14) * Kp < 7, "[A] C' is minimal")
c7p = 105000 * Cp
C0p = 52500 * Cp
check(c7p == 131533373580000, f"[A] c_7' = 105000 C' = {c7p}")
check(125 * c7p < 2 ** 4148, "[A] 125 c_7' < 2^4148 (schedulable by the c_q route)")
check(C0p == 65766686790000, f"[A] C_0,7' = 52500 C' = {C0p}")
check(max(626502316, Cp) == Cp, "[A] effective Q=2 constant is C' (dominates C_Q(2))")

# variance factor: q >= L/128 implies 16/q + d^2/q^2 <= K' d^2/L
ok = True
for L in range(400, 2001):
    q0 = -(-L // 128)
    for d in (1, 2, 3, 7, 10, 50):
        if Fraction(16, q0) + Fraction(d * d, q0 * q0) > Fraction(Kp * d * d, L):
            ok = False
            print("  variance fails", L, d)
            break
    if not ok:
        break
check(ok, "[A] 16/q + d^2/q^2 <= 2^14 d^2/L for q >= L/128, L=400..2000")

# Chebyshev budget with m >= 2^14 K' U^4/L
ok = True
for L in range(400, 2001):
    q0 = -(-L // 128)
    # 256 U^4 (16/q + d^2/q^2) / (m d^2) at d=1, m = 2^14 K' U^4/L
    val = Fraction(256 * L * (Fraction(16, q0) + Fraction(1, q0 * q0)), (2 ** 14) * Kp)
    if val > Fraction(1, 64):
        ok = False
        print("  chebyshev fails", L, val)
        break
check(ok, "[A] Chebyshev failure <= 1/64 for m >= 2^14 K' U^4/L")

# rounding margin: |d/z - h| <= h^2/(8 U^2) <= 1/8 < 1/2 for U >= h >= 2
check(all(Fraction(h * h, 8 * U * U) <= Fraction(1, 8) for U in range(2, 200) for h in range(2, U + 1)),
      "[A] h^2/(8U^2) <= 1/8 for U >= h >= 2 (rounding margin)")
check(all(Fraction(1, 2) ** (2 * (u + 4)) <= Fraction(1, 2) ** (u + 4) for u in range(3, 200)),
      "[A] majority failure 2^{-2g} <= 2^{-u-4}, g=u+4")
check(2 <= 2 * 1, "[A] pattern degree r=2 <= 2Q at Q=1")
check(12 * Cp - 56 * (2 ** 14) * Kp >= 7, "[A] effective absorption at K_eff = K' = 2^14")
check(all(127 * L // 128 <= L - 1 for L in range(128, 2001)),
      "[A] L >= 128: 127L/128 <= L-1 (pattern fits)")
# Remark 5.1: eligibility bounds
check(Fraction(9, 8) * Fraction(64, 63) == Fraction(8, 7) and 1 - Fraction(1, 7) == Fraction(6, 7),
      "[A] Remark 5.1: H/h <= 8/7 gives kp/h <= 1/7")
check(Fraction(7, 8) * Fraction(64, 65) == Fraction(56, 65) and 1 - Fraction(56, 65) == Fraction(9, 65),
      "[A] Remark 5.1: H/h >= 56/65 gives |k|p/h <= 9/65")

# ---------------------------------------------------------------------------
# [B] Explicit (D) guard
# ---------------------------------------------------------------------------
print("== [B] explicit (D) guard on R3 ==")
Cguard = 122880
ok = True
for t in range(3, 201):
    for L in range(2, 1001):
        if Cguard * t * L < 49152 * (t + 2 * L + 8):
            ok = False
            print("  guard fails", t, L)
            break
    if not ok:
        break
check(ok, "[B] 122880 t L >= 49152 (t+2L+8), t>=3, L=2..1000")
check(122880 * 3 * 2 == 49152 * (3 + 4 + 8), "[B] equality at the corner (t,L)=(3,2)")
check(9939628 >= Cguard, "[B] C_Q(1) = 9939628 >= 122880 (existing constant covers the guard)")
# D <= n/4 gives dense work LD <= nL/4 and O(D) = O(n) memory
check(all(L * D <= (n * L) // 4 for n in (4, 8, 400, 100000) for L in (2, 3, 10, 400)
          for D in [4 ** L] if D <= n // 4),
      "[B] D <= n/4 implies L D <= n L/4 on checked rows")

# ---------------------------------------------------------------------------
# [C] Pattern obstructions
# ---------------------------------------------------------------------------
print("== [C] pattern obstructions ==")
ok = True
for L in range(2, 2001):
    W = L // 2
    for p in range(W + 1, L):
        for i in range(0, W):
            if i + p < W:
                ok = False
                print("  nonvacuous", L, p, i)
                break
        if not ok:
            break
    if not ok:
        break
check(ok, "[C] p > floor(L/2): every length-W word has period p vacuously (L=2..2000)")

ok = True
for L in range(2, 2001):
    W = L // 2
    for p in range(W + 1, L):
        if 2 * p <= W - 1:
            ok = False
            print("  W-lemma", L, p)
check(ok, "[C] p > floor(L/2) gives 2p > W-1 (W-lemma hypothesis fails)")

ok = True
for L in range(2, 2001):
    for p in range(L // 2 + 1, L):
        q = L - p
        if not Fraction(1, q) > Fraction(2, L):
            ok = False
check(ok, "[C] span p > L/2 gives q = L-p < L/2, so 1/q > 2/L (variance factor)")

# full-window pattern: R^2 = 4^L = D; need m >= 16384 D U^4/d^2 >= 4096 n U^4 if D <= n/4
# full-window pattern: R^2 = 4^L = D, so a group needs m >= 16384 D U^4.
# With U the branch ceiling, n < 16 C U^4 t / L, so m <= n forces
# 16384 D L < 16 C t.  On R3 at L=400 this fails for every t below 2^780.
ok = True
Csp = 2 ** 31
for t in (3, 100, 2 ** 100, 2 ** 700):
    if not (16384 * (4 ** 400) * 400 > 16 * Csp * t):
        ok = False
check(ok, "[C] full-window pattern is impossible for t <= 2^700 on R3 at L=400")

# span-p pattern: the required design constant at q = L/128 stays bounded,
# while at q = 1 it grows with L
def Creq(L, q, u=3):
    return Fraction(32768 * (u + 4) * L * (16 * q + 1), u * q * q)
check(all(Creq(L, -(-L // 128)) <= 2 ** 30 for L in range(400, 3001)),
      "[C] span-p arm at q >= L/128 needs C <= 2^30 (u=3, L=400..3000)")
check(all(Creq(L, 1) >= 10 ** 6 * L for L in range(400, 3001)),
      "[C] span-p arm at q = 1 needs C >= 10^6 L (grows with L)")
# large-gap: the residual intermediate p has p^2 < L V^L, so the branch's
# guard Delta^2 >= L V^L (Delta = p for a single cycle) cannot hold
check(Fraction(25 * 25) < 49 * V ** 49, "[C] least intermediate instance L=49, p=25: 25^2 < 49 V^49")


# annihilation equivalence on finite instances
def occurs_in(W, pat):
    m = len(W)
    for j in range(m):
        if all(W[(j + o) % m] == a for (o, a) in pat):
            return True
    return False


def edge_matches(W, pat, s, L):
    p = len(W)
    edge = [W[(s + i) % p] for i in range(L)]
    b = max(o for o, _ in pat)
    for j in range(0, L - b):
        if all(edge[j + o] == a for (o, a) in pat):
            return True
    return False


ok = True
for p in (3, 4, 5):
    W = [0] * (p - 1) + [1]
    for L in (p + 1, p + 2, 2 * p):
        pats = []
        for r in (1, 2):
            for offs in combinations(range(0, p), r):
                offs = tuple(o - min(offs) for o in offs)
                for letters in range(2 ** r):
                    pat = tuple((offs[i], (letters >> i) & 1) for i in range(r))
                    pats.append(pat)
        for pat in pats:
            occ = occurs_in(W, pat)
            allkilled = not any(edge_matches(W, pat, s, L) for s in range(p))
            if occ == allkilled:  # occ True must give allkilled False
                ok = False
                print("  equivalence fails", p, L, pat, occ, allkilled)
                break
        if not ok:
            break
    if not ok:
        break
check(ok, "[C] finite annihilation equivalence: kills every edge iff not in W-infinity")

# ---------------------------------------------------------------------------
# [D] Count-one pinning obstruction
# ---------------------------------------------------------------------------
print("== [D] count-one pinning obstruction ==")
check([U for U in range(2, 1000) if Fraction(1, 64 * U) < Fraction(1, 2 * U * U)] == list(range(2, 32)),
      "[D] 1/(64U) < 1/(2U^2) exactly for U < 32")
# sharp u: n1 >= 12288 V^L U^4 a; with n <= C U^4 t / L: C >= 12288 V^L L a / t
val400 = Fraction(768) * V ** 400 * 400 * (3 + 800 + 8) / 3
check(val400 > 10 ** 16, f"[D] at L=400,t=3 the pinning constant exceeds 10^16 ({float(val400):.3g} by float, exact Fraction stored)")
ok = True
for L in range(2, 400):
    f1 = V ** L * L * (3 + 2 * L + 8)
    f2 = V ** (L + 1) * (L + 1) * (3 + 2 * (L + 1) + 8)
    if not f2 > f1:
        ok = False
        print("  not growing", L)
        break
check(ok, "[D] 12288 V^L L a/t is strictly increasing (so no L-independent bound)")

# ---------------------------------------------------------------------------
# [E] The L=400 single-period family
# ---------------------------------------------------------------------------
print("== [E] L=400 family and the L=18 analogue ==")


def isqrt_ceil_quartic(x):
    lo, hi = 0, 1
    while hi ** 4 < x:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


def Kband(L):
    num = L * L * 3307 ** L
    den = 3136 ** L
    lo, hi = 0, 10 ** 400
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * den >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


L = 400
p = 201
q = L - p
g = L - 1
D = 4 ** L
H1 = isqrt_ceil_quartic(L * D)
check(H1 ** 4 >= L * D and (H1 - 1) ** 4 < L * D, "[E] H1 = least H with H^4 >= L 4^L")
m0 = max(-(-(H1 - g) // p), -(-(L + 2 * p - 1) // p))
h0 = p * m0 + g
check(h0 ** 4 >= L * D, "[E] (D) instance h0: h0^4 >= 400*4^400")
check((h0 - p) ** 4 < L * D, "[E] h0 is the least family member meeting (D)'s first clause")
h1 = h0 - p
check(h1 ** 4 < L * D, "[E] not-(D) sibling h1 = h0 - 201: h1^4 < 400*4^400")
K = Kband(L)
K4 = max(64 * K, isqrt_ceil_quartic(D * K * L))
check(K <= h1 < K4 and K <= h0 < K4, "[E] both instances lie in R3 = {K <= h < K4}")
check(Fraction(D * L, h1 ** 4) > 1, "[E] D L / h1^4 > 1 (not-(D) but D <= n/4 at C t >= 4)")
check(Fraction(D * L, h1 ** 4) < Fraction(4, 3), "[E] D L / h1^4 < 4/3 (D <= n/4 for C t >= 4)")
check(p <= 127 * L // 128, "[E] p = 201 <= 127*400/128 = 396 (arm covers)")
check(32 * h1 * max(p, 2 * (L - 1)) <= h1 * (h1 + p),
      "[E] Sec. 3.5: 32 U max(p,ell) <= h(h+p) at U=h for the L=400 family")
check(q >= -(-L // 128), "[E] q = 199 >= ceil(400/128) = 4")

# multiplicity formula: residues 0..p-q get m-1, residues p-q+1..p-1 get m-2
for m in (4, 5, 10, m0):
    heavy = (p - q + 1) * (m - 1) + (q - 1) * (m - 2)
    check(heavy == p * (m - 1) - (q - 1) == p * m - L + 1, f"[E] heavy mass formula at m={m if m < 100 else 'm0'}")
    check(2 * (L - 1) + heavy == p * m + g, f"[E] heavy + light = h at m={m if m < 100 else 'm0'}")


def rotations(v, h):
    mask = (1 << (2 * h)) - 1
    return [((v << (2 * s)) | (v >> (2 * (h - s)))) & mask if s else v for s in range(h)]


def windows_key(v, h, L):
    mask = (1 << (2 * L)) - 1
    ext = v | (v << (2 * h))
    return tuple(sorted((ext >> (2 * i)) & mask for i in range(h)))


def windows_counts(S, L):
    h = len(S)
    SS = S + S
    cnt = Counter()
    for i in range(h):
        cnt[SS[i:i + L]] += 1
    return cnt


def heavy_cycles(cnt):
    """Cycle vertex lists of the heavy functional graph (rho shapes allowed)."""
    succ = {}
    for w, c in cnt.items():
        if c >= 2:
            u, v = w[:-1], w[1:]
            assert u not in succ or succ[u] == v, "heavy out not functional"
            succ[u] = v
    cycles = []
    done = set()
    for st in list(succ):
        if st in done:
            continue
        path = []
        pos = {}
        x = st
        while x in succ and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = succ[x]
        if x in pos:
            cycles.append(path[pos[x]:])
        done.update(path)
    return cycles


def euler_word(cnt):
    adj = defaultdict(list)
    for w in cnt:
        adj[w[:-1]].append(w)
    start = next(iter(cnt))
    rem = dict(cnt)
    stack = [(start[:-1], None)]
    trail = []
    while stack:
        u, e = stack[-1]
        while adj[u] and rem[adj[u][-1]] == 0:
            adj[u].pop()
        if adj[u]:
            w = adj[u][-1]
            rem[w] -= 1
            stack.append((w[1:], w))
        else:
            stack.pop()
            if e is not None:
                trail.append(e)
    trail.reverse()
    assert len(trail) == sum(cnt.values()), "short Euler trail"
    for i in range(len(trail)):
        assert trail[i][1:] == trail[(i + 1) % len(trail)][:-1], "not a circuit"
    return [w[0] for w in trail]


def arm_mechanism(S, L):
    """Return (P, p, d, kmax, covered) after the constructive checks."""
    h = len(S)
    cnt = windows_counts(S, L)
    cycles = heavy_cycles(cnt)
    P = sorted(len(c) for c in cycles)
    l0 = 1
    for x in P:
        l0 = l0 // gcd(l0, x) * x
    if l0 > 127 * L // 128 or l0 > L - 1:
        return P, l0, None, None, False
    cyc_edges = set()
    for cyc in cycles:
        for vtx in cyc:
            for w, c in cnt.items():
                if w[:-1] == vtx and c >= 2:
                    cyc_edges.add(w)
    kmax = min(cnt[w] for w in cyc_edges) - 1
    cH = dict(cnt)
    for w in cyc_edges:
        cH[w] -= kmax
    T = euler_word(cH)
    assert len(T) == sum(cH.values())
    assert any(T[i] != T[(i + l0) % len(T)] for i in range(len(T))), "T is p-periodic"
    mis = next(i for i in range(len(T)) if T[i] != T[(i + l0) % len(T)])
    a, b = T[mis], T[(mis + l0) % len(T)]
    ds = []
    for k in range(kmax + 1):
        ck = dict(cnt)
        for w in cyc_edges:
            ck[w] -= k
        ds.append(sum(c for w, c in ck.items() if w[0] == a and w[l0] == b))
    assert len(set(ds)) == 1 and ds[0] >= 1, "d not constant or zero"
    assert all(not (w[0] == a and w[l0] == b) for w in cyc_edges), "cycle edge matches"
    return P, l0, ds[0], kmax, True


# L=18 analogue of the single-period family from the merged note
L18, p18, m18, g18 = 18, 12, 7, 17
B18 = [A_] * (p18 - 1) + [C_]
S18 = []
for _ in range(m18):
    S18 += B18
S18 += [G_] * g18
S18 = tuple(S18)
P18, l018, d18, kmax18, cov18 = arm_mechanism(S18, L18)
check(P18 == [12] and l018 == 12 and cov18, "[E] L=18 analogue: P={12}, lcm 12 <= 127*18/128")
check(d18 >= 1 and kmax18 == m18 - 3, f"[E] L=18 analogue: d={d18} constant over k=0..{kmax18}")
cnt18 = windows_counts(S18, L18)
check(sorted(Counter(c for w, c in cnt18.items() if c >= 2).items()) == [(m18 - 2, 5), (m18 - 1, 7)],
      "[E] L=18 analogue heavy multiplicities {m-2, m-1}")

# Remark 2.2: the single letter G avoids the 12-periodic word and d = 17
W12 = [A_] * (p18 - 1) + [C_]
check(all(W12[(j) % p18] != G_ for j in range(p18)), "[E] G does not occur in the 12-periodic word")
cnt18b = windows_counts(S18, L18)
cyc18 = set()
for cyc in heavy_cycles(cnt18b):
    for vtx in cyc:
        for w, cc in cnt18b.items():
            if w[:-1] == vtx and cc >= 2:
                cyc18.add(w)
ds = []
for k in range(kmax18 + 1):
    ck = dict(cnt18b)
    for w in cyc18:
        ck[w] -= k
    ds.append(sum(c for w, c in ck.items() if w[0] == G_))
check(len(set(ds)) == 1 and ds[0] == g18, f"[E] Remark 2.2: d = {ds[0]} constant for the span-0 pattern")

# ---------------------------------------------------------------------------
# [F] Census
# ---------------------------------------------------------------------------
print("== [F] census ==")


def periods_of(key, L):
    cnt = Counter(key)
    succ = {}
    for w, c in cnt.items():
        if c >= 2:
            o = w & ((1 << (2 * (L - 1))) - 1)
            i = w >> 2
            assert o not in succ or succ[o] == i, "heavy functional violated"
            succ[o] = i
    seen = set()
    P = set()
    for st in list(succ):
        if st in seen:
            continue
        path = []
        pos = {}
        x = st
        while x in succ and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = succ[x]
        if x in pos:
            P.add(len(path) - pos[x])
        seen.update(path)
    return P


def lcmset(P):
    r = 1
    for x in P:
        r = r // gcd(r, x) * x
    return r


def Kdense(L):
    n = (L * L) * (3307 ** L)
    d = 3136 ** L
    k = 0
    while k * k * d < n:
        k += 1
    return k


# (D) rows: totals and residuals from the merged note
EXPECTED = {(2, 8): (1164, 24), (2, 10): (2334, 264), (3, 9): (23212, 12), (4, 9): (28880, 0)}
arm_rows = []
for (L, h), (exp_total, exp_res) in sorted(EXPECTED.items()):
    spec = defaultdict(list)
    for v in range(4 ** h):
        rots = rotations(v, h)
        if rots[0] != min(rots):
            continue
        spec[windows_key(v, h, L)].append((v, len(set(rots)) == h))
    total = 0
    residual = 0
    rp = Counter()
    for key, prims in spec.items():
        if len(prims) != 1 or not prims[0][1]:
            continue
        word = prims[0][0]
        if not (h ** 4 >= L * (4 ** L) and h * h * (3136 ** L) >= (L * L) * (3307 ** L)):
            continue
        total += 1
        P = periods_of(key, L)
        A = (len(P) == 0)
        B = (lcmset(P) <= L // 2)
        E = all(x * x * (3136 ** L) >= L * (3307 ** L) for x in P)
        Cinf = all(4 * x + 2 <= L for x in P)
        if not (A or B or E or Cinf):
            residual += 1
            rp[tuple(sorted(P))] += 1
            arm_rows.append((L, h, word, tuple(sorted(P))))
    check(total == exp_total and residual == exp_res,
          f"[F] (D) census L={L} h={h}: total {total} (expect {exp_total}), residual {residual} (expect {exp_res})")
check(sorted((L, h, P) for (L, h, _, P) in arm_rows) ==
      [(2, 8, (1, 2))] * 24 + [(2, 10, (1, 2))] * 240 + [(2, 10, (1, 3))] * 24 + [(3, 9, (1, 2))] * 12,
      "[F] residual (L,h,P) multiset (L=2: {1,2}; L=3: {1,2})")

# mechanism on every residual truth at L=3, h=9 (the arm covers all 12)
covered = 0
for (L, h, word, P) in arm_rows:
    if (L, h) != (3, 9):
        continue
    # the canonical representative word itself (base-4 digits, length h)
    S = tuple((word >> (2 * (h - 1 - i))) & 3 for i in range(h))
    enc = lambda w: sum(x * (4 ** (L - 1 - i)) for i, x in enumerate(w))
    assert windows_key(word, h, L) == tuple(sorted(enc(w) for w in windows_counts(S, L).elements()))
    P2, l0, d, kmax, cov = arm_mechanism(S, L)
    assert P2 == list(P) and cov
    covered += 1
check(covered == 12, "[F] L=3 h=9: all 12 residual truths pass the arm mechanism check")

# L=2 residual truths are outside the arm's span (p >= L)
notcov = 0
for (L, h, word, P) in arm_rows:
    if (L, h) != (2, 8):
        continue
    S = tuple((word >> (2 * (h - 1 - i))) & 3 for i in range(h))
    P2, l0, d, kmax, cov = arm_mechanism(S, L)
    assert P2 == list(P) and not cov
    notcov += 1
check(notcov == 24, "[F] L=2 h=8: none of the 24 residual truths is arm-covered (p >= L)")

# not-(D) census: exact counts over all canonical primitive words, h = L..K+2
NOTD = {
    (2, 2): (6, {(): 6}),
    (3, 3): (20, {(): 20}),
    (4, 4): (60, {(): 60}), (4, 5): (204, {(): 204}),
    (5, 5): (204, {(): 204}), (5, 6): (670, {(): 670}),
    (5, 7): (2340, {(1,): 12, (): 2328}), (5, 8): (8160, {(1,): 48, (): 8112}),
    (6, 6): (670, {(): 670}), (6, 7): (2340, {(): 2340}),
    (6, 8): (8160, {(1,): 12, (): 8148}),
    (6, 9): (29120, {(1,): 48, (): 29060, (2,): 12}),
    (6, 10): (104754, {(1,): 192, (): 104514, (2,): 36, (3,): 12}),
}
for L in sorted({x[0] for x in NOTD}):
    K = Kdense(L)
    for h in range(L, K + 3):
        spec = defaultdict(list)
        for v in range(4 ** h):
            rots = rotations(v, h)
            if rots[0] != min(rots):
                continue
            spec[windows_key(v, h, L)].append(len(set(rots)) == h)
        tot = 0
        notD = 0
        ndP = Counter()
        for key, prims in spec.items():
            if len(prims) != 1 or not prims[0]:
                continue
            tot += 1
            P = periods_of(key, L)
            Dh = (h ** 4 >= L * (4 ** L) and h * h * (3136 ** L) >= (L * L) * (3307 ** L))
            if not Dh:
                notD += 1
                ndP[tuple(sorted(P))] += 1
        exp = NOTD.get((L, h))
        if exp is None:
            check(notD == 0, f"[F] not-(D) census L={L} h={h}: none")
        else:
            check(notD == exp[0] and dict(ndP) == exp[1],
                  f"[F] not-(D) census L={L} h={h}: {notD} truths, P sets {dict(ndP)}")

# ---------------------------------------------------------------------------
print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURES")
    raise SystemExit(1)
print("all checks passed")
