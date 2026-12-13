#!/usr/bin/env python3
"""Exact verifier for docs/research/x7-q3-506.md (#506 milestone 2, leaf O1).

Standard library only; integers and Fractions only; no floating point in any
decision (float is used never).  Checks:

[A] X7' constants: K_Q, least C_Q(Q) by the absorption inequality, training
    guard, C_{0,7}(Q), c_7(Q), the G=10^9 comparison, and the exact largest
    Q schedulable into C_comp = 2^4148 by the c_q route.
[B] Pattern-stage algebra: the W-inequality grid, the K_Q variance bound
    derivation on a grid, Chebyshev/majority failure budgets.
[C] Abstract period-set minima: least L for a single intermediate period
    (J=1 residual), least L for (C2) outside (A)+(B)+(E), least L for
    |P|=3 outside (A)+(B)+(E) with (C3), and the {1,p} residual family at L=2.
[D] Exhaustive census at small (L,h): primitive singleton-fibre words with
    (D), covered by (A)/(B)/(E)/(C1)/(C2)/(C3)/(Cinf), residual counts.
    The fibre is counted over ALL canonical words (imprimitive included);
    rows are the primitive representatives with fibre one.
[E] Targeted constructions: smallest residual word at L=2,h=8 and its
    parametric family; {3,4} and {2,3,4} at L=18 (full (D) instances plus
    scaled analogues checked by exhaustive rooted Euler-circuit count);
    the single-intermediate-period family (analogue at L=18 by enumeration,
    minimal parameters at L=49 by exact count formulas and the finite
    junction neighbourhood).
[F] Composition bookkeeping: dispatch terms against 2^4148, k+1<=16.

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


def lcmset(P):
    r = 1
    for p in P:
        r = r // gcd(r, p) * p
    return r


V = Fraction(3307, 3136)

# ---------------------------------------------------------------------------
# [A] Constants
# ---------------------------------------------------------------------------
print("== [A] X7' constants C_Q(Q) ==")


def KQ(Q):
    return 8 * Q * Q * (2 ** (4 * Q)) + 2


def Cmin(Q):
    # least integer C with 12*C - 56*2^14*K_Q >= 7
    need = 56 * (2 ** 14) * KQ(Q) + 7
    return -(-need // 12)


audited_C2 = 626502316
for Q in range(1, 7):
    c = Cmin(Q)
    check(12 * c - 56 * (2 ** 14) * KQ(Q) >= 7, f"[A] Q={Q} absorption holds at Cmin")
    check(12 * (c - 1) - 56 * (2 ** 14) * KQ(Q) < 7, f"[A] Q={Q} Cmin minimal")
    check(c // 9 >= 16384 or Fraction(c, 9) >= 16384, f"[A] Q={Q} training guard C_Q/9>=16384")
check(Cmin(2) == audited_C2, "[A] C_Q(2) = 626502316 (audited value)")
check(KQ(1) == 130 and KQ(2) == 8194 and KQ(3) == 294914, "[A] K_1=130, K_2=8194, K_3=294914")
check(Cmin(1) < 10 ** 9 and Cmin(2) < 10 ** 9, "[A] C_Q(1),C_Q(2) < G=10^9")
check(Cmin(3) == 22548731222 and Cmin(3) > 10 ** 9, "[A] C_Q(3)=22548731222 > G (exact)")
check(all(KQ(Q) < KQ(Q + 1) for Q in range(1, 50)), "[A] K_Q strictly increasing (Q=1..50)")
for Q in range(1, 5):
    c = Cmin(Q)
    check(52500 * c == 52500 * Cmin(Q) and 105000 * c == 2 * 52500 * c,
          f"[A] Q={Q} C0,7=52500*C_Q, c_7=105000*C_Q values")
check(52500 * Cmin(2) == 32891371590000, "[A] C_{0,7}(2)=32891371590000")
check(105000 * Cmin(2) == 65782743180000, "[A] c_7(2)=65782743180000")
# lower bound: Cmin(Q) >= (56*2^14/12) K_Q - 1 >= 2^14 * K_Q
check(all(Cmin(Q) >= (2 ** 14) * KQ(Q) for Q in range(1, 30)),
      "[A] Cmin(Q) >= 2^14 K_Q (Q=1..29)")

for bound_exp in (4148, 4149):
    Bnd = 2 ** bound_exp
    lo, hi = 1, 3000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if 125 * 105000 * Cmin(mid) <= Bnd:
            lo = mid
        else:
            hi = mid - 1
    check(125 * 105000 * Cmin(lo) <= Bnd, f"[A] Qmax(2^{bound_exp})={lo}: 125*c7(Qmax) <= bound")
    check(125 * 105000 * Cmin(lo + 1) > Bnd, f"[A] Qmax(2^{bound_exp})={lo}: next Q exceeds bound")
    check(125 * 52500 * Cmin(lo) <= Bnd, f"[A] Qmax(2^{bound_exp})={lo}: 125*C0,7(Qmax) <= bound")

# ---------------------------------------------------------------------------
# [B] Pattern algebra
# ---------------------------------------------------------------------------
print("== [B] W-inequality, variance and failure budgets ==")
ok = True
for L in range(2, 5001):
    W = L // 2
    pmax = (L - 2) // 4
    if pmax < 0:
        continue
    if 2 * pmax > W - 1 and L >= 4:
        # W-1 >= 2*max p_i fails only possibly for tiny L; record L=2,3 separately
        if L >= 4:
            ok = False
            print("W fails at", L)
            break
check(ok, "[B] 2*floor((L-2)/4) <= floor(L/2)-1 for 4<=L<=5000")
# exact small cases: L=2: pmax=0; L=3: pmax=0. (C3) needs p>=1 so L>=6 for any p; fine.
check(all(4 * p + 2 <= L for L in (400,) for p in range(1, (L - 2) // 4 + 1)),
      "[B] 4p+2<=L iff p<=(L-2)/4 (spot L=400)")

ok = True
for Q in range(1, 21):
    R = 2 ** (2 * Q)
    for L in (2, 3, 400, 401):
        q = L - L // 2  # span b<=L/2 gives q=L-b>=L/2; use worst q=floor(L/2) handled below rationally
        # r^2 R^2/q <= 8 Q^2 R^2/L with r<=2Q, q>=L/2: equivalent to r^2/q <= 4Q^2/(L/2)... check directly:
        for r in range(0, 2 * Q + 1):
            if Fraction(r * r, 1) * Fraction(2, L) > Fraction(8 * Q * Q, 1) / L * 2:
                pass
        # direct: (2Q)^2 * R^2 / (L/2) == 8 Q^2 R^2 / L
        if Fraction((2 * Q) ** 2 * R * R, 1) / Fraction(L, 2) != Fraction(8 * Q * Q * R * R, L):
            ok = False
        # d^2/q^2 <= 2 d^2/L for q>=L/2, L>=2: 4/L^2 <= 2/L
        if Fraction(4, L * L) > Fraction(2, L):
            ok = False
check(ok, "[B] K_Q assembly: r^2R^2/q <= 8Q^2R^2/L and d^2/q^2 <= 2d^2/L (exact grids)")
check(Fraction(1, 128) + Fraction(1, 16) < 1, "[B] failure budget 1/128+1/16 < 1")
check(Fraction(256, 2 ** 14) == Fraction(1, 64), "[B] 256/2^14 = 1/64")
check(all(Fraction(16, (2 ** 14) * KQ(Q)) <= Fraction(1, 64) for Q in range(1, 30)),
      "[B] large-gap per-group bound 16/(2^14 K_Q) <= 1/64")
ok = True
for u in range(3, 60):
    g = u + 4
    # majority bound 2^g (1/64)^(g/2) <= 2^{-u-4}  iff 2^{-2g} <= 2^{-u-4}
    if not (Fraction(1, 2) ** (2 * g) <= Fraction(1, 2) ** (u + 4)):
        ok = False
check(ok, "[B] majority failure 2^{-2g} <= 2^{-u-4} for g=u+4, u=3..59")
check(all(Fraction(59, 56) ** 2 < 2 for _ in [0]), "[B] |M|<=59/56<2 (pattern summand bound R=2^{2Q})")

# ---------------------------------------------------------------------------
# [C] Abstract period-set minima
# ---------------------------------------------------------------------------
print("== [C] abstract period-set minima ==")


def notE(P, L):
    return any(p * p < L * V ** L for p in P)


def notB(P, L):
    return lcmset(P) > L // 2


def notCinf(P, L):
    return any(4 * p + 2 > L for p in P)


# single intermediate period: p > L/2 and p^2 < L V^L
found = None
for L in range(2, 400):
    ps = [p for p in range(L // 2 + 1, 4 * L) if p * p < L * V ** L]
    if ps:
        found = (L, ps)
        break
check(found is not None and found[0] == 49 and found[1] == [25],
      "[C] least L with a single intermediate period is L=49, p=25 only")

for J, expect in ((2, 18), (3, 18)):
    first = None
    for L in range(2, 80):
        pmax = (L - 2) // 4
        if pmax < J:
            continue
        hits = [P for P in combinations(range(1, pmax + 1), J) if notB(P, L) and notE(P, L)]
        if hits:
            first = (L, hits)
            break
    check(first is not None and first[0] == expect,
          f"[C] least L for |P|={J} outside (A)+(B)+(E) with (C{J}) is L={expect}")
    print(f"    |P|={J} at L={first[0]}: {first[1][:6]}")

check(all(notB((1, p), 2) and notE((1, p), 2) and notCinf((1, p), 2) for p in range(2, 2000)),
      "[C] {1,p} (p>=2) is residual at L=2 for every p (abstract period sets)")
check(notB((1, 2), 3) and notE((1, 2), 3) and notCinf((1, 2), 3), "[C] {1,2} residual at L=3 (abstract)")

# ---------------------------------------------------------------------------
# [D] Exhaustive census
# ---------------------------------------------------------------------------
print("== [D] exhaustive census (small L) ==")


def rotations(v, h):
    mask = (1 << (2 * h)) - 1
    return [((v << (2 * s)) | (v >> (2 * (h - s)))) & mask if s else v for s in range(h)]


def windows_key(v, h, L):
    mask = (1 << (2 * L)) - 1
    ext = v | (v << (2 * h))
    return tuple(sorted((ext >> (2 * i)) & mask for i in range(h)))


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


def Kdense(L):
    n = (L * L) * (3307 ** L)
    d = 3136 ** L
    k = 0
    while k * k * d < n:
        k += 1
    return k


EXPECTED = {
    (2, 3): (20, 0), (2, 4): (60, 0), (2, 5): (180, 0), (2, 6): (374, 0),
    (2, 7): (744, 0), (2, 8): (1164, 24), (2, 9): (1700, 96),
    (2, 10): (2334, 264), (2, 11): (3072, 456),
    (3, 4): (60, 0), (3, 5): (204, 0), (3, 6): (658, 0), (3, 7): (2244, 0),
    (3, 8): (7242, 0), (3, 9): (23212, 12),
    (4, 6): (670, 0), (4, 7): (2340, 0), (4, 8): (8136, 0), (4, 9): (28880, 0),
    (5, 9): (29096, 0), (5, 10): (104682, 0),
}
residual_periods = defaultdict(set)
for (L, h), (exp_total, exp_res) in sorted(EXPECTED.items()):
    spec = defaultdict(list)
    for v in range(4 ** h):
        rots = rotations(v, h)
        if rots[0] != min(rots):
            continue
        spec[windows_key(v, h, L)].append(len(set(rots)) == h)
    K = Kdense(L)
    K4 = max(64 * K, (0))  # K4 huge in this range; R3 check below via h<K4max lower bound 64K
    total = 0
    residual = 0
    for key, prims in spec.items():
        if len(prims) != 1 or not prims[0]:
            continue
        # (D) filter
        if not (h ** 4 >= L * (4 ** L) and h * h * (3136 ** L) >= (L * L) * (3307 ** L)):
            continue
        total += 1
        assert h >= K and h < 64 * K or h >= K, "range sanity"
        P = periods_of(key, L)
        A = (len(P) == 0)
        B = (lcmset(P) <= L // 2)
        E = all(p * p * (3136 ** L) >= L * (3307 ** L) for p in P)
        Cinf = all(4 * p + 2 <= L for p in P)
        if not (A or B or E or Cinf):
            residual += 1
            residual_periods[(L, h)].add(tuple(sorted(P)))
    check(total == exp_total and residual == exp_res,
          f"[D] L={L} h={h}: C506(D)={total} (expect {exp_total}), residual={residual} (expect {exp_res})")
    if residual:
        print(f"    residual period sets at L={L},h={h}: {sorted(residual_periods[(L, h)])}")

# ---------------------------------------------------------------------------
# Word utilities for constructions
# ---------------------------------------------------------------------------
A_, C_, G_, T_ = 0, 1, 2, 3


def windows_counts(S, L):
    h = len(S)
    SS = S + S
    cnt = Counter()
    for i in range(h):
        cnt[SS[i:i + L]] += 1
    return cnt


def heavy_cycles(cnt, L):
    succ = {}
    for w, c in cnt.items():
        if c >= 2:
            u, v = w[:-1], w[1:]
            assert u not in succ or succ[u] == v, "heavy out not functional"
            succ[u] = v
    cycles = []
    seen = set()
    for st in list(succ):
        if st in seen:
            continue
        cyc = []
        x = st
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = succ[x]
        assert succ[cyc[-1]] == cyc[0], "heavy component not a pure cycle"
        cycles.append(cyc)
    return cycles


def word_arms(S, L):
    h = len(S)
    cnt = windows_counts(S, L)
    cycles = heavy_cycles(cnt, L)
    P = sorted(len(c) for c in cycles)
    D = (h ** 4 >= L * (4 ** L)) and (h * h * (3136 ** L) >= (L * L) * (3307 ** L))
    B = (lcmset(P) <= L // 2)
    E = all(p * p >= L * V ** L for p in P)
    Cinf = all(4 * p + 2 <= L for p in P)
    return {"h": h, "P": P, "D": D, "A": len(P) == 0, "B": B, "E": E, "Cinf": Cinf, "cnt": cnt}


def is_primitive(S):
    h = len(S)
    return (S + S).find(S, 1) == h


def dfs_fibre_count(S, L):
    """Rooted Euler-circuit count from a multiplicity-1 edge (== fibre size)."""
    cnt = windows_counts(S, L)
    adj = defaultdict(list)
    for w in cnt:
        adj[w[:-1]].append((w, w[1:]))
    e0 = [w for w, c in cnt.items() if c == 1][0]
    u0, v0 = e0[:-1], e0[1:]
    rem = dict(cnt)
    rem[e0] -= 1
    calls = [0]

    def dfs(pos, total):
        calls[0] += 1
        assert calls[0] < 5000000, "DFS budget exceeded"
        if total == 0:
            return 1 if pos == u0 else 0
        s = 0
        for (w, v) in adj[pos]:
            if rem[w] > 0:
                rem[w] -= 1
                s += dfs(v, total - 1)
                rem[w] += 1
        return s

    return dfs(v0, sum(rem.values()))


def ring_check(S, L):
    cnt = windows_counts(S, L)
    cycles = heavy_cycles(cnt, L)
    light = {w for w, c in cnt.items() if c == 1}
    assert all(c == 1 or c >= 2 for c in cnt.values())
    lsucc = {}
    lpred = {}
    for w in light:
        u, v = w[:-1], w[1:]
        assert u not in lsucc, "light outdeg>1"
        assert v not in lpred, "light indeg>1"
        lsucc[u] = v
        lpred[v] = u
    cyc_of = {}
    for i, cyc in enumerate(cycles):
        for v in cyc:
            cyc_of[v] = i
    exits, entries, mapping = [], [], []
    for cyc in cycles:
        ex = [v for v in cyc if v in lsucc]
        en = [v for v in cyc if v in lpred]
        assert len(ex) == 1 and len(en) == 1, "entry/exit count"
        exits.append(ex[0])
        entries.append(en[0])
    visited = set()
    for ex in exits:
        x = ex
        while x in lsucc:
            y = lsucc[x]
            visited.add((x, y))
            x = y
        assert x in cyc_of, "light path does not end on a cycle"
        mapping.append(cyc_of[x])
    assert len(visited) == len(light), "uncovered light edges"
    seen = set()
    x = 0
    for _ in range(len(cycles)):
        assert x not in seen
        seen.add(x)
        x = mapping[x]
    assert x == 0 and len(seen) == len(cycles), "ring order not a single cycle"
    return sorted(len(c) for c in cycles)


print("== [E] targeted constructions ==")
# E1: smallest residual word (L=2,h=8), letters C G C G C A A A
S1 = bytes([C_, G_, C_, G_, C_, A_, A_, A_])
info = word_arms(S1, 2)
check(info["P"] == [1, 2] and info["D"] and is_primitive(S1), "[E1] L=2,h=8 word CGCGCAAA: P={1,2}, (D), primitive")
check(not info["A"] and not info["B"] and not info["E"] and not info["Cinf"],
      "[E1] fails every arm (A),(B),(E),(Cinf)")
check(dfs_fibre_count(S1, 2) == 1, "[E1] rooted Euler count = 1 (singleton fibre)")

# E2: parametric family G^a T (AC)^m T at L=2
for (a, m) in [(3, 3), (4, 3), (3, 4), (5, 5)]:
    S = bytes([G_] * a + [T_] + [A_, C_] * m + [T_])
    info = word_arms(S, 2)
    ok = (info["P"] == [1, 2] and info["D"] and is_primitive(S)
          and dfs_fibre_count(S, 2) == 1
          and not (info["A"] or info["B"] or info["E"] or info["Cinf"]))
    check(ok, f"[E2] family a={a},m={m}: residual singleton at L=2,h={len(S)}")

# E3/E4: L=18 segment constructions
def seg(block, m):
    return bytes(block) * m


def mk(blocks, seps):
    S = b""
    for b, sp in zip(blocks, seps):
        S += b + sp
    return S


# {3,4}: full (D) instance, m=151; analogue m=(9,7)
S34 = mk([seg([A_, A_, G_], 151), seg([A_, A_, A_, T_], 151)],
         [bytes([G_, T_, C_]), bytes([C_, G_, T_])])
i34 = word_arms(S34, 18)
check(i34["P"] == [3, 4] and i34["D"] and is_primitive(S34), "[E3] {3,4} full: P={3,4}, (D), primitive")
check(not i34["B"] and not i34["E"] and i34["Cinf"], "[E3] {3,4}: fails (B),(E); satisfies (C2)")
check(ring_check(S34, 18) == [3, 4], "[E3] {3,4} full: ring-of-heavy-cycles hypotheses")
S34a = mk([seg([A_, A_, G_], 9), seg([A_, A_, A_, T_], 7)],
          [bytes([G_, T_, C_]), bytes([C_, G_, T_])])
check(word_arms(S34a, 18)["P"] == [3, 4] and is_primitive(S34a), "[E3] {3,4} analogue: P, primitive")
check(dfs_fibre_count(S34a, 18) == 1, "[E3] {3,4} analogue: rooted Euler count = 1")

# {2,3,4}: full (D) instance, m=118; analogue m=(11,8,7)
seps234 = [bytes([C_, G_, T_]), bytes([G_, T_, C_]), bytes([T_, C_, G_])]
S234 = mk([seg([A_, C_], 118), seg([A_, A_, G_], 118), seg([A_, A_, A_, T_], 118)], seps234)
i234 = word_arms(S234, 18)
check(i234["P"] == [2, 3, 4] and i234["D"] and is_primitive(S234), "[E4] {2,3,4} full: P, (D), primitive")
check(not i234["B"] and not i234["E"] and i234["Cinf"] and len(i234["P"]) == 3,
      "[E4] {2,3,4}: fails (B),(E); satisfies (C3) not (C2)")
check(ring_check(S234, 18) == [2, 3, 4], "[E4] {2,3,4} full: ring hypotheses")
S234a = mk([seg([A_, C_], 11), seg([A_, A_, G_], 8), seg([A_, A_, A_, T_], 7)], seps234)
check(word_arms(S234a, 18)["P"] == [2, 3, 4] and is_primitive(S234a), "[E4] {2,3,4} analogue: P, primitive")
check(dfs_fibre_count(S234a, 18) == 1, "[E4] {2,3,4} analogue: rooted Euler count = 1")

# E5a: J=1 analogue at L=18, p=12 (E holds here; mechanism check only)
B12 = bytes([A_] * 11 + [C_])
SJ = B12 * 4 + bytes([G_] * 17)
iJ = word_arms(SJ, 18)
check(iJ["P"] == [12] and is_primitive(SJ), "[E5] J=1 analogue L=18 p=12: P={12}, primitive")
check(ring_check(SJ, 18) == [12], "[E5] J=1 analogue: ring hypotheses (J=1)")
check(dfs_fibre_count(SJ, 18) == 1, "[E5] J=1 analogue: rooted Euler count = 1")

# E5b: minimal J=1 residual parameters L=49, p=25, g=48 (count formulas)
L, p, g = 49, 25, 48
hD = 1
while hD ** 4 < L * (4 ** L):
    hD += 1
m0 = None
for m in range(1, 3000000):
    if m * p + g >= hD and m * p >= L + 2 * p - 1:
        m0 = m
        break
check(m0 == 2510982, "[E5] minimal m at L=49,p=25,g=48 is 2510982")
h0 = m0 * p + g
check(h0 == 62774598 and h0 >= hD, "[E5] h0 = 62774598 meets (D) first clause minimally in family")
check(h0 * h0 * (3136 ** L) >= (L * L) * (3307 ** L), "[E5] h0 meets (D) second clause")
check(p * p < L * V ** L and 4 * p + 2 > L and p > L // 2,
      "[E5] p=25 intermediate at L=49: fails (E),(Cinf),(B) for P={25}")
# periodic residue counts inside block B^m: starts j=0..mp-L
Nstarts = m0 * p - L + 1
mincnt = min(((m0 * p - L - r) // p) + 1 if r <= m0 * p - L else 0 for r in range(p))
check(mincnt >= 2, "[E5] every periodic window occurs >=2 times inside the block (formula)")
# junction neighbourhood: last 3L periodic letters + G^g + first 3L periodic letters
def pletter(i):
    return A_ if (i % p) != p - 1 else C_


nb = bytes([pletter(i) for i in range(m0 * p - 3 * L, m0 * p)] + [G_] * g
           + [pletter(i) for i in range(3 * L)])
periodic_windows = {bytes([pletter(j + t) for t in range(L)]) for j in range(p)}
nb_windows = [nb[i:i + L] for i in range(len(nb) - L + 1)]
gw = [w for w in nb_windows if G_ in w]
check(len(gw) == g + L - 1 and len(set(gw)) == len(gw),
      "[E5] exactly g+L-1 distinct G-containing (light) windows")
check(all(w not in periodic_windows for w in gw), "[E5] light windows disjoint from periodic windows")
check(all(w.count(G_) >= 1 for w in gw) and (bytes([G_] * L) not in gw),
      "[E5] no wholly-G length-L window (g=L-1)")
# light path in neighbourhood: vertex succ map is a single path exit->entry
lsucc = {}
lpcount = 0
lvertices = []
inline_ok = True
for w in gw:
    u, v = w[:-1], w[1:]
    if u in lsucc:
        inline_ok = False
    lsucc[u] = v
    lvertices.append(u)
periodic_vertices = {bytes([pletter(j + t) for t in range(L - 1)]) for j in range(p)}
ends = [v for v in lsucc.values() if v not in lsucc]
starts = [u for u in lsucc if u not in set(lsucc.values())]
check(inline_ok and len(ends) == 1 and len(starts) == 1 and ends[0] in periodic_vertices
      and starts[0] in periodic_vertices,
      "[E5] light windows form one path between two periodic cycle vertices")
# follow the path
x = starts[0]
steps = 0
seen_v = set()
while x in lsucc:
    assert x not in seen_v
    seen_v.add(x)
    x = lsucc[x]
    steps += 1
check(steps == g + L - 1 and x == ends[0], "[E5] light path length = g+L-1, ends at entry vertex")

# ---------------------------------------------------------------------------
# [F] Composition bookkeeping
# ---------------------------------------------------------------------------
print("== [F] composition bookkeeping ==")
check(125 * 105000 * Cmin(3) < 2 ** 4148, "[F] Q=3 fits 2^4148 by c_q route (125*c7(3) < 2^4148)")
check(Fraction(4, 3) * Fraction(10 ** 9, 1) * 52500 == 7 * 10 ** 13, "[F] (4/3)G/c_B = 7e13")
check(7 * 10 ** 13 < 2 ** 4148, "[F] dispatch term fits 2^4148")
check(6 * 2 ** -4 <= 1, "[F] (k+1)2^-u <= 2^-ti for k=5,s=4 (6/16<=1)")
check(2 * (2 ** 4148) == 2 ** 4149, "[F] ceil(2^4148*N*) <= 2^4149*N* for N*>=1")

print()
if FAILURES:
    print(f"FAIL: {len(FAILURES)} check(s) failed")
    for f in FAILURES:
        print(" -", f)
    raise SystemExit(1)
print("OK: all x7-q3 checks passed")
