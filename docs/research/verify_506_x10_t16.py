#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-t16-506.md (#506 milestone 2, T_16 packet).

Standard library only. Exact integer / Fraction arithmetic; no randomness;
no floating point in any decision or printed value (math.log is never used;
the ln 2 bracket is proved by the atanh series with a geometric tail).

Checks:
 [A] the 5% channel inverse at order k (K M = I, 56M integral), and the
     Bernstein constants C_B(k) = 8 k^2 alpha^{2k} + (8/3) alpha^k for
     k = 16, 17, 18, 20: exact values, the gate inequality
     A_k >= (7/10) C_B(k) for the stated integer gates, and exponential
     growth C_B(17) > C_B(16), C_B(20) > 2 * C_B(16) (method obstruction).
 [B] the BEST count Phi_k(w) (exact Bareiss determinant) against brute-force
     Eulerian-circuit enumeration on all primitive binary words of length
     4..9 at orders 2..4, and against the order-15/16 brute count on the
     L = 17 census words with k* >= 16 (spot check).
 [C] exhaustive binary census L = 14..20 of primitive words: k* distribution,
     and for every word with k* >= 16 the exact values Phi_15, Phi_16:
     report counts of E_15, E_16, E_16 \\ E_15. (Finite evidence only.)
 [D] the literal word w40 (binary, L = 40): primitive, k* = 16, Phi_15 = 2,
     Phi_16 = 1 (so E_16 \\ E_15 is nonempty as word classes on H_10).
 [E] monotonicity spot check: on the census words, Phi_15 = 1 implies
     Phi_16 = 1 (instance of the proved set inclusion E_15 <= E_16).
 [F] the four-marker family at m = 16 (L = 176): primitive, k* >= 16,
     Phi_15 > 1 (exact fraction), and Phi_k > 1 for k = 16, 17, 18, 20 with
     the recorded exact values; D_k(S) = D_k(rev S) checked literally for
     k = 15, 16, 17 (equal spectra, distinct rotation classes).
 [G] work/scale arithmetic for the order-16 Eulerian branch: inversion work
     16*4*4^16 = 2^38 <= 3*10^11; gate floor 3*10^11/L at L >= 16 absorbed by
     c = 10^18 against N* >= 5*10^-8 L; vertex array 4^15 <= 3*10^11.
 [H] ln 2 bracket (69/100, 7/10) by the atanh(1/3) series with geometric
     tail (exact Fractions), hence ln L >= 2 for L >= 16.

Run: python3 docs/research/verify_506_x10_t16.py
"""

import itertools
import math
import sys
from fractions import Fraction

CHECKS = 0


def ok(msg):
    global CHECKS
    CHECKS += 1
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)
    ok(msg)


# ---------------------------------------------------------------- utilities

def primitive(w):
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and w == w[:d] * (L // d):
            return False
    return True


def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def kstar(w):
    """min k >= 9 with pairwise distinct cyclic k-windows; L if none < L
    (for primitive w the L-windows are the distinct rotations)."""
    L = len(w)
    ww = w + w
    for k in range(9, L + 1):
        if len({ww[i:i + k] for i in range(L)}) == L:
            return k
    return L


def Dk(w, k):
    L = len(w)
    ww = w + w
    d = {}
    for i in range(L):
        c = ww[i:i + k]
        d[c] = d.get(c, 0) + 1
    return d


def det_int(M):
    """Exact integer determinant by fraction-free Bareiss elimination."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
        if A[k][k] == 0:
            return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
        for i in range(k + 1, n):
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def phi(w, k):
    """BEST count Phi of G_k(D_k(w)): sum over cyclic type circuits of
    1/|stab|. For primitive w this is the number of rotation classes of
    Eulerian circuits. Exact Fraction."""
    d = Dk(w, k)
    out = {}
    inn = {}
    verts = set()
    for c, m in d.items():
        a, b = c[:k - 1], c[1:]
        verts.add(a)
        verts.add(b)
        out[a] = out.get(a, 0) + m
        inn[b] = inn.get(b, 0) + m
    # weak connectivity on the support
    adj = {v: set() for v in verts}
    for c in d:
        a, b = c[:k - 1], c[1:]
        adj[a].add(b)
        adj[b].add(a)
    seen = set()
    stack = [next(iter(verts))]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        stack.extend(adj[v] - seen)
    if seen != verts:
        raise RuntimeError("support not weakly connected")
    for v in verts:
        if out[v] != inn[v]:
            raise RuntimeError("vertex not balanced")
    vl = sorted(verts)
    idx = {v: i for i, v in enumerate(vl)}
    n = len(vl)
    if n == 1:
        Tw = 1
    else:
        Mx = [[0] * (n - 1) for _ in range(n - 1)]
        for v in vl[1:]:
            i = idx[v] - 1
            Mx[i][i] += out[v]
            for c, m in d.items():
                if c[:k - 1] == v:
                    b = c[1:]
                    if b != vl[0]:
                        Mx[i][idx[b] - 1] -= m
        Tw = det_int(Mx)
    num = Tw
    for v in verts:
        num *= math.factorial(out[v] - 1)
    den = 1
    for m in d.values():
        den *= math.factorial(m)
    return Fraction(num, den)


def brute_circuit_classes(w, k):
    """Number of rotation classes of Eulerian circuits of G_k(D_k(w)),
    by exhaustive DFS fixing the first edge copy."""
    d = Dk(w, k)
    edges = []
    for c, m in d.items():
        edges.extend([c] * m)
    E = len(edges)
    out = {}
    for i, c in enumerate(edges):
        out.setdefault(c[:k - 1], []).append(i)
    results = set()
    used = [False] * E
    used[0] = True

    def dfs(v, seq):
        if len(seq) == E:
            if edges[seq[-1]][1:] == edges[0][:k - 1]:
                ts = tuple(edges[i] for i in seq)
                results.add(min(ts[r:] + ts[:r] for r in range(len(ts))))
            return
        for i in out.get(v, []):
            if not used[i]:
                used[i] = True
                seq.append(i)
                dfs(edges[i][1:], seq)
                seq.pop()
                used[i] = False

    dfs(edges[0][1:], [0])
    # BEST weighted count: sum over distinct rotation classes of 1/|stab|
    total = Fraction(0)
    for ts in results:
        stab = sum(1 for r in range(len(ts)) if ts[r:] + ts[:r] == ts)
        total += Fraction(1, stab)
    return total


def ln2_bracket(terms=60):
    """Exact bracket for ln 2 via ln 2 = 2 * atanh(1/3), geometric tail."""
    x = Fraction(1, 3)
    s = Fraction(0)
    for j in range(terms):
        s += x ** (2 * j + 1) / (2 * j + 1)
    lo = 2 * s
    # tail <= x^{2t+1} / ((2t+1)(1-x^2))
    tail = x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return lo, lo + 2 * tail


# ---------------------------------------------------------------- [H] ln 2

lo, hi = ln2_bracket()
require(lo > Fraction(69, 100), f"[H] ln2 > 69/100 (exact series): ln2 > {lo}")
require(hi < Fraction(7, 10), f"[H] ln2 < 7/10 (exact series + geometric tail): ln2 < {hi}")
require(4 * lo > 2, "[H] 4 ln 2 > 2, so ln L >= 2 for L >= 16")

# ---------------------------------------------------------------- [A] channel

alpha = Fraction(59, 56)
# K(a,a)=19/20, K(a,b)=1/60; M(a,a)=59/56, M(a,b)=-1/56.
require(Fraction(19, 20) * Fraction(59, 56) + 3 * Fraction(1, 60) * Fraction(-1, 56) == 1
        and Fraction(19, 20) * Fraction(-1, 56) + Fraction(1, 60) * Fraction(59, 56)
        + 2 * Fraction(1, 60) * Fraction(-1, 56) == 0,
        "[A] K M = I exactly at the 5% channel (diagonal/off-diagonal entries)")
require(56 * Fraction(59, 56) == 59 and 56 * Fraction(-1, 56) == -1,
        "[A] 56 M has integer entries 59 (diagonal) and -1 (off-diagonal)")

def CB(k):
    return 8 * k * k * alpha ** (2 * k) + Fraction(8, 3) * alpha ** k

cb16 = CB(16)
require(cb16 == Fraction(1395182163613562295951991853856487841896634130842632099459,
                         128176428603879402532689167928577701605642970486276096),
        "[A] C_B(16) = 8*16^2 alpha^32 + (8/3) alpha^16 exact value reproduced")
require(30000 >= Fraction(133, 60) * cb16,
        f"[A] 30000 >= (133/60) C_B(16): C_B(16) = {cb16} <= 1800000/133")
for k in (17, 18, 20):
    c = CB(k)
    print(f"       C_B({k}) = {c}")
require(CB(17) > CB(16), "[A] C_B(17) > C_B(16) (Bernstein constant grows in k)")
require(CB(20) > 2 * CB(16), "[A] C_B(20) > 2 * C_B(16) (growth factor alpha^8 * (20/16)^2 > 2)")
require(alpha ** 16 < Fraction(59, 25),
        f"[A] alpha^16 < 59/25: alpha^16 = {alpha ** 16}")
# Euler branch at exponent u+1 needs (u+34) ln 2 (union over 4^16 at v=u+1):
# 30000 (u+24) >= (7/10) C_B(16) (u+34) for all u >= 3 (linear: slope + value at u=3).
require(30000 > Fraction(7, 10) * cb16,
        "[A] slope: 30000 > (7/10) C_B(16)")
require(30000 * 27 >= Fraction(7, 10) * cb16 * 37,
        "[A] value at u=3: 30000*27 >= (7/10) C_B(16) * 37, so 30000 L(u+24) covers exponent u+1")
require(30000 * 28 >= Fraction(7, 10) * cb16 * 37,
        "[A] actual gate u+25 at u=3: 30000*28 >= (7/10) C_B(16) * 37")

# ---------------------------------------------------------------- [G] work/scale

require(16 * 4 * 4 ** 16 == 2 ** 38 == 274877906944 <= 3 * 10 ** 11,
        "[G] order-16 inversion work 16*4*4^16 = 2^38 <= 3*10^11 (gate floor 3*10^11/L)")
require(4 ** 15 <= 3 * 10 ** 11, "[G] 4^15 vertex array <= 3*10^11 at the gate")
require(4 ** 16 <= 3 * 10 ** 11, "[G] 4^16 dense table <= 3*10^11 at the gate")
# scale: 3*10^11/L <= 10^18 * N*, N* >= 10^-8 L (u + ln L) >= 5*10^-8 L for L>=16, u>=3
require(3 * 10 ** 11 <= 10 ** 18 * Fraction(1, 10 ** 8) * 16 ** 2,
        "[G] 3*10^11/L <= 10^18 * 10^-8 * L for L >= 16 (L^2 >= 256 >= 6)")
require(30000 * 9 == 270000 <= 10 ** 8,
        "[G] linear gate term scale: 30000 L (u+24) <= 270000 L (u+ln L) <= 2.7*10^13 N* <= 10^18 N*")
nstar_lo = Fraction(1, 10 ** 8) * 16 * (3 * Fraction(69, 100) + 4 * Fraction(69, 100))
t16_corner = max(30000 * 16 * 28, Fraction(3 * 10 ** 11, 16))
require(t16_corner <= 5 * 10 ** 18 * nstar_lo,
        "[G] corner L=16,u=3: T16(u+1,L) <= 5*10^18 N* (exact, using ln2 > 69/100): "
        "C_eu16 = 5 * C_0(I16), the factor 5 imported from X2'(c)")

# ---------------------------------------------------------------- [B] Phi vs brute

ncase = 0
for L in range(4, 10):
    for bits in itertools.product("01", repeat=L):
        w = "".join(bits)
        if not primitive(w):
            continue
        for k in (2, 3, 4):
            if k > L:
                continue
            p = phi(w, k)
            b = brute_circuit_classes(w, k)
            if p != b:
                require(False, f"[B] Phi = brute weighted count at L={L} k={k} w={w}: Phi={p} brute={b}")
            ncase += 1
print(f"[ok] [B] BEST Phi agrees with brute-force circuit count on {ncase} cases (binary L=4..9, orders 2..4)")

# ---------------------------------------------------------------- [C] census

print()
print("[C] exhaustive binary census of primitive words, L = 14..20")
print("   L  prim  k<=13  k=14  k=15  k>=16 | in E15(of k*>=16)  in E16  E16\\E15")
census_rows = []
for L in range(14, 21):
    prim = 0
    byk = {}
    big = []
    for bits in itertools.product("01", repeat=L):
        w = "".join(bits)
        if not primitive(w):
            continue
        prim += 1
        ks = kstar(w)
        key = ks if ks <= 15 else 16
        byk[key] = byk.get(key, 0) + 1
        if ks >= 16:
            big.append(w)
    e15 = e16 = both = e16only = 0
    for w in big:
        p15 = phi(w, 15)
        p16 = phi(w, 16)
        in15 = (p15 == 1)
        in16 = (p16 == 1)
        e15 += in15
        e16 += in16
        both += in15 and in16
        e16only += in16 and not in15
        if in15 and not in16:
            require(False, f"[E] monotonicity violated at L={L} w={w}")
    census_rows.append((L, prim, byk, len(big), e15, e16, e16only))
    kle13 = sum(v for kk, v in byk.items() if kk <= 13)
    print(f"  {L:2d} {prim:7d}  {kle13:7d} "
          f"{byk.get(14,0):6d} {byk.get(15,0):6d} {byk.get(16,0):7d} | {e15:7d} {e16:13d} {e16only:8d}")

tot16 = sum(r[6] for r in census_rows)
print(f"[ok] [C] census complete: total words with k*>=16 and in E16\\E15 over L=14..20 binary: {tot16}")
recorded_census = {
    14: (16254, 16254, 0, 0, 0),
    15: (32730, 32610, 120, 0, 0),
    16: (65280, 64928, 224, 128, 0),
    17: (131070, 130118, 442, 238, 272),
    18: (261576, 259848, 828, 504, 396),
    19: (524286, 519612, 2280, 1178, 1216),
    20: (1047540, 1037580, 4960, 2800, 2200),
}
for L, prim, byk, nbig, e15, e16, e16only in census_rows:
    kle13 = sum(v for kk, v in byk.items() if kk <= 13)
    row = (prim, kle13, byk.get(14, 0), byk.get(15, 0), byk.get(16, 0))
    require(row == recorded_census[L],
            f"[C] L={L}: k* distribution {row} equals the recorded table")
require(all(r[4] == r[3] for r in census_rows),
        "[C] at every census length every word with k* >= 16 lies in E_15 (Phi_15 = 1)")
require(tot16 == 0, "[C] E_16 \\ E_15 is empty on the binary census L = 14..20 (finite evidence only)")

# spot brute-force check of Phi_15 = Phi_16 = 1 at L = 17
spot = None
for bits in itertools.product("01", repeat=17):
    w = "".join(bits)
    if primitive(w) and kstar(w) >= 16:
        spot = w
        break
b15 = brute_circuit_classes(spot, 15)
b16 = brute_circuit_classes(spot, 16)
require(b15 == 1 and b16 == 1,
        f"[B] brute-force spot check at L=17, w={spot}: one circuit class at orders 15 and 16")

# ---------------------------------------------------------------- [D] w40 example

w40 = "1111111111111111000000000011111111100000"
require(len(w40) == 40 and primitive(w40), "[D] w40 is primitive, L = 40")
require(kstar(w40) == 16, f"[D] k*(w40) = 16 (got {kstar(w40)})")
p15 = phi(w40, 15)
p16 = phi(w40, 16)
require(p15 == 2, f"[D] Phi_15(w40) = 2 (got {p15}): w40 not in E_15")
require(p16 == 1, f"[D] Phi_16(w40) = 1 (got {p16}): w40 in E_16 \\ E_15")

# ---------------------------------------------------------------- [F] marker family

m = 16
L = 11 * m
S = ["A"] * L
for pos in (0, m, 4 * m, 10 * m):
    S[pos] = "C"
S = "".join(S)
T = S[::-1]
require(primitive(S) and primitive(T), "[F] four-marker word at m=16 is primitive (both orientations)")
require([c for c in rotations(S)] and min(rotations(S)) != min(rotations(T)),
        "[F] [S_m] != [rev S_m] at m=16 (distinct rotation classes)")
require(kstar(S) >= 6 * m - 1, f"[F] k*(S_m) >= 6m-1 at m=16 (got {kstar(S)}, 6m-1={6*m-1})")
for k in (15, 16, 17):
    require(Dk(S, k) == Dk(T, k), f"[F] D_{k}(S_m) = D_{k}(rev S_m) literally at m=16, k={k}")
p15m = phi(S, 15)
require(p15m == Fraction(273819, 4), f"[F] Phi_15(S_m) at m=16 = 273819/4 (got {p15m}): S_m not in E_15")
exact_marker = {16: Fraction(246905, 4), 17: Fraction(333, 2),
                18: Fraction(327, 2), 20: Fraction(315, 2)}
for k, val in exact_marker.items():
    pk = phi(S, k)
    require(pk == val, f"[F] Phi_{k}(S_m) = {val} exactly at m=16 (got {pk}): S_m not in E_{k}")
p100 = phi(S, 100)
require(p100 == 1, f"[F] Phi_100(S_m) = 1 at m=16 (got {p100}): S_m enters E_k only at large k")

print()
print(f"all checks passed ({CHECKS} recorded checks + census)")
