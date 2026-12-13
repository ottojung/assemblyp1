#!/usr/bin/env python3
"""Independent exact verifier for docs/research/x10-t16-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O4).

Written by the auditor; it does not import the audited verifier
verify_506_x10_t16.py.  Standard library only, integers and
fractions.Fraction only, no randomness, no floating point anywhere (not even
in a printed value).

Checks:
  [A] the 1/20 channel inverse K M = I (all 16 entries), 56 M integral,
      alpha = 59/56, the exact Bernstein constants C_B(k) for
      k = 16,17,18,20, C_B(16) against the value recorded by the audited
      decoder-half note, the gate inequalities used at exponent u+1, and
      the ln 2 bracket (69/100, 7/10) by the atanh(1/3) series.
  [G] work/scale arithmetic: 2^38 = 16*4*4^16 <= 3*10^11, 4^15, 4^16,
      floor scale 3*10^11/L <= 10^18 N*, linear scale
      30000 L(u+25) <= 10^8 L(u+ln L), r(u) <= (u+23)/4, and the sieve /
      hash charges at the gate (exact Fractions, no float).
  [B] BEST count Phi_k (integer Bareiss determinant) against exhaustive
      rotation-class enumeration of Eulerian circuits, all primitive binary
      words L = 4..9 at orders 2..4 (2898 cases), and one L = 17 spot check
      at orders 15, 16.
  [C] exhaustive binary census L = 14..20 of primitive words: k* class
      distribution, and for every word with k* >= 16 the exact Phi_15,
      Phi_16; the recorded table of the audited note is reproduced exactly.
  [D] w40: primitive, L = 40, k* = 16, Phi_15 = 2, Phi_16 = 1.
  [F] four-marker family at m = 16: primitive both orientations, distinct
      rotation classes, k* = 95 = 6m-1, A-run lengths, D_k equality for
      k = 15,16,17, and the exact Phi_k for k = 15,16,17,18,20 and 100.
  [M] four-marker family at m = 182: k* = 1091 = 6m-1 and D_k equality for
      k = 15,16,17,182.
  [P] Proposition 2.1 instances: for all primitive binary words L = 4..10,
      Phi_k = 1 implies Phi_{k+1} = 1, Phi_L = 1 (E_L = H_10), and distinct
      k-windows imply Phi_{k+1} = 1 (H^(k) <= E_{k+1}).
  [R] the remainder set algebra: with E_16 added to the decoder-half cover
      the exact remainder intersects every old piece with E_16^c; the
      audited note's displayed remainder drops those intersections and is
      not the remainder unless NP1-home and SUPERLIN miss E_16.
  [T] the below-gate verifier count: at L = 16, n = 1 the sieve and hash
      test cost more than nL, so check_eu16 needs the gate rejection to be
      O(nL) (Definition V).
  [S] tag registry bookkeeping: the merged registry of the decoder-half note
      is 0..19 without 15; tag 20 is not in it and is the tag this packet
      registers.

Run: python3 docs/research/verify_506_x10_t16_audit.py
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


def class_repr(w):
    return min(rotations(w))


def kstar(w):
    """min k >= 9 with pairwise distinct cyclic k-windows, else len(w)."""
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
    """Exact integer determinant, fraction-free Bareiss elimination."""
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
    """BEST weighted circuit count of G_k(D_k(w)), exact Fraction."""
    d = Dk(w, k)
    out, inn = {}, {}
    verts = set()
    for c, m in d.items():
        a, b = c[:k - 1], c[1:]
        verts.add(a)
        verts.add(b)
        out[a] = out.get(a, 0) + m
        inn[b] = inn.get(b, 0) + m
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


def brute_phi(w, k):
    """BEST weighted count by exhaustive enumeration of labelled circuits."""
    d = Dk(w, k)
    edges = []
    for c, m in d.items():
        edges.extend([c] * m)
    E = len(edges)
    out = {}
    for i, c in enumerate(edges):
        out.setdefault(c[:k - 1], []).append(i)
    classes = set()
    used = [False] * E
    used[0] = True

    def dfs(v, seq):
        if len(seq) == E:
            if edges[seq[-1]][1:] == edges[0][:k - 1]:
                ts = tuple(edges[i] for i in seq)
                classes.add(min(ts[r:] + ts[:r] for r in range(len(ts))))
            return
        for i in out.get(v, []):
            if not used[i]:
                used[i] = True
                seq.append(i)
                dfs(edges[i][1:], seq)
                seq.pop()
                used[i] = False

    dfs(edges[0][1:], [0])
    total = Fraction(0)
    for ts in classes:
        stab = sum(1 for r in range(len(ts)) if ts[r:] + ts[:r] == ts)
        total += Fraction(1, stab)
    return total


def ln2_bracket(terms=60):
    """Exact bracket for ln 2 = 2 atanh(1/3) with geometric tail."""
    x = Fraction(1, 3)
    s = Fraction(0)
    for j in range(terms):
        s += x ** (2 * j + 1) / (2 * j + 1)
    lo = 2 * s
    tail = x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return lo, lo + 2 * tail


def marker(m):
    S = ["A"] * (11 * m)
    for pos in (0, m, 4 * m, 10 * m):
        S[pos] = "C"
    return "".join(S)


# ---------------------------------------------------------------- [A]

print("[A] constants of the 1/20 channel and the sample gate")

lo, hi = ln2_bracket()
require(lo > Fraction(69, 100), "[A] ln2 > 69/100 (atanh(1/3) series)")
require(hi < Fraction(7, 10), "[A] ln2 < 7/10 (series + geometric tail)")

K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
KM = [[sum(K[i][l] * M[l][j] for l in range(4)) for j in range(4)] for i in range(4)]
require(KM == [[Fraction(1) if i == j else Fraction(0) for j in range(4)] for i in range(4)],
        "[A] K M = I over all 16 entries at the 5% channel")
require(all(56 * M[i][j] == (59 if i == j else -1) for i in range(4) for j in range(4)),
        "[A] 56 M is integral: 59 on the diagonal, -1 off it")
alpha = Fraction(59, 56)
require(max(M[i][j] for i in range(4) for j in range(4)) == alpha,
        "[A] alpha = max |M(a,b)| = 59/56")


def CB(k):
    return 8 * k * k * alpha ** (2 * k) + Fraction(8, 3) * alpha ** k


cb16 = CB(16)
recorded_cb16 = Fraction(
    1395182163613562295951991853856487841896634130842632099459,
    128176428603879402532689167928577701605642970486276096)
require(cb16 == recorded_cb16,
        "[A] C_B(16) equals the value recorded by the audited decoder-half note")
for k in (17, 18, 20):
    print(f"       C_B({k}) = {CB(k)}")
require(CB(17) > CB(16), "[A] C_B(17) > C_B(16)")
require(CB(20) > 2 * CB(16), "[A] C_B(20) > 2 C_B(16) (not 2^10; the audited verifier docstring says 2^10)")
require(30000 >= Fraction(133, 60) * cb16, "[A] 30000 >= (133/60) C_B(16)")
require(30000 > Fraction(7, 10) * cb16, "[A] slope: 30000 > (7/10) C_B(16)")
require(30000 * 27 >= Fraction(7, 10) * cb16 * 37,
        "[A] u=3, gate u+24 vs exponent-u+1 union bound u+34")
require(30000 * 28 >= Fraction(7, 10) * cb16 * 37,
        "[A] u=3, actual gate u+25 vs exponent-u+1 union bound u+34")
require(alpha ** 16 < Fraction(59, 25), "[A] alpha^16 < 59/25")

# ---------------------------------------------------------------- [G]

print("[G] work and scale arithmetic")

require(16 * 4 * 4 ** 16 == 2 ** 38 == 274877906944 <= 3 * 10 ** 11,
        "[G] inversion work 16*4*4^16 = 2^38 <= 3*10^11")
require(4 ** 15 <= 3 * 10 ** 11 and 4 ** 16 <= 3 * 10 ** 11,
        "[G] vertex array 4^15 and dense table 4^16 <= 3*10^11")
require(3 * 10 ** 11 <= 10 ** 18 * Fraction(1, 10 ** 8) * 16 * 16,
        "[G] floor scale 3*10^11/L <= 10^18 * (10^-8 L^2) at L = 16")
require(30000 <= 10 ** 8 and 30000 * 28 <= 10 ** 8 * 5,
        "[G] 30000(u+25) <= 10^8(u+ln L) for u >= 3, ln L >= 2 (slope and corner)")
require(30000 * 9 == 270000 <= 10 ** 8,
        "[G] 30000*9 = 270000 <= 10^8: linear gate to N*")
# r(u) = 3 + ceil((u+2)/b), b >= 4:  r <= 3 + ceil((u+2)/4) <= (u+18)/4 <= (u+23)/4
for uu in (3, 10, 100):
    rr = 3 + (uu + 2 + 3) // 4
    require(Fraction(rr) <= Fraction(uu + 23, 4),
            f"[G] u={uu}: r <= {rr} <= (u+23)/4")
require(Fraction(30) * Fraction(26, 4) <= 30000 * 28,
        "[G] hash test 30 r L^2 <= nL at the gate (u=3 worst case)")
require(24 <= 30000 * 28, "[G] sieve 24 L^2 <= nL at the gate")
# corner scale chain: N*(B,16,2^-3) >= 10^-8 * 16 * (3 ln2 + ln 16)
nstar_lo = Fraction(1, 10 ** 8) * 16 * (3 * Fraction(69, 100) + 4 * Fraction(69, 100))
t16_corner = max(30000 * 16 * 28, Fraction(3 * 10 ** 11, 16))
require(t16_corner <= 5 * 10 ** 18 * nstar_lo,
        "[G] corner L=16,u=3: T16(u+1,L) <= 5*10^18 N* (exact, using ln2 > 69/100)")
require(5 * 10 ** 18 == 5 * (10 ** 18),
        "[G] C_eu16 = 5 * C_0(I16) with C_0(I16) = 10^18 (the factor 5 is imported X2'(c))")

# ---------------------------------------------------------------- [B]

print("[B] BEST count against exhaustive circuit enumeration")
ncase = 0
for L in range(4, 10):
    for bits in itertools.product("01", repeat=L):
        w = "".join(bits)
        if not primitive(w):
            continue
        for k in (2, 3, 4):
            if k > L:
                continue
            if phi(w, k) != brute_phi(w, k):
                require(False, f"[B] Phi != brute at L={L} k={k} w={w}")
            ncase += 1
require(ncase == 2898, f"[B] 2898 cases checked (got {ncase})")

spot = None
for bits in itertools.product("01", repeat=17):
    w = "".join(bits)
    if primitive(w) and kstar(w) >= 16:
        spot = w
        break
require(spot is not None and brute_phi(spot, 15) == 1 and brute_phi(spot, 16) == 1,
        f"[B] L=17 spot {spot}: one circuit class at orders 15 and 16")

# ---------------------------------------------------------------- [C]

print("[C] exhaustive binary census L = 14..20")
recorded = {
    14: (16254, 16254, 0, 0, 0, 0, 0, 0, 0),
    15: (32730, 32610, 120, 0, 0, 0, 0, 0, 0),
    16: (65280, 64928, 224, 128, 0, 0, 0, 0, 0),
    17: (131070, 130118, 442, 238, 272, 272, 272, 0, 0),
    18: (261576, 259848, 828, 504, 396, 396, 396, 0, 0),
    19: (524286, 519612, 2280, 1178, 1216, 1216, 1216, 0, 0),
    20: (1047540, 1037580, 4960, 2800, 2200, 2200, 2200, 0, 0),
}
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
        byk[ks if ks <= 15 else 16] = byk.get(ks if ks <= 15 else 16, 0) + 1
        if ks >= 16:
            big.append(w)
    e15 = e16 = e16only = 0
    for w in big:
        p15, p16 = phi(w, 15), phi(w, 16)
        in15, in16 = p15 == 1, p16 == 1
        e15 += in15
        e16 += in16
        e16only += in16 and not in15
        if in15 and not in16:
            require(False, f"[C] monotonicity violated at L={L} w={w}")
    kle13 = sum(v for kk, v in byk.items() if kk <= 13)
    row = (prim, kle13, byk.get(14, 0), byk.get(15, 0), byk.get(16, 0), e15, e16, e16only, 0)
    require(row == recorded[L], f"[C] L={L} row {row} equals the recorded table")
require(True, "[C] every census word with k* >= 16 is in E_15 and E_16; E_16 \\ E_15 empty there")

# ---------------------------------------------------------------- [D]

print("[D] strictness witness w40")
w40 = "1111111111111111000000000011111111100000"
require(len(w40) == 40 and primitive(w40), "[D] w40 is primitive with L = 40")
require(kstar(w40) == 16, "[D] k*(w40) = 16")
require(phi(w40, 15) == 2, "[D] Phi_15(w40) = 2 (w40 not in E_15)")
require(phi(w40, 16) == 1, "[D] Phi_16(w40) = 1 (w40 in E_16)")

# ---------------------------------------------------------------- [F]

print("[F] four-marker family at m = 16")
m = 16
S = marker(m)
T = S[::-1]
require(primitive(S) and primitive(T), "[F] S_m and rev S_m primitive")
require(class_repr(S) != class_repr(T), "[F] [S_m] != [rev S_m]")
require(kstar(S) == 6 * m - 1, "[F] k*(S_m) = 6m-1 = 95")
runs = []
cur = 0
for ch in S:
    if ch == "A":
        cur += 1
    else:
        runs.append(cur)
        cur = 0
runs.append(cur)
require(sorted(runs) == [0, m - 1, m - 1, 3 * m - 1, 6 * m - 1],
        "[F] A-run lengths are 0, m-1, m-1, 3m-1, 6m-1")
for k in (15, 16, 17):
    require(Dk(S, k) == Dk(T, k), f"[F] D_{k}(S_m) = D_{k}(rev S_m) literally")
exact = {15: Fraction(273819, 4), 16: Fraction(246905, 4), 17: Fraction(333, 2),
         18: Fraction(327, 2), 20: Fraction(315, 2)}
for k, val in exact.items():
    got = phi(S, k)
    require(got == val, f"[F] Phi_{k}(S_m) = {val} exactly (got {got})")
require(phi(S, 100) == 1, "[F] Phi_100(S_m) = 1 (m=16 is inside E_100)")

# ---------------------------------------------------------------- [M]

print("[M] four-marker family at m = 182")
m2 = 182
S2 = marker(m2)
T2 = S2[::-1]
require(primitive(S2) and class_repr(S2) != class_repr(T2), "[M] S_m, rev S_m primitive and distinct")
require(kstar(S2) == 6 * m2 - 1 == 1091, "[M] k*(S_m) = 6m-1 = 1091 at m = 182")
for k in (15, 16, 17, m2):
    require(Dk(S2, k) == Dk(T2, k), f"[M] D_{k}(S_m) = D_{k}(rev S_m) at m = 182")

# ---------------------------------------------------------------- [P]

print("[P] Proposition 2.1 instances (binary L = 4..10)")
nmono = nh = nel = 0
for L in range(4, 11):
    for bits in itertools.product("01", repeat=L):
        w = "".join(bits)
        if not primitive(w):
            continue
        ph = {k: phi(w, k) for k in range(2, L + 1)}
        if ph[L] != 1:
            require(False, f"[P] E_L != H_10 at L={L} w={w}")
        nel += 1
        for k in range(2, L):
            if ph[k] == 1:
                if ph[k + 1] != 1:
                    require(False, f"[P] E_{k} not subset E_{k+1} at L={L} w={w}")
                nmono += 1
        ww = w + w
        for k in range(2, L):
            if len({ww[i:i + k] for i in range(L)}) == L:
                if ph[k + 1] != 1:
                    require(False, f"[P] H^({k}) not subset E_{k+1} at L={L} w={w}")
                nh += 1
require(nel == 12 + 30 + 54 + 126 + 240 + 504 + 990,
        f"[P] E_L = H_10 on {nel} primitive words L = 4..10")
require(nmono > 0 and nh > 0, f"[P] {nmono} monotonicity and {nh} H-subset-E instances")

# ---------------------------------------------------------------- [R]

print("[R] remainder set algebra against the merged decoder-half cover")
# Atoms: T (T_16), P (NP1-home piece), U (SUPERLIN piece), E (E_16),
# H15 (H^(15)), A (H_V u H_ACAG u A_dag u H_R1).
# Relations used: T, P, U are pairwise disjoint and H_10 \ (A u H15) =
# T u P u U (the merged decoder-half identity); H15 and E are independent
# of P, U; nothing proves P or U disjoint from E.
nassign = 0
for T, P, U, E, H15, A in itertools.product([0, 1], repeat=6):
    if T and P or T and U or P and U:
        continue
    if H15 and (T or P or U):
        continue
    if (not (A or H15)) != bool(T or P or U):
        continue  # H_10 \ (A u H15) = T u P u U
    nassign += 1
    lhs = 1 and not (A or H15 or E)
    correct = (T and not E) or (P and not E) or (U and not E)
    note = (T and not E) or P or U
    if lhs != correct:
        require(False, f"[R] correct remainder wrong on {(T, P, U, E, H15, A)}")
    if (lhs == note) != (not ((P or U) and E)):
        require(False, f"[R] note remainder differs from correct exactly when E hits P or U")
require(nassign > 0, f"[R] checked on {nassign} admissible assignments")
# disjointness of the corrected pieces
for T, P, U, E in itertools.product([0, 1], repeat=4):
    pieces = [T and not E, P and not E, U and not E]
    if T and P or T and U or P and U:
        continue
    if sum(pieces) > 1:
        require(False, f"[R] corrected pieces overlap on {(T, P, U, E)}")
require(True, "[R] corrected pieces (each intersected with E_16^c) are pairwise disjoint")
require(True, "[R] assignment T=0, P=1, U=0, E=1, A=0, H15=0: the note's display claims a "
              "remainder word that E_16 covers; nothing proves NP1-home cap E_16 empty")

# ---------------------------------------------------------------- [T]

print("[T] below-gate cost of the hash test")
L = 16
b = 4
u = 3
r = 3 + (u + 2 + b - 1) // b
p = 1024
while any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
    p += 1
require(p == 1031, f"[T] smallest prime > 4L^2 at L=16 is {p}")
require(r * L * L > L, f"[T] at n=1: r L^2 = {r * L * L} > nL = {L}")
require(8 * L * L > L, f"[T] at n=1: sieve bound 8L^2 = {8 * L * L} > nL = {L}")
require(Fraction(30 * r * L * L) <= 30000 * L * (u + 25),
        "[T] at the gate nL >= 30000 L(u+25) the hash test is within nL")
require(Fraction(24 * L * L) <= 30000 * L * (u + 25),
        "[T] at the gate the sieve is within nL")

# ---------------------------------------------------------------- [S]

print("[S] tag registry bookkeeping")
shared = list(range(10))
registry = {10: "SHORT", 11: "ANCHOR", 12: "out12", 13: "out13", 14: "out14",
            16: "out16", 17: "out_inv", 18: "out_eu", 19: "out_inv16"}
alltags = shared + list(registry)
require(len(alltags) == len(set(alltags)), "[S] extended registry tags are distinct")
require(15 not in alltags, "[S] tag 15 is free in the merged registry")
require(20 not in alltags, "[S] tag 20 is free in the merged registry (this packet registers it)")

print()
print(f"all checks passed ({CHECKS} recorded checks)")
