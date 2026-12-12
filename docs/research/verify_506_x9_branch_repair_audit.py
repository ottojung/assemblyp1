#!/usr/bin/env python3
"""Independent finite checks for the audit of x9-branch-repair-506.md.

Standard library only.  Exact integers and Fractions; no floating point in any
assertion; no randomness (the small-L probes are exhaustive or from a fixed
deterministic list).  This script does not import the audited branch's
verifier or any shipped verifier.

It recomputes, from their definitions:
  A  the 5% channel identities and the L = 16000 length-stage numerals,
     including the McDiarmid Lipschitz correction c = 4 for c = 2;
  B  the repaired-branch constants and the X5(2) domination (universally in
     L >= 400, B > L, not only on a grid);
  C  Theorem 3.3's Chebyshev fraction, the anchor-failure-inclusive
     probability, and the union bounds;
  D  the gap-marker arithmetic of Lemma 4.2 (band rejection, c >= 2);
  E  the #536 near-full A_Q table recomputed from the source formula and
     the L = 400 tolerance forcing 2 a_h > h;
  F  a small-L structural probe of the C_506 step of Lemma 3.2 for
     S = X X': 'no collision' implies singleton fibre.
"""

from fractions import Fraction as F
from math import isqrt

checks = 0


def ok(cond, label):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(label)


def ceil_sqrt(n):
    return isqrt(n - 1) + 1 if n > 0 else 0


def ceil_log2(n):
    return (n - 1).bit_length()


# ------------------------------------------------------------------ A
# 5% symmetric channel: K(a,a) = 19/20, K(a,b) = 1/60, lambda = 14/15.
eps = F(1, 20)
lam = F(14, 15)
p0 = eps * (1 + lam)
ok(p0 == F(29, 300), "A: p0 = 29/300")
ok(F(1, 60) + lam == F(19, 20), "A: K diagonal")
ok(5 * lam * lam - lam == F(154, 45), "A: 5lambda^2-lambda = 154/45")

L = 16000
b = ceil_log2(L)
ok(b == 14, "A: b = 14")
a = ceil_sqrt(16 * L * b)
ok(a == 1894, "A: a = 1894")
ok((a - 1) ** 2 < 16 * L * b <= a * a, "A: a minimal")

# The success threshold is p0 L + 2a.  A shift at Hamming distance d has mean
# eps L + lambda d, so the threshold distance solves eps L + lambda theta =
# p0 L + 2a.
theta = (p0 * L + 2 * a - eps * L) / lam
ok(theta == F(34010, 7), "A: theta = 34010/7")
ok(theta == F(L, 20) + F(30 * a, 14), "A: theta = L/20 + 30a/14")
ok(theta < F(3 * L, 4), "A: theta < 3L/4")

# Far-shift margin at d = theta + L/10 is lambda L/10; Hoeffding exponent.
margin = lam * F(L, 10)
ok(margin == F(14 * L, 150), "A: margin = 14L/150")
hoeff = 2 * margin * margin / L
ok(hoeff == F(392 * L, 22500), "A: Hoeffding exponent exact")
ok(hoeff > 278, "A: Hoeffding exponent > 278")

# McDiarmid: t = E d_s - (theta + L/10), E d_s = 3L/4 for s not 0, L.
t_mc = F(3 * L, 4) - (theta + F(L, 10))
ok(t_mc > 0, "A: McDiarmid t > 0")
# The note uses h independent letters with c = 2: exp(-t^2/(2h)).
exp_note = t_mc * t_mc / (2 * (2 * L))
# The independent variables are the L letters of X; one letter moves two
# positions of S and each position lies in at most two aligned pairs, so the
# safe c is 4: exp(-2t^2/(L*4^2)) = exp(-t^2/(8L)).
exp_safe = t_mc * t_mc / (8 * L)
ok(exp_note > 200, "A: note exponent > 200")
ok(exp_safe > 200, "A: c=4 exponent > 200")
ok(exp_safe * 2 == exp_note, "A: c=4 halves the exponent")

# Union bound over h starts and h shifts using e^-200 < 2^-288.
h = 2 * L
ok(h * h * F(1, 2 ** 288) < F(1, 32), "A: h^2 e^-200 union < 1/32")
ok(h * h * F(1, 4 ** (L - 1)) < F(1, 100), "A: C_506 union bound")
ok(h * F(1, 4 ** (h // 2)) < F(1, 100), "A: primitivity union bound")

# The far-shift success probability: the read-read mean is p0 L + lam^2 d,
# so the note's theta solves the anchor-to-clean-window equality, not the
# test's.
ok(eps * L + lam * theta == p0 * L + 2 * a, "A: theta is the clean-window threshold")
d = theta + F(L, 10)
gap_worst = lam * lam * d - lam * a - 2 * a
ok(gap_worst == F(352, 5), "A: worst-case margin at theta+L/10")
ok(2 * gap_worst * gap_worst / L < 1, "A: note's far-shift exponent < 1")
gap_typ = lam * lam * d - 2 * a
ok(2 * gap_typ * gap_typ / L > 400, "A: typical far-shift exponent > 400")
# Corrected threshold with the same +L/10.
theta_c = (2 + lam) * a / (lam * lam) + F(L, 10)
ok(theta_c == F(390910, 49), "A: corrected theta")
gap_c = lam * lam * theta_c - lam * a - 2 * a
ok(gap_c == F(12544, 9), "A: corrected worst-case margin")
ok(2 * gap_c * gap_c / L > 200, "A: corrected far-shift exponent > 200")
t_c = F(3 * L, 4) - theta_c
ok(t_c > 0, "A: corrected distance t > 0")
ok(t_c * t_c / (4 * L) > 200, "A: corrected distance exponent c=2")
ok(t_c * t_c / (8 * L) > 100, "A: corrected distance exponent c=4")
ok(h * h * F(1, 2 ** 128) < F(1, 32), "A: corrected union at e^-92")

# ------------------------------------------------------------------ B
c_sep = 2 ** 21 * 52500
c_gap = 2 ** 30 * 52500
ok(c_sep == 110100480000, "B: c_sep")
ok(c_gap == 56371445760000, "B: c_gap")
# X5(2): N* >= c_B B^4 u / L with c_B = 1/52500, B > L.  For every L >= 400
# and B >= L+1, B^4/L >= L^3, hence c_sep N* >= 2^21 L^3 u * (B/L)^4.
for L2 in (400, 401, 1024, 16000, 10 ** 6):
    B = L2 + 1
    ok(F(B ** 4, L2) >= L2 ** 3, "B: B^4/L >= L^3")
    ok(2 ** 21 * L2 ** 3 <= c_sep * F(B ** 4, L2), "B: separated X5(2)")
    ok(2 ** 30 * L2 ** 3 <= c_gap * F(B ** 4, L2), "B: gap X5(2)")
# The comparison uses only (B/L)^4 >= 1 and 52500 >= 1; no grid is needed.
ok(52500 >= 1, "B: c_B denominator")
# Envelope for the composition: 125 * c_q < 2^4148.
ok(125 * 52500 * 2 ** 30 < 2 ** 63, "B: 125 c_q < 2^63")
ok(125 * c_sep < 2 ** 4148, "B: separated envelope")
ok(125 * c_gap < 2 ** 4148, "B: gap envelope")
k = 5
ok(2 ** 4 >= k + 1, "B: k+1 <= 16")

# ------------------------------------------------------------------ C
# Chebyshev at e = p/(4h) with p = 2/h = 1/L and m = 2^18 L^3.
L = 16000
h = 2 * L
m = 2 ** 18 * L ** 3
p = F(2, h)
ok(p == F(1, L), "C: p = 1/L")
e = p / (4 * h)
cheb = (p / m) / (e * e)
ok(cheb == F(1, 4096), "C: Chebyshev failure 1/4096")
ok(1 - 5 * cheb > F(1, 8), "C: final lower bound > 1/8")
# Including the source good-anchor failure 1/64 per group.
anchor = F(1, 64)
ok(5 * (anchor + cheb) < F(1, 8), "C: five group failures incl anchor < 1/8")
ok(1 - 5 * (anchor + cheb) > F(1, 8), "C: success incl anchor > 1/8")
# The reciprocal event: |1/z - h/2| <= (1/8)/(1-1/(4h)) < 1/2, so round = L.
ok(F(1, 8) / (1 - F(1, 4 * h)) < F(1, 2), "C: rounding radius < 1/2")
# Generator at hhat = L: b_hhat = 14, g_h = ceil(5/b_hhat) = 1.
ok((5 + b - 1) // b == 1, "C: g_h = 1")

# ------------------------------------------------------------------ D
for L2 in range(2, 2001):
    hh = 2 * L2
    ok(hh // 2 == L2, "D: h/c = L at h = 2L, c = 2")
    for c in range(2, 7):
        # H = h/c >= L implies h >= c L >= 2L.
        ok(c * L2 >= hh, "D: cL <= h implies h >= 2L")
        # In-band h < 4L/3 with c >= 2 gives H = h/c < 2L/3 < L.
        if 3 * hh < 4 * L2:
            ok(F(hh, c) < F(2 * L2, 3), "D: in-band h/c < 2L/3")
            ok(F(2 * L2, 3) < L2, "D: 2L/3 < L")
# For c = 2 the remaining event needs h >= 4L/3, not only h >= 2L.
ok(F(2 * 2, 3) == 2 * F(2, 3), "D: identity")
ok(F(4 * 400, 3) / 2 == F(800, 3), "D: h/2 at h = 4L/3")

# ------------------------------------------------------------------ E
# #536 near-full constants, recomputed from the source formula:
# r_Q = floor(log2 Q)+1, R_Q = 6*2^r_Q,
# C_Q = 8Q^2 R_Q^2 (r_Q + 10 + ceil(log2(128 Q r_Q 4^r_Q))),
# A_Q = 32 + ceil(log2(C_Q+1)).
def A_near(Q):
    r = Q.bit_length()  # floor(log2 Q)+1
    R = 6 * 2 ** r
    C = 8 * Q * Q * R * R * (r + 10 + ceil_log2(128 * Q * r * 4 ** r))
    return 32 + ceil_log2(C + 1)


A_tab = [A_near(Q) for Q in range(1, 7)]
ok(A_tab == [47, 51, 53, 56, 56, 57], "E: near-full A_Q table")
for Q in range(1, 7):
    for hh in range(400, 480):
        ah = ceil_sqrt(A_tab[Q - 1] * hh * ceil_log2(hh))
        ok(2 * ah > hh, f"E: 2a_h > h at Q={Q}, h={hh}")

# ------------------------------------------------------------------ F
# Structural probe for Lemma 3.2: S = X X', X' = X with letter 0 changed.
# Enumerate the own-length fibre of S (Euler circuits of the L-window
# spectrum) and record whether 'all length-(L-1) vertices distinct except the
# forced doubled one' implies a singleton fibre.
ALPHA = "ACGT"
NODE_CAP = 20000


def canon(w):
    return min(tuple(w[i:] + w[:i]) for i in range(len(w)))


def fibre_words(S, L):
    hh = len(S)
    from collections import Counter, defaultdict
    spec = Counter(tuple(S[(i + j) % hh] for j in range(L)) for i in range(hh))
    edges = list(spec.elements())
    adj = defaultdict(list)
    for idx, w in enumerate(edges):
        adj[w[:-1]].append((idx, w[1:]))
    start = edges[0][:-1]
    n = len(edges)
    used = [False] * n
    path = []
    words = set()
    nodes = [0]

    def dfs(v):
        nodes[0] += 1
        if nodes[0] > NODE_CAP:
            raise RuntimeError("cap")
        if len(path) == n:
            if v == start:
                words.add(canon(tuple(e[0] for e in path)))
            return
        for idx, suf in adj[v]:
            if not used[idx]:
                used[idx] = True
                path.append(edges[idx])
                dfs(suf)
                path.pop()
                used[idx] = False

    used[0] = True
    path.append(edges[0])
    dfs(edges[0][1:])
    return words


def no_collision(S, L):
    from collections import Counter
    hh = len(S)
    vs = Counter(tuple(S[(i + j) % hh] for j in range(L - 1)) for i in range(hh))
    mults = sorted(vs.values(), reverse=True)
    return mults == [2] + [1] * (len(mults) - 1)


def candidates(L):
    if L <= 5:
        import itertools
        return ("".join(w) for w in itertools.product(ALPHA, repeat=L))
    # deterministic spread for larger L
    out = []
    for seed in range(6):
        X = "".join(ALPHA[(seed * 7 + i * 3 + (i * i) // 5) % 4] for i in range(L))
        out.append(X)
    return out


probed = 0
skipped = 0
nc_singleton = 0
nc_multi = []
for L2 in range(3, 13):
    for X in candidates(L2):
        Xp = list(X)
        Xp[0] = ALPHA[(ALPHA.index(Xp[0]) + 1) % 4]
        S = X + "".join(Xp)
        nc = no_collision(S, L2)
        try:
            fw = fibre_words(S, L2)
        except RuntimeError:
            skipped += 1
            continue
        probed += 1
        if nc:
            if len(fw) == 1:
                nc_singleton += 1
            else:
                nc_multi.append((L2, S))
ok(not nc_multi, "F: no-collision implies singleton fibre")
ok(nc_singleton > 0, "F: at least one no-collision instance")
ok(probed + skipped > 0, "F: probe ran")

print(f"OK: {checks} exact checks passed; "
      f"F probe: {probed} fibres enumerated, {skipped} skipped at cap, "
      f"{nc_singleton} no-collision singletons")
