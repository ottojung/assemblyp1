#!/usr/bin/env python3
"""Finite exact checks for long-read-soundness-506.md (issue #506, milestone 2).

Standard library only. Exact integers and Fractions throughout; no floating
point, no randomness. Checks finite arithmetic and small instances only; the
analytical steps are the proofs in the note and the audited branch theorems.
"""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, isqrt
from collections import defaultdict

N = 0
def ok(cond, msg):
    global N
    assert cond, "FAILED: " + msg
    N += 1

# ---------- helpers ----------
def ceil_log2(x):
    assert x >= 1
    return (x - 1).bit_length()

def rot(s, w):
    return w[s:] + w[:s]

def primitive(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and w == w[:d] * (h // d):
            return False
    return True

def windows(w, L):
    ww = w + w
    return [ww[s:s + L] for s in range(len(w))]

def bareiss_det(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    break
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
        if prev == 0:
            return 0
    return A[n - 1][n - 1]

def euler_count(w, L):
    sp = windows(w, L)
    verts = sorted(set(e[:-1] for e in sp) | set(e[1:] for e in sp))
    idx = {v: i for i, v in enumerate(verts)}
    outd = defaultdict(int)
    loops = defaultdict(int)
    n = len(verts)
    Lm = [[0] * n for _ in range(n)]
    for e in sp:
        u, v = e[:-1], e[1:]
        outd[u] += 1
        if u == v:
            loops[u] += 1
        else:
            Lm[idx[u]][idx[v]] -= 1
    for v in verts:
        Lm[idx[v]][idx[v]] = outd[v] - loops[v]
    M = [row[1:] for row in Lm[1:]]
    prod = 1
    for v in verts:
        prod *= factorial(outd[v] - 1)
    return bareiss_det(M) * prod

# ================= A: X9' witness arithmetic =================
ok(F(7, 84) == F(6, 72) == F(1, 12), "7/84 = 6/72 = 1/12")
Lw, hhat, htrue = 71, 72, 84
ok(Lw < hhat < htrue and 5 * htrue < 6 * Lw, "band 71 < 72 < 84, 5*84 < 6*71")
b = ceil_log2(Lw)
ok(b == 7, "ceil log2 71 = 7")
vab = 16 * Lw * b
a = isqrt(vab) + (0 if isqrt(vab) ** 2 == vab else 1)
ok((a - 1) * (a - 1) < vab <= a * a and a == 90, "a = 90")
T0m = F(29, 300) * Lw + 2 * a
ok(T0m == F(56059, 300) and T0m > Lw, "T_0^- = 56059/300 > 71")
# least-minimizer uniqueness per Q0: max c/h over 1<=c<=Q0, 72<=h<=85
for Q0 in range(1, 7):
    best = None
    for c in range(1, Q0 + 1):
        for h in range(72, 86):
            if 5 * h >= 6 * Lw:
                continue
            r = F(c, h)
            if best is None or r > best[0]:
                best = (r, c, h)
    ok(best == (F(Q0, 72), Q0, 72), "unique minimizer (Q0,72) at Q0=%d" % Q0)
# no exact alias possible at Q0 <= 5
for Q0 in range(1, 6):
    ok(F(Q0 + 1, Q0) >= F(6, 5), "(Q0+1)/Q0 >= 6/5 for Q0<=5")
# separated: reciprocal rounding fallback (1/z = 1 < L, outside [L,6L/5))
ok(1 < Lw, "round value 1 outside [L,6L/5): group fallback L")

# ================= B: witness words =================
S = "A" * 83 + "C"
ok(len(S) == 84 and primitive(S), "S* primitive length 84")
sp = windows(S, 71)
ok(sp.count("A" * 71) == 13, "13 pure-A windows")
rest = [w for w in sp if w != "A" * 71]
ok(len(rest) == 71 and len(set(rest)) == 71, "71 distinct one-C windows")
ok(all(w.count("C") == 1 for w in rest), "each carries exactly one C")
for s in range(1, 84):
    ok(sum(1 for x, y in zip(S, rot(s, S)) if x != y) == 2, "D_s = 2, s=%d" % s)
AQ = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
for Q0 in range(1, 7):
    v = AQ[Q0] * 84 * 7
    ah = isqrt(v) + (0 if isqrt(v) ** 2 == v else 1)
    ok(2 * 13 + 12 * (Q0 + 1) * ah > 2, "bounded premise fails Q0=%d" % Q0)
v = 16 * 84 * 7
ah = isqrt(v) + (0 if isqrt(v) ** 2 == v else 1)
ok(ah == 97 and 2 * 13 + 5 * ah == 511 > 2, "separated premise fails")
# spectrum balance + connectivity (instance half of fibre structure)
verts = set(e[:-1] for e in sp) | set(e[1:] for e in sp)
outd = defaultdict(int)
ind = defaultdict(int)
adj = defaultdict(set)
for e in sp:
    u, v = e[:-1], e[1:]
    outd[u] += 1
    ind[v] += 1
    adj[u].add(v)
    adj[v].add(u)
ok(all(outd[x] == ind[x] for x in verts), "balanced")
seen = {next(iter(verts))}
stack = [next(iter(verts))]
while stack:
    u = stack.pop()
    for x in adj[u]:
        if x not in seen:
            seen.add(x)
            stack.append(x)
ok(seen == verts, "connected")

# ================= C: X7' Q=2 constant =================
R2 = 2 ** 4
KQ2 = 8 * 4 * R2 * R2 + 2
ok(R2 == 16 and KQ2 == 8194, "R=16, K_Q=8194")
CQ2 = 626502316
ok(12 * CQ2 - 56 * (2 ** 14) * KQ2 == 16 >= 7, "guard absorption holds")
ok(12 * (CQ2 - 1) - 56 * (2 ** 14) * KQ2 < 7, "CQ2 minimal")
ok(CQ2 >= 9 * 16384, "condition (i)")
ok(CQ2 < 10 ** 9, "condition (iii) C_Q < G")

# ================= D: Q=2 derived constants, budgets =================
C07 = CQ2 * 52500
c7 = 2 * CQ2 * 52500
ok(C07 == 32891371590000, "C_{0,7}(2)")
ok(c7 == 65782743180000, "c_7(2)")
ok(F(1, 128) + F(1, 16) < 1, "failure budget")
ok(F(256 * KQ2, (2 ** 14) * KQ2) == F(1, 64), "short-pattern per-group 1/64")
ok(16 * 64 <= (2 ** 14) * KQ2, "large-gap per-group <= 1/64")
ok(125 * c7 < 2 ** 4148, "125 c_7(2) < 2^4148")
ok(125 * C07 < 2 ** 4148, "125 C_{0,7}(2) < 2^4148")

# ================= E: Q>=3 exceedance =================
def KQ(Q):
    return 8 * Q * Q * (2 ** (4 * Q)) + 2
ok(KQ(3) == 294914, "K_Q(3)")
minC3 = (7 + 56 * (2 ** 14) * KQ(3) + 11) // 12
ok(minC3 == 22548731222 and minC3 > 10 ** 9, "Q=3 exceeds G")
for Q in range(2, 7):
    ok(KQ(Q + 1) > KQ(Q), "K_Q increasing at %d" % Q)

# ================= F: gap-marker =================
ok(F(2 * 12, 2) == 12, "h/c = L at h=2L, c=2")
for L in range(2, 501):
    for h in range(L, (4 * L - 1) // 3 + 1):
        if 3 * h < 4 * L:
            ok(F(h, 2) < L and F(2 * L, 3) < L, "in-band c>=2 rejected")
W1 = "AACGAAAATAAAATAAAAAAAAAA"
ok(len(W1) == 24 and primitive(W1), "gap word primitive length 24")
ok(euler_count(W1, 12) == 1, "gap word fibre-1 (ec=1)")
sp1 = windows(W1, 12)
cntT = sum(w.count("T") for w in sp1)
ok(cntT == 2 * 12, "single-T total count 24 => mean 1/12")
ok(F(24, 2) == 12, "round(1/z)=12=L in band [12,16)")

# ================= G: composition =================
sched = [2 ** 42, 215040000, 215040000, 14 * 10 ** 12,
         2 ** 26 * 52500, 2 ** 4140, 2 ** 42]
for c in sched:
    ok(125 * c < 2 ** 4148, "125 c_q < 2^4148")
ok(2 ** 4148 + 1 <= 2 ** 4149, "ceiling step")
ok((4 * 10 ** 9 * 52500) // 3 == 7 * 10 ** 13, "dispatch (4/3)G/c_B")
ok(4 * 10 ** 5 * 10 ** 8 == 4 * 10 ** 13, "dispatch 4G_/c_")
# K >= 6L/5 spot checks (K = ceil(L sqrt(V^L)), V = 3307/3136)
V = F(3307, 3136)
for L in [2, 3, 7, 30, 71, 400]:
    # ceil(L sqrt(V^L)) >= 6L/5  <=>  L^2 V^L > (6L/5 - 1)^2  (ceil(x) >= m <=> x > m-1)
    ok(L * L * V ** L > (F(6 * L, 5) - 1) ** 2, "K >= 6L/5 at L=%d" % L)

print("OK: %d long-read-soundness checks passed" % N)
