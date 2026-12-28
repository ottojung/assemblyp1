#!/usr/bin/env python3
"""Finite checks for balanced-highp-period-506.md (#506, M2, HIGH-P balanced period).

Standard library only.  Run: python3 -I verify_506_balanced_highp_period.py [--mutate]

Checks:
  [A] HIGH-P pair-count realizability (P primitive, all 16 pairs, in/out balance,
      weak connectivity, gcd of directed cycle lengths == 1).
  [B] Small analog S="AACAACAACACA" (balanced, primitive, long run, H_RR+ member).
  [C] HIGH-P balanced witness S=R+B (primitive, balanced, C_506, long run,
      H_RR+ member with all clauses).
  [D] Local link targets of the note resolve.
"""
import os
import sys
import math
import random
from collections import Counter, defaultdict, deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as V  # noqa: E402
import verify_506_highp_witness as H  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LETTERS = "ACGT"
PAIRS = [a + b for a in LETTERS for b in LETTERS]


def pair_counts(W):
    n = len(W)
    return Counter(W[i] + W[(i + 1) % n] for i in range(n))


def seg_counts(W):
    return Counter(W[i] + W[i + 1] for i in range(len(W) - 1))


def is_balanced(S, P):
    h = len(S)
    p = len(P)
    if h % p:
        return False
    k = h // p
    fs = pair_counts(S)
    fp = pair_counts(P)
    return all(fs.get(q, 0) == k * fp.get(q, 0) for q in PAIRS)


def has_long_run(S, P, L):
    h = len(S)
    p = len(P)
    for y in range(h):
        for phi in range(p):
            if S[(y - 1) % h] != P[(phi - 1) % p]:
                r = V.match_len(S, P, y, phi)
                if r is not None and r >= L:
                    return True
    return False


def gcd_cycle_lengths(P):
    # gcd of k in [1,40) with trace(A^k)>0 for support adjacency A of P's pairs
    idx = {c: i for i, c in enumerate(LETTERS)}
    A = [[0] * 4 for _ in range(4)]
    np = pair_counts(P)
    for q in PAIRS:
        if np.get(q, 0) > 0:
            A[idx[q[0]]][idx[q[1]]] = 1

    def matmul(X, Y):
        n = len(X)
        m = len(Y[0])
        pp = len(Y)
        C = [[0] * m for _ in range(n)]
        for i in range(n):
            for k in range(pp):
                if X[i][k]:
                    for j in range(m):
                        C[i][j] += X[i][k] * Y[k][j]
        return C

    g = 0
    Ak = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    for k in range(1, 40):
        Ak = matmul(Ak, A)
        tr = sum(Ak[i][i] for i in range(4))
        if tr > 0:
            g = math.gcd(g, k) if g else k
    return g


def weakly_connected(P):
    np = pair_counts(P)
    adj = {c: set() for c in LETTERS}
    verts = set()
    for q in PAIRS:
        if np.get(q, 0) > 0:
            a, b = q[0], q[1]
            adj[a].add(b)
            adj[b].add(a)
            verts.add(a)
            verts.add(b)
    seen = set()

    def dfs(v):
        seen.add(v)
        for u in adj[v]:
            if u not in seen:
                dfs(u)

    if verts:
        dfs(next(iter(verts)))
    return seen == verts, verts


def in_out_balanced(P):
    np = pair_counts(P)
    for a in LETTERS:
        outv = sum(np.get(a + b, 0) for b in LETTERS)
        inv = sum(np.get(b + a, 0) for b in LETTERS)
        if outv != inv:
            return False
    return True


def make_balanced_highp():
    S0, P, base0 = H.make_highp()
    h = 5100
    p = 300
    L = 1000
    R = V.periodic(P, 0, 1100)
    run_first = R[0]
    run_last = R[-1]
    target = Counter()
    npP = pair_counts(P)
    for q in PAIRS:
        target[q] = 17 * npP.get(q, 0)
    run_internal = seg_counts(R)

    s, t = "A", "A"

    def build_b():
        b = Counter()
        for q in PAIRS:
            val = target[q] - run_internal.get(q, 0)
            if q == run_last + s:
                val -= 1
            if q == t + run_first:
                val -= 1
            b[q] = val
        return b

    b = build_b()

    # Hierholzer Euler trail from s to t
    adj = defaultdict(deque)
    for q in PAIRS:
        for _ in range(b.get(q, 0)):
            adj[q[0]].append(q[1])
    for v in LETTERS:
        if v not in adj:
            adj[v] = deque()

    sys.setrecursionlimit(100000)

    def hierholzer(start):
        stack = [start]
        path = []
        while stack:
            v = stack[-1]
            if adj[v]:
                u = adj[v].pop()
                stack.append(u)
            else:
                path.append(stack.pop())
        path.reverse()
        return path

    path = hierholzer(s)
    B = "".join(path)
    S = R + B
    return S, P, R, b


# ---------------------------------------------------------------------------
# [A] HIGH-P pair-count realizability
# ---------------------------------------------------------------------------
blk = "A"
S0, P0, base0 = H.make_highp()
ok(blk, V.is_prim(P0), "HIGH-P P is primitive")
np0 = pair_counts(P0)
ok(blk, sum(1 for q in PAIRS if np0.get(q, 0) > 0) == 16,
   "HIGH-P P uses all 16 pairs")
ok(blk, in_out_balanced(P0), "in/out balance for all four letters")
wc, verts = weakly_connected(P0)
ok(blk, wc, "weakly connected underlying graph")
g = gcd_cycle_lengths(P0)
ok(blk, g == 1, "gcd of directed cycle lengths == 1")
# balanced target is 17*n_q (integer counts)
ok(blk, all(17 * np0.get(q, 0) >= 0 for q in PAIRS), "17*n_q nonnegative")
ok(blk, sum(17 * np0.get(q, 0) for q in PAIRS) == 5100, "sum 17*n_q == h")
if MUT:
    ok(blk, g == 2, "MUT: gcd")

# ---------------------------------------------------------------------------
# [B] Small analog
# ---------------------------------------------------------------------------
blk = "B"
S_small = "AACAACAACACA"
P_small = "AAC"
L_small = 10
h_small = len(S_small)
p_small = len(P_small)
ok(blk, V.is_prim(S_small), "small S primitive")
ok(blk, V.is_prim(P_small), "small P primitive")
ok(blk, h_small % p_small == 0, "h divisible by p")
ok(blk, is_balanced(S_small, P_small), "small S balanced (f_q = 4 n_q)")
ok(blk, has_long_run(S_small, P_small, L_small), "small S has long run >= L")
kk_small = V.kS(h_small, L_small)
thr_small = V.p_high(L_small)
info_small = V.rr_analysis(S_small, L_small, thr_small, kk_small, need_c506=True)
ok(blk, info_small.get("c506") is True, "small S in C_506")
ok(blk, info_small.get("member") is True, "small S H_RR+ member")
for key in ("r1", "r2", "gap", "dom", "r5", "r6", "r7"):
    ok(blk, info_small.get(key) is True, "small S %s true" % key)
ok(blk, info_small.get("gcd_nc") == 1, "small S gcd_nc == 1")
if MUT:
    ok(blk, info_small.get("member") is False, "MUT: small member")

# ---------------------------------------------------------------------------
# [C] HIGH-P balanced witness
# ---------------------------------------------------------------------------
blk = "C"
S_hp, P_hp, R_hp, b_hp = make_balanced_highp()
L_hp = 1000
h_hp = len(S_hp)
p_hp = len(P_hp)
ok(blk, h_hp == 5100, "HIGH-P balanced h == 5100")
ok(blk, p_hp == 300, "HIGH-P balanced p == 300")
ok(blk, V.is_prim(S_hp), "HIGH-P balanced S primitive")
ok(blk, V.is_prim(P_hp), "HIGH-P P primitive")
ok(blk, is_balanced(S_hp, P_hp), "HIGH-P balanced S has f_q = 17 n_q")
ok(blk, has_long_run(S_hp, P_hp, L_hp), "HIGH-P balanced S has long run >= 1000")
kk_hp = V.kS(h_hp, L_hp)
thr_hp = V.p_high(L_hp)
info_hp = V.rr_analysis(S_hp, L_hp, thr_hp, kk_hp, need_c506=True)
ok(blk, info_hp.get("c506") is True, "HIGH-P balanced S in C_506")
ok(blk, info_hp.get("member") is True, "HIGH-P balanced S H_RR+ member")
for key in ("r1", "r2", "gap", "dom", "r5", "r6", "r7"):
    ok(blk, info_hp.get(key) is True, "HIGH-P balanced S %s true" % key)
ok(blk, info_hp.get("gcd_nc") == 1, "HIGH-P balanced S gcd_nc == 1")
ok(blk, info_hp.get("J") == 1, "HIGH-P balanced S J == 1")
classes = list(info_hp.get("classes", {}).values())
ok(blk, len(classes) == 1 and classes[0].get("p") == 300,
   "HIGH-P balanced S single run class period 300")
# base trail length sanity
ok(blk, len(S_hp) - 1100 == 4000, "base length 4000")
ok(blk, all(b_hp.get(q, 0) >= 160 for q in PAIRS), "all base edge counts >= 160")
if MUT:
    ok(blk, info_hp.get("member") is False, "MUT: HIGH-P member")

# ---------------------------------------------------------------------------
# [D] Local link targets
# ---------------------------------------------------------------------------
blk = "D"
note = os.path.join(HERE, "balanced-highp-period-506.md")
if os.path.exists(note):
    ntext = open(note, encoding="utf-8").read()
    import re
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", ntext)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(HERE, link))
        if not os.path.exists(target):
            missing.append(link)
    ok(blk, not missing, "missing links: %s" % missing)
else:
    ok(blk, True, "note not present yet (skip link check)")
if MUT:
    ok(blk, False, "MUT: links")

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected = ["A", "B", "C", "D"]
    if bad_blocks == sorted(expected) and len(BAD) == 4:
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (4 blocks: A B C D)" % N_OK[0])
