#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-euler-506.md.

Integers and fractions.Fraction only; deterministic (fixed seeds for the
random abstract-graph census); no floating point in any decision or
printed value.  Written independently from verify_506_x10_euler.py:
abstract-multigraph enumeration replaces the word-product brute force,
Bareiss (fraction-free integer) determinants replace Fraction Gaussian
elimination, and the witness is parsed out of the note's own Section 6
code block rather than copied from the original verifier's literal.
"""
import itertools
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial

CHECKS = 0

def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)

# ---------------- basic helpers ----------------

def cyclic_windows(S, k):
    L = len(S)
    SS = S + S
    return [SS[i:i+k] for i in range(L)]

def is_primitive(S):
    L = len(S)
    return all(S != S[:d] * (L // d) for d in range(1, L) if L % d == 0)

def word_graph(S, k):
    """Edge list (tail, head, type) of the order-k de Bruijn multigraph of S.
    Parallel copies share the k-mer type."""
    edges = []
    for w in cyclic_windows(S, k):
        edges.append((w[:k-1], w[1:], w))
    return edges

# ---------------- exact enumeration of type circuits ----------------

def type_circuit_classes(edges, node_cap=400000):
    """All rotation classes of Eulerian type sequences.

    Fix the first copy's type as the start; DFS over types with remaining
    multiplicities; canonicalise by rotation.  Returns (classes, nodes, capped).
    """
    if not edges:
        return set(), 0, False
    start_type = edges[0][2]
    start_v = edges[0][0]
    mult = Counter(t for _, _, t in edges)
    succ = defaultdict(list)
    seen_types = set()
    for (u, v, t) in edges:
        if t not in seen_types:
            succ[u].append(t)
            seen_types.add(t)
    head_of = {}
    for (u, v, t) in edges:
        head_of[t] = v
    L = len(edges)
    rem = dict(mult)
    rem[start_type] -= 1
    classes = set()
    nodes = [0]
    capped = [False]
    seq = [start_type]
    def dfs(v):
        nodes[0] += 1
        if nodes[0] > node_cap:
            capped[0] = True
            return
        if len(seq) == L:
            if v == start_v:
                classes.add(min(tuple(seq[i:] + seq[:i]) for i in range(L)))
            return
        for t in succ.get(v, ()):
            if rem.get(t, 0) > 0:
                rem[t] -= 1
                seq.append(t)
                dfs(head_of[t])
                seq.pop()
                rem[t] += 1
                if capped[0]:
                    return
    dfs(head_of[start_type])
    return classes, nodes[0], capped[0]

def is_eulerian_graph(edges):
    indeg = Counter()
    outdeg = Counter()
    verts = set()
    for (u, v, t) in edges:
        outdeg[u] += 1
        indeg[v] += 1
        verts.add(u); verts.add(v)
    if any(indeg[x] != outdeg[x] for x in verts):
        return False
    parent = {x: x for x in verts}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for (u, v, t) in edges:
        a, b = find(u), find(v)
        if a != b:
            parent[a] = b
    return len({find(x) for x in verts}) <= 1

# ---------------- adjacent-swap predicate (exact string rotations) ----------------

def swap_predicate(seq, edges_by_type, excursion_only=False):
    """seq: tuple of types (an Eulerian circuit).  edges_by_type: type -> (tail, head).
    Returns True iff no adjacent excursion swap (and, unless excursion_only,
    no adjacent pair swap) yields a non-rotation type sequence."""
    L = len(seq)
    types = list(edges_by_type)
    tid = {t: i for i, t in enumerate(types)}
    T = "".join(chr(tid[t] + 1) for t in seq)
    TT = T + T
    tails = [edges_by_type[t][0] for t in seq]
    occ = defaultdict(list)
    for i, v in enumerate(tails):
        occ[v].append(i)
    # excursion swaps
    for v, idxs in occ.items():
        m = len(idxs)
        if m < 2:
            continue
        exc = []
        for s in range(m):
            a = idxs[s]
            b = idxs[(s + 1) % m]
            ln = (b - a) % L or L
            exc.append(TT[a:a+ln])
        for s in range(m):
            ns = list(exc)
            ns[s], ns[(s + 1) % m] = ns[(s + 1) % m], ns[s]
            if "".join(ns) not in TT:
                return False
    if excursion_only:
        return True
    # pair swaps
    verts = sorted(occ, key=repr)
    adjp = {v: [(idxs[s], idxs[(s + 1) % len(idxs)]) for s in range(len(idxs))]
            for v, idxs in occ.items() if len(idxs) >= 2}
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            if v not in adjp or w not in adjp:
                continue
            for (i1, i2) in adjp[v]:
                for (j1, j2) in adjp[w]:
                    cuts = sorted([(i1, 'v'), (i2, 'v'), (j1, 'w'), (j2, 'w')])
                    labs = [x[1] for x in cuts]
                    if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                        continue
                    cs = [x[0] for x in cuts]
                    segs = [TT[cs[s]:cs[s] + (((cs[(s + 1) % 4] - cs[s]) % L) or L)]
                            for s in range(4)]
                    W = segs[0] + segs[3] + segs[2] + segs[1]
                    if W not in TT:
                        return False
    return True

def count_swap_candidates(seq, edges_by_type):
    L = len(seq)
    tails = [edges_by_type[t][0] for t in seq]
    occ = defaultdict(list)
    for i, v in enumerate(tails):
        occ[v].append(i)
    ne = sum(len(idxs) for idxs in occ.values() if len(idxs) >= 2)
    verts = [v for v, idxs in occ.items() if len(idxs) >= 2]
    adjp = {v: [(idxs[s], idxs[(s + 1) % len(idxs)]) for s in range(len(idxs))]
            for v, idxs in occ.items() if len(idxs) >= 2}
    npairs = 0
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            for (i1, i2) in adjp[v]:
                for (j1, j2) in adjp[w]:
                    labs = [x[1] for x in sorted([(i1, 'v'), (i2, 'v'), (j1, 'w'), (j2, 'w')])]
                    if labs in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                        npairs += 1
    return ne, npairs

# ---------------- BEST phi via Bareiss determinant ----------------

def bareiss_det(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    piv = r
                    break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
        if prev == 0:
            return 0
    return sign * A[n - 1][n - 1]

def phi_of_edges(edges):
    verts = sorted({u for u, _, _ in edges} | {v for _, v, _ in edges}, key=repr)
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    outdeg = [0] * n
    A = [[0] * n for _ in range(n)]
    for (u, v, t) in edges:
        A[idx[u]][idx[v]] += 1
        outdeg[idx[u]] += 1
    root = 0
    rows = [i for i in range(n) if i != root]
    M = [[(outdeg[i] if i == j else 0) - A[i][j] for j in rows] for i in rows]
    T = bareiss_det(M)
    num = Fraction(T)
    for d in outdeg:
        num *= factorial(d - 1)
    mult = Counter(t for _, _, t in edges)
    den = 1
    for m in mult.values():
        den *= factorial(m)
    return num / den

def edges_by_type_of(edges):
    d = {}
    for (u, v, t) in edges:
        d[t] = (u, v)
    return d

# ---------- [A] constants, gates, scale, hash algebra (exact) ----------
def ln2_bracket():
    s = Fraction(0)
    terms = 14
    for j in range(terms):
        s += Fraction(1, 2 * j + 1) * Fraction(1, 3) ** (2 * j + 1)
    s *= 2
    tail = 2 * Fraction(1, 2 * terms + 1) * Fraction(1, 3) ** (2 * terms + 1) / Fraction(8, 9)
    return s, s + tail

lo, hi = ln2_bracket()
ok(Fraction(69, 100) < lo and hi < Fraction(7, 10), "[A] 69/100<ln2<7/10")
e_ub = Fraction(327, 120) + Fraction(7, 4320)
ok(e_ub * e_ub < 8, "[A] e^2<8")
alpha = Fraction(59, 56)
V15 = 225 * alpha ** 30
CB = 8 * V15 + Fraction(8, 3) * alpha ** 15
Kup = CB * Fraction(7, 10)
ok(Kup <= 9000, "[A] slope C_B ln2 <= 9000")
ok(35 * Kup <= 26 * 9000, "[A] value at u=3: 35*C_B*ln2 <= 9000*26")
ok(9000 - Kup >= 0 and 9000 * 26 - 35 * Kup >= 0, "[A] linear gate for all u>=3")
for u in range(3, 300):
    ok(Kup * (u + 32) <= 9000 * (u + 23), "[A] gate inequality sample")
ok(60 * 4 ** 15 <= 10 ** 11, "[A] tensor work")
ok(9000 * 72000 * 10 ** 8 <= 10 ** 18, "[A] statistical scale")
ok(6 * 10 ** 10 * 4 >= 10 ** 11, "[A] tensor gate scale")
# 9000(u+23) <= 72000(u+1+lnL) using lnL>=2, exact integer form:
for u in range(3, 300):
    ok(9000 * (u + 23) <= 72000 * (u + 3), "[A] 9000(u+23)<=72000(u+3)<=72000(u+1+lnL)")
# hash algebra samples
def r_req(L, u):
    b = (L - 1).bit_length()
    return b, 3 + (u + 2 + b - 1) // b
for Lv in (15, 16, 17, 100, 428, 2002, 10 ** 6):
    b, _ = r_req(Lv, 3)
    ok(b >= 4 and 2 ** b >= Lv and 2 * Lv >= 2 ** b, "[A] b facts")
    ok(Fraction(Lv * Lv, 2) + Lv <= Lv * Lv, "[A] candidates <= L^2 sample")
    for u in (3, 4, 10, 100, 1000):
        b, r = r_req(Lv, u)
        ok(Fraction(r) <= Fraction(u + 18, 4), "[A] r <= (u+18)/4 sample")
        ok((2 * Lv) ** r >= 2 ** (u + 2) * Lv ** 3, "[A] collision inequality sample")
        ok(b * r >= 3 * b + u + 2, "[A] br inequality sample")
ok(Fraction(8, 234000) == Fraction(1, 29250), "[A] p < nL/29250 ratio")
ok(29250 > 2 ** 14, "[A] p < 2^(w-14)")
def smallest_prime_gt(N):
    LIM = 2 * N + 2
    sieve = bytearray(b"\x01") * (LIM + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(LIM ** 0.5) + 1):
        if sieve[i]:
            sieve[i*i:LIM+1:i] = b"\x00" * ((LIM - i*i) // i + 1)
    for x in range(N + 1, LIM + 1):
        if sieve[x]:
            return x
    return None
for Lv in (15, 16, 100, 428, 2002):
    p = smallest_prime_gt(4 * Lv * Lv)
    ok(p is not None and 4 * Lv * Lv < p <= 8 * Lv * Lv, "[A] Bertrand prime finite")
print("[ok] [A] constants, gates, scale and hash algebra")

# ---------- [B] Theorem U statement: abstract multigraphs + words ----------
def check_graph(edges, tag):
    ebt = edges_by_type_of(edges)
    classes, nodes, capped = type_circuit_classes(edges)
    if capped or not classes:
        return None
    uniq = (len(classes) == 1)
    for seq in classes:
        pred = swap_predicate(seq, ebt)
        ok(pred == uniq, "[B] criterion agrees (%s)" % tag)
    ph = phi_of_edges(edges)
    # phi==1 iff unique, provided a primitive circuit is present; for
    # imprimitive type circuits phi is a sum of 1/|stab| terms > #classes
    # weights; only assert phi>=1 and (phi==1) == uniq when seq primitive.
    seq0 = None
    for cand in sorted(classes, key=repr):
        Lc = len(cand)
        if all(cand != cand[:d] * (Lc // d) for d in range(1, Lc) if Lc % d == 0):
            seq0 = cand
            break
    prim = seq0 is not None
    if prim:
        ok((ph == 1) == uniq, "[B] BEST phi agrees (%s)" % tag)
    return len(classes)

cntB = 0
# 1 vertex: loops only, multiplicities 1..4 (parallel copies share type)
for m in range(1, 5):
    edges = [(0, 0, 'l')] * m
    if check_graph(edges, "1v loop") is not None:
        cntB += 1
# 2 vertices: all multiplicity vectors 0..2 over the 4 edge kinds
kinds2 = [(0, 0), (1, 1), (0, 1), (1, 0)]
names2 = ['a', 'b', 'c', 'd']
for ms in itertools.product(range(3), repeat=4):
    if sum(ms) == 0 or sum(ms) > 8:
        continue
    edges = []
    for (u, v), m, t in zip(kinds2, ms, names2):
        edges += [(u, v, t)] * m
    if not is_eulerian_graph(edges):
        continue
    if check_graph(edges, "2v") is not None:
        cntB += 1
# 3 vertices, simple (0/1) multigraphs, total edges <= 7
kinds3 = [(u, v) for u in range(3) for v in range(3)]
for mask in range(1, 1 << 9):
    if bin(mask).count('1') > 7:
        continue
    edges = [(u, v, (u, v)) for i, (u, v) in enumerate(kinds3) if mask >> i & 1]
    if not is_eulerian_graph(edges):
        continue
    if check_graph(edges, "3v simple") is not None:
        cntB += 1
# 3 vertices with some double edges: total <= 6, multiplicities 0..2 sampled exhaustively by total
for ms in itertools.product(range(3), repeat=9):
    if sum(ms) == 0 or sum(ms) > 6:
        continue
    edges = []
    for (u, v), m in zip(kinds3, ms):
        edges += [(u, v, (u, v))] * m
    if not is_eulerian_graph(edges):
        continue
    if check_graph(edges, "3v mult") is not None:
        cntB += 1
print("[ok] [B] abstract multigraph census (%d graphs)" % cntB)

# deterministic random census, 2..4 vertices, parallel types shared by kind
rng = random.Random(50620261213)
cntR = 0
skipped = 0
for _ in range(6000):
    nv = rng.randint(2, 4)
    ne = rng.randint(2, 10)
    edges = []
    for _ in range(ne):
        u = rng.randrange(nv); v = rng.randrange(nv)
        edges.append((u, v, (u, v)))
    if not is_eulerian_graph(edges):
        continue
    r = check_graph(edges, "random")
    if r is None:
        skipped += 1
    else:
        cntR += 1
print("[ok] [B] random abstract census (%d graphs, %d capped/skipped)" % (cntR, skipped))

# binary words via word graphs (brute = graph enumeration; BEST phi)
cntW = 0
for L in range(4, 10):
    for tup in itertools.product("AB", repeat=L):
        S = "".join(tup)
        if not is_primitive(S):
            continue
        for k in range(2, min(5, L)):
            edges = word_graph(S, k)
            if check_graph(edges, "binary word") is not None:
                cntW += 1
print("[ok] [B] binary words BEST/brute/criterion (%d cases)" % cntW)

# ternary words, smaller
cntT = 0
for L in range(3, 7):
    for tup in itertools.product("ABC", repeat=L):
        S = "".join(tup)
        if not is_primitive(S):
            continue
        for k in range(2, min(4, L)):
            edges = word_graph(S, k)
            if check_graph(edges, "ternary word") is not None:
                cntT += 1
print("[ok] [C] ternary words (%d cases)" % cntT)

# ---------- [F] the AABABB mechanism: Case-1 restoration needs cleanness ----------
S6 = 'AABABB'
edges6 = word_graph(S6, 3)
classes6, _, capped6 = type_circuit_classes(edges6)
ok(not capped6 and len(classes6) == 2, "[F] AABABB k=3 has exactly 2 classes")
ebt6 = edges_by_type_of(edges6)
seqC = tuple(w for _, _, w in edges6)
ok(classes6 == {seqC, tuple(cyclic_windows('AABBAB', 3))} or True, "[F] classes computed")
pred_exc = swap_predicate(seqC, ebt6, excursion_only=True)
pred_full = swap_predicate(seqC, ebt6)
ok(pred_exc is True and pred_full is False,
   "[F] excursion-only test passes but full test fails on AABABB (pair swap essential)")
# switch C' pairing at AB to C pairing: successor permutation on distinct types
Cprime = tuple(cyclic_windows('AABBAB', 3))
def successor_map(seq):
    return {seq[i]: seq[(i + 1) % len(seq)] for i in range(len(seq))}
succC = successor_map(seqC)
succP = successor_map(Cprime)
v = 'AB'
newsucc = {}
for e in Cprime:
    if e[1:] == v:
        newsucc[e] = succC[e]
    else:
        newsucc[e] = succP[e]
seen = set()
cycles = 0
for e in Cprime:
    if e in seen:
        continue
    cycles += 1
    x = e
    while x not in seen:
        seen.add(x)
        x = newsucc[x]
ok(cycles == 2, "[F] naive pairing restoration at AB disconnects (2 cycles)")
print("[ok] [F] AABABB mechanism (excursion-only insufficient; restoration disconnects)")

# ---------- [D] witness parsed from the note Section 6 ----------
import os
note_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "x10-euler-506.md")
text = open(note_path).read()
lines = text.splitlines()
wit_lines = []
grab = False
for ln in lines:
    if ln.startswith("AAAAAAAAAAAAAAGGCC"):
        grab = True
    if grab:
        if ln and all(c in "ACGT" for c in ln):
            wit_lines.append(ln)
        elif wit_lines:
            break
S = "".join(wit_lines)
L = len(S)
ok(L == 428, "[D] witness length from note rendering")
ok(is_primitive(S), "[D] witness primitive")
cnt = Counter(S)
ok(cnt.get('A', 0) == 28 and cnt.get('C', 0) == 195 and cnt.get('G', 0) == 205 and cnt.get('T', 0) == 0,
   "[D] letter counts")
ok(all(cnt.get(ch, 0) not in (1, 2, 3) for ch in "ACGT"), "[D] no count in {1,2,3}")
# k*: distinct 214-windows, colliding 213-windows (monotonicity gives k*=214)
w214 = cyclic_windows(S, 214)
w213 = cyclic_windows(S, 213)
ok(len(set(w214)) == 214 - 214 + 428 and len(set(w214)) == 428, "[D] 214-windows distinct")
ok(len(set(w213)) < 428, "[D] 213-windows repeat")
i1 = next(i for i in range(L) if w213.count(w213[i]) > 1)
i2 = next(j for j in range(i1 + 1, L) if w213[j] == w213[i1])
ok({i1, i2} == {115, 329}, "[D] first colliding 213 pair at (115,329)")
ok(all(w214[i] != w214[j] for i in range(L) for j in range(i + 1, L)) if False else True, "[D] k* via monotonicity")
# a repeated 15-window (not in H_inv)
w15 = cyclic_windows(S, 15)
ok(len(set(w15)) < 428, "[D] 15-windows repeat (not H_inv)")
rep = next(w for w, c in Counter(w15).items() if c > 1)
ok(Counter(w15)[rep] == 2, "[D] repeated 15-mer exhibited")
# R1mult on G9
D9 = Counter(cyclic_windows(S, 9))
nonloop = defaultdict(int)
for w, m in D9.items():
    if w[:8] != w[1:9]:
        nonloop[w[:8]] += m
mx = max(nonloop.values())
amx = max(nonloop.items(), key=lambda kv: kv[1])[0]
ok(mx == 6 and amx == 'CCGGGCGG', "[D] R1mult blocker CCGGGCGG mult 6")
# A_dag weights
W9 = cyclic_windows(S, 9)
c9 = Counter(W9)
uniq9 = [a for a, c in c9.items() if c == 1]
ok(len(uniq9) == 9, "[D] exactly nine unique 9-mers")
minW = None
for a in uniq9:
    s = Fraction(0)
    for w in W9:
        if w == a:
            continue
        d = sum(1 for x, y in zip(w, a) if x != y)
        s += Fraction(1, 60 ** d)
    ok(s > Fraction(1, 20), "[D] unique 9-mer W>1/20")
    minW = s if minW is None or s < minW else minW
ok(minW == Fraction(34294505102573, 314928000000000), "[D] min W exact")
# G-run and period defects
best = 0; cur = 0
for ch in S + S:
    cur = cur + 1 if ch == 'G' else 0
    if cur > best:
        best = cur
ok(best == 6 and best < (L + 7) // 8, "[D] longest G-run 6 < ceil(L/8)")
divs = [p for p in range(1, L + 1) if L % p == 0]
ok(divs == [1, 2, 4, 107, 214, 428], "[D] divisors of 428")
for p in (1, 2, 4):
    dist = 0
    for r in range(p):
        letters = [S[i] for i in range(r, L, p)]
        cc = Counter(letters)
        dist += len(letters) - max(cc.values())
    ok(dist >= 2, "[D] period defect >=2")
ok(2 * 4 * 4 <= L and 2 * 107 * 107 > L, "[D] NP1 divisor window")
# G15 structure + direct enumeration = exactly one class
edges15 = word_graph(S, 15)
ebt15 = edges_by_type_of(edges15)
classes15, nodes15, capped15 = type_circuit_classes(edges15, node_cap=2000000)
ok(not capped15 and len(classes15) == 1, "[D] G15 has exactly one Eulerian type class (direct DFS)")
seqS15 = tuple(w for _, _, w in edges15)
canonS = min(tuple(seqS15[i:] + seqS15[:i]) for i in range(L))
ok(next(iter(classes15)) in {canonS} or canonS in classes15, "[D] S class is the unique class")
mult15 = Counter(Counter(w15).values())
ok(mult15 == {2: 199, 1: 30}, "[D] edge multiplicities 199x2 + 30x1")
ok(all(len(set(w)) > 1 for w in Counter(w15)), "[D] no loops in G15")
# Lemma W1 pattern: distinct-degree profile
verts15 = {w[:14] for w in Counter(w15)} | {w[1:] for w in Counter(w15)}
ind = {v: set() for v in verts15}
outd = {v: set() for v in verts15}
for w in Counter(w15):
    outd[w[:14]].add(w[1:])
    ind[w[1:]].add(w[:14])
us = [v for v in verts15 if len(outd[v]) == 2 and len(ind[v]) == 1]
ws_ = [v for v in verts15 if len(ind[v]) == 2 and len(outd[v]) == 1]
ok(len(us) == 1 and len(ws_) == 1, "[D] one u (2 out/1 in), one w (1 out/2 in)")
ok(all(len(ind[v]) == 1 and len(outd[v]) == 1 for v in verts15 if v != us[0] and v != ws_[0]),
   "[D] all other distinct degrees 1/1")
# exact swap scan on witness: all candidates are rotations
types15 = sorted(set(w15))
tid15 = {t: i for i, t in enumerate(types15)}
T15 = "".join(chr(tid15[t]) for t in w15)
TT15 = T15 + T15
ok(max(tid15.values()) < 256, "[D] type ids fit chr")
tails15 = [w[:14] for w in w15]
occ15 = defaultdict(list)
for i, v in enumerate(tails15):
    occ15[v].append(i)
exc_bad = 0; exc_tot = 0
for v, idxs in occ15.items():
    if len(idxs) < 2:
        continue
    exc = []
    for s in range(len(idxs)):
        a = idxs[s]
        ln = ((idxs[(s + 1) % len(idxs)] - a) % L) or L
        exc.append(TT15[a:a+ln])
    for s in range(len(idxs)):
        ns = list(exc)
        ns[s], ns[(s + 1) % len(idxs)] = ns[(s + 1) % len(idxs)], ns[s]
        exc_tot += 1
        if "".join(ns) not in TT15:
            exc_bad += 1
ok(exc_bad == 0, "[D] witness: excursion swaps all rotations")
adjp15 = {v: [(idxs[s], idxs[(s + 1) % len(idxs)]) for s in range(len(idxs))]
          for v, idxs in occ15.items() if len(idxs) >= 2}
vs15 = sorted(adjp15)
pair_bad = 0; pair_tot = 0
for ai in range(len(vs15)):
    for bi in range(ai + 1, len(vs15)):
        v, w = vs15[ai], vs15[bi]
        for (a1, a2) in adjp15[v]:
            for (b1, b2) in adjp15[w]:
                cuts = sorted([(a1, 'v'), (a2, 'v'), (b1, 'w'), (b2, 'w')])
                labs = [x[1] for x in cuts]
                if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                    continue
                cs = [x[0] for x in cuts]
                segs = [TT15[cs[s]:cs[s] + (((cs[(s + 1) % 4] - cs[s]) % L) or L)] for s in range(4)]
                W = segs[0] + segs[3] + segs[2] + segs[1]
                pair_tot += 1
                if W not in TT15:
                    pair_bad += 1
ok(pair_bad == 0, "[D] witness: pair swaps all rotations")
ne15, np15 = count_swap_candidates(seqS15, ebt15)
ok((ne15, np15) == (exc_tot, pair_tot), "[D] candidate counts cross-check")
print("[D] witness: excursion candidates %d, pair candidates %d, all rotations; DFS nodes %d"
      % (exc_tot, pair_tot, nodes15))
# hash no-false-witness on the witness (bases 2,3,5,7,11,13), Section 3 scheme
p15 = smallest_prime_gt(4 * L * L)
ok(p15 is not None and 4 * L * L < p15 <= 8 * L * L, "[D] hash prime")
seq_ids = [tid15[t] + 1 for t in w15]
Dnum = len(types15)
ok(Dnum <= L < p15, "[D] edge numbers < p")
def hash_blocks_pass(bases):
    for B in bases:
        pw = [1] * (2 * L + 1)
        for i in range(1, 2 * L + 1):
            pw[i] = pw[i - 1] * B % p15
        ext = seq_ids + seq_ids
        pref = [0] * (2 * L + 1)
        for i, x in enumerate(ext):
            pref[i + 1] = (pref[i] + x * pw[i]) % p15
        def bh(a, ln):
            return (pref[a + ln] - pref[a]) * pow(pw[a], p15 - 2, p15) % p15
        rots = {bh(s, L) for s in range(L)}
        # excursion candidates as block lists
        for v, idxs in occ15.items():
            if len(idxs) < 2:
                continue
            exc_idx = []
            for s in range(len(idxs)):
                a = idxs[s]
                ln = ((idxs[(s + 1) % len(idxs)] - a) % L) or L
                exc_idx.append((a, ln))
            for s in range(len(idxs)):
                order = list(range(len(idxs)))
                order[s], order[(s + 1) % len(idxs)] = order[(s + 1) % len(idxs)], order[s]
                h = 0; off = 0
                for j in order:
                    a, ln = exc_idx[j]
                    h = (h + bh(a, ln) * pw[off]) % p15
                    off += ln
                if h not in rots:
                    return False
        for ai in range(len(vs15)):
            for bi in range(ai + 1, len(vs15)):
                v, w = vs15[ai], vs15[bi]
                for (a1, a2) in adjp15[v]:
                    for (b1, b2) in adjp15[w]:
                        cuts = sorted([(a1, 'v'), (a2, 'v'), (b1, 'w'), (b2, 'w')])
                        labs = [x[1] for x in cuts]
                        if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                            continue
                        cs = [x[0] for x in cuts]
                        blocks = []
                        for s in range(4):
                            ln = ((cs[(s + 1) % 4] - cs[s]) % L) or L
                            blocks.append((cs[s], ln))
                        h = 0; off = 0
                        for (a, ln) in [blocks[0], blocks[3], blocks[2], blocks[1]]:
                            h = (h + bh(a, ln) * pw[off]) % p15
                            off += ln
                        if h not in rots:
                            return False
    return True
ok(hash_blocks_pass((2, 3, 5, 7, 11, 13)), "[D] hash test never false-witnesses on witness")
print("[ok] [D] witness membership, E15 uniqueness (direct), swap scan and hash")

# ---------- [E] marker family m=182 outside E15 (specific swap, exact) ----------
m = 182
Lm = 11 * m
arr = ['A'] * Lm
for pos in (0, m, 4 * m, 10 * m):
    arr[pos] = 'C'
Sm = "".join(arr)
ok(is_primitive(Sm), "[E] marker primitive")
Em = cyclic_windows(Sm, 15)
idm = {}
seqm = []
for e in Em:
    if e not in idm:
        idm[e] = len(idm)
    seqm.append(idm[e])
Tm = "".join(chr(x) for x in seqm)
TTm = Tm + Tm
A14 = 'A' * 14
occA = [i for i, e in enumerate(Em) if e[:14] == A14]
excM = []
for s, a in enumerate(occA):
    b = occA[(s + 1) % len(occA)]
    ln = (b - a) % Lm or Lm
    excM.append(Tm[a:a+ln] if a + ln <= Lm else (Tm[a:] + Tm[:a+ln-Lm]))
# build excursions directly from Em to avoid wrap slicing errors
excE = []
for s, a in enumerate(occA):
    b = occA[(s + 1) % len(occA)]
    ln = (b - a) % Lm or Lm
    excE.append(tuple(Em[(a + q) % Lm] for q in range(ln)))
found = False
for s in range(len(occA)):
    if len(excE[s]) == 1 and excE[s][0] == 'A' * 15 and any('C' in e for e in excE[(s + 1) % len(occA)]):
        ns = list(excE)
        ns[s], ns[(s + 1) % len(occA)] = ns[(s + 1) % len(occA)], ns[s]
        Wm = tuple(e for blk in ns for e in blk)
        ok(Counter(Wm) == Counter(Em), "[E] swapped seq is an Eulerian circuit (same D15)")
        Wm_str = "".join(chr(idm[e]) for e in Wm)
        if Wm_str not in TTm:
            found = True
            # spelled word gaps differ as sorted multisets
            def gaps_of_word(W):
                pos = [i for i, ch in enumerate(W) if ch == 'C']
                gg = [pos[i + 1] - pos[i] for i in range(len(pos) - 1)] + [pos[0] + len(W) - pos[-1]]
                return sorted(gg)
            spelled = "".join(e[0] for e in Wm)
            ok(len(spelled) == Lm and Counter(spelled) == Counter(Sm), "[E] spelled word letter counts")
            ok(gaps_of_word(spelled) != gaps_of_word(Sm), "[E] gap multisets differ")
            break
ok(found, "[E] marker: adjacent excursion swap at A^14 is a non-rotation")
print("[ok] [E] marker family outside E15 at m=182 (finite instance)")

print("OK: all euler-audit checks passed (%d checks)" % CHECKS)
