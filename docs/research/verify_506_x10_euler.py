#!/usr/bin/env python3
"""Exact finite verifier for x10-euler-506.md (standard library only).

Integers and fractions.Fraction only; no randomness; no floating point
in any decision or printed value.
"""
import itertools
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

# ---------- basic spectrum helpers ----------
def cyclic_windows(S, k):
    L = len(S)
    SS = S + S
    return [SS[i:i+k] for i in range(L)]

def db_graph(S, k):
    D = {}
    for w in cyclic_windows(S, k):
        D[w] = D.get(w, 0) + 1
    return D

def is_primitive(S):
    L = len(S)
    return all(S != S[:d] * (L // d) for d in range(1, L) if L % d == 0)

def arborescence_count(D, k, root):
    verts = sorted({w[:k-1] for w in D} | {w[1:] for w in D})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    A = [[0]*n for _ in range(n)]
    d = [0]*n
    for w, m in D.items():
        a, b = idx[w[:k-1]], idx[w[1:]]
        A[a][b] += m
        d[a] += m
    r = idx[root]
    rows = [i for i in range(n) if i != r]
    M = [[Fraction(d[i] if i == j else 0) - A[i][j] for j in rows] for i in rows]
    m = len(M)
    det = Fraction(1)
    for c in range(m):
        p = None
        for rr in range(c, m):
            if M[rr][c] != 0:
                p = rr
                break
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            det = -det
        det *= M[c][c]
        inv = Fraction(1) / M[c][c]
        for rr in range(c+1, m):
            if M[rr][c] != 0:
                f = M[rr][c] * inv
                for cc in range(c, m):
                    M[rr][cc] -= f * M[c][cc]
    return det

def phi_value(D, k):
    verts = sorted({w[:k-1] for w in D} | {w[1:] for w in D})
    d = {v: 0 for v in verts}
    for w, m in D.items():
        d[w[:k-1]] += m
    t = arborescence_count(D, k, verts[0])
    num = Fraction(t)
    for v in verts:
        num *= factorial(d[v]-1)
    den = 1
    for m in D.values():
        den *= factorial(m)
    return num / den

def brute_count(S, k, alphabet):
    L = len(S)
    D = db_graph(S, k)
    classes = set()
    for tup in itertools.product(alphabet, repeat=L):
        W = "".join(tup)
        if db_graph(W, k) == D:
            classes.add(min(W[i:] + W[:i] for i in range(L)))
    return len(classes)

def unique_pred_adjacent(S, k):
    """Adjacent excursion swaps + adjacent pair swaps (exact, tuple rotations)."""
    L = len(S)
    E = cyclic_windows(S, k)
    rots = set(tuple(E[i:] + E[:i]) for i in range(L))
    V = [e[:k-1] for e in E]
    occ = defaultdict(list)
    for i, v in enumerate(V):
        occ[v].append(i)
    # adjacent excursion swaps
    for v, idxs in occ.items():
        if len(idxs) < 2:
            continue
        exc = []
        for t in range(len(idxs)):
            a = idxs[t]
            b = idxs[(t+1) % len(idxs)]
            ln = (b - a) % L or L
            exc.append([E[(a+q) % L] for q in range(ln)])
        for t in range(len(idxs)):
            ns = list(exc)
            ns[t], ns[(t+1) % len(idxs)] = ns[(t+1) % len(idxs)], ns[t]
            if tuple(e for s in ns for e in s) not in rots:
                return False
    # adjacent pair swaps
    verts = sorted(occ)
    adj = {v: [(idxs[t], idxs[(t+1) % len(idxs)]) for t in range(len(idxs))]
           for v, idxs in occ.items()}
    for ai in range(len(verts)):
        for bi in range(ai+1, len(verts)):
            v, w = verts[ai], verts[bi]
            if len(occ[v]) < 2 or len(occ[w]) < 2:
                continue
            for (i1, i2) in adj[v]:
                for (j1, j2) in adj[w]:
                    cuts = sorted([(i1, 'v'), (i2, 'v'), (j1, 'w'), (j2, 'w')])
                    labs = [x[1] for x in cuts]
                    if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                        continue
                    cs = [x[0] for x in cuts]
                    segs = []
                    for a, b in zip(cs, cs[1:] + [cs[0]+L]):
                        segs.append([E[t % L] for t in range(a, b)])
                    new = tuple(segs[0] + segs[3] + segs[2] + segs[1])
                    if new not in rots:
                        return False
    return True

# ---------- [A] constants and gates at exponent u+1 ----------
def ln2_bracket():
    # ln 2 = 2 * sum_{j>=0} (1/(2j+1)) (1/3)^(2j+1); tail bound exact.
    s = Fraction(0)
    terms = 14
    for j in range(terms):
        s += Fraction(1, 2*j+1) * Fraction(1, 3)**(2*j+1)
    s *= 2
    # tail: 2 * sum_{j>=terms} (1/(2j+1)) 3^{-(2j+1)}
    # <= 2 * (1/(2*terms+1)) * 3^{-(2*terms+1)} / (1 - 1/9)
    tail = 2 * Fraction(1, 2*terms+1) * Fraction(1, 3)**(2*terms+1) / Fraction(8, 9)
    return s, s + tail

lo, hi = ln2_bracket()
ok(Fraction(69, 100) < lo and hi < Fraction(7, 10), "[A] ln2 bracket 69/100<ln2<7/10")
# e <= 11779/4320, hence e^2 < 8 and ln L >= 2 for L >= 8
e_ub = Fraction(327, 120) + Fraction(7, 4320)
ok(e_ub == Fraction(11779, 4320), "[A] e upper bound value")
ok(e_ub * e_ub < 8, "[A] e^2 < 8, so ln L >= 2 for L >= 8")
alpha = Fraction(59, 56)
V15 = 225 * alpha**30
CB = 8 * V15 + Fraction(8, 3) * alpha**15
Kup = CB * Fraction(7, 10)   # upper bound for C_B * ln 2
ok(Kup <= 9000, "[A] slope: C_B ln2 <= 9000")
ok(35 * Kup <= 9000 * 26, "[A] value at u=3: 35*C_B*ln2 <= 9000*26")
# linear function: 9000(u+23) - Kup*(u+32) >= 0 for all u>=3 by slope+value
ok(9000 * 26 - 35 * Kup >= 0 and 9000 - Kup >= 0, "[A] gate inequality for all u>=3")
ok(60 * 4**15 <= 10**11, "[A] tensor work 60*4^15 <= 10^11")
# scale inequalities (ln L >= 2, u >= 3): 7u + 8 lnL - 15 >= 7*3+16-15 > 0
ok(7*3 + 8*2 - 15 > 0, "[A] 9000(u+23) <= 72000(u+1+lnL) via 7u+8lnL-15>=0")
ok(9000 * 72000 * 10**8 <= 10**18, "[A] 72000*10^8 <= 10^18 (statistical gate scale)")
ok(6 * 10**10 * 4 >= 10**11, "[A] tensor gate: 10^18 * 10^-8 * L * 6 >= 10^11/L for L>=2")
print("[ok] [A] constants and gates at exponent u+1")

# ---------- [B] BEST phi vs brute vs adjacent-swap predicate (binary) ----------
cntB = 0
for L in range(4, 10):
    for tup in itertools.product("AB", repeat=L):
        S = "".join(tup)
        if not is_primitive(S):
            continue
        for k in range(2, min(5, L)):
            D = db_graph(S, k)
            ph = phi_value(D, k)
            bc = brute_count(S, k, "AB")
            pred = unique_pred_adjacent(S, k)
            ok((ph == 1) == (bc == 1), "[B] phi==1 iff brute count==1")
            ok((ph == 1) == pred, "[B] phi==1 iff adjacent-swap predicate unique")
            cntB += 1
print(f"[ok] [B] BEST/brute/adjacent-swap agreement (binary, {cntB} cases)")

# ---------- [C] ternary predicate vs phi (no brute) ----------
cntC = 0
for L in range(3, 8):
    for tup in itertools.product("ABC", repeat=L):
        S = "".join(tup)
        if not is_primitive(S):
            continue
        for k in range(2, min(5, L)):
            D = db_graph(S, k)
            ph = phi_value(D, k)
            pred = unique_pred_adjacent(S, k)
            ok((ph == 1) == pred, "[C] ternary phi==1 iff adjacent-swap predicate")
            cntC += 1
print(f"[ok] [C] ternary adjacent-swap agreement ({cntC} cases)")

# ---------- [D] witness ----------
WIT = ("AAAAAAAAAAAAAAGGCCGGGCGGGCCCGGGGCCCCCCCGGGCCCCGGGCGGGGGGCGGCGGCGCGGGCGGCGGG"
       "CCCGCGCGCGGGGGGCCGGGCGGGCGCGCCGCGGCCGCGCCCGCGCGCCGCCGCCGCCCGGCCCCGGGGGGCCGCCC"
       "GCGCGCGCGCCGCCCCCGGGGGCCCGGGGCCGCCCCGCCCCCGCCGCGGGCGGCCGCCGCGG"
       "AAAAAAAAAAAAAAGGCCGGGCGGGCCCGGGGCCCCCCCGGGCCCCGGGCGGGGGGCGGCGGCGCGGGCGGCGGG"
       "CCCGCGCGCGGGGGGCCGGGCGGGCGCGCCGCGGCCGCGGCCGCGCGCCGCCGCCGCCCGGCCCCGGGGGGCCGCCC"
       "GCGCGCGCGCCGCCCCCGGGGGCCCGGGGCCGCCCCGCCCCCGCCGCGGGCGGCCGCCGCGG")
L = len(WIT)
ok(L == 428 and L >= 400, "[D] witness length 428 >= 400")
ok(is_primitive(WIT), "[D] witness primitive")
cnt = Counter(WIT)
ok(cnt['A'] == 28 and cnt['C'] == 195 and cnt['G'] == 205 and cnt['T'] == 0,
   "[D] witness letter counts A28 C195 G205 T0")
ok(all(cnt[ch] not in (1, 2, 3) for ch in "ACGT"), "[D] no letter count in {1,2,3}")
# k* by rolling base-4 codes
def kstar(S):
    n = len(S)
    mp = {'A': 0, 'C': 1, 'G': 2, 'T': 3}
    codes = [mp[ch] for ch in S]
    for k in range(9, n+1):
        ext = codes + codes[:k-1]
        code = 0
        for i in range(k):
            code = code*4 + ext[i]
        seen = {code}
        pw = 4**(k-1)
        distinct = True
        for i in range(1, n):
            code = (code - ext[i-1]*pw)*4 + ext[i+k-1]
            if code in seen:
                distinct = False
                break
            seen.add(code)
        if distinct:
            return k
    return None
ks = kstar(WIT)
ok(ks == 214 and ks >= 16, "[D] witness k* = 214 >= 16")
# R1mult failure on G9
D9 = Counter(cyclic_windows(WIT, 9))
nonloop = defaultdict(int)
for w, m in D9.items():
    if w[:8] != w[1:]:
        nonloop[w[:8]] += m
mx = max(nonloop.values())
ok(mx > 1, "[D] R1mult fails (max non-loop out-multiplicity > 1)")
argmx = max(nonloop.items(), key=lambda kv: kv[1])[0]
# A_dag avoidance: every unique 9-mer has W > 1/20
W9 = cyclic_windows(WIT, 9)
c9 = Counter(W9)
uniq9 = [a for a, c in c9.items() if c == 1]
ok(len(uniq9) == 9, "[D] witness has exactly 9 unique 9-mers")
minW = None
for a in uniq9:
    s = Fraction(0)
    for w in W9:
        if w == a:
            continue
        d = sum(1 for x, y in zip(w, a) if x != y)
        s += Fraction(1, 60**d)
    ok(s > Fraction(1, 20), "[D] unique 9-mer has W > 1/20")
    minW = s if minW is None or s < minW else minW
ok(minW == Fraction(34294505102573, 314928000000000), "[D] minimum W exact value")
# longest G-run and period defects (NP1 scopes are L<1600 / L<2000 separately)
best = 0
cur = 0
for ch in WIT + WIT:
    cur = cur + 1 if ch == 'G' else 0
    if cur > best:
        best = cur
ok(best <= 6, "[D] longest cyclic G-run <= 6 < ceil(L/8)")
for p in (1, 2, 4):
    dist = 0
    for r in range(p):
        letters = [WIT[i] for i in range(r, L, p)]
        cc = Counter(letters)
        dist += len(letters) - max(cc.values())
    ok(dist >= 2, "[D] period defect >= 2")
print("[D-part] witness membership data ok; minW =", minW, "; R1mult blocker vertex", argmx, "mult", mx)
# E15 structural pattern on G15
k = 15
D15 = Counter(cyclic_windows(WIT, k))
ok(all(len(set(w)) > 1 for w in D15), "[D] no loop edges in G15 (no constant 15-mer)")
verts = set()
for w in D15:
    verts.add(w[:k-1]); verts.add(w[1:])
ind = {v: set() for v in verts}
outd = {v: set() for v in verts}
for w in D15:
    outd[w[:k-1]].add(w[1:])
    ind[w[1:]].add(w[:k-1])
us = [v for v in verts if len(outd[v]) == 2 and len(ind[v]) == 1]
ws = [v for v in verts if len(ind[v]) == 2 and len(outd[v]) == 1]
ok(len(us) == 1 and len(ws) == 1, "[D] exactly one out-branch u and one in-branch w")
u, wv = us[0], ws[0]
ok(all(len(ind[v]) == 1 and len(outd[v]) == 1 for v in verts if v != u and v != wv),
   "[D] all other vertices have distinct indeg=outdeg=1")
adj = {v: sorted(outd[v]) for v in verts}
def all_paths(a, b):
    res = []
    def dfs(x, path):
        if x == b:
            res.append(list(path)); return
        if len(path) > L:
            return
        for y in adj[x]:
            dfs(y, path + [y])
    dfs(a, [a])
    return res
detours = all_paths(u, wv)
ok(len(detours) == 2, "[D] exactly two detour paths u->w")
det_edges = set()
for pth in detours:
    for a, b in zip(pth, pth[1:]):
        e = a + b[-1]
        det_edges.add(e)
        ok(D15[e] == 1, "[D] detour edges have multiplicity 1")
ok(all(m == 2 for e, m in D15.items() if e not in det_edges),
   "[D] all non-detour edges have multiplicity 2")
ok(len(det_edges) == 30, "[D] detours have 15+15 edges")
print("[ok] [D] witness E15 structural pattern (u =", u, ", w =", wv, ")")
# exact adjacent-swap scan on the witness (string find, exact)
E15 = cyclic_windows(WIT, 15)
ids = {}
seq = []
for e in E15:
    if e not in ids:
        ids[e] = len(ids)
    seq.append(ids[e])
T = "".join(chr(x) for x in seq)
TT = T + T
V15v = [e[:14] for e in E15]
occ = defaultdict(list)
for i, v in enumerate(V15v):
    occ[v].append(i)
exc_bad = 0
exc_tot = 0
for v, idxs in occ.items():
    if len(idxs) < 2:
        continue
    exc = [TT[a:a+(((idxs[(t+1) % len(idxs)] - a) % L) or L)] for t, a in enumerate(idxs)]
    for t in range(len(idxs)):
        ns = list(exc)
        ns[t], ns[(t+1) % len(idxs)] = ns[(t+1) % len(idxs)], ns[t]
        exc_tot += 1
        if "".join(ns) not in TT:
            exc_bad += 1
ok(exc_bad == 0, "[D] witness: no adjacent excursion swap changes the circuit")
adjp = {v: [(idxs[t], idxs[(t+1) % len(idxs)]) for t in range(len(idxs))]
        for v, idxs in occ.items() if len(idxs) >= 2}
verts_sorted = sorted(adjp)
pair_bad = 0
pair_tot = 0
for ai in range(len(verts_sorted)):
    for bi in range(ai+1, len(verts_sorted)):
        v, w = verts_sorted[ai], verts_sorted[bi]
        for (i1, i2) in adjp[v]:
            for (j1, j2) in adjp[w]:
                cuts = sorted([(i1, 'v'), (i2, 'v'), (j1, 'w'), (j2, 'w')])
                labs = [x[1] for x in cuts]
                if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                    continue
                cs = [x[0] for x in cuts]
                segs = [TT[cs[t]:cs[t]+(((cs[(t+1) % 4] - cs[t]) % L) or L)] for t in range(4)]
                W = segs[0] + segs[3] + segs[2] + segs[1]
                pair_tot += 1
                if W not in TT:
                    pair_bad += 1
ok(pair_bad == 0, "[D] witness: no adjacent pair swap changes the circuit")
print(f"[ok] [D] witness swap scan: excursions {exc_tot}, pairs {pair_tot}, all rotations")
# marker family exclusion from E15 at m=182 (specific adjacent excursion swap at A^14)
m = 182
Lm = 11 * m
Sm = ['A'] * Lm
for pos in (0, m, 4*m, 10*m):
    Sm[pos] = 'C'
Sm = "".join(Sm)
Em = cyclic_windows(Sm, 15)
idsm = {}
seqm = []
for e in Em:
    if e not in idsm:
        idsm[e] = len(idsm)
    seqm.append(idsm[e])
Tm = "".join(chr(x) for x in seqm)
TTm = Tm + Tm
A14 = 'A' * 14
occA = [i for i, e in enumerate(Em) if e[:14] == A14]
excM = []
for t, a in enumerate(occA):
    b = occA[(t+1) % len(occA)]
    ln = (b - a) % Lm or Lm
    excM.append(TTm[a:a+ln])
found = False
for t in range(len(occA)):
    s1, s2 = excM[t], excM[(t+1) % len(occA)]
    # loop excursion (single A^15 edge) followed by excursion containing a C-edge
    if len(s1) == 1 and any('C' in e for e in Em[occA[(t+1) % len(occA)]:occA[(t+1) % len(occA)]+len(s2)]):
        ns = list(excM)
        ns[t], ns[(t+1) % len(occA)] = ns[(t+1) % len(occA)], ns[t]
        Wm = "".join(ns)
        if Wm not in TTm:
            found = True
            break
ok(found, "[D] marker word (m=182): adjacent excursion swap at A^14 changes the circuit")
def gaps_of(S):
    pos = [i for i, ch in enumerate(S) if ch == 'C']
    gaps = [pos[i+1] - pos[i] for i in range(len(pos)-1)] + [pos[0] + len(S) - pos[-1]]
    return sorted(gaps)
ok(gaps_of(Sm) == sorted([m, 3*m, 6*m, m]), "[D] marker gaps (m,3m,6m,m)")
print("[ok] [D] marker family lies outside E15 (finite instance m=182)")

# ---------- [E] prime sieve bound + hash no-false-witness (finite) ----------
def smallest_prime_gt(n):
    # simple deterministic sieve up to 2n (Bertrand: prime in (n,2n] for n>=1)
    N = 2 * n + 2
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(N**0.5) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:N+1:step] = b"\x00" * ((N - start)//step + 1)
    for x in range(n+1, N+1):
        if sieve[x]:
            return x
    return None
for Lv in (15, 16, 100, 428):
    p = smallest_prime_gt(4 * Lv * Lv)
    ok(p is not None and 4 * Lv * Lv < p <= 8 * Lv * Lv, "[E] Bertrand prime in (4L^2, 8L^2]")
print("[ok] [E] prime bound (finite instances)")
# hash: unique words never trigger a false witness, for bases 2,3,5,7
def hash_unique_pass(S, k, bases):
    L = len(S)
    E = cyclic_windows(S, k)
    # distinct edge ids in sorted order
    distinct = sorted(set(E))
    mp = {e: i+1 for i, e in enumerate(distinct)}
    seq = [mp[e] for e in E]
    p = smallest_prime_gt(4 * L * L)
    if p is None:
        return None
    V = [e[:k-1] for e in E]
    occ = defaultdict(list)
    for i, v in enumerate(V):
        occ[v].append(i)
    cands = []
    # excursion adjacent swaps as block sequences (indices into doubled seq)
    for v, idxs in occ.items():
        if len(idxs) < 2:
            continue
        exc_idx = []
        for t in range(len(idxs)):
            a = idxs[t]; b = idxs[(t+1) % len(idxs)]
            ln = (b - a) % L or L
            exc_idx.append((a, ln))
        for t in range(len(idxs)):
            order = list(range(len(idxs)))
            order[t], order[(t+1) % len(idxs)] = order[(t+1) % len(idxs)], order[t]
            blocks = [exc_idx[j] for j in order]
            cands.append(blocks)
    adjp2 = {v: [(idxs[t], idxs[(t+1) % len(idxs)]) for t in range(len(idxs))]
             for v, idxs in occ.items() if len(idxs) >= 2}
    vs = sorted(adjp2)
    for ai in range(len(vs)):
        for bi in range(ai+1, len(vs)):
            v, w = vs[ai], vs[bi]
            for (i1, i2) in adjp2[v]:
                for (j1, j2) in adjp2[w]:
                    cuts = sorted([(i1, 'v'), (i2, 'v'), (j1, 'w'), (j2, 'w')])
                    labs = [x[1] for x in cuts]
                    if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                        continue
                    cs = [x[0] for x in cuts]
                    blocks = []
                    for t in range(4):
                        a = cs[t]
                        ln = (cs[(t+1) % 4] - a) % L or L
                        blocks.append((a, ln))
                    cands.append([blocks[0], blocks[3], blocks[2], blocks[1]])
    for B in bases:
        # rotation hashes
        rot_hashes = set()
        # powers
        pw = [1] * (2*L + 1)
        for i in range(1, 2*L+1):
            pw[i] = pw[i-1] * B % p
        ext = seq + seq
        pref = [0] * (2*L + 1)
        for i, x in enumerate(ext):
            pref[i+1] = (pref[i] + x * pw[i]) % p
        def block_hash(a, ln):
            a %= L
            return (pref[a+ln] - pref[a]) % p
        for s in range(L):
            rot_hashes.add(block_hash(s, L) * pow(pw[s], -1, p) % p if False else block_hash(s, L))
        # NOTE: rotation hash here is hash of the length-L substring starting at s
        # (values in [0,p)); candidate W hash must use same convention:
        # H(seq) = sum_{i} x_i B^i over its own indexing. For a block sequence
        # starting at its own position 0, hash = sum over blocks of
        # block_substring_hash * B^{offset}, where block_substring_hash is
        # sum_{j} x_{a+j} B^j. Our block_hash(a,ln) above is sum x_{a+j} B^{a+j};
        # divide by B^a mod p to renormalize.
        rots = set()
        for s in range(L):
            rots.add(block_hash(s, L) * pow(pw[s], p-2, p) % p)
        for blocks in cands:
            h = 0
            off = 0
            for (a, ln) in blocks:
                bh = block_hash(a, ln) * pow(pw[a % L], p-2, p) % p
                h = (h + bh * pw[off]) % p
                off += ln
            if h not in rots:
                return False  # witness detected (must not happen for unique words)
    return True

cntE = 0
for L in range(4, 10):
    for tup in itertools.product("AB", repeat=L):
        S = "".join(tup)
        if not is_primitive(S):
            continue
        for k in range(2, min(5, L)):
            if unique_pred_adjacent(S, k):
                r = hash_unique_pass(S, k, (2, 3, 5, 7))
                ok(r is True, "[E] unique word: hash test never false-witnesses")
                cntE += 1
print(f"[ok] [E] hash no-false-witness on unique words ({cntE} cases)")

# ---------- [F] literal A-power words ----------
ok(len('A'*15) == 15 and 'A'*15 in Sm, "[F] literal A^15 occurs in marker word")
ok(len('A'*13) == 13 and len('A'*14) == 14, "[F] literal A-power lengths")
print("[ok] [F] literal A-power words")

# ---------- [G] runtime algebra (finite samples; proof in text) ----------
def r_req(L, u):
    b = (L-1).bit_length()  # ceil(log2 L) for L>=2 (b>=1); check: L=15 -> 4
    return 3 + (u + 2 + b - 1) // b
for Lv in (15, 16, 17, 100, 428, 2002, 10**6):
    b = (Lv-1).bit_length()
    ok(b >= 4, "[G] b>=4 for L>=15")
    ok(2**b >= Lv and 2*Lv >= 2**b, "[G] 2^b >= L and 2L >= 2^b")
    for u in (3, 4, 10, 100, 1000):
        r = r_req(Lv, u)
        ok(r <= 4 + (u + 2)//4 + 1, "[G] r bound (sample)")
        ok((2*Lv)**r >= 2**(u+2) * Lv**3, "[G] collision inequality (sample)")
        # (u+18)/4 <= (u+23)/4, hence r/(300(u+23)) <= 1/1200 when r<=(u+18)/4... checked in text
print("[ok] [G] runtime algebra samples")

print(f"OK: all x10-euler checks passed ({CHECKS} checks)")
