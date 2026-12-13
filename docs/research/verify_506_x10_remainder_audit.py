#!/usr/bin/env python3
"""Independent exact verifier for x10-remainder-audit-506.md: my own audit
of x10-remainder-506.md (written from the definitions, not from the audited
note's verifier).

Checks:
  [H] ln 2 bracket by my own atanh(1/3) series with exact geometric tail;
      ln 2000 < 77/10 from 2000 < 2^11.
  [A] channel inverse at eps=1/20; C_B(16) recorded fraction reproduced;
      C_B growth; alpha^2 > 11/10; alpha^366 > 10^8; the Theorem C1
      case-k>m gate/N* lower bound at m=182 exceeds 10^6.
  [B] cross-validation of my own BEST determinant against brute-force
      Eulerian-circuit enumeration and of Phi==1 against my own
      adjacent-swap test (primitive binary L=4..9, orders 2..4);
      Lemmas 2.1/2.2 hypotheses => Phi=1 on small words (no counterexample);
      E_k subset E_{k+1} on small words.
  [C] binary census L=17..20 (272, 396, 1216, 2200 words with k*>=16, all
      in E_15 cap E_16): the note's L=17,18 rows and the imported L=19,20
      rows are both recomputed here.
  [D] S400: literal structure, primitivity, counts, k*=200 exactly,
      G_16 two-detour shape and u,w, |Q|=184, detours [16,16], my swap test
      finds no non-rotation swap at order 16, the order-15 A^14 swap witness
      is a non-rotation Eulerian circuit (Phi_15>1), R1mult fails at A^8,
      min anchor weight over the 9 unique 9-mers.
  [E] S_NP: one defect from AC-periodic, p=2<=H_max arithmetic, 17 vertices /
      18 edge types in G_16, unique branch vertex, excursion histogram,
      Phi_16=1 by exact BEST determinant, min anchor weight, R1mult failure
      at CACACACA/ACACACAC (996), G-count, 15-window repeat.
  [F] S_SING: literal structure, T-count 1, counts, G_16 two-detour shape,
      swap test at order 16, min anchor weight over 11 unique 9-mers,
      R1mult failure, 15-window repeat.
  [G] marker family: m=16 (k*=95, D_15=D_16=D_17 equal to the reversal,
      swap witnesses at orders 15/16/17, exact Phi values); m=182
      (k*=1091, D_16 equality, order-16 witness, exact W_1 > L/10).
  [X] imported rows and failed approaches: w40 (Phi_15=2, Phi_16=1) and the
      S400-seed SING variant in A_dag.
  [R] the exact remainder identity and disjointness on all admissible
      assignments, and that the unsubtracted display differs exactly when
      E_16 meets P or U (both witnessed).
Standard library only; integers and Fractions only; no randomness; no
floating point in any decision or printed value; about 80 seconds.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial

CHECKS = []

def ok(tag, msg):
    CHECKS.append((tag, msg))
    print(f"[ok] [{tag}] {msg}")

def kmers(S, k):
    L = len(S); T = S + S
    return [T[i:i + k] for i in range(L)]

def primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and S == S[:d] * (L // d):
            return False
    return True

def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))

# ---------------- exact linear algebra (Bareiss) ----------------
def det(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for c in range(n - 1):
        if A[c][c] == 0:
            piv = next((r for r in range(c + 1, n) if A[r][c] != 0), None)
            if piv is None:
                return 0
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        for r in range(c + 1, n):
            for j in range(c + 1, n):
                A[r][j] = (A[r][j] * A[c][c] - A[r][c] * A[c][j]) // prev
        prev = A[c][c]
        for r in range(c + 1, n):
            A[r][c] = 0
    return sign * A[n - 1][n - 1]

def phi_best(S, k):
    """BEST count Phi_k(S) = tau_w * prod (out-1)! / prod mult!."""
    D = Counter(kmers(S, k))
    outdeg = defaultdict(int)
    for e, m in D.items():
        outdeg[e[:-1]] += m
    verts = sorted({e[:-1] for e in D} | {e[1:] for e in D})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    Lap = [[0] * n for _ in range(n)]
    for v in verts:
        Lap[idx[v]][idx[v]] = outdeg[v]
    for e, m in D.items():
        Lap[idx[e[:-1]]][idx[e[1:]]] -= m
    red = [[Lap[i][j] for j in range(n) if j] for i in range(n) if i]
    num = det(red)
    for v in verts:
        num *= factorial(outdeg[v] - 1)
    den = 1
    for m in D.values():
        den *= factorial(m)
    return Fraction(num, den)

def phi_bruteforce(S, k):
    """Enumerate Eulerian circuits by backtracking; sum 1/|stab| over rotation classes."""
    D = Counter(kmers(S, k))
    edges = sorted(D)
    copies = {e: D[e] for e in edges}
    start = edges[0]
    total = sum(copies.values())
    seqs = []

    def rec(cur, seq, remaining):
        if len(seq) == total:
            if cur == seq[0][:-1]:
                seqs.append(tuple(seq))
            return
        for e in edges:
            if remaining[e] > 0 and e[:-1] == cur:
                remaining[e] -= 1
                seq.append(e)
                rec(e[1:], seq, remaining)
                seq.pop()
                remaining[e] += 1

    rem = dict(copies)
    rem[start] -= 1
    rec(start[1:], [start], rem)
    # normalise rotation classes and stabilisers
    seen = {}
    for sq in seqs:
        rots = [sq[i:] + sq[:i] for i in range(total)]
        canon = min(rots)
        stab = sum(1 for r in rots if r == sq)
        seen.setdefault(canon, stab)
    return sum(Fraction(1, st) for st in seen.values()), len(seen)

def occ_positions(edges):
    pos = defaultdict(list)
    for i, e in enumerate(edges):
        pos[e[:-1]].append(i)
    return pos

def arc(edges, a, b):
    return edges[a:b] if a <= b else edges[a:] + edges[:b]

def swap_candidates(edges):
    L = len(edges)
    pos = occ_positions(edges)
    for v, ps in pos.items():
        n = len(ps)
        if n < 2:
            continue
        blocks = [arc(edges, ps[t], ps[(t + 1) % n]) for t in range(n)]
        for t in range(n):
            rot = [blocks[(t + s) % n] for s in range(n)]
            rot[0], rot[1] = rot[1], rot[0]
            yield ('exc', v, ps[t], ps[(t + 1) % n]), [e for blk in rot for e in blk]
    vs = [v for v, ps in pos.items() if len(ps) >= 2]
    for ai in range(len(vs)):
        for bi in range(ai + 1, len(vs)):
            v, w = vs[ai], vs[bi]
            pv, pw = pos[v], pos[w]
            for t1 in range(len(pv)):
                i1, i2 = pv[t1], pv[(t1 + 1) % len(pv)]
                for t2 in range(len(pw)):
                    j1, j2 = pw[t2], pw[(t2 + 1) % len(pw)]
                    rel = lambda p: (p - i1) % L
                    if rel(j1) < rel(i2) < rel(j2):
                        yield (('pair', v, w, i1, j1, i2, j2),
                               arc(edges, i1, j1) + arc(edges, j2, i1)
                               + arc(edges, i2, j2) + arc(edges, j1, i2))

def swap_unique(S, k):
    """(True, None) if every adjacent swap is a rotation, else (False, witness)."""
    edges = kmers(S, k)
    dbl = S + S
    for info, seq in swap_candidates(edges):
        assert Counter(seq) == Counter(edges)
        w = ''.join(e[0] for e in seq)
        if w not in dbl:
            return False, (info, w)
    return True, None

# ---------------- [H] ln 2 bracket ----------------
def ln2_bracket(N=60):
    s = sum(Fraction(1, 3 ** (2 * j + 1) * (2 * j + 1)) for j in range(N))
    s *= 2
    tail = 2 * Fraction(1, 3 ** (2 * N + 1) * (2 * N + 1)) * Fraction(9, 8)
    return s, s + tail

lo, hi = ln2_bracket()
assert Fraction(69, 100) < lo and hi < Fraction(7, 10)
ok('H', f'ln 2 in (69/100, 7/10) by my own atanh(1/3) series (N=60, exact tail)')
assert 2000 < 2 ** 11
ok('H', 'ln 2000 < 11 ln 2 < 77/10 since 2000 < 2^11 and ln 2 < 7/10 (exact)')

# ---------------- [A] channel and C1 constants ----------------
alpha = Fraction(59, 56)
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
for a in range(4):
    for b in range(4):
        assert sum(K[a][x] * M[x][b] for x in range(4)) == (1 if a == b else 0)
ok('A', 'K M = I exactly at eps = 1/20')

def CB(k):
    return 8 * k ** 2 * alpha ** (2 * k) + Fraction(8, 3) * alpha ** k

CB16_RECORDED = Fraction(
    1395182163613562295951991853856487841896634130842632099459,
    128176428603879402532689167928577701605642970486276096)
assert CB(16) == CB16_RECORDED
assert CB(17) > CB(16) and CB(20) > 2 * CB(16)
assert alpha ** 2 > Fraction(11, 10) and alpha ** 366 > 10 ** 8
ratio_lb = (8 * 183 ** 2 * alpha ** 366 * Fraction(69, 100) * 4
            / (15000 * (3 + Fraction(77, 10))))
assert ratio_lb > 10 ** 6
ok('A', f'C_B(16) = {CB16_RECORDED} reproduced; C_B(17) > C_B(16); '
        f'C_B(20) > 2 C_B(16); alpha^2 > 11/10; alpha^366 > 10^8')
ok('A', 'Theorem C1 case k > m: gate/N* lower bound at m = 182 exceeds 10^6 '
        '(exact Fraction, numerator has %d digits)' % len(str(ratio_lb.numerator)))
assert 2002 < 2 ** 11
assert Fraction(2002, 10) - 1 - Fraction(77, 10) > 0
ok('A', 'Theorem C2 repair: ln y <= y/10 - 1 at y = 2002 follows from '
        'ln 2002 < 77/10, so k_a = ceil(ln L) <= ln L + 1 <= 11m/10')

# ---------------- [B] cross-validation on small cases ----------------
cnt = 0
for L in range(4, 10):
    for tup in product('AB', repeat=L):
        S = ''.join(tup)
        if not primitive(S):
            continue
        for k in range(2, min(4, L) + 1):
            bf, ncls = phi_bruteforce(S, k)
            assert bf == phi_best(S, k), (S, k, bf, phi_best(S, k))
            su, _ = swap_unique(S, k)
            assert su == (bf == 1), (S, k, su, bf)
            cnt += 1
ok('B', f'BEST = brute-force circuit enumeration and Phi==1 iff swap-unique '
        f'on {cnt} primitive binary cases L=4..9, orders 2..4')

# Lemma 2.1 / 2.2 hypothesis -> conclusion on small words
n21 = n22 = 0
for L in range(4, 13):
    for tup in product('AB', repeat=L):
        S = ''.join(tup)
        if not primitive(S):
            continue
        for k in range(2, min(8, L) + 1):
            D = Counter(kmers(S, k))
            outd = defaultdict(dict); ind = defaultdict(dict)
            for e, m in D.items():
                outd[e[:-1]][e[1:]] = m
                ind[e[1:]][e[:-1]] = m
            verts = set(outd) | set(ind)
            U = [v for v in verts if len(outd[v]) == 2]
            W = [v for v in verts if len(ind[v]) == 2]
            if (len(U) == 1 and len(W) == 1 and U[0] != W[0]
                    and all(len(outd[v]) == 1 and len(ind[v]) == 1
                            for v in verts if v not in U and v not in W)):
                u, w = U[0], W[0]
                def walk(start, first, target):
                    cur, head, path = start, first, []
                    while True:
                        path.append(cur + head[-1])
                        if head == target:
                            return path
                        cur = head
                        heads = list(outd[cur])
                        assert len(heads) == 1
                        head = heads[0]
                q = walk(w, list(outd[w])[0], u)
                ds = [walk(u, h, w) for h in outd[u]]
                allp = q + ds[0] + ds[1]
                if (sorted(allp) == sorted(D) and all(D[e] == 2 for e in q)
                        and all(D[e] == 1 for dt in ds for e in dt)):
                    n21 += 1
                    assert phi_best(S, k) == 1, ('W1 counterexample', S, k)
            # Lemma 2.2 hypotheses
            multi = [v for v in verts if len(outd[v]) > 1]
            if len(multi) == 1:
                u = multi[0]
                edges = kmers(S, k)
                ps = [i for i, e in enumerate(edges) if e[:-1] == u]
                blocks = [tuple(arc(edges, ps[t], ps[(t + 1) % len(ps)]))
                          for t in range(len(ps))]
                cntb = Counter(blocks)
                if len(cntb) <= 2 and (len(cntb) == 1 or min(cntb.values()) == 1):
                    n22 += 1
                    assert phi_best(S, k) == 1, ('S counterexample', S, k)
ok('B', f'Lemmas 2.1/2.2: on all primitive binary words L<=12, orders k<=8, '
        f'{n21} two-detour instances and {n22} single-branch instances all have Phi = 1 '
        f'(no counterexample)')

# E_k monotone (Proposition 2.1) on small words
for L in range(4, 14):
    for tup in product('AB', repeat=L):
        S = ''.join(tup)
        if not primitive(S):
            continue
        for k in range(2, L):
            if phi_best(S, k) == 1:
                assert phi_best(S, k + 1) == 1, ('E_k not monotone', S, k)
ok('B', 'E_k subset E_{k+1} checked on all primitive binary words L=4..13 (no counterexample)')

# ---------------- shared word facts ----------------
def dag_minW(S):
    W9 = kmers(S, 9)
    cnt = Counter(W9)
    uniq = sorted(a for a in cnt if cnt[a] == 1)
    best = arg = None
    for a in uniq:
        tot = sum((Fraction(1, 60 ** hamming(w, a)) for w in W9 if w != a), Fraction(0))
        if best is None or tot < best:
            best, arg = tot, a
    return best, arg, len(uniq)

def r1_bad(S):
    D = Counter(kmers(S, 9))
    out = defaultdict(int)
    for e, m in D.items():
        if e[:-1] != e[1:]:
            out[e[:-1]] += m
    return {v: c for v, c in out.items() if c >= 2}

def w1_paths(S, k):
    D = Counter(kmers(S, k))
    outd = defaultdict(dict); ind = defaultdict(dict)
    for e, m in D.items():
        outd[e[:-1]][e[1:]] = m
        ind[e[1:]][e[:-1]] = m
    verts = set(outd) | set(ind)
    U = [v for v in verts if len(outd[v]) == 2]
    W = [v for v in verts if len(ind[v]) == 2]
    assert len(U) == 1 and len(W) == 1
    u, w = U[0], W[0]
    assert u != w
    assert len(ind[u]) == 1 and len(outd[w]) == 1
    assert all(len(outd[v]) == 1 and len(ind[v]) == 1
               for v in verts if v not in (u, w))
    def walk(start, first, target):
        cur, head, path = start, first, []
        while True:
            path.append(cur + head[-1])
            if head == target:
                return path
            cur = head
            heads = list(outd[cur])
            assert len(heads) == 1
            head = heads[0]
    q = walk(w, list(outd[w])[0], u)
    ds = [walk(u, h, w) for h in outd[u]]
    allp = q + ds[0] + ds[1]
    assert sorted(allp) == sorted(D)
    assert all(D[e] == 2 for e in q)
    assert all(D[e] == 1 for dt in ds for e in dt)
    iq = [e[:-1] for e in q[1:-1]]
    i1 = [e[:-1] for e in ds[0][1:-1]]
    i2 = [e[:-1] for e in ds[1][1:-1]]
    assert len(set(iq + i1 + i2)) == len(iq + i1 + i2)
    return u, w, len(q), [len(x) for x in ds]

# ---------------- [C] binary census ----------------
for L, expect in ((17, 272), (18, 396), (19, 1216), (20, 2200)):
    ge = 0
    for tup in product('AB', repeat=L):
        S = ''.join(tup)
        if not primitive(S):
            continue
        if len(set(kmers(S, 15))) == L:
            continue
        ge += 1
        assert phi_best(S, 15) == 1 and phi_best(S, 16) == 1, S
    assert ge == expect
    tag = 'recomputed here' if L <= 18 else 'imported row, independently recomputed'
    ok('C', f'binary L={L}: {ge} words with k*>=16, all in E_15 cap E_16 ({tag})')

# ---------------- [D] S400 ----------------
S400 = (
 'AAAAAAAAAAAAAAACGCGGCCCCGGCCGGCCGCCGGCCGGGCGGCCCGGCGCGGCGGGGGCCGGCCCGGGGCCCGCGG'
 'CGGGCGCCCGCCGCGGCCGCGGCGGGCGCGCGGCGGCGCGCGCGGGCGCGCCCCCCCCGCGCCGGCGCCGGGCCGGCG'
 'CGCCCGGCCCGGCGCGCGCGGCGCCGGGGGCGGGGCGCCGCGCAAAAAAAAAAAAAAACGCGGCCCCGGCCGGCCGCC'
 'GGCCGGGCGGCCCGGCGCGGCGGGGGCCGGCCCGGGGCCCGCCGCGGGCGCCCGCCGCGGCCGCGGCGGGCGCGCGG'
 'CGGCGCGCGCGGGCGCGCCCCCCCCGCGCCGGCGCCGGGCCGGCGCGCCCGGCCCGGCGCGCGCGGCGCCGGGGGCG'
 'GGGCGCCGCGC')
assert len(S400) == 400 and primitive(S400)
assert S400[:15] == 'A' * 15 and S400[200:215] == 'A' * 15
Xb, Yb = S400[15:200], S400[215:400]
assert [i for i in range(185) if Xb[i] != Yb[i]] == [62]
assert Counter(S400) == Counter({'A': 30, 'C': 179, 'G': 191})
ok('D', 'S400 literal: L=400, primitive, A^15 X A^15 Y, X/Y differ only at block position 62, '
        'counts A:30 C:179 G:191')
ks = next(k for k in range(9, 401) if len(set(kmers(S400, k))) == 400)
assert ks == 200
assert len(set(kmers(S400, 15))) < 400
ok('D', 'k*(S400) = 200 exactly (15-windows repeat; first k with 400 distinct windows is 200)')
u16, w16, nq, nd = w1_paths(S400, 16)
assert (u16, w16, nq, nd) == ('CGGCCCGGGGCCCGC', 'GCGGGCGCCCGCCGC', 184, [16, 16])
uniq, wit = swap_unique(S400, 16)
assert uniq
ok('D', f'G_16 W1 shape: u={u16}, w={w16}, |Q|=184 mult 2, detours [16,16] mult 1, internal '
        f'disjoint => Phi_16 = 1 by Lemma 2.1; my adjacent-swap test finds no non-rotation swap')
found, wit15 = swap_unique(S400, 15)
assert not found and wit15[0][0] == 'exc' and wit15[0][1] == 'A' * 14
assert wit15[0][2:] == (0, 1)
edges15 = kmers(S400, 15)
# rebuild the swapped circuit for the recorded witness and check Eulerian + non-rotation
for info, seq in swap_candidates(edges15):
    if info == wit15[0]:
        assert Counter(seq) == Counter(edges15)
        assert wit15[1] not in (S400 + S400)
        break
else:
    raise AssertionError('witness not reproduced')
ok('D', 'order-15 witness: adjacent excursion swap at A^14 occurrences 0,1 is an Eulerian '
        'circuit of G_15 spelling a non-rotation => Phi_15 > 1, S400 not in E_15')
bad = r1_bad(S400)
assert bad.get('A' * 8) == 2
T15 = kmers(S400, 15)
assert [i for i, v in enumerate(T15) if v[:14] == 'A' * 14] == [0, 1, 200, 201]
minw, argmin, nu = dag_minW(S400)
assert nu == 9 and minw == Fraction(150697253324563, 1679616000000000) and argmin == 'GGCCCGCGG'
ok('D', 'R1mult fails at A^8 with non-loop out-multiplicity 2; exactly 9 unique 9-mers; '
        'min anchor weight 150697253324563/1679616000000000 > 1/20 (argmin GGCCCGCGG)')

# ---------------- [E] S_NP ----------------
LNP = 2000
SNP = ''.join('G' if i == 0 else ('A' if i % 2 == 0 else 'C') for i in range(LNP))
assert len(SNP) == 2000 and primitive(SNP) and Counter(SNP)['G'] == 1
assert sum(1 for i in range(LNP) if SNP[i] != ('A' if i % 2 == 0 else 'C')) == 1
assert 2000 % 2 == 0 and 4 <= 2000
assert Fraction(77, 10) * 4 <= 2000  # 4 ln L < 4*77/10 <= L, so p=2 <= sqrt(L/ln L)
ok('E', 'S_NP(L=2000): primitive, one defect from the AC-periodic word (p=2, p|L, 2p<=L), '
        'and 4 ln L < 4*77/10 <= L gives p <= H_max = sqrt(L/ln L); hence NP1-home')
DNP = Counter(kmers(SNP, 16))
outNP = defaultdict(set)
for e in DNP:
    outNP[e[:-1]].add(e[1:])
assert [v for v in outNP if len(outNP[v]) == 2] == ['CACACACACACACAC']
assert Counter(len(v) for v in outNP.values()) == Counter({1: 16, 2: 1})
assert len(outNP) == 17 and len(DNP) == 18
assert sum(1 for v in outNP if 'G' in v) == 15
TNP = kmers(SNP, 15); ENP = kmers(SNP, 16)
occ = [i for i, v in enumerate(TNP) if v == 'CACACACACACACAC']
blocks = [tuple(ENP[occ[t]:occ[(t + 1) % len(occ)]]) if occ[(t + 1) % len(occ)] > occ[t]
          else tuple(ENP[occ[t]:] + ENP[:occ[(t + 1) % len(occ)]]) for t in range(len(occ))]
assert len(occ) == 993
assert Counter(map(len, blocks)) == Counter({2: 992, 16: 1}) and len(set(blocks)) == 2
assert phi_best(SNP, 16) == 1
ok('E', 'G_16(S_NP): unique branch vertex (CA)^7C, 18 edge types, excursions 992 x 2-edge block '
        '+ 1 x 16-edge block => Phi_16 = 1 (Lemma 2.2; confirmed by exact BEST determinant)')
minw, argmin, nu = dag_minW(SNP)
assert nu == 9 and minw == Fraction(167132989440001, 10077696000000)
bad = r1_bad(SNP)
assert bad == {'CACACACA': 996, 'ACACACAC': 996}
assert len(set(kmers(SNP, 15))) < LNP
ok('E', 'not A_dag (9 unique 9-mers, min weight 167132989440001/10077696000000 > 1/20); '
        'R1mult fails at CACACACA/ACACACAC with 996 (not H_R1, not H_V); G-count 1 < 250 '
        '(not H_ACAG^bal); 15-windows repeat (k* >= 16)')

# ---------------- [F] S_SING ----------------
SSING = (
 'AAAAAAAAAAAAAAACGGGGGCGGGCCCGGCGGGGCCGGGCGCGGCCCCCGCCCGGCGCCCTCGGGGGGCGGGCGGGCCG'
 'CGCGGGGGCCGGGGGCGGGGGCCGGGCGGGCGGCGCCCCCCGCCCGGGCCGGCCCCCGGGGGGCCCGGCCCGGCGCGG'
 'CCGCGCGGCCCCGGCCCGCGGCGCCCGCGGGCGCGGGCGGCGAAAAAAAAAAAAAAACGGGGGCGGGCCCGGCGGGGCCGGG'
 'CGCGGCCCCCGCCCGGCGCCCCCGGGGGGCGGGCGGGCCGCGCGGGGGCCGGGGGCGGGGGCCGGGCGGGCGGCGCCC'
 'CCCGCCCGGGCCGGCCCCCGGGGGGCCCGGCCCGGCGCGGCCGCGCGGCCCCGGCCCGCGGCGCCCGCGGGCGCGGGCGGCG')
assert len(SSING) == 400 and primitive(SSING)
assert SSING[:15] == 'A' * 15 and SSING[200:215] == 'A' * 15
Xs, Ys = SSING[15:200], SSING[215:400]
assert [i for i in range(185) if Xs[i] != Ys[i]] == [46] and Xs[46] == 'T'
assert Counter(SSING) == Counter({'A': 30, 'C': 165, 'G': 204, 'T': 1})
ok('F', 'S_SING literal: L=400, primitive, A^15 X\' A^15 Y, X\'/Y differ only at 46 with X\'[46]=T, '
        'counts A:30 C:165 G:204 T:1 (T has multiplicity 1, so in SING)')
u, w, nq2, nd2 = w1_paths(SSING, 16)
assert nq2 == 184 and nd2 == [16, 16]
uniq, _ = swap_unique(SSING, 16)
assert uniq
ok('F', f'G_16 W1 shape ({nq2} edges mult 2, detours {nd2} mult 1) => Phi_16 = 1; '
        f'my adjacent-swap test finds no non-rotation swap')
minw, argmin, nu = dag_minW(SSING)
assert nu == 11 and minw == Fraction(43484882615767, 839808000000000) and argmin == 'GCGCCCTCG'
bad = r1_bad(SSING)
assert len(bad) == 131
assert len(set(kmers(SSING, 15))) < 400
ok('F', f'R1mult fails ({len(bad)} vertices); 11 unique 9-mers, min anchor weight '
        f'43484882615767/839808000000000 > 1/20 (argmin GCGCCCTCG); 15-windows repeat (k*>=16); '
        f'L=400<2000 so not NP1-home')

# ---------------- [G] marker family ----------------
def marker(m):
    s = ['A'] * (11 * m)
    for p in (0, m, 4 * m, 10 * m):
        s[p] = 'C'
    return ''.join(s)

def rev_cyclic(w):
    return w[0] + w[:0:-1] if len(w) > 1 else w

Sm16 = marker(16)
assert primitive(Sm16) and primitive(rev_cyclic(Sm16))
assert next(k for k in range(9, 177) if len(set(kmers(Sm16, k))) == 176) == 95
for k in (15, 16, 17):
    assert Counter(kmers(Sm16, k)) == Counter(kmers(rev_cyclic(Sm16), k))
    found, wit = swap_unique(Sm16, k)
    assert not found
    assert wit[0] == ('exc', 'C' + 'A' * (k - 2), 0, 16), wit[0]
assert (phi_best(Sm16, 15), phi_best(Sm16, 16), phi_best(Sm16, 17)) == (
    Fraction(273819, 4), Fraction(246905, 4), Fraction(333, 2))
ok('G', 'm=16 marker: primitive both orientations, k*=95=6m-1, D_15=D_16=D_17 equal to the '
        'reversal; exact Phi_15=273819/4, Phi_16=246905/4, Phi_17=333/2 > 1 (swap witnesses '
        'reproduced), so not in E_15, E_16, E_17')
Sm182 = marker(182)
L182 = 11 * 182
assert Counter(kmers(Sm182, 16)) == Counter(kmers(rev_cyclic(Sm182), 16))
found, wit = swap_unique(Sm182, 16)
assert not found
assert next(k for k in range(9, L182 + 1) if len(set(kmers(Sm182, k))) == L182) == 1091
beta = Fraction(29, 813)
ka = 8
W1 = Fraction(0)
for x in range(L182):
    h = sum(1 for i in range(ka) if Sm182[(x + i) % L182] != Sm182[(x + 1 + i) % L182])
    W1 += beta ** h
assert W1 == Fraction(1299677218, 660969) and W1 > Fraction(L182, 10)
ok('G', f'm=182 marker: k*=1091=6m-1, D_16 equal to reversal, order-16 swap witness is a '
        f'non-rotation (not E_16); exact W_1 = {W1} > L/10 with k_a = 8')

# ---------------- [X] imported rows and failed approaches ----------------
w40 = '1111111111111111000000000011111111100000'
assert next(k for k in range(9, 41) if len(set(kmers(w40, k))) == 40) == 16
assert (phi_best(w40, 15), phi_best(w40, 16)) == (2, 1)
ok('X', 't16 strictness witness w40 (L=40, imported row): k*=16, Phi_15=2, Phi_16=1 '
        '(independently recomputed)')
X400, Y400 = S400[15:200], S400[215:400]
seed_sing = 'A' * 15 + X400[:62] + 'T' + X400[63:] + 'A' * 15 + Y400
mseed, aseed, nuseed = dag_minW(seed_sing)
assert mseed < Fraction(1, 20)
ok('X', f'S400-seed SING variant lies in A_dag (min anchor weight {mseed} < 1/20, '
        f'argmin {aseed}, {nuseed} unique 9-mers): the note\'s recorded failed approach')

# ---------------- [R] remainder identity ----------------
# On {k*>=16} the merged cover is H_10 = A u H^(15) u T_16 u P u U, a disjoint
# union with P c NP1-home, U c SUPERLIN, T_16 c RES \ H_R1, and H^(15) c E_16.
count = differ = 0
for T, P, U, E, Hh, A in product((False, True), repeat=6):
    if T and (P or U) or P and U:
        continue
    if A and (Hh or T or P or U):
        continue
    if Hh and (T or P or U):
        continue
    if Hh and not E:
        continue
    if not (A or Hh or T or P or U):
        continue
    lhs = not (A or Hh or E)
    corrected = (T and not E) or (P and not E) or (U and not E)
    assert corrected == lhs
    assert not ((T and not E) and (P and not E)) and not ((T and not E) and (U and not E)) \
        and not ((P and not E) and (U and not E))
    count += 1
    # the t16 note's original display subtracted E_16 only from T_16
    if ((T and not E) or P or U) != lhs:
        assert E and (P or U)
        differ += 1
ok('R', f'remainder identity H_10 \\ (A u H^(15) u E_16) = (T_16\\E_16) u (P\\E_16) u (U\\E_16) '
        f'and disjointness checked on all {count} admissible assignments; the unsubtracted display '
        f'differs on exactly the {differ} assignments with E meeting P or U, both realized '
        f'(S_NP in P cap E_16, S_SING in U cap E_16)')

print()
print(f'all checks passed ({len(CHECKS)} recorded checks)')
