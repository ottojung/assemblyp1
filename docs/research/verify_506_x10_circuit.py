#!/usr/bin/env python3
"""Exact verifier for x10-circuit-likelihood-506.md.

Standard library only; integers and Fractions; no randomness; no floating
point in any decision or printed value.
"""
from fractions import Fraction
from collections import Counter, defaultdict
from math import comb, factorial, gcd

CHECKS = 0
def ok(sec, msg):
    global CHECKS
    CHECKS += 1
    print(f"[ok] [{sec}] {msg}", flush=True)

# ---------- basic utilities ----------
def windows(s, k):
    L = len(s); ss = s + s
    return [ss[i:i+k] for i in range(L)]

def primitive(s):
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s[:d] * (L // d) == s:
            return False
    return True

def det_exact(M):
    """Determinant by Fraction Gaussian elimination (exact)."""
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r; break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]; det = -det
        det *= A[col][col]
        pv = A[col][col]
        for r in range(col+1, n):
            if A[r][col] == 0:
                continue
            f = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= f * A[col][c]
    return det

def best_phi(s, k):
    D = Counter(windows(s, k))
    verts = sorted({c[:-1] for c in D} | {c[1:] for c in D})
    idx = {v: i for i, v in enumerate(verts)}
    V = len(verts)
    if V == 1:
        return Fraction(1)
    root = 0; n = V - 1
    Mx = [[0]*n for _ in range(n)]
    for c, m in D.items():
        u, v = idx[c[:-1]], idx[c[1:]]
        if u == v:
            continue
        if v != root:
            Mx[v-1][v-1] += m
        if u != root and v != root:
            Mx[v-1][u-1] -= m
    Tw = det_exact(Mx)
    outdeg = Counter()
    for c, m in D.items():
        outdeg[idx[c[:-1]]] += m
    num = Tw
    for v in range(V):
        num *= factorial(outdeg[v]-1)
    den = 1
    for m in D.values():
        den *= factorial(m)
    return Fraction(num, den)

def swap_unique(s, k):
    """Theorem U test (imported): True iff no adjacent excursion/pair swap
    spells a non-rotation. Returns (unique, witness_or_None)."""
    L = len(s); E = windows(s, k); T = windows(s, k-1)
    occ = defaultdict(list)
    for i, v in enumerate(T):
        occ[v].append(i)
    def arc(a, b):
        return E[a:b] if b > a else E[a:] + E[:b]
    dbl = s + s
    def check(seq):
        w = ''.join(e[0] for e in seq)
        return w if w not in dbl else None
    for v, ps in occ.items():
        if len(ps) < 2:
            continue
        blocks = [arc(ps[t], ps[(t+1) % len(ps)]) for t in range(len(ps))]
        nb = len(blocks)
        for t in range(nb):
            rot = [blocks[(t+u) % nb] for u in range(nb)]
            rot[0], rot[1] = rot[1], rot[0]
            seq = [e for blk in rot for e in blk]
            w = check(seq)
            if w is not None:
                return False, (v, ps[t], w)
    verts = list(occ.keys())
    for ai in range(len(verts)):
        for bi in range(ai+1, len(verts)):
            v, wv = verts[ai], verts[bi]
            pv, pw = occ[v], occ[wv]
            if len(pv) < 2 or len(pw) < 2:
                continue
            for t1 in range(len(pv)):
                i1 = pv[t1]; i2 = pv[(t1+1) % len(pv)]
                for t2 in range(len(pw)):
                    j1 = pw[t2]; j2 = pw[(t2+1) % len(pw)]
                    def rel(p, i1=i1):
                        return (p - i1) % L
                    if rel(j1) < rel(i2) < rel(j2):
                        seq = arc(i1, j1) + arc(j2, i1) + arc(i2, j2) + arc(j1, i2)
                        w = check(seq)
                        if w is not None:
                            return False, (v, wv, i1, j1, i2, j2, w)
    return True, None

def excursion_swap_at(s, k, vtx, start_index=0):
    """Swap the first two excursions at vtx in the rotation starting at its
    occurrence start_index. Returns spelled word."""
    L = len(s); E = windows(s, k); T = windows(s, k-1)
    occ = defaultdict(list)
    for i, vv in enumerate(T):
        occ[vv].append(i)
    ps = occ[vtx]
    blocks = []
    for t in range(len(ps)):
        a = ps[t]; b = ps[(t+1) % len(ps)]
        blocks.append(E[a:b] if b > a else E[a:] + E[:b])
    nb = len(blocks)
    rot = [blocks[(start_index+u) % nb] for u in range(nb)]
    assert len(rot[0]) > 0 and len(rot[1]) > 0
    rot[0], rot[1] = rot[1], rot[0]
    seq = [e for blk in rot for e in blk]
    return ''.join(e[0] for e in seq), Counter(seq), Counter(E)

def anchor_min(s):
    W = windows(s, 9); cnt = Counter(W)
    uniq = [w for w, c in cnt.items() if c == 1]
    best = None
    for a in uniq:
        tot = Fraction(0)
        for w in W:
            if w == a:
                continue
            d = sum(1 for x, y in zip(w, a) if x != y)
            tot += Fraction(1, 60**d)
        if best is None or tot < best[0]:
            best = (tot, a)
    return uniq, best

def r1mult_max(s):
    D = Counter(windows(s, 9)); out = defaultdict(int)
    for c, m in D.items():
        if c[:-1] != c[1:]:
            out[c[:-1]] += m
    if not out:
        return None, 0
    v = max(out, key=lambda x: out[x])
    return v, out[v]

def word_from_runs(runs):
    return ''.join('C' + 'A'*r for r in runs)

def marker(m):
    return word_from_runs([m-1, 3*m-1, 6*m-1, m-1])

# ---------- [H] ln 2 bracket ----------
def ln2_bracket(N=50):
    s = Fraction(0)
    for j in range(N):
        s += Fraction(1, 3**(2*j+1) * (2*j+1))
    s *= 2
    tail = 2 * Fraction(1, 3**(2*N+1) * (2*N+1)) * Fraction(9, 8)
    return s, s + tail
lo2, hi2 = ln2_bracket()
assert lo2 > Fraction(69, 100) and hi2 < Fraction(7, 10)
ok('H', 'ln2 in (69/100,7/10) by atanh(1/3) series with exact geometric tail')
assert 2002 < 2048 and 8800 < 16384
ok('H', 'ln(2002) < 11 ln2 < 77/10 and ln(8800) < 14 ln2 < 98/10 (integer powers of 2)')

# ---------- [A] channel, C_B growth, gate ratio at m=182 ----------
K = [[Fraction(19,20) if a == b else Fraction(1,60) for b in range(4)] for a in range(4)]
M = [[Fraction(59,56) if a == b else Fraction(-1,56) for b in range(4)] for a in range(4)]
for a in range(4):
    for b in range(4):
        assert sum(K[a][x]*M[x][b] for x in range(4)) == (1 if a == b else 0)
ok('A', 'K M = I exactly at eps=1/20')
alpha = Fraction(59, 56)
assert alpha*alpha > Fraction(11, 10)
def CB(k):
    return 8*k*k*alpha**(2*k) + Fraction(8,3)*alpha**k
assert CB(17) > CB(16) and CB(183) > CB(182) > CB(16)
ok('A', 'alpha^2 > 11/10 and C_B(k) strictly increasing at checked points (exact Fractions)')
m = 182; L = 11*m
# gate lower bound for k=m+1 (drop the positive (8/3)alpha^k term) vs N* upper bound
gate_lb = 8*(m+1)**2 * alpha**(2*(m+1)) * L * Fraction(69,100) * 4
nstar_ub = 15000 * L * (3 + Fraction(77,10))
ratio = gate_lb / nstar_ub
assert ratio > 10**6
ok('A', f'gate/N* lower bound at m=182, k=m+1 exceeds 10^6 (exact Fraction, numerator {len(str(ratio.numerator))} digits)')

# ---------- [B] BEST vs Theorem-U swap test on small primitive binary words ----------
cases = 0; mism = 0
for L in range(4, 10):
    for code in range(1 << L):
        s = ''.join('1' if (code >> i) & 1 else '0' for i in range(L))
        if not primitive(s):
            continue
        for k in (2, 3, 4):
            if k > L:
                continue
            cases += 1
            phi = best_phi(s, k)
            uniq, _w = swap_unique(s, k)
            if (phi == 1) != uniq:
                mism += 1
assert mism == 0 and cases == 2898, (cases, mism)
ok('B', f'BEST Phi==1 iff swap-unique on {cases} primitive binary cases L=4..9, orders 2..4')

# ---------- [C] binary census L=17,18 ----------
def census_binary(L):
    # rolling 15-window codes over doubled bit list
    count = 0; bad = 0
    for code in range(1 << L):
        bits = [(code >> i) & 1 for i in range(L)]
        dbl = bits + bits
        # 15-window codes
        c = 0
        for i in range(15):
            c = (c << 1) | dbl[i]
        seen = {c}
        mask = (1 << 15) - 1
        for i in range(15, L+15):
            c = ((c << 1) | dbl[i]) & mask
            seen.add(c)
        if len(seen) == L:
            continue  # k* <= 15
        s = ''.join('1' if b else '0' for b in bits)
        if not primitive(s):
            continue
        count += 1
        if best_phi(s, 15) != 1 or best_phi(s, 16) != 1:
            bad += 1
    return count, bad
for L, expect in ((17, 272), (18, 396)):
    cnt, bad = census_binary(L)
    assert cnt == expect and bad == 0, (L, cnt, bad)
    ok('C', f'binary L={L}: {cnt} primitive words with k*>=16, all with Phi15=Phi16=1 (exact BEST)')

# ---------- [D] marker family at m=16 ----------
s16 = marker(16)
assert primitive(s16) and primitive(s16[::-1])
assert len(set(windows(s16, 94))) < len(s16) and len(set(windows(s16, 95))) == len(s16)
ok('D', 'm=16 marker: primitive both orientations, k*=95 (94-windows repeat, 95 distinct; monotonicity)')
for k, rec in ((15, Fraction(273819,4)), (16, Fraction(246905,4)), (17, Fraction(333,2))):
    phi = best_phi(s16, k)
    assert phi == rec, (k, phi)
    ok('D', f'm=16 marker Phi_{k} = {rec} (exact BEST, recorded value reproduced)')
assert Counter(windows(s16,16)) == Counter(windows(s16[::-1],16))
w, cntseq, cntE = excursion_swap_at(s16, 16, 'C' + 'A'*14, 0)
assert cntseq == cntE and w not in (s16+s16)
ok('D', 'm=16 marker order-16 excursion-swap witness at CA^14 is a non-rotation Eulerian circuit')

# ---------- [E] subfamily F_m: D_k formula, counts ----------
def dk_formula(L, k):
    d = {'A'*k: L - 4*(k-1) - 4}  # placeholder replaced below
    d = {'A'*k: (L-4) - 4*(k-1)}
    for j in range(k):
        d['A'*j + 'C' + 'A'*(k-1-j)] = 4
    return d
def check_family(m, sample_runs, ks):
    L = 11*m
    for runs in sample_runs:
        assert sum(runs) == L - 4 and all(r >= m-1 for r in runs), runs
        s = word_from_runs(runs)
        assert len(s) == L
        cnt = Counter(s)
        assert cnt['C'] == 4 and cnt['A'] == L-4 and cnt.get('G',0) == 0 and cnt.get('T',0) == 0
        for k in ks:
            assert Counter(windows(s,k)) == dk_formula(L,k), (m, runs, k)
        # no unique 9-mer, R1mult fails at A^8
        W9 = Counter(windows(s,9))
        assert all(c != 1 for c in W9.values())
        v, mx = r1mult_max(s)
        assert mx >= 4
        assert len(set(windows(s,15))) < L
    return True
check_family(16, [[15,47,95,15],[15,15,15,127],[127,15,15,15],[16,17,18,121],[30,40,50,52]], list(range(9,17)))
ok('E', 'm=16 subfamily samples (5 run vectors): counts C=4, D_k = common formula for every k=9..16, no unique 9-mer, R1mult fails')
check_family(182, [[181,545,1091,181],[181,181,181,1455],[1455,181,181,181],[500,500,499,499],[181,900,181,736]], [9,16,182])
ok('E', 'm=182 subfamily samples (5 run vectors): D_k = common formula for k=9,16,182 (=m), no unique 9-mer, R1mult fails')
for mm in (16, 182):
    tot = comb(7*mm+3, 3)
    lower = Fraction(tot, 4) - (6*mm + 1)
    assert lower > 0
    ok('E', f'm={mm}: linear run compositions C(7m+3,3)={tot}; primitive rotation classes >= C/4-(6m+1) = {lower} (imprimitive classes <= 6m+1)')
assert Fraction(comb(7*182+3,3),4) - (6*182+1) > 80_000_000
ok('E', 'm=182 primitive-class lower bound exceeds 80,000,000')

# Phi_16 at m=182 (exact BEST) and comparison with subfamily count
s182 = marker(182)
assert primitive(s182)
phi182 = best_phi(s182, 16)
assert phi182 == Fraction(608448505, 2), phi182
assert phi182 > Fraction(comb(1277,3),4)
ok('F', f'm=182 marker Phi16 = {phi182} (exact BEST); exceeds subfamily class count C(1277,3)/4 = {Fraction(comb(1277,3),4)}')

# ---------- [G] P witness at L=8800 ----------
V = 'ACGTACGTACGTACGTACGTAC'; p = 22; Lp = 8800
for d in (1,2,11):
    assert V != V[:d]*(22//d)
assert Lp % p == 0 and 2*p <= Lp
assert Fraction(484) * Fraction(98,10) < Lp  # p^2 * ln(Lp) <= Lp via ln(Lp)<14 ln2<98/10
arr = [V[i%p] for i in range(Lp)]
assert arr[0] == 'A'
arr[0] = 'G'; sP = ''.join(arr)
assert sum(1 for i in range(Lp) if sP[i] != V[i%p]) == 1
assert primitive(sP)
assert len(set(windows(sP,15))) < Lp
vP, mxP = r1mult_max(sP); assert mxP >= 2
uniqP, bestP = anchor_min(sP)
assert len(uniqP) == 8 and bestP[0] > Fraction(1,20)
trans = sum(1 for i in range(Lp) if sP[i] != sP[i-1]); assert trans > 4
wP, cntseqP, cntEP = excursion_swap_at(sP, 16, 'CGTACGTACGTACGT', 0)
assert cntseqP == cntEP and wP not in (sP+sP)
ok('G', f'P witness L=8800 (V period 22, one defect at 0): primitive, NP1-home arith., R1mult fails (max {mxP} at {vP}), 8 unique 9-mers minW={bestP[0]} > 1/20, >4 runs, 15-windows repeat, order-16 excursion swap at CGTACGTACGTACGT is a non-rotation => in P\\E16')

# ---------- [U] U witness: m=182 marker with T at 7m ----------
arrU = ['A']*(11*182)
for pp in (0,182,4*182,10*182):
    arrU[pp] = 'C'
arrU[7*182] = 'T'; sU = ''.join(arrU); LU = len(sU)
assert primitive(sU) and Counter(sU)['T'] == 1 and Counter(sU)['C'] == 4
assert len(set(windows(sU,15))) < LU
uniqU, bestU = anchor_min(sU)
assert len(uniqU) == 9 and bestU[0] == Fraction(1177,36) and bestU[0] > Fraction(1,20)
vU, mxU = r1mult_max(sU); assert mxU >= 2
# max C-run = 1 < ceil(L/8)=251
assert (LU+7)//8 == 251
maxcrun = 0; run = 0
for ch in sU+sU[:1]:
    run = run+1 if ch == 'C' else 0; maxcrun = max(maxcrun, run)
assert maxcrun == 1
# NP1 exclusion: every p|L with 2p<=L has >1 periodic defects
divs = [d for d in range(1, LU//2+1) if LU % d == 0]
for pp in divs:
    defects = 0
    for r in range(pp):
        cls = Counter(sU[r::pp]); defects += (LU//pp) - max(cls.values())
    assert defects > 1, (pp, defects)
wU, cntseqU, cntEU = excursion_swap_at(sU, 16, 'C' + 'A'*14, 0)
assert cntseqU == cntEU and wU not in (sU+sU)
ok('U', f'U witness L=2002 (marker m=182, T at 7m): primitive, SING (T count 1), min anchor weight {bestU[0]} > 1/20 over 9 unique 9-mers, R1mult max {mxU}, C-runs 1 < 251, >1 defect from every p-periodic word (NP1 excluded), 15-windows repeat, order-16 excursion swap at CA^14 non-rotation => in U\\E16')

# ---------- [R] cap-vs-family finite ratios (normalized, evidence only) ----------
def fam_lower(mm):
    return Fraction(comb(7*mm+3,3),4) - (6*mm+1)
def ceil_log2(x):
    b = 0; v = 1
    while v < x:
        v <<= 1; b += 1
    return b
r182 = fam_lower(182) / (182 * 2002 * ceil_log2(2002)**2)
r1000 = fam_lower(1000) / (1000 * 11000 * ceil_log2(11000)**2)
r10000 = fam_lower(10000) / (10000 * 110000 * ceil_log2(110000)**2)
assert r182 > 1 and r1000 > r182 and r10000 > r1000
ok('R', f'normalized |F_m|/(m*L*(ceil_log2 L)^2) at m=182,1000,10000: {r182} > 1 and strictly increasing (finite evidence; analytic limit in note)')

print(f"all checks passed ({CHECKS} recorded checks)")
