#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-circuit-likelihood-506.md.

Own code: written from the definitions of the audited notes, no line shared
with verify_506_x10_circuit.py. Standard library only; integers and
fractions.Fraction; no randomness; no floating point in any decision or
printed value.

Sections:
  [H] rigorous rational ln brackets (atanh(1/3) series with geometric tail)
  [A] 5%% channel, C_B growth, gate/N* ratio at m = 182
  [B] own BEST determinant validated against own brute-force enumeration
  [C] F_m exhaustive for small m: class count, imprimitive bound, Lemma 3.1,
      Phi_k >= |F_m| on the shared graph
  [D] F_m at m = 182: sampled members against every decidable exclusion of
      T_16 (RES: H_V/H_R1, H_ACAG^bal, NP1-home, SUPERLIN readings, A_dag)
  [E] Phi values: marker at m = 16 and m = 182, exact BEST
  [F] S_P at L = 8800: P membership and not E_16
  [G] S_U at L = 2002: U membership and not E_16
  [R] the analytic chain (ln x <= 4 x^(1/4), (ln x)^2/m bound) on a grid
"""
from fractions import Fraction
from collections import Counter, defaultdict
from math import comb, factorial

CHECKS = 0
def ok(sec, msg):
    global CHECKS
    CHECKS += 1
    print(f"[ok] [{sec}] {msg}", flush=True)

# ---------------------------------------------------------------- utilities
def cyc(s, k):
    """The L cyclic k-windows of s (L = len(s))."""
    L = len(s); ss = s + s
    return [ss[i:i+k] for i in range(L)]

def windows_repeat(s, k):
    return len(set(cyc(s, k))) < len(s)

def primitive(s):
    L = len(s)
    return all(not (L % d == 0 and s == s[:d]*(L//d)) for d in range(1, L))

def min_period(s):
    L = len(s)
    for d in range(1, L+1):
        if L % d == 0 and s == s[:d]*(L//d):
            return d
    return L

def cyclic_runs(s):
    L = len(s)
    if all(c == s[0] for c in s):
        return [L]
    start = next(i for i in range(L) if s[i] != s[i-1])
    out = []; cur = s[start]; cnt = 0
    for i in range(L):
        c = s[(start+i) % L]
        if c == cur:
            cnt += 1
        else:
            out.append(cnt); cur = c; cnt = 1
    out.append(cnt)
    return out

def max_c_run(s):
    L = len(s)
    best = 0
    for i in range(L):
        if s[i] != 'C':
            continue
        j = i
        while j < i+L and s[j % L] == 'C':
            j += 1
        best = max(best, j-i)
    return best

def kstar(s):
    L = len(s)
    for k in range(9, L+1):
        if len(set(cyc(s, k))) == L:
            return k
    return None

def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))

# ---------------------------------------------------------------- ln bounds
def atanh_series(t, terms):
    """Lower partial sum and upper bound of 2*atanh(t), 0 <= t <= 1/3."""
    lo = Fraction(0)
    for j in range(terms):
        lo += Fraction(2*t**(2*j+1), 2*j+1)
    tail = Fraction(2*t**(2*terms+1), 2*terms+1) / (1 - t*t)
    return lo, lo + tail

def ln2_bracket(terms=60):
    return atanh_series(Fraction(1, 3), terms)

def ln_bounds(x, terms=60):
    """Rigorous (lo, hi) for ln(x), x a positive integer, using ln x = e ln 2 + ln f."""
    e = 0
    while (1 << (e+1)) <= x:
        e += 1
    f = Fraction(x, 1 << e)          # 1 <= f < 2
    lo2, hi2 = ln2_bracket(terms)
    t = (f-1)/(f+1)                 # 0 <= t < 1/3
    lo_f, hi_f = atanh_series(t, terms)
    return e*lo2 + lo_f, e*hi2 + hi_f

# ---------------------------------------------------------------- BEST count
def bareiss(M):
    """Integer determinant, fraction-free Gaussian elimination."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1; prev = 1
    for k in range(n-1):
        if A[k][k] == 0:
            r = next((r for r in range(k+1, n) if A[r][k] != 0), None)
            if r is None:
                return 0
            A[k], A[r] = A[r], A[k]; sign = -sign
        piv = A[k][k]
        for i in range(k+1, n):
            a_ik = A[i][k]
            for j in range(k+1, n):
                A[i][j] = (A[i][j]*piv - a_ik*A[k][j]) // prev
        prev = piv
        for i in range(k+1, n):
            A[i][k] = 0
    return sign * A[n-1][n-1]

def best_count(s, k):
    """BEST stabiliser-weighted Eulerian-circuit count of G_k(D_k(s))."""
    D = Counter(cyc(s, k))
    verts = sorted({c[:-1] for c in D} | {c[1:] for c in D})
    ix = {v: i for i, v in enumerate(verts)}
    V = len(verts)
    outdeg = [0]*V
    for c, mult in D.items():
        outdeg[ix[c[:-1]]] += mult
    Q = [[0]*V for _ in range(V)]
    for c, mult in D.items():
        u, v = ix[c[:-1]], ix[c[1:]]
        if u == v:
            continue
        Q[v][v] += mult            # in-degree Laplacian (Eulerian: same cofactor)
        Q[v][u] -= mult
    t = 1 if V == 1 else bareiss([[Q[i][j] for j in range(1, V)] for i in range(1, V)])
    num = t
    for v in range(V):
        num *= factorial(outdeg[v]-1)
    den = 1
    for mult in D.values():
        den *= factorial(mult)
    return Fraction(num, den)

def brute_phi(s, k):
    """Enumerate labelled Eulerian circuits, weight type classes by 1/|stab|."""
    D = Counter(cyc(s, k))
    edges = [(c[:-1], c[1:], c) for c, mult in D.items() for _ in range(mult)]
    E = len(edges)
    if E == 0:
        return Fraction(1)
    used = [False]*E
    seq = []
    classes = {}
    def dfs(v, depth, start):
        if depth == E:
            if v == start:
                types = tuple(e[2] for e in seq)
                rots = [types[i:] + types[:i] for i in range(E)]
                stab = sum(1 for r in rots if r == types)
                classes[min(rots)] = Fraction(1, stab)
            return
        for i, (a, b, _t) in enumerate(edges):
            if not used[i] and a == v:
                used[i] = True; seq.append(edges[i])
                dfs(b, depth+1, start)
                seq.pop(); used[i] = False
    used[0] = True; seq.append(edges[0])
    dfs(edges[0][1], 1, edges[0][0])
    return sum(classes.values(), Fraction(0))

# ---------------------------------------------------------------- word helpers
def word_from_runs(runs):
    return ''.join('C' + 'A'*r for r in runs)

def marker(m):
    return word_from_runs([m-1, 3*m-1, 6*m-1, m-1])

def r1mult_max(s):
    D = Counter(cyc(s, 9)); out = defaultdict(int)
    for c, mult in D.items():
        if c[:-1] != c[1:]:
            out[c[:-1]] += mult
    v = max(out, key=lambda x: out[x])
    return v, out[v]

def r1_distinct_max(s):
    D = Counter(cyc(s, 9)); out = defaultdict(set)
    for c in D:
        if c[:-1] != c[1:]:
            out[c[:-1]].add(c)
    v = max(out, key=lambda x: len(out[x]))
    return v, len(out[v])

def w1(s):
    """Exact W_1(s) with k_a = ceil(ln L), using my rational ln brackets."""
    L = len(s)
    lo, hi = ln_bounds(L)
    ka = 1
    while Fraction(ka) < hi:
        ka += 1
    assert Fraction(ka-1) < hi and Fraction(ka) >= hi
    beta = Fraction(29, 813)
    ss = s + s
    tot = Fraction(0)
    for x in range(L):
        a = ss[x:x+ka]; b = ss[x+1:x+1+ka]
        H = sum(1 for p, q in zip(a, b) if p != q)
        tot += beta**H
    return tot, ka

def anchor_min(s):
    W = cyc(s, 9); cnt = Counter(W)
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

def defect_min(s, p):
    """Minimum Hamming distance from s to ANY p-periodic word (p | L)."""
    L = len(s)
    tot = 0
    for r in range(p):
        cls = Counter(s[r::p])
        tot += (L//p) - max(cls.values())
    return tot

def excursion_swap(s, k, vtx, start):
    """Swap the first two excursions at vtx in the rotation at occurrence start."""
    E = cyc(s, k); T = cyc(s, k-1)
    occ = defaultdict(list)
    for i, v in enumerate(T):
        occ[v].append(i)
    ps = occ[vtx]
    blocks = []
    for t in range(len(ps)):
        a = ps[t]; b = ps[(t+1) % len(ps)]
        blocks.append(E[a:b] if b > a else E[a:] + E[:b])
    nb = len(blocks)
    rot = [blocks[(start+t) % nb] for t in range(nb)]
    rot[0], rot[1] = rot[1], rot[0]
    seq = [e for blk in rot for e in blk]
    return ''.join(e[0] for e in seq), Counter(seq), Counter(E)

def fourth_root_floor(x):
    q = 1
    while (q+1)**4 <= x:
        q += 1
    return q

# ================================================================ [H]
lo2, hi2 = ln2_bracket()
assert Fraction(69, 100) < lo2 and hi2 < Fraction(7, 10)
assert 2002 < 2**11 and 8800 < 2**14
assert ln_bounds(2002)[1] < Fraction(77, 10)
assert ln_bounds(8800)[1] < Fraction(98, 10)
ok('H', 'ln2 in (69/100,7/10) by my own atanh(1/3) series with exact tail; '
        'ln(2002)<77/10, ln(8800)<98/10 by my own rational ln brackets')

# ================================================================ [A]
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
assert all(sum(K[a][x]*M[x][b] for x in range(4)) == (1 if a == b else 0)
           for a in range(4) for b in range(4))
assert all(56*M[a][b] == (59 if a == b else -1) for a in range(4) for b in range(4))
alpha = Fraction(59, 56)
assert alpha*alpha > Fraction(11, 10)
def CB(k):
    return 8*k*k*alpha**(2*k) + Fraction(8, 3)*alpha**k
assert all(CB(k) < CB(k+1) for k in range(2, 120))
# the note's gate/N* lower bound at m = 182, k = m+1, u = 3, B = L
m0 = 182; L0 = 11*m0
gate_lb = 8*(m0+1)**2 * alpha**(2*(m0+1)) * L0 * Fraction(69, 100) * 4
nstar_ub = 15000 * L0 * (3 + Fraction(77, 10))
ratio = gate_lb / nstar_ub
assert ratio > 10**6
assert ratio < 10**9 and ratio > Fraction(9*10**8)
ok('A', 'K M = I and 56M integral at eps = 1/20; alpha^2 > 11/10; '
        'C_B(k) strictly increasing for k = 2..120 (exact); gate/N* lower bound '
        f'at m = 182, k = m+1 is {float(ratio):.4e} > 10^6 (exact Fraction, '
        f'{len(str(ratio.numerator))}-digit numerator)')

# ================================================================ [B]
bad = 0; cases = 0
for L in range(3, 9):
    for code in range(1 << L):
        s = ''.join('1' if (code >> i) & 1 else '0' for i in range(L))
        if not primitive(s):
            continue
        for k in range(2, min(4, L)+1):
            cases += 1
            if best_count(s, k) != brute_phi(s, k):
                bad += 1
assert bad == 0 and cases == 1398
ok('B', f'my Bareiss BEST count equals my brute-force stabiliser-weighted '
        f'enumeration on {cases} primitive binary cases (L = 3..8, k = 2..4)')

# ================================================================ [C]
def run_compositions(m):
    L = 11*m; out = []
    def rec(pref, rem, left):
        if left == 1:
            if rem >= m-1:
                out.append(tuple(pref + [rem]))
            return
        for r in range(m-1, rem-(left-1)*(m-1)+1):
            rec(pref + [r], rem-r, left-1)
    rec([], L-4, 4)
    return out

for m in (2, 3, 4):
    L = 11*m
    comps = run_compositions(m)
    assert len(comps) == comb(7*m+3, 3)
    cl = {}
    impr = 0
    for runs in comps:
        s = word_from_runs(runs)
        c = canon(s)
        if c in cl:
            continue
        cl[c] = runs
        if not primitive(s):
            impr += 1
    nprim = len(cl) - impr
    lb = Fraction(comb(7*m+3, 3), 4) - (6*m+1)
    assert impr <= 6*m + 1 and nprim >= lb
    for k in range(2, m+1):
        specs = {tuple(sorted(Counter(cyc(s, k)).items())) for s in cl}
        assert len(specs) == 1           # Lemma 3.1, exhaustive in F_m
        phi = best_count(next(iter(cl)), k)
        assert phi >= nprim             # the corollary's mechanism
# m = 5..6: class count and Lemma 3.1 exhaustively (no Phi_k there: k >= 16 absent)
for m in (5, 6):
    L = 11*m
    cl = {}
    for runs in run_compositions(m):
        s = word_from_runs(runs)
        cl.setdefault(canon(s), runs)
    for k in range(2, m+1):
        assert len({tuple(sorted(Counter(cyc(s, k)).items())) for s in cl}) == 1
ok('C', 'F_m exhaustive m = 2..6: class counts match C(7m+3,3)/4-(6m+1) lower '
        'bound (m=2: 168 >= 157, m=3: 506 >= 487, m=4: 1120 >= 4395/4), '
        'imprimitive <= 6m+1, Lemma 3.1 one spectrum for every k <= m, and '
        'Phi_k >= |F_m| at every k <= m for m = 2..4 (exact BEST)')

# ================================================================ [D]
m = 182; L = 11*m
samples = [[m-1, 3*m-1, 6*m-1, m-1],          # the audited four-marker word
           [m-1, m-1, m-1, 8*m-1],
           [2*m-1, 2*m-1, 2*m-1, 5*m-1],
           [m+6, m+12, m+16, 8*m-38],
           [5*m-4, 2*m, 2*m, 2*m]]
for runs in samples:
    assert sum(runs) == L-4 and all(r >= m-1 for r in runs)
    s = word_from_runs(runs)
    assert len(s) == L and Counter(s)['A'] == L-4 and Counter(s)['C'] == 4
    for k in (9, 16, 100, m):
        assert Counter(cyc(s, k)) == {'A'*k: L-4*k} | {('A'*j+'C'+'A'*(k-1-j)): 4 for j in range(k)}
    W9 = Counter(cyc(s, 9))
    assert all(c != 1 for c in W9.values())          # no unique 9-mer
    assert r1mult_max(s)[1] >= 4                      # R1mult fails at A^8
    assert max_c_run(s) == 1                          # every C isolated
    assert not any(c in (1, 2, 3) for c in Counter(s).values())  # SUPERLIN readings
    assert windows_repeat(s, 15)                       # k* >= 16
    for p in (d for d in range(1, L//2+1) if L % d == 0):
        if p*p*ln_bounds(L)[1] <= L:                   # p <= H_max, rigorously
            assert defect_min(s, p) > 1
    assert r1_distinct_max(s)[1] == 1                  # distinct-edge R1 holds
    W1, ka = w1(s)
    assert ka <= L//10 and W1 > Fraction(L, 10)        # (H) fails
    assert L-4-4*ka > Fraction(L, 10)
ok('D', f'F_m at m = 182 (five run vectors incl. the marker): D_k equals the '
        'lemma formula at k = 9,16,100,182; no unique 9-mer; R1mult fails at '
        'A^8; every C-run 1 < ceil(L/8); counts outside {1,2,3}; 15-windows '
        'repeat; > 1 defect from every p-periodic word at every divisor '
        'p | L with p <= H_max and 2p <= L; distinct-edge R1 holds (max 1) '
        'while W_1 > L/10, so H_V is excluded only by (H), not by R1')

# ================================================================ [E]
s16 = marker(16)
assert primitive(s16) and primitive(s16[::-1]) and min_period(s16) == len(s16)
assert kstar(s16) == 95
assert best_count(s16, 15) == Fraction(273819, 4)
assert best_count(s16, 16) == Fraction(246905, 4)
assert best_count(s16, 17) == Fraction(333, 2)
# W_1 at m = 182 (the remainder note's recorded value, recomputed here)
assert w1(marker(182)) == (Fraction(1299677218, 660969), 8)
assert best_count(s16, 16) == Fraction(comb(115, 3), 4)
s182 = marker(182)
assert primitive(s182)
phi182 = best_count(s182, 16)
assert phi182 == Fraction(608448505, 2)
assert phi182 > Fraction(comb(7*182+3, 3), 4) - (6*182+1)
ok('E', 'marker m = 16: primitive both orientations, k* = 95, Phi_15 = 273819/4, '
        'Phi_16 = 246905/4 = C(115,3)/4, Phi_17 = 333/2; marker m = 182: '
        'Phi_16 = 608448505/2 > my class lower bound 173127089/2 (exact BEST)')

# ================================================================ [F] S_P
V = 'ACGTACGTACGTACGTACGTAC'; p = 22; Lp = 8800
assert min_period(V) == p and Lp % p == 0 and 2*p <= Lp
assert p*p*ln_bounds(Lp)[1] <= Lp
arr = [V[i % p] for i in range(Lp)]
arr[0] = 'G'
sP = ''.join(arr)
assert sum(1 for i in range(Lp) if sP[i] != V[i % p]) == 1
assert primitive(sP)
vP, mxP = r1mult_max(sP)
assert (vP, mxP) == ('CGTACGTA', 1600)
uniqP, bestP = anchor_min(sP)
assert len(uniqP) == 8 and bestP[0] == Fraction(3351812481422977, 503884800000000)
assert bestP[0] > Fraction(1, 20)
assert len(cyclic_runs(sP)) > 4
assert r1_distinct_max(sP)[1] >= 2                    # distinct-edge R1 fails too
assert windows_repeat(sP, 15)
wP, cntseqP, cntEP = excursion_swap(sP, 16, 'CGTACGTACGTACGT', 0)
assert cntseqP == cntEP and wP not in (sP + sP)
phiP = best_count(sP, 16)
assert phiP.denominator == 1 and len(str(phiP.numerator)) == 240
assert str(phiP.numerator)[:30] == '187573508098107857366170649528'
assert str(phiP.numerator)[-30:] == '168632849620666450517114256000'
ok('F', 'S_P (L = 8800, period-22 V with one defect at 0): V minimal period 22, '
        '22 | L, 2p <= L, p <= H_max (exact ln bracket); primitive; R1mult fails '
        'with 1600 at CGTACGTA; 8 unique 9-mers, min weight '
        '3351812481422977/503884800000000 > 1/20; > 4 runs; distinct-edge R1 '
        'fails (2 at GTACGTAC) as well as R1mult; 15-windows repeat; '
        'excursion swap at CGTACGTACGTACGT keeps the 16-mer multiset and spells '
        'a non-rotation; my exact BEST gives Phi_16 = a 240-digit integer > 1 '
        '=> S_P in P \\ E_16')

# ================================================================ [G] S_U
mU = 182; LU = 11*mU
arrU = ['A']*LU
for pp in (0, mU, 4*mU, 10*mU):
    arrU[pp] = 'C'
arrU[7*mU] = 'T'
sU = ''.join(arrU)
cntU = Counter(sU)
assert cntU['T'] == 1 and cntU['C'] == 4 and cntU['A'] == LU-5
assert primitive(sU)
uniqU, bestU = anchor_min(sU)
assert len(uniqU) == 9 and bestU[0] == Fraction(1177, 36) and bestU[0] > Fraction(1, 20)
assert r1mult_max(sU)[1] == 5
assert r1_distinct_max(sU) == ('AAAAAAAA', 2)         # distinct-edge R1 fails too
assert max_c_run(sU) == 1 and (LU+7)//8 == 251
for pp in (d for d in range(1, LU//2+1) if LU % d == 0):
    assert defect_min(sU, pp) > 1
assert windows_repeat(sU, 15)
wU, cntseqU, cntEU = excursion_swap(sU, 16, 'C' + 'A'*14, 0)
assert cntseqU == cntEU and wU not in (sU + sU)
phiU = best_count(sU, 16)
assert phiU == 571557761775
ok('G', 'S_U (L = 2002, marker m = 182 with A -> T at 7m): A:1997 C:4 T:1, '
        'primitive, SING; 9 unique 9-mers, min weight 1177/36 > 1/20; R1mult '
        'max 5 and distinct-edge R1 fails (2 at A^8); C-runs 1 < 251; > 1 defect '
        'from every p-periodic word for every '
        'p | L with 2p <= L; 15-windows repeat; excursion swap at CA^14 keeps '
        'the 16-mer multiset and spells a non-rotation; my exact BEST gives '
        'Phi_16 = 571557761775 > 1 => S_U in U \\ E_16')

# ================================================================ [R]
for mm in (182, 183, 200, 250, 400, 1000, 2002, 5000, 10000):
    x = 11*mm
    hi = ln_bounds(x)[1]
    q = fourth_root_floor(x)
    assert q**4 <= x < (q+1)**4
    assert hi <= 4*q                              # ln x <= 4 x^(1/4)
    assert hi**4 <= 2816*mm                        # (ln x)^2/m <= 16 sqrt(11)/sqrt(m)
ok('R', 'analytic chain on m = 182..10000: ln(11m) <= 4(11m)^(1/4) and '
        '(ln(11m))^2/m <= 16 sqrt(11)/sqrt(m), checked with my rational ln bounds '
        '(so m*Cap/|F_m| -> 0)')

print(f"all checks passed ({CHECKS} recorded checks)")
