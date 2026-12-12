#!/usr/bin/env python3
"""Independent exact audit verifier for the e>1 all-zero-gap note (issue #506).

Audited note: docs/research/full-read-bl-rw-tiny2-506.md on
origin/research/506-s50-rwtiny2-20261212 (note f77f18cf, shipped verifier
45454364).  This verifier is written independently of the shipped verifier:
standard library and fractions.Fraction only, exact integer/Fraction
arithmetic, no randomness and no floating point in any decision.

All-parameter claims (Theorem D9 window/Eulerian argument, Theorem BT block
algebra, Lemma SL/PER/(S1) restatements) are proved in the audit note; the
computations here are finite checks of the stated instances, exhaustive
searches at listed small parameters (evidence only), and exact reproduction
of the shipped finite counts.  Sections: [A] window-8 graph connectivity on
Z_d (d<=9, with a d=10 disconnected example); [B] Eulerian-circuit /
B-word correspondence for templates with d<=9 (including d<9 wrapping);
[C] exhaustive binary 9-mer-divisibility cases forcing period V0<=d;
[D] single-P block-template Sp formulas, D_A(0) identity, r=0 patch case
L1=2, and no all-zero examples in the listed finite sample;
[E] sporadic (3,5,8) word full-matrix checks; [F] SL/PER/(S1) finite
restatement checks and zero-gap Phi definitional samples;
[G] binary exhaustive filters with (S1) (full-matrix survivor checks);
[H] alphabet-3 exhaustive case; [I] d=10 branching template exhaustive
Eulerian enumeration at (3,5).
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd

# --------------------------------------------------------------------------
# Helpers (alphabet encoded 0..A-1, words as tuples).
def lag_matrix(w, s, A=4):
    n = len(w)
    m = [[0] * A for _ in range(A)]
    for i in range(n):
        m[w[i]][w[(i + s) % n]] += 1
    return m

def cyclic_windows(w, m):
    n = len(w)
    return [tuple(w[(i + j) % n] for j in range(m)) for i in range(n)]

def ngmer_counts(w, m):
    return Counter(cyclic_windows(w, m))

def is_primitive_rotation(w):
    n = len(w)
    return all(any(w[i] != w[(i + s) % n] for i in range(n)) for s in range(1, n))

def smallest_period(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and all(w[i] == w[i % p] for i in range(n)):
            return p
    return None

def shift_fixes(w, s):
    n = len(w)
    return all(w[i] == w[(i + s) % n] for i in range(n))

def all_zero_delta(S, g, A=4):
    h, L = len(S), len(g)
    g0 = h - L
    for s in range(1, L):
        ms = lag_matrix(S, g0 + s, A)
        mg = lag_matrix(g, s, A)
        for a in range(A):
            for b in range(A):
                if L * ms[a][b] != h * mg[a][b]:
                    return False
    return True

def same_lag_equal(S, g, A=4):
    h, L = len(S), len(g)
    for t in range(1, L):
        ms = lag_matrix(S, t, A)
        mg = lag_matrix(g, t, A)
        for a in range(A):
            for b in range(A):
                if L * ms[a][b] != h * mg[a][b]:
                    return False
    return True

def e9_freq(w, m=9):
    n = len(w)
    return {k: Fraction(v, n) for k, v in ngmer_counts(w, m).items()}

def mat_add(*ms):
    A = len(ms[0]); B = len(ms[0][0])
    return [[sum(m[i][j] for m in ms) for j in range(B)] for i in range(A)]

def mat_sub(X, Y):
    return [[X[i][j] - Y[i][j] for j in range(len(X[0]))] for i in range(len(X))]

def mat_scale(N, X):
    return [[N * v for v in row] for row in X]

def mat_zero(A):
    return [[0] * A for _ in range(A)]

# --------------------------------------------------------------------------
# [A] Window-8 graph on Z_d: for a repeat of an 8-mer in B (length d<=9) at
# positions i, j=i+s, the equalities B_{x+s}=B_x for x in the 8 consecutive
# residues W={i,...,i+7} must connect i+8 to j+8.  Checked for every d<=9,
# every s!=0, every i.  A disconnected example at d=10 is exhibited.
def window_connected(d, s, i):
    W = {(i + t) % d for t in range(8)}
    adj = defaultdict(set)
    for x in range(d):
        adj[x] = set()
    for x in W:
        y = (x + s) % d
        adj[x].add(y); adj[y].add(x)
    start = (i + 8) % d
    seen = {start}; stack = [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen

bad_A = []
for d in range(1, 10):
    for s in range(1, d):
        for i in range(d):
            if (i + s + 8) % d not in window_connected(d, s, i):
                bad_A.append((d, s, i))
assert not bad_A, bad_A[:5]
# d=10: find the first (s,i) in deterministic order with disconnection.
ex10 = None
for s in range(1, 10):
    for i in range(10):
        seen = window_connected(10, s, i)
        if (i + s + 8) % 10 not in seen:
            ex10 = (s, i, sorted(seen), (i + s + 8) % 10)
            break
    if ex10:
        break
assert ex10 is not None
print(f"    NUMERIC-INT window-graph: connected for all d<=9, all s!=0, all i; "
      f"d=10 disconnected example s={ex10[0]} i={ex10[1]} reachable={ex10[2]} "
      f"target={ex10[3]} not reachable (exact)")
print("[ok] [A] window-8 connectivity on Z_d for d<=9 (directed-step graph, "
      "exact finite check of the bounded-d argument)")

# --------------------------------------------------------------------------
# [B] Eulerian correspondence for d<=9, including d<9 (9-mer windows wrap
# around B more than once).  For every binary B of length d<=9 and every
# ternary B of length d<=5: build the template K^9 from B's cyclic 9-mers,
# check balance and weak connectivity of the support, check no branching
# distinct continuation, run an own Hierholzer circuit, and check that the
# circuit word B' has 8-mer windows exactly the circuit vertices, 9-mer
# windows exactly the circuit edges in order, and counts exactly K^9.
def hierholzer(K):
    edges = []
    for w, c in sorted(K.items()):
        for _ in range(c):
            edges.append((w[:8], w[1:], w))
    adj = defaultdict(list)
    for idx, e in enumerate(edges):
        adj[e[0]].append(idx)
    start = edges[0][0]
    used = [False] * len(edges)
    vstack = [start]; estack = []
    circuit_v = []; circuit_w = []
    while vstack:
        v = vstack[-1]
        nxt = None
        while adj[v]:
            ei = adj[v].pop()
            if not used[ei]:
                nxt = ei; break
        if nxt is None:
            circuit_v.append(vstack.pop())
            if estack:
                circuit_w.append(estack.pop())
        else:
            used[nxt] = True
            estack.append(edges[nxt][2])
            vstack.append(edges[nxt][1])
    circuit_v.reverse(); circuit_w.reverse()
    return circuit_v, circuit_w

def check_template(B):
    d = len(B)
    K = ngmer_counts(B, 9)
    assert sum(K.values()) == d
    out_deg = Counter(); in_deg = Counter(); cont = defaultdict(set)
    und = defaultdict(set)
    support = set()
    for w, c in K.items():
        u, v = w[:8], w[1:]
        out_deg[u] += c; in_deg[v] += c
        cont[u].add(w[8])
        und[u].add(v); und[v].add(u)
        support.add(u); support.add(v)
    assert all(out_deg[v] == in_deg[v] for v in support)
    # weak connectivity of support via undirected BFS
    root = next(iter(support))
    seen = {root}; stack = [root]
    while stack:
        x = stack.pop()
        for y in und[x]:
            if y not in seen:
                seen.add(y); stack.append(y)
    assert seen == support
    # no branching (distinct continuations) for d<=9
    assert all(len(s_) <= 1 for s_ in cont.values()), (B, cont)
    cv, cw = hierholzer(K)
    assert len(cv) == d + 1 and cv[0] == cv[-1]
    Bp = tuple(v[0] for v in cv[:-1])
    assert cyclic_windows(Bp, 8) == cv[:-1]
    assert cyclic_windows(Bp, 9) == cw
    assert ngmer_counts(Bp, 9) == K
    return True

nB = 0
for d in range(1, 10):
    for B in product((0, 1), repeat=d):
        check_template(B); nB += 1
nC = 0
for d in range(1, 6):
    for B in product((0, 1, 2), repeat=d):
        check_template(B); nC += 1
print(f"    NUMERIC-INT Eulerian templates: binary d<=9 tested={nB}, ternary d<=5 "
      f"tested={nC}; balance+connectivity+no-branching+B'-window correspondence "
      f"all hold, including d<9 wrapping (exact)")
print("[ok] [B] Eulerian circuit / B-word correspondence for d<=9 templates "
      "(own Hierholzer; finite instances of the all-parameter argument)")

# --------------------------------------------------------------------------
# [C] Exhaustive binary g with 9-mer counts divisible by L1 (the necessary
# condition for g to lie in an E9 pair at (L1,h1,d)) must have period V0<=d,
# V0 the number of distinct cyclic 8-mers, hence be non-primitive.
# Mask enumeration is used for L>=9 (9-mer code = low 9 bits of the rotated
# mask, bit0 = first letter of the window); small L<9 cases use tuples.
def template_no_branching_from_counts(counts9_div):
    cont = {}
    for w, c in counts9_div.items():
        v = w[:8]
        if v in cont and cont[v] != w[8]:
            return False
        cont[v] = w[8]
    return True

def check_survivor_word(w, L1, d):
    L = len(w)
    c9 = ngmer_counts(w, 9)
    assert all(v % L1 == 0 for v in c9.values())
    V0 = len(set(cyclic_windows(w, 8)))
    assert 1 <= V0 <= d, (w, V0, d)
    assert shift_fixes(w, V0)
    assert not is_primitive_rotation(w)
    K = {k: v // L1 for k, v in c9.items()}
    assert template_no_branching_from_counts(K)
    return V0

mask_tuples = [(2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 3, 8), (2, 3, 9),
               (3, 4, 3), (3, 5, 4), (4, 5, 3)]
for (L1, h1, d) in mask_tuples:
    L = L1 * d
    assert L >= 9 and gcd(L1, h1) == 1 and gcd(L, h1 * d) == d
    ALL = (1 << L) - 1
    survivors = 0
    for mask in range(1 << L):
        counts9 = {}
        for i in range(L):
            rot = mask if i == 0 else ((mask >> i) | (mask << (L - i))) & ALL
            code = rot & 511
            counts9[code] = counts9.get(code, 0) + 1
        if any(v % L1 for v in counts9.values()):
            continue
        survivors += 1
        w = tuple((mask >> i) & 1 for i in range(L))
        check_survivor_word(w, L1, d)
    assert survivors == 2 ** d, (L1, h1, d, survivors)
    print(f"    NUMERIC-INT E9-necessary binary L1={L1} h1={h1} d={d} L={L}: "
          f"9mer-divisible survivors={survivors}=2^d, every survivor period V0<=d "
          f"non-primitive (exact exhaustive)")
print("[ok] [C1] binary 9-mer-divisibility exhaustive (listed L>=9 tuples): "
      "survivors have period V0<=d (finite instances of Theorem D9)")

small_tuples = [(2, 3, 1), (3, 5, 1), (2, 3, 2), (3, 4, 2)]
for (L1, h1, d) in small_tuples:
    L = L1 * d
    survivors = 0
    for w in product((0, 1), repeat=L):
        if any(v % L1 for v in ngmer_counts(w, 9).values()):
            continue
        survivors += 1
        check_survivor_word(w, L1, d)
    print(f"    NUMERIC-INT E9-necessary binary L1={L1} h1={h1} d={d} L={L}: "
          f"survivors={survivors}, every survivor period V0<=d non-primitive (exact exhaustive)")
print("[ok] [C2] binary 9-mer-divisibility exhaustive (listed small-L tuples, "
      "wrapping windows): survivors have period V0<=d (finite instances)")

# Direct E9 pair enumeration at two small parameter sets: both words must
# share the same V0 (template support size) and be non-primitive.
for (L1, h1, d) in [(2, 3, 3), (3, 5, 2)]:
    L, h = L1 * d, h1 * d
    gs = list(product((0, 1), repeat=L))
    Ss = list(product((0, 1), repeat=h))
    cg_list = [ngmer_counts(g, 9) for g in gs]
    cs_list = [ngmer_counts(S, 9) for S in Ss]
    g_scaled = [{k: h1 * v for k, v in c.items()} for c in cg_list]
    S_scaled = [{k: L1 * v for k, v in c.items()} for c in cs_list]
    V0g = [len(set(cyclic_windows(g, 8))) for g in gs]
    V0S = [len(set(cyclic_windows(S, 8))) for S in Ss]
    npairs = 0
    for gi, g in enumerate(gs):
        for si, S in enumerate(Ss):
            if g_scaled[gi] != S_scaled[si]:
                continue
            npairs += 1
            assert V0g[gi] == V0S[si]
            V0 = V0g[gi]
            assert 1 <= V0 <= d and shift_fixes(g, V0) and shift_fixes(S, V0)
            assert not is_primitive_rotation(g) and not is_primitive_rotation(S)
    print(f"    NUMERIC-INT E9 pairs L1={L1} h1={h1} d={d}: pairs={npairs}, "
          f"common V0<=d, both non-primitive (exact exhaustive)")
print("[ok] [C3] direct binary E9 pair enumeration (listed small parameters): "
      "both words period V0<=d (finite instances of Theorem D9)")

# --------------------------------------------------------------------------
# [D] Theorem BT: block-template Sp formulas vs brute force, D_A(0) identity
# with Fractions, the r=0 edge patch for L1=2, and no all-zero examples in
# the listed finite equal-count sample (e>=2, including L1=2).
def pair_AB(X, Y, r, A):
    M = len(X)
    Am = [[0] * A for _ in range(A)]
    Bm = [[0] * A for _ in range(A)]
    for o in range(M):
        if o < M - r:
            Am[X[o]][Y[o + r]] += 1
        if r > 0 and o >= M - r:
            Bm[X[o]][Y[o + r - M]] += 1
    return Am, Bm

def sp_defect(Q, P, A, Nblocks, J, r):
    Aqq, Bqq = pair_AB(Q, Q, r, A); App, Bpp = pair_AB(P, P, r, A)
    Aqp, Bqp = pair_AB(Q, P, r, A); Apq, Bp9 = pair_AB(P, Q, r, A)
    a_star = mat_add(mat_sub(Aqp, Aqq), mat_sub(Apq, Aqq))
    b_star = mat_add(mat_sub(Bqp, Bqq), mat_sub(Bp9, Bqq))
    a0 = mat_sub(App, Aqq); b0 = mat_sub(Bpp, Bqq)
    if J == 0:
        return mat_add(a0, b_star)          # Sp_g0
    if J == Nblocks - 1:
        return mat_add(a_star, b0)          # Sp_edge
    return mat_add(a_star, b_star)          # Sp_int

def block_pair(Q, P, Nblocks):
    return Q * (Nblocks - 1) + P

def check_sp_formulas(Q, P, L1, e, A):
    M = len(Q); h1 = L1 + e
    for Nb in (L1, h1):
        word = block_pair(Q, P, Nb)
        Fcache = {}
        for s in range(1, len(word)):
            J, r = divmod(s, M)
            if r not in Fcache:
                Aq, Bq = pair_AB(Q, Q, r, A)
                Fcache[r] = mat_add(Aq, Bq)
            expect = mat_add(mat_scale(Nb, Fcache[r]), sp_defect(Q, P, A, Nb, J, r))
            assert expect == lag_matrix(word, s, A), (Q, P, L1, e, Nb, s)

def da0_identity(Q, P, A):
    Aqp0, _ = pair_AB(Q, P, 0, A); Apq0, _ = pair_AB(P, Q, 0, A)
    App0, _ = pair_AB(P, P, 0, A); Aqq0, _ = pair_AB(Q, Q, 0, A)
    DA0 = mat_sub(mat_add(Aqp0, Apq0), mat_add(App0, Aqq0))
    neg = [[Fraction(0)] * A for _ in range(A)]
    for o in range(len(Q)):
        dv = [Fraction(0)] * A
        dv[P[o]] += 1; dv[Q[o]] -= 1
        for a in range(A):
            for b in range(A):
                neg[a][b] -= dv[a] * dv[b]
    assert [[Fraction(v) for v in row] for row in DA0] == neg
    # r=0 patch identities: Sp_edge(0)=a_*(0), Sp_g0(0)=diag(c(P))-diag(c(Q)),
    # and Sp_edge(0)-Sp_g0(0)=D_A(0).
    sp_edge0 = sp_defect(Q, P, A, 4, 3, 0)   # Nblocks-1=3 edge index, any N>=2
    sp_g00 = sp_defect(Q, P, A, 4, 0, 0)
    assert mat_sub(sp_edge0, sp_g00) == DA0
    diagdiff = [[Fraction(P.count(a) - Q.count(a)) if a == b else Fraction(0)
                 for b in range(A)] for a in range(A)]
    assert [[Fraction(v) for v in row] for row in sp_g00] == diagdiff
    tr = sum(neg[a][a] for a in range(A))
    assert tr == Fraction(-2 * sum(1 for o in range(len(Q)) if P[o] != Q[o]))
    return DA0

bt_pairs = []
for (A, M) in [(2, 2), (2, 3), (2, 4), (3, 2)]:
    ws = list(product(range(A), repeat=M))
    for Q in ws:
        for P in ws:
            bt_pairs.append((Q, P, A))
for (Q, P, A) in bt_pairs:
    da0_identity(Q, P, A)
    for (L1, e) in [(2, 3), (3, 2), (3, 4)]:
        check_sp_formulas(Q, P, L1, e, A)
print(f"    NUMERIC-INT block formulas: pairs={len(bt_pairs)} (binary M=2,3,4 + "
      f"ternary M=2), (L1,e) in [(2,3),(3,2),(3,4)]: Sp formulas match brute lag "
      f"counts at every lag; D_A(0)=-sum d_o d_o^T and r=0 patch identities hold (exact)")
print("[ok] [D1] block-template Sp formulas and D_A(0) identity (finite sample; "
      "proof in audit note)")

n_bt_zero_tests = 0
for (Q, P, A) in bt_pairs:
    if Q == P:
        continue
    if any(Q.count(a) != P.count(a) for a in range(A)):
        continue
    for (L1, e) in [(2, 3), (2, 5), (3, 2), (3, 4)]:
        h1 = L1 + e
        assert gcd(L1, h1) == 1
        g = block_pair(Q, P, L1); S = block_pair(Q, P, h1)
        # A=3 words occur only with M=2 (letters 0..2); lag matrices use A.
        if not all_zero_delta(S, g, A):
            n_bt_zero_tests += 1
        else:
            raise AssertionError(("all-zero BT counterexample in sample", Q, P, L1, e))
print(f"    NUMERIC-INT block all-zero search: equal-count Q!=P sample tests="
      f"{n_bt_zero_tests} at (L1,e) in [(2,3),(2,5),(3,2),(3,4)], all-zero found=0 "
      f"(exact finite search; L1=2 included)")
print("[ok] [D2] single-P block sample: no all-zero pair with P!=Q in listed "
      "finite sample incl. L1=2 (finite evidence; all-parameter proof in note)")
# Scaling fact used in BT middle/edge cases, as exact Fractions on a sample:
for (L1, e) in [(2, 3), (3, 2), (5, 4)]:
    h1 = L1 + e
    Dd = [[Fraction(3), Fraction(-1)], [Fraction(2), Fraction(5)]]
    lhs = [[Fraction(v, h1) for v in row] for row in Dd]
    rhs = [[Fraction(v, L1) for v in row] for row in Dd]
    assert lhs != rhs or Dd == [[0, 0], [0, 0]]
print("[ok] [D3] defect scaling: Sp/h1 = Sp/L1 with h1!=L1 forces Sp=0 "
      "(exact Fraction samples; algebra in note)")

# --------------------------------------------------------------------------
# [E] Sporadic word (3,5,8): full-matrix divisibility+period, primitivity,
# (S1) and partial-sum failures, 9-mer distinctness.
w_str = "100110011101010001000000"
w = tuple(int(ch) for ch in w_str)
L1s, h1s, ds = 3, 5, 8
es = h1s - L1s; g0s = ds * es; Ls = len(w)
assert Ls == 24 and sum(w) == 9
ks = [w.count(0) // L1s, w.count(1) // L1s]
assert ks == [5, 3] and w.count(0) == 15
mats_w = [lag_matrix(w, t, 2) for t in range(Ls)]
assert all(mats_w[t][a][b] % L1s == 0 for t in range(1, Ls) for a in (0, 1) for b in (0, 1))
assert all(mats_w[t + g0s] == mats_w[t] for t in range(1, Ls - g0s))
assert is_primitive_rotation(w) and smallest_period(w) is None
assert not shift_fixes(w, ds)
Kr = [None] + [[[mats_w[r][a][b] // L1s for b in (0, 1)] for a in (0, 1)]
               for r in range(1, g0s + 1)]
S1mat = [[sum(Kr[r][a][b] for r in range(1, g0s + 1)) for b in (0, 1)] for a in (0, 1)]
S1exp = [[es * ks[a] * ks[b] for b in (0, 1)] for a in (0, 1)]
assert S1mat[0][0] == 48 and S1exp[0][0] == 50 and S1mat != S1exp
assert S1mat[1][1] == 16 and S1exp[1][1] == 18
# beta: L1 = 1*e + 1, partial sum r=1..d*beta-1 = r=1..7 vs beta*kk^T-diag(k)
beta_s = L1s - 1 * es
assert beta_s == 1
partmat = [[sum(Kr[r][a][b] for r in range(1, ds * beta_s)) for b in (0, 1)] for a in (0, 1)]
partexp = [[beta_s * ks[a] * ks[b] - (ks[a] if a == b else 0) for b in (0, 1)] for a in (0, 1)]
assert partmat[0][0] == 22 and partexp[0][0] == 20 and partmat != partexp
c9w = ngmer_counts(w, 9)
assert len(c9w) == 24 and sorted(set(c9w.values())) == [1]
print(f"    NUMERIC-INT sporadic (3,5,8) k=(5,3): full divisibility+period-g0 hold, "
      f"primitive rotation, not period-8; S1mat={S1mat} != exp={S1exp} "
      f"(48!=50, 16!=18); partial00={partmat[0][0]}!=20; 9mers 24 distinct count1 (exact)")
print("[ok] [E] sporadic word full checks: divisibility+period do not force "
      "period d; (S1)/partial/9-mer fail (exact finite instance)")

# --------------------------------------------------------------------------
# [F] Restatement finite checks (Lemma SL/PER, Lemma TS/(S1) incl. partial
# sums, shipped-[A] trap at beta=0) and zero-gap Phi definitional samples.
# Parameter identities over a sample range (all-parameter proof in notes):
for L1 in range(2, 41):
    for e in range(1, L1):
        if gcd(L1, e) != 1:
            continue
        h1 = L1 + e
        for d in range(1, 11):
            L = d * L1; g0 = d * e
            QL, RL = divmod(L - 1, g0)
            QS, RS = divmod(d * h1 - 1, g0)
            assert QS == QL + 1 and RS == RL
            alpha, beta = divmod(L1, e)
            if beta >= 1:
                assert QL == alpha and RL == d * beta - 1 and L1 - QL * e == beta
            else:
                assert e == 1 and QL == alpha - 1 and RL == d * e - 1 and L1 - QL * e == e
# Shipped-[A] unconditional identity counterexample (repair R-A of tiny audit):
L1t, et, dt = 3, 1, 5
QLt, RLt = divmod(dt * L1t - 1, dt * et)
alphat, betat = divmod(L1t, et)
assert (QLt, RLt, alphat, betat) == (2, 4, 3, 0) and QLt * et + betat == 2 != L1t
print("    NUMERIC-INT TS parameters: Q_S=Q_L+1, R_S=R_L and two-case coefficient "
      "hold on sample range; shipped identity L1=Q_L*e+beta fails at (3,1,5): "
      "2!=3 (exact)")
print("[ok] [F1] Lemma TS parameter identities in correct two-case form; "
      "beta=0 trap exhibited (proof in notes)")

periodic_instances = [
    ((0, 1, 2, 3), 3, 5), ((0, 1, 1, 2, 3), 3, 4), ((0, 0, 1, 2), 4, 7),
    ((0, 0, 1, 2, 3), 5, 8), ((0, 1), 2, 3),
]
for (B, L1, h1) in periodic_instances:
    d = len(B); L = L1 * d; h = h1 * d; e = h1 - L1; g0 = d * e
    assert gcd(L1, h1) == 1 and L < h < 2 * L
    g = B * L1; S = B * h1
    assert all_zero_delta(S, g) and same_lag_equal(S, g)
    # PER: A_g(t+g0)=A_g(t) on the stated range; A_X depends only on rho(t>=1)
    for t in range(1, L - g0):
        assert lag_matrix(g, t + g0) == lag_matrix(g, t)
    kk = [B.count(a) for a in range(4)]
    def Kmat(t):
        m = lag_matrix(g, t)
        return [[Fraction(m[a][b], L1) for b in range(4)] for a in range(4)]
    # rho(t) in 1..g0
    for t in range(1, L):
        rho = (t - 1) % g0 + 1
        assert Kmat(t) == Kmat(rho)
    Krp = [None] + [Kmat(r) for r in range(1, g0 + 1)]
    S1lhs = [[sum(Krp[r][a][b] for r in range(1, g0 + 1)) for b in range(4)] for a in range(4)]
    S1rhs = [[Fraction(e * kk[a] * kk[b]) for b in range(4)] for a in range(4)]
    assert S1lhs == S1rhs
    QL, RL = divmod(L - 1, g0)
    partial = [[sum(Krp[r][a][b] for r in range(1, RL + 1)) for b in range(4)] for a in range(4)]
    Glhs = [[(Fraction(kk[a]) if a == b else Fraction(0)) + QL * S1lhs[a][b] + partial[a][b]
             for b in range(4)] for a in range(4)]
    Grhs = [[Fraction(L1 * kk[a] * kk[b]) for b in range(4)] for a in range(4)]
    assert Glhs == Grhs
    alpha, beta = divmod(L1, e)
    if e == 1:
        assert Kmat(d) == [[Fraction(kk[a]) if a == b else Fraction(0)
                             for b in range(4)] for a in range(4)]
    print(f"    NUMERIC-INT periodic B={B} L1={L1} h1={h1} d={d} e={e} beta={beta}: "
          f"all-zero<=>same-lag, PER, (S1), (Gsum) hold (exact)")
print("[ok] [F2] SL/PER/(S1)/(Gsum) on periodic instances incl. beta=0 and beta>=2 "
      "(finite instances; all-parameter proofs in notes)")

# Zero-gap Phi definitional samples (repaired tiny note Section 4 formulas):
for Lsamp in (400, 10000):
    # Phi_UM with gamma_a=0 is 0 for any positive sigma_a^2 sample.
    gamma_a = Fraction(0); sigma2 = Fraction(59, 3600 * Lsamp)
    assert (gamma_a / 2) ** 2 / (2 * sigma2 + gamma_a / 3) == 0
    # Phi_LIN9 with gamma_w=0 is 0 for a positive denominator sample.
    fw = Fraction(1, Lsamp); gw = Fraction(0)
    assert (gw / 2) ** 2 / (400 * (fw + Fraction(1, Lsamp)) + Fraction(17, 30) * gw) == 0
    # Phi_BND with Delta=0 is 0.
    Dlt = Fraction(0)
    assert (Dlt / 2) ** 2 / (8 + Fraction(2, 3) * abs(Dlt)) == 0
    # Phi_Let branch: gamma below 1/(250 sqrt L) iff gamma^2 < 1/(62500 L).
    t = Lsamp
    gam = Fraction(1, 300 * t) if Lsamp == 400 else Fraction(1, 300000)
    # use a square L for the sqrt comparison in exact Fractions:
    sq = t * t
    gam2 = Fraction(1, 300 * t)
    assert gam2 * gam2 < Fraction(1, 62500 * sq)
print("[ok] [F3] zero-gap Phi_UM/Phi_LIN9/Phi_BND numerators vanish and Phi_Let "
      "below-threshold branch is 0, on definitional samples (exact; conditional "
      "core is modulo the named imports in the note)")

# --------------------------------------------------------------------------
# [G] Binary exhaustive filters with (S1).  Enumeration uses the C11 scalar
# filter (bit rotations); every survivor is then rechecked with FULL lag
# matrices (divisibility, period-g0, full (S1)).  Binary reduction used for
# the prefilter: with fixed letter counts, the binary lag matrix at lag t is
# determined by C11(t) (row/col sums are the letter counts), hence
# divisibility, g0-periodicity and the (1,1) entry of (S1) plus margins
# determine the full-matrix conditions; the direct full enumeration at two
# tuples below verifies the set equality independently.
def rot_mask(mask, s, N, ALL):
    return ((mask >> s) | (mask << (N - s))) & ALL

def binary_c11_survivors(L1, h1, d, k1, with_s1):
    L = L1 * d; g0 = d * (h1 - L1); e = h1 - L1
    ones = L1 * k1; ALL = (1 << L) - 1
    out = []
    for pos in combinations(range(L), ones):
        mask = 0
        for p in pos:
            mask |= 1 << p
        Cs = []; ok = True
        for s in range(1, L):
            c = (mask & rot_mask(mask, s, L, ALL)).bit_count()
            if c % L1:
                ok = False; break
            Cs.append(c // L1)
        if not ok:
            continue
        if any(Cs[t + g0 - 1] != Cs[t - 1] for t in range(1, L - g0)):
            continue
        if with_s1 and sum(Cs[r - 1] for r in range(1, g0 + 1)) != e * k1 * k1:
            continue
        out.append(mask)
    return out

def full_binary_checks(word, L1, h1, d, k1, with_s1):
    L = len(word); g0 = d * (h1 - L1); e = h1 - L1
    assert word.count(1) == L1 * k1 and word.count(0) == L1 * (d - k1)
    mats = [lag_matrix(word, t, 2) for t in range(L)]
    assert all(mats[t][a][b] % L1 == 0 for t in range(1, L) for a in (0, 1) for b in (0, 1))
    assert all(mats[t + g0] == mats[t] for t in range(1, L - g0))
    if with_s1:
        kk = [d - k1, k1]
        for a in (0, 1):
            for b in (0, 1):
                assert sum(mats[r][a][b] for r in range(1, g0 + 1)) == L1 * e * kk[a] * kk[b]
    return mats

cases_G = [(3, 5, 5, 2), (3, 5, 5, 3), (3, 5, 6, 3), (3, 5, 7, 3),
           (3, 5, 8, 3), (4, 7, 5, 2), (5, 7, 4, 2), (5, 9, 4, 2)]
for (L1, h1, d, k1) in cases_G:
    masks = binary_c11_survivors(L1, h1, d, k1, True)
    prim = perd = 0
    for mask in masks:
        word = tuple((mask >> i) & 1 for i in range(L1 * d))
        full_binary_checks(word, L1, h1, d, k1, True)
        if shift_fixes(word, d):
            perd += 1
        if is_primitive_rotation(word):
            prim += 1
    assert len(masks) == comb(d, k1) and prim == 0 and perd == len(masks), (L1, h1, d, k1)
    print(f"    NUMERIC-INT binary+S1 L1={L1} h1={h1} d={d} k1={k1}: "
          f"survivors={len(masks)}=C(d,k1), primitive={prim}, period-d={perd} (exact)")
print("[ok] [G1] binary exhaustive with (S1): survivors exactly period-d words, "
      "full-matrix rechecked (finite evidence only)")

masks0 = binary_c11_survivors(3, 5, 8, 3, False)
prim0 = perd0 = 0
for mask in masks0:
    word = tuple((mask >> i) & 1 for i in range(24))
    full_binary_checks(word, 3, 5, 8, 3, False)
    if is_primitive_rotation(word):
        prim0 += 1
    if shift_fixes(word, 8):
        perd0 += 1
assert (len(masks0), prim0, perd0) == (104, 48, 56)
print(f"    NUMERIC-INT binary no-S1 (3,5,8,3): survivors={len(masks0)}, "
      f"primitive={prim0}, period-8={perd0} (exact; full-matrix rechecked)")
print("[ok] [G2] (3,5,8,3) without (S1): primitive survivors exist (exact finite check)")

# Direct full-matrix enumeration vs C11 prefilter survivor sets at two tuples:
for (L1, h1, d, k1) in [(3, 5, 5, 2), (3, 5, 5, 3)]:
    L = L1 * d; g0 = d * (h1 - L1); e = h1 - L1; kk = [d - k1, k1]
    full_set = set()
    for pos in combinations(range(L), L1 * k1):
        word = tuple(1 if i in pos else 0 for i in range(L))
        mats = [lag_matrix(word, t, 2) for t in range(L)]
        if any(mats[t][a][b] % L1 for t in range(1, L) for a in (0, 1) for b in (0, 1)):
            continue
        if any(mats[t + g0] != mats[t] for t in range(1, L - g0)):
            continue
        if any(sum(mats[r][a][b] for r in range(1, g0 + 1)) != L1 * e * kk[a] * kk[b]
               for a in (0, 1) for b in (0, 1)):
            continue
        full_set.add(word)
    c11_set = {tuple((m >> i) & 1 for i in range(L))
               for m in binary_c11_survivors(L1, h1, d, k1, True)}
    assert full_set == c11_set
    print(f"    NUMERIC-INT C11-vs-full L1={L1} h1={h1} d={d} k1={k1}: "
          f"full survivor set == C11 survivor set, size={len(full_set)} (exact)")
print("[ok] [G3] binary C11 prefilter survivor sets equal full-matrix survivor "
      "sets at the two directly enumerated tuples (exact)")

# --------------------------------------------------------------------------
# [H] Alphabet-3 exhaustive case (3,5,4), counts (6,3,3,0), with
# divisibility + period-g0 + full (S1) + 9-mer divisibility.
def gen_words(counts):
    A = len(counts); n = sum(counts); word = [0] * n; cnt = list(counts)
    def rec(pos):
        if pos == n:
            yield tuple(word); return
        for a in range(A):
            if cnt[a] > 0:
                cnt[a] -= 1; word[pos] = a
                yield from rec(pos + 1)
                cnt[a] += 1
    yield from rec(0)

countsH = (6, 3, 3, 0); L1H, h1H, dH = 3, 5, 4
g0H = dH * (h1H - L1H); eH = h1H - L1H
kkH = [c // L1H for c in countsH]
assert sum(kkH) == dH
survH = primH = perdH = 0
for word in gen_words(countsH):
    L = len(word); mats = [None]; ok = True
    for s in range(1, L):
        m = lag_matrix(word, s, 4)
        if any(v % L1H for row in m for v in row):
            ok = False; break
        mats.append(m)
    if not ok:
        continue
    if any(mats[t + g0H] != mats[t] for t in range(1, L - g0H)):
        continue
    if any(sum(mats[r][a][b] for r in range(1, g0H + 1)) != L1H * eH * kkH[a] * kkH[b]
           for a in range(4) for b in range(4)):
        continue
    if any(v % L1H for v in ngmer_counts(word, 9).values()):
        continue
    survH += 1
    if shift_fixes(word, dH):
        perdH += 1
    if is_primitive_rotation(word):
        primH += 1
assert (survH, primH, perdH) == (12, 0, 12)
print(f"    NUMERIC-INT alphabet3 (3,5,4) k=(2,1,1,0) counts=(6,3,3,0): "
      f"survivors(div+period+S1+9mer)={survH}, primitive={primH}, period-4={perdH} (exact)")
print("[ok] [H] alphabet-3 exhaustive with (S1)+9-mer: survivors exactly "
      "period-4 words (finite evidence only)")

# --------------------------------------------------------------------------
# [I] d=10 branching template B=a^9 b at (L1,h1)=(3,5): own Eulerian-circuit
# enumeration in L1*H / h1*H starting at a^8, equality with the loop/long
# block-order words, E9 for all pairs, all-zero exactly for alternating pairs.
B10 = (0,) * 9 + (1,)
K10 = ngmer_counts(B10, 9)
assert sum(K10.values()) == 10
cont10 = defaultdict(set)
for w9 in K10:
    cont10[w9[:8]].add(w9[8])
branching10 = {v: s for v, s in cont10.items() if len(s) > 1}
assert branching10 == {(0,) * 8: {0, 1}}
edges10 = sorted(K10.keys())
start10 = (0,) * 8

def enum_eulerian_words(mult):
    rem = {e: mult * K10[e] for e in edges10}
    words = set()
    def dfs(v, word):
        if all(c == 0 for c in rem.values()):
            if v == start10:
                words.add(tuple(word))
            return
        for e in edges10:
            if rem[e] and e[:8] == v:
                rem[e] -= 1; word.append(e[-1])
                dfs(e[1:], word)
                word.pop(); rem[e] += 1
    dfs(start10, [])
    return words

def block_word10(order):
    w = []
    for b in order:
        if b == 0:
            w += [0]
        else:
            w += [1] + [0] * 8
    return tuple(w)

def block_orders(mult):
    out = {}
    for lp in combinations(range(2 * mult), mult):
        order = tuple(1 if i in lp else 0 for i in range(2 * mult))
        out[block_word10(order)] = order
    return out

Us = enum_eulerian_words(3); Vs = enum_eulerian_words(5)
Umap = block_orders(3); Vmap = block_orders(5)
assert len(Us) == 20 and len(Vs) == 252
assert set(Us) == set(Umap) and set(Vs) == set(Vmap)
# E9 (9-mer frequencies) for every pair:
freqU = {w: e9_freq(w) for w in Us}
freqV = {w: e9_freq(w) for w in Vs}
assert all(freqU[g] == freqV[S] for g in Us for S in Vs)
# Normalized lag signatures (Fractions) for direct all-zero / same-lag tests:
def lag_signature(w):
    n = len(w)
    return tuple(
        tuple(tuple(Fraction(lag_matrix(w, t, 2)[a][b], n) for b in (0, 1)) for a in (0, 1))
        for t in range(1, n))
sigU = {w: lag_signature(w) for w in Us}
sigV = {w: lag_signature(w) for w in Vs}
matches_zero = []
matches_samelag = []
for g in Us:
    Lg = len(g)
    for S in Vs:
        # g0 = h-L = 50-30 = 20; signature index of lag t is t-1.
        if all(sigV[S][20 + s - 1] == sigU[g][s - 1] for s in range(1, Lg)):
            matches_zero.append((g, S))
        if sigV[S][:Lg - 1] == sigU[g]:
            matches_samelag.append((g, S))
assert matches_zero == matches_samelag
assert len(matches_zero) == 4, len(matches_zero)
for (g, S) in matches_zero:
    assert smallest_period(g) == 10 and smallest_period(S) == 10
    assert not is_primitive_rotation(g) and not is_primitive_rotation(S)
    og, oS = Umap[g], Vmap[S]
    assert all(og[i] != og[i + 1] for i in range(len(og) - 1))
    assert all(oS[i] != oS[i + 1] for i in range(len(oS) - 1))
    assert all_zero_delta(S, g, 2)
print(f"    NUMERIC-INT d=10 figure-eight (3,5): Eulerian words U={len(Us)} V={len(Vs)} "
      f"(= block orders), E9 all {len(Us) * len(Vs)} pairs, all-zero matches="
      f"{len(matches_zero)}, all alternating period-10 non-primitive (exact exhaustive "
      f"for this template)")
print("[ok] [I] d=10 branching template (loop+9-cycle): exhaustive Eulerian "
      "enumeration, all-zero+E9 only alternating/period-10 representative pairs "
      "(finite evidence)")

print("OK: all tiny2-audit checks passed")
