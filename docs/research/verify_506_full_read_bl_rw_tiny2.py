#!/usr/bin/env python3
"""Exact verifier for the e>1 all-zero-gap note (issue #506, milestone 2).

Standard library and fractions.Fraction only; no randomness, no floats in
any decision.  Checks finite instances and exact integer identities used
in full-read-bl-rw-tiny2-506.md.  The all-parameter statements proved here
in the note are: (i) if d<=9 and (S,g) is in E9 then g (and S) have
period V0<=d, via the Eulerian circuit of the common 9-mer template and
absence of branching for d<=9; (ii) a single-P block-template pair with all-zero Delta and
e>=2 forces P=Q, via D_A(0)=-sum_o d_o d_o^T (main case L1>=3, extended
to L1=2 by the r=0 edge patch).  The exhaustive searches
below are finite evidence for the listed small parameters only and are
not used as proofs of all-parameter statements.
Audit repairs (audited at 5c6a704b, applied here): [G] the L1=1
out-of-scope pair g=(0,1), S=(0,1,0,1); [H] window-8 graph connectivity
for d<=9 with the disconnected d=10 example, and the Eulerian B-word
correspondence including d<9 wrapping; [I] the BT r=0 patch identities
(including L1=2) and an equal-count sample search; [J] Lemma TS
two-case parameter identities (with the (3,1,5) beta=0 trap) and the
binary C11 determination formula.  Every pre-existing check [A]-[F] is
kept unchanged.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, gcd
from itertools import combinations, product

# --------------------------------------------------------------------------
# Helpers (alphabet encoded 0..A-1, words as tuples).
def lag_matrix(w, s, A=4):
    n = len(w)
    m = [[0] * A for _ in range(A)]
    for i in range(n):
        m[w[i]][w[(i + s) % n]] += 1
    return m

def period_of(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and all(w[i] == w[i % p] for i in range(n)):
            return p
    return None

def is_primitive(w):
    """Cyclic primitivity: no nontrivial rotation fixes w."""
    n = len(w)
    for s in range(1, n):
        if all(w[i] == w[(i + s) % n] for i in range(n)):
            return False
    return True

def ngmer_counts(w, m):
    n = len(w)
    from collections import Counter
    return Counter(tuple(w[(i + j) % n] for j in range(m)) for i in range(n))

def delta_all_zero(S, g):
    h, L = len(S), len(g)
    g0 = h - L
    for s in range(1, L):
        ms = lag_matrix(S, g0 + s, A=4)
        mg = lag_matrix(g, s, A=4)
        for a in range(4):
            for b in range(4):
                if L * ms[a][b] != h * mg[a][b]:
                    return False
    return True

# --------------------------------------------------------------------------
# [A] Sporadic binary word at (L1,h1,d)=(3,5,8): divisibility by L1 at all
# lags plus autocorrelation period g0=16 hold, the word is primitive and
# not period-8, but the total-sum equation S1 (and the partial sum) fail.
# Hence divisibility+period alone do not force period d; S1/E9 is essential.
# Letters: 0=A, 1=C in the examples below (a binary subalphabet of DNA).
w_str = "100110011101010001000000"
w = tuple(int(ch) for ch in w_str)
L1, h1, d = 3, 5, 8
L = len(w)
e = h1 - L1
g0 = d * e
k_ones = sum(w) // L1          # k_1 = 3
k_zero = (L - sum(w)) // L1    # k_0 = 5
assert L == 24 and sum(w) == 9 and k_ones == 3 and k_zero == 5
assert all(sum(w[i] == a for i in range(L)) == L1 * (k_zero if a == 0 else k_ones)
           for a in (0, 1))
mats = [lag_matrix(w, t, A=2) for t in range(L)]
# divisibility by L1 at every lag, every entry:
assert all(mats[t][a][b] % L1 == 0 for t in range(1, L) for a in (0, 1) for b in (0, 1))
# autocorrelation period g0 for 1<=t<=L-g0-1:
assert all(mats[t + g0] == mats[t] for t in range(1, L - g0))
assert is_primitive(w) is True
assert period_of(w) is None
assert any(w[i] != w[(i + d) % L] for i in range(L))  # not period d
# K_r = C_g(r)/L1; S1 would require sum_{r=1}^{g0} K_r = e*k*k^T.
S1_00 = sum(mats[r][0][0] // L1 for r in range(1, g0 + 1))
S1_11 = sum(mats[r][1][1] // L1 for r in range(1, g0 + 1))
assert S1_00 == 48 and e * k_zero * k_zero == 50 and S1_00 != e * k_zero * k_zero
assert S1_11 == 16 and e * k_ones * k_ones == 18 and S1_11 != e * k_ones * k_ones
# Partial sum (beta=1 here, since L1=1*e+1): sum_{r=1}^{d-1} K_r(0,0) should
# be beta*k0^2-k0 = 20 for an all-zero pair; it is 22.
part_00 = sum(mats[r][0][0] // L1 for r in range(1, d))
assert part_00 == 22
# 9-mer counts: 24 distinct windows, each once; not divisible by L1.
c9 = ngmer_counts(w, 9)
assert len(c9) == 24 and sorted(set(c9.values())) == [1]
print(f"    NUMERIC-INT sporadic (3,5,8) k=(5,3): divisibility+period-g0 hold, "
      f"primitive, not period-8; S1 sums (0,0)={S1_00}!=50, (1,1)={S1_11}!=18; "
      f"partial(0,0)={part_00}!=20; 9mers 24 distinct count1 (exact)")
print("[ok] [A] sporadic word: divisibility+period-g0 do not force period d; "
      "S1 and 9-mer divisibility fail (exact finite instance)")

# --------------------------------------------------------------------------
# [B] Period-d instances with d<=9: E9 holds, K_d=diag(k), all-zero Delta,
# and both words are non-primitive (period d).  Finite illustrations of
# Theorem D9 in the note (proof there is for all parameters with d<=9).
for (B, L1, h1) in [((0, 1, 2, 3), 3, 5), ((0, 1, 1, 2, 3), 3, 5),
                    ((0, 0, 1, 2), 4, 7), ((0, 0, 1, 2, 3, 1, 2, 3), 3, 4),
                    ((0, 1, 2, 3, 0, 1, 2, 3, 1), 3, 5)]:
    dd = len(B)
    assert dd <= 9 and gcd(L1, h1) == 1 and h1 > L1
    g = B * L1
    S = B * h1
    L, h = len(g), len(S)
    assert gcd(L, h) == dd
    # E9: order-1 and order-9 frequencies equal (exact Fractions).
    for a in range(4):
        assert Fraction(g.count(a), L) == Fraction(S.count(a), h)
    cg, cS = ngmer_counts(g, 9), ngmer_counts(S, 9)
    keys = set(cg) | set(cS)
    assert all(Fraction(cg.get(x, 0), L) == Fraction(cS.get(x, 0), h) for x in keys)
    # K_d = diag(k), k_a = count of a in B:
    kd = [[Fraction(v, L1) for v in row] for row in lag_matrix(g, dd, A=4)]
    for a in range(4):
        for b in range(4):
            expect = Fraction(B.count(a)) if a == b else Fraction(0)
            assert kd[a][b] == expect, (B, a, b, kd[a][b], expect)
    assert delta_all_zero(S, g)
    assert period_of(g) == dd and period_of(S) == dd
    print(f"    NUMERIC-INT period-d B={B} L1={L1} h1={h1} d={dd}: E9 holds, "
          f"K_d=diag(k), Delta=0 all s, period d (exact)")
print("[ok] [B] period-d instances (d<=9): E9, K_d=diag(k), all-zero Delta, "
      "non-primitive (exact finite instances; proof in note)")

# --------------------------------------------------------------------------
# [C] Binary exhaustive filter with S1 added: lag counts divisible by L1,
# autocorrelation period g0, and sum_{r=1}^{g0} K_r(1,1) = e*k1^2.
# (For binary words the (1,1) S1 entry plus the row sums k at every lag
# imply the full matrix S1; survivors are rechecked in full below.)
def rot(mask, s, N, ALL):
    return ((mask >> s) | (mask << (N - s))) & ALL

def binary_filter_s1(L1, h1, d, k1):
    L = L1 * d; h = h1 * d; g0 = h - L; e = h1 - L1
    ones = L1 * k1; ALL = (1 << L) - 1
    survivors = primitive_survivors = perd_survivors = 0
    for pos in combinations(range(L), ones):
        mask = 0
        for p in pos:
            mask |= 1 << p
        Cs = []
        ok = True
        for s in range(1, L):
            c = (mask & rot(mask, s, L, ALL)).bit_count()  # C11(s)
            if c % L1:
                ok = False; break
            Cs.append(c // L1)
        if not ok:
            continue
        if any(Cs[t + g0 - 1] != Cs[t - 1] for t in range(1, L - g0)):
            continue
        # S1 (1,1)-entry: sum_{r=1}^{g0} K_r(1,1) = e*k1^2.
        if sum(Cs[r - 1] for r in range(1, g0 + 1)) != e * k1 * k1:
            continue
        survivors += 1
        word = tuple((mask >> i) & 1 for i in range(L))
        if all(word[i] == word[(i + d) % L] for i in range(L)):
            perd_survivors += 1
        if period_of(word) is None:
            primitive_survivors += 1
        else:
            # full S1 recheck for survivors (matrix form, exact integers):
            mats_w = [lag_matrix(word, t, A=2) for t in range(L)]
            kk = [d - k1, k1]
            for a in (0, 1):
                for b in (0, 1):
                    assert sum(mats_w[r][a][b] for r in range(1, g0 + 1)) == L1 * e * kk[a] * kk[b]
    return survivors, primitive_survivors, perd_survivors

cases_C = [(3, 5, 5, 2), (3, 5, 5, 3), (3, 5, 6, 3), (3, 5, 7, 3),
           (3, 5, 8, 3), (4, 7, 5, 2), (5, 7, 4, 2), (5, 9, 4, 2)]
for (L1c, h1c, dc, k1c) in cases_C:
    surv, prim, perd = binary_filter_s1(L1c, h1c, dc, k1c)
    expected = comb(dc, k1c)
    assert surv == expected and prim == 0 and perd == surv, (L1c, h1c, dc, k1c, surv, prim, perd)
    print(f"    NUMERIC-INT binary+S1 L1={L1c} h1={h1c} d={dc} k1={k1c}: "
          f"survivors={surv}=C(d,k1), primitive={prim}, period-d={perd} (exact)")
print("[ok] [C] binary exhaustive with S1 (listed parameters): survivors are "
      "exactly the period-d words, none primitive (finite evidence only)")

# [C2] At (3,5,8,3) WITHOUT S1 there are primitive survivors (the sporadic
# word in [A] is one of them): S1 is exactly what excludes them there.
def binary_filter_plain(L1, h1, d, k1):
    L = L1 * d; h = h1 * d; g0 = h - L
    ones = L1 * k1; ALL = (1 << L) - 1
    survivors = primitive_survivors = perd_survivors = 0
    for pos in combinations(range(L), ones):
        mask = 0
        for p in pos:
            mask |= 1 << p
        Cs = []; ok = True
        for s in range(1, L):
            c = (mask & rot(mask, s, L, ALL)).bit_count()
            if c % L1:
                ok = False; break
            Cs.append(c // L1)
        if not ok:
            continue
        if any(Cs[t + g0 - 1] != Cs[t - 1] for t in range(1, L - g0)):
            continue
        survivors += 1
        word = tuple((mask >> i) & 1 for i in range(L))
        if all(word[i] == word[(i + d) % L] for i in range(L)):
            perd_survivors += 1
        if period_of(word) is None:
            primitive_survivors += 1
    return survivors, primitive_survivors, perd_survivors

surv0, prim0, perd0 = binary_filter_plain(3, 5, 8, 3)
assert (surv0, prim0, perd0) == (104, 48, 56), (surv0, prim0, perd0)
print(f"    NUMERIC-INT binary no-S1 (3,5,8,3): survivors={surv0}, primitive={prim0}, "
      f"period-8={perd0} (exact; S1 in [C] removes the 48 primitive ones)")
print("[ok] [C2] (3,5,8,3) without S1: primitive divisibility+period survivors "
      "exist (exact finite check; S1 essential there)")

# --------------------------------------------------------------------------
# [D] One alphabet-3 exhaustive case with S1 added (listed case only).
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

def alphabet_filter_s1(counts, L1, h1, d):
    g0 = d * (h1 - L1); e = h1 - L1
    # k_a = counts[a]/L1 must be integers summing to d:
    kk = [c // L1 for c in counts]
    assert all(counts[a] == L1 * kk[a] for a in range(len(counts))) and sum(kk) == d
    survivors = primitive = perd = 0
    for word in gen_words(counts):
        L = len(word); ok = True; mats = [None]
        for s in range(1, L):
            m = lag_matrix(word, s, A=len(counts))
            if any(v % L1 for row in m for v in row):
                ok = False; break
            mats.append(m)
        if not ok:
            continue
        if any(mats[t + g0] != mats[t] for t in range(1, L - g0)):
            continue
        # full S1: sum_{r=1}^{g0} C(r) = L1*e*k*k^T
        if any(sum(mats[r][a][b] for r in range(1, g0 + 1)) != L1 * e * kk[a] * kk[b]
               for a in range(len(counts)) for b in range(len(counts))):
            continue
        # 9-mer divisibility by L1 (necessary for E9):
        if any(v % L1 for v in ngmer_counts(word, 9).values()):
            continue
        survivors += 1
        if all(word[i] == word[(i + d) % L] for i in range(L)):
            perd += 1
        if period_of(word) is None:
            primitive += 1
    return survivors, primitive, perd

surv, prim, perd = alphabet_filter_s1((6, 3, 3, 0), 3, 5, 4)
assert (surv, prim, perd) == (12, 0, 12), (surv, prim, perd)
print("    NUMERIC-INT alphabet3 (3,5,4) k=(2,1,1,0) counts=(6,3,3,0): "
      "survivors(div+period+S1+9mer)={surv}, primitive={prim}, period-4={perd} (exact)".format(surv=surv, prim=prim, perd=perd))
print("[ok] [D] alphabet-3 exhaustive with S1+9mer (listed case): survivors "
      "exactly period-4 words, none primitive (finite evidence only)")

# --------------------------------------------------------------------------
# [E] Block-template algebra: D_A(0) = -sum_o d_o d_o^T identity on a sample,
# and the generalised Sp formulas (any block counts L1,h1 with e=h1-L1>=1)
# agree with brute-force lag counts for a small explicit pair.
def AB_matrices(Q, P, r):
    """A_{QP}(r), B_{QP}(r) etc. are computed by caller via pair_AB."""
    raise NotImplementedError

def pair_AB(X, Y, r, Ac=4):
    M = len(X)
    A = [[0] * Ac for _ in range(Ac)]
    B = [[0] * Ac for _ in range(Ac)]
    for o in range(M):
        if o < M - r:
            A[X[o]][Y[o + r]] += 1
        if r > 0 and o >= M - r:
            B[X[o]][Y[o + r - M]] += 1
    return A, B

def mat_sub(X, Y):
    return [[X[i][j] - Y[i][j] for j in range(len(X[0]))] for i in range(len(X))]

def mat_add(*ms):
    A = len(ms[0]); B = len(ms[0][0])
    return [[sum(m[i][j] for m in ms) for j in range(B)] for i in range(A)]

Q = (0, 1, 2, 3, 1, 2)
P = (0, 2, 2, 3, 1, 1)   # swap of positions 1 and 5 of Q; same letter counts
assert all(Q.count(a) == P.count(a) for a in range(4))
M = len(Q)
# D_A(r) = A_QP+A_PQ-A_PP-A_QQ; at r=0 it equals -sum_o d_o d_o^T:
Aqp0, _ = pair_AB(Q, P, 0); Apq0, _ = pair_AB(P, Q, 0)
App0, _ = pair_AB(P, P, 0); Aqq0, _ = pair_AB(Q, Q, 0)
DA0 = mat_sub(mat_add(Aqp0, Apq0), mat_add(App0, Aqq0))
neg_dd = [[0] * 4 for _ in range(4)]
for o in range(M):
    dv = [Fraction(0)] * 4
    dv[P[o]] += 1; dv[Q[o]] -= 1
    for a in range(4):
        for b in range(4):
            neg_dd[a][b] -= dv[a] * dv[b]
assert [[Fraction(v) for v in row] for row in DA0] == neg_dd
tr_neg = sum(Fraction(neg_dd[a][a]) for a in range(4))
ndiff = sum(1 for o in range(M) if P[o] != Q[o])
assert tr_neg == -2 * ndiff
print(f"    NUMERIC-INT block sample M={M}: D_A(0)=-sum d_o d_o^T, "
      f"trace={tr_neg}=-2*{ndiff} (exact; identity proved in note)")

# Generalised Sp formulas vs brute force for g=Q^{L1-1}P, S=Q^{h1-1}P.
L1b, h1b = 3, 5
eb = h1b - L1b
g_blk = Q * (L1b - 1) + P
S_blk = Q * (h1b - 1) + P
assert len(g_blk) == L1b * M and len(S_blk) == h1b * M
def sp_defect(Nblocks, J, r):
    """Cnt_N(J*M+r) - N*F(r), F=A_QQ+B_QQ, via rw block counts (general N,J)."""
    Aqq, Bqq = pair_AB(Q, Q, r); App, Bpp = pair_AB(P, P, r)
    Aqp, Bqp = pair_AB(Q, P, r); Apq, Bp9 = pair_AB(P, Q, r)
    a_star = mat_add(mat_sub(Aqp, Aqq), mat_sub(Apq, Aqq))
    b_star = mat_add(mat_sub(Bqp, Bqq), mat_sub(Bp9, Bqq))
    a0 = mat_sub(App, Aqq); b0 = mat_sub(Bpp, Bqq)
    if J == 0:
        return mat_add(a0, b_star)
    if J == Nblocks - 1:
        return mat_add(a_star, b0)
    return mat_add(a_star, b_star)

for (word, Nb) in [(g_blk, L1b), (S_blk, h1b)]:
    F_cache = {}
    for s in range(1, len(word)):
        J, r = divmod(s, M)
        if r not in F_cache:
            Aq, Bq = pair_AB(Q, Q, r)
            F_cache[r] = mat_add(Aq, Bq)
        expect = mat_add([[Nb * v for v in row] for row in F_cache[r]], sp_defect(Nb, J, r))
        assert expect == lag_matrix(word, s, A=4), (Nb, s)
print("[ok] [E] block-template Sp formulas (general L1,h1) match brute-force "
      "lag counts at every lag for the sample (exact; formulas proved in note)")

# --------------------------------------------------------------------------
# [F] One branching template at d=10 (four-figure-eight in the 9-mer graph:
# a self-loop at v=a^8 plus a 9-cycle returning to v; template word
# B=a^9 b has these edges).  Every Eulerian trail in L1*H (resp. h1*H) is a
# concatenation of loop blocks "a" and long blocks "ba^8", L1 (resp. h1) of
# each, in some order.  At (L1,h1)=(3,5) we enumerate all block orders:
# E9 holds for every pair (windows of length 9 contain at most one b, since
# b's are at distance >=9), and all-zero same-lag equality holds exactly
# for the alternating orders (period-10 words, non-primitive).
def block_word(order):
    w = []
    for b in order:
        if b == 0:
            w += [0]          # loop block "a"
        else:
            w += [1] + [0] * 8  # long block "b a^8"
    return tuple(w)

def same_lag_binary(g, S):
    L, h = len(g), len(S)
    for t in range(1, L):
        cg = lag_matrix(g, t, A=2); cs = lag_matrix(S, t, A=2)
        for a in (0, 1):
            for b in (0, 1):
                if L * cs[a][b] != h * cg[a][b]:
                    return False
    return True

L1f, h1f = 3, 5
Us_f = [block_word([1 if i in lp else 0 for i in range(2 * L1f)])
        for lp in combinations(range(2 * L1f), L1f)]
Vs_f = [block_word([1 if i in lp else 0 for i in range(2 * h1f)])
        for lp in combinations(range(2 * h1f), h1f)]
assert len(Us_f) == 20 and len(Vs_f) == 252
assert all(len(x) == 10 * L1f for x in Us_f) and all(len(x) == 10 * h1f for x in Vs_f)
# E9 for every pair (compare precomputed 9-mer frequency dicts):
freqU = []
for x in Us_f:
    c = ngmer_counts(x, 9)
    freqU.append({k: Fraction(v, len(x)) for k, v in c.items()})
freqV = []
for x in Vs_f:
    c = ngmer_counts(x, 9)
    freqV.append({k: Fraction(v, len(x)) for k, v in c.items()})
assert all(fu == fv for fu in freqU for fv in freqV)
matches_f = [(g, S) for g in Us_f for S in Vs_f if same_lag_binary(g, S)]
assert len(matches_f) == 4, len(matches_f)
assert all(period_of(g) == 10 and period_of(S) == 10 for g, S in matches_f)
assert all(not is_primitive(g) and not is_primitive(S) for g, S in matches_f)
print(f"    NUMERIC-INT d=10 figure-eight (3,5): block orders U=20 V=252, "
      f"E9 all pairs, all-zero matches={len(matches_f)}, all period-10 "
      f"non-primitive (exact exhaustive for this template)")
print("[ok] [F] d=10 branching template (loop+9-cycle): exhaustive block "
      "orders, all-zero+E9 only alternating/period-10 (finite evidence)")

# --------------------------------------------------------------------------
# [G] Audit repair (scope for Theorem D9): the L1=1 edge pair
# g=(0,1), S=(0,1,0,1) (L=2, h=4, d=2) is order-1 equal, E9-equal and
# all-zero, with g primitive and V0=2=L.  It is outside L<h<2L
# (h=2L), so it confirms L1>=2 is essential in Theorem D9; it is not a
# counterexample in scope.
g_edge = (0, 1)
S_edge = (0, 1, 0, 1)
assert len(g_edge) == 2 and len(S_edge) == 4 and gcd(len(g_edge), len(S_edge)) == 2
assert not (len(g_edge) < len(S_edge) < 2 * len(g_edge))
for a in range(4):
    assert Fraction(g_edge.count(a), len(g_edge)) == Fraction(S_edge.count(a), len(S_edge))
cg_e, cS_e = ngmer_counts(g_edge, 9), ngmer_counts(S_edge, 9)
assert all(Fraction(cg_e.get(x, 0), len(g_edge)) == Fraction(cS_e.get(x, 0), len(S_edge))
           for x in set(cg_e) | set(cS_e))
assert delta_all_zero(S_edge, g_edge)
assert is_primitive(g_edge) is True
assert len(ngmer_counts(g_edge, 8)) == 2  # V0 = 2 = L
print("    NUMERIC-INT edge L1=1: L=2 h=4 d=2 g=(0, 1) primitive, S=(0, 1, 0, 1), "
      "order-1 equal, E9 equal, Delta all-zero, V0=2=L; h=2L outside L<h<2L (exact)")
print("[ok] [G] L1=1 edge pair: unqualified 'E9 => non-primitive' is false "
      "outside L<h<2L; Theorem D9 needs L1>=2 (exact finite instance)")

# --------------------------------------------------------------------------
# [H] Audit repairs R-D9a/R-D9b (finite instances): (1) window-8 graph
# connectivity on Z_d for all d<=9, every s!=0, every i (edges x~x+s for
# x in W={i,...,i+7} connect i+8 to i+8+s), with the disconnected d=10
# example s=1, i=0; (2) Eulerian B-word correspondence including d<9
# wrapping, on all binary templates d<=9 and ternary templates d<=5
# (balance, weak connectivity, no distinct-continuation branching,
# own Hierholzer circuit windows equal circuit vertices/edges).
def window_reachable(d, s, i):
    W = {(i + t) % d for t in range(8)}
    adj = {x: set() for x in range(d)}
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

for d_w in range(1, 10):
    for s_w in range(1, d_w):
        for i_w in range(d_w):
            assert (i_w + s_w + 8) % d_w in window_reachable(d_w, s_w, i_w), (d_w, s_w, i_w)
seen10 = window_reachable(10, 1, 0)
assert sorted(seen10) == list(range(9)) and 9 not in seen10
print("    NUMERIC-INT window-graph: connected for all d<=9, all s!=0, all i; "
      "d=10 disconnected example s=1 i=0 reachable=[0, 1, 2, 3, 4, 5, 6, 7, 8] "
      "target=9 not reachable (exact)")
print("[ok] [H1] window-8 connectivity on Z_d for d<=9; d=10 disconnected "
      "example (exact finite check of the bounded-d argument)")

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

def cyclic_windows(w, m):
    n = len(w)
    return [tuple(w[(i + j) % n] for j in range(m)) for i in range(n)]

def check_template(B):
    d_t = len(B)
    K = ngmer_counts(B, 9)
    assert sum(K.values()) == d_t
    out_deg = Counter(); in_deg = Counter(); cont = defaultdict(set)
    und = defaultdict(set); support = set()
    for w, c in K.items():
        u, v = w[:8], w[1:]
        out_deg[u] += c; in_deg[v] += c
        cont[u].add(w[8])
        und[u].add(v); und[v].add(u)
        support.add(u); support.add(v)
    assert all(out_deg[v] == in_deg[v] for v in support)
    root = next(iter(support))
    seen = {root}; stack = [root]
    while stack:
        x = stack.pop()
        for y in und[x]:
            if y not in seen:
                seen.add(y); stack.append(y)
    assert seen == support
    assert all(len(s_) <= 1 for s_ in cont.values()), (B, cont)
    cv, cw = hierholzer(K)
    assert len(cv) == d_t + 1 and cv[0] == cv[-1]
    Bp = tuple(v[0] for v in cv[:-1])
    assert cyclic_windows(Bp, 8) == cv[:-1]
    assert cyclic_windows(Bp, 9) == cw
    assert ngmer_counts(Bp, 9) == K
    return True

n_bin = 0
for d_t in range(1, 10):
    for B_t in product((0, 1), repeat=d_t):
        assert check_template(B_t)
        n_bin += 1
n_ter = 0
for d_t in range(1, 6):
    for B_t in product((0, 1, 2), repeat=d_t):
        assert check_template(B_t)
        n_ter += 1
assert (n_bin, n_ter) == (1022, 363), (n_bin, n_ter)
print(f"    NUMERIC-INT Eulerian templates: binary d<=9 tested={n_bin}, "
      f"ternary d<=5 tested={n_ter}; balance+connectivity+no-branching+"
      f"B'-window correspondence all hold, including d<9 wrapping (exact)")
print("[ok] [H2] Eulerian circuit / B-word correspondence for d<=9 "
      "templates incl. d<9 wrapping (own Hierholzer; finite instances)")

# --------------------------------------------------------------------------
# [I] Audit repair R-BT (finite part): r=0 patch identities for the
# L1=2 extension, and no all-zero equal-count sample pair with P!=Q
# (Theorem BT main case L1>=3 is proved in the note; the L1=2 patch is
# the two-sentence edge argument there, checked here on samples).
def bt_r0_defects(Q, P):
    Aqq, Bqq = pair_AB(Q, Q, 0); App, Bpp = pair_AB(P, P, 0)
    Aqp, Bqp = pair_AB(Q, P, 0); Apq, Bpq = pair_AB(P, Q, 0)
    a_star = mat_add(mat_sub(Aqp, Aqq), mat_sub(Apq, Aqq))
    b_star = mat_add(mat_sub(Bqp, Bqq), mat_sub(Bpq, Bqq))
    a0 = mat_sub(App, Aqq); b0 = mat_sub(Bpp, Bqq)
    Sp_edge0 = mat_add(a_star, b0); Sp_g00 = mat_add(a0, b_star)
    DA0 = mat_sub(mat_add(Aqp, Apq), mat_add(App, Aqq))
    return Sp_edge0, Sp_g00, DA0, a_star, a0, b0

bt_pairs = []
for M_t in (2, 3, 4):
    for ones_t in range(M_t + 1):
        Ws = []
        for pos_t in combinations(range(M_t), ones_t):
            w_t = [0] * M_t
            for p_t in pos_t:
                w_t[p_t] = 1
            Ws.append(tuple(w_t))
        for Q_t in Ws:
            for P_t in Ws:
                if Q_t != P_t:
                    bt_pairs.append((Q_t, P_t))
for Q_t in product((0, 1, 2), repeat=2):
    for P_t in product((0, 1, 2), repeat=2):
        if Q_t != P_t and all(Q_t.count(a) == P_t.count(a) for a in range(4)):
            bt_pairs.append((Q_t, P_t))
for (Q_t, P_t) in bt_pairs:
    Sp_edge0, Sp_g00, DA0, a_star0, a00, b00 = bt_r0_defects(Q_t, P_t)
    assert Sp_edge0 == a_star0  # b0(0)=0 since B=0 at r=0
    assert Sp_g00 == a00        # b_*(0)=0
    assert mat_sub(Sp_edge0, Sp_g00) == DA0
    exp_diag = [[0] * 4 for _ in range(4)]
    for a_t in range(4):
        exp_diag[a_t][a_t] = P_t.count(a_t) - Q_t.count(a_t)
    assert Sp_g00 == exp_diag
    assert all(exp_diag[a_t][a_t] == 0 for a_t in range(4))  # equal counts
    tr_da = sum(DA0[a_t][a_t] for a_t in range(4))
    ndiff_t = sum(1 for o_t in range(len(Q_t)) if P_t[o_t] != Q_t[o_t])
    assert tr_da == -2 * ndiff_t
bt_tests = 0; bt_found = []
for (Q_t, P_t) in bt_pairs:
    for (L1_t, e_t) in [(2, 2), (2, 3), (2, 5), (3, 2)]:
        h1_t = L1_t + e_t
        if gcd(L1_t, h1_t) != 1:
            continue
        bt_tests += 1
        g_t = Q_t * (L1_t - 1) + P_t
        S_t = Q_t * (h1_t - 1) + P_t
        if delta_all_zero(S_t, g_t):
            bt_found.append((Q_t, P_t, L1_t, e_t))
assert not bt_found, bt_found[:3]
print(f"    NUMERIC-INT BT r=0 patch: equal-count Q!=P pairs={len(bt_pairs)}, "
      f"all-zero search tests={bt_tests} at (L1,e) in [(2,3),(2,5),(3,2)] coprime, "
      f"all-zero found=0; Sp_edge(0)=a_*(0), Sp_g0(0)=diag(c(P)-c(Q))=0, "
      f"Sp_edge(0)-Sp_g0(0)=D_A(0) (exact)")
print("[ok] [I] single-P BT r=0 patch identities and no all-zero sample "
      "pair with P!=Q incl. L1=2 (finite evidence; proof in note)")

# --------------------------------------------------------------------------
# [J] Audit repairs R-T2-2/R-C11 (finite parts): Lemma TS two-case
# parameter identities on a sample range with the (3,1,5) beta=0 trap
# exhibited, and the binary C11 determination formula (full lag matrix
# from C11(t) and fixed letter counts via row/column sums) on all
# binary words of length 8.
for L1_j in range(2, 21):
    for e_j in range(1, L1_j):
        if gcd(L1_j, e_j) != 1:
            continue
        alpha_j, beta_j = divmod(L1_j, e_j)
        for d_j in (1, 3, 5):
            QL_j, RL_j = divmod(d_j * L1_j - 1, d_j * e_j)
            if beta_j >= 1:
                assert QL_j == alpha_j and RL_j == d_j * beta_j - 1, (L1_j, e_j, d_j)
            else:
                assert QL_j == alpha_j - 1 and RL_j == d_j * e_j - 1, (L1_j, e_j, d_j)
QL_trap, RL_trap = divmod(3 * 5 - 1, 5 * 1)
alpha_trap, beta_trap = divmod(3, 1)
assert (QL_trap, RL_trap, alpha_trap, beta_trap) == (2, 4, 3, 0)
assert QL_trap * 1 + beta_trap == 2 != 3 and QL_trap * 1 + 1 == 3
print("    NUMERIC-INT TS parameters: Q_L,R_L two-case identities hold on sample "
      "range; trap (L1,e,d)=(3,1,5): Q_L*e+beta=2!=3 (correct beta=0 form: "
      "Q_L*e+e=3) (exact)")
n_c11 = 0
for w_j in product((0, 1), repeat=8):
    c1_j = sum(w_j); c0_j = 8 - c1_j
    for s_j in range(8):
        m_j = lag_matrix(w_j, s_j, A=2)
        c11_j = m_j[1][1]
        assert m_j[1][0] == c1_j - c11_j and m_j[0][1] == c1_j - c11_j
        assert m_j[0][0] == c0_j - (c1_j - c11_j)
    n_c11 += 1
assert n_c11 == 256
print(f"    NUMERIC-INT C11 determination: all {n_c11} binary words length 8, "
      f"every lag: full matrix determined by C11 and letter counts via "
      f"row/column sums (exact)")
print("[ok] [J] TS two-case identities, (3,1,5) trap, and binary C11 "
      "determination formula (exact finite checks)")

print("OK: all tiny2 checks passed")
