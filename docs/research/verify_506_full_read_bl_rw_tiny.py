#!/usr/bin/env python3
"""Exact verifier for the R_W^tiny subcase (i) note (issue #506, milestone 2).

Standard library and fractions.Fraction only; no randomness, no floats in
any decision.  Checks finite instances and exact integer identities used
in full-read-bl-rw-tiny-506.md.  The all-parameter statements (same-lag
equivalence, autocorrelation period g0, total-sum equations, e=1
impossibility) are proofs in that note; the exhaustive searches below are
finite evidence for the listed small parameters only.
"""
from fractions import Fraction
from math import gcd
from itertools import combinations

# --------------------------------------------------------------------------
# [A] Parameter identities for the total-sum argument (finite sample range;
# the identities Q_S=Q_L+1, R_S=R_L and L1=Q_L*e+beta are proved in the note
# for all parameters, checked here for a sample range by exact integers).
for L1 in range(2, 41):
    for e in range(1, L1):
        h1 = L1 + e
        if gcd(L1, h1) != 1:
            continue
        for d in (2, 3, 4, 5, 7, 96):
            L, h, g0 = d * L1, d * h1, d * e
            QL, RL = divmod(L - 1, g0)
            QS, RS = divmod(h - 1, g0)
            assert QS == QL + 1 and RS == RL, (L1, e, d, QL, RL, QS, RS)
            alpha, beta = divmod(L1, e)
            # beta = L1 mod e; RL = d*beta-1 if beta>=1, else g0-1.
            if beta >= 1:
                assert (QL, RL) == (alpha, d * beta - 1), (L1, e, d)
                assert QL * e + beta == L1
            else:
                assert e == 1 and RL == g0 - 1  # beta=0 iff e=1 (gcd(L1,e)=1)
print("[ok] [A] total-sum parameter identities Q_S=Q_L+1, R_S=R_L, "
      "L1=Q_L*e+beta (sample range L1<=40; all-parameter proof in note)")

# e=1 deduction, as exact matrix algebra on a concrete k vector:
# S1 = e*k k^T and sum_{1}^{R} B_r = beta*k k^T - diag(k) with R=d-1, beta=0
# in the e=1 notation (R=g0-1) give B_{g0}=diag(k).  Checked on samples by
# exhibiting the subtraction with Fraction matrices (identities, not data).
def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]
def mat_scale(c, A):
    return [[c * x for x in row] for row in A]
for d, k in [(5, [2, 1, 1, 1]), (7, [4, 3, 0, 0]), (96, [53, 43, 0, 0])]:
    kk = [[Fraction(k[i] * k[j]) for j in range(4)] for i in range(4)]
    diagk = [[Fraction(k[i]) if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    # e=1: S1 = 1*kk (sum_{r=1}^{d} B_r), partial sum_{1}^{d-1} = kk-diagk.
    Bd = mat_add(mat_scale(1, kk), mat_scale(-1, mat_add(kk, mat_scale(-1, diagk))))
    assert Bd == diagk
print("[ok] [A2] e=1 subtraction: B_d = kk^T - (kk^T-diag(k)) = diag(k) "
      "(exact Fraction matrix identity on samples)")

# --------------------------------------------------------------------------
# Helpers for word lag counts (alphabet encoded 0..A-1, words as tuples).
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

def delta_all_zero(S, g):
    """True iff Delta_s=0 for all s=1..L-1 (rw definition, indices swapped
    in the entry labels only; renaming a,b gives R_S(g0+s)=R_g(s))."""
    h, L = len(S), len(g)
    g0 = h - L
    for s in range(1, L):
        ms = lag_matrix(S, g0 + s, A=4)
        mg = lag_matrix(g, s, A=4)
        for a in range(4):
            for b in range(4):
                # C_S/h == C_g/L  <=>  L*C_S == h*C_g
                if L * ms[a][b] != h * mg[a][b]:
                    return False
    return True

def same_lag_equal(S, g):
    h, L = len(S), len(g)
    for t in range(1, L):
        ms = lag_matrix(S, t, A=4)
        mg = lag_matrix(g, t, A=4)
        for a in range(4):
            for b in range(4):
                if L * ms[a][b] != h * mg[a][b]:
                    return False
    return True

# --------------------------------------------------------------------------
# [B] Periodic pairs: all-zero, same-lag and period-g0 hold, B_d diagonal,
# both words non-primitive.  Finite exact instances of Lemmas SL/PERIOD.
for (B, L1, h1) in [((0, 1, 2, 3), 3, 5), ((0, 0, 1, 2), 2, 3), ((0, 1, 1, 2, 3), 4, 7)]:
    d = len(B)
    g = B * L1
    S = B * h1
    L, h, g0 = len(g), len(S), len(S) - len(g)
    assert gcd(L, h) == d and g0 == d * (h1 - L1)
    assert delta_all_zero(S, g) and same_lag_equal(S, g)
    assert period_of(g) == d and period_of(S) == d
    # autocorrelation period g0 for t>=1 (representatives):
    for X in (g, S):
        n = len(X)
        mats = [lag_matrix(X, t) for t in range(n)]
        for t in range(1, n - g0):
            # compare normalised: mats are counts; equality of frequencies
            # for the same word is equality of counts / n, i.e. counts equal.
            assert mats[t + g0] == mats[t]
    # order-1 frequencies equal:
    for a in range(4):
        assert Fraction(S.count(a), h) == Fraction(g.count(a), L)
    print(f"    NUMERIC-INT periodic B={B} L1={L1} h1={h1}: L={L} h={h} "
          f"Delta=0 all s, same-lag equal, period-g0 holds, period d (exact)")
print("[ok] [B] periodic pairs satisfy all-zero/same-lag/period-g0 and are "
      "non-primitive (exact finite instances)")

# --------------------------------------------------------------------------
# [C] Binary exhaustive filter: g alone, lag counts divisible by L1 for all
# lags AND autocorrelation period g0 (necessary conditions derived in the
# note from a hypothetical all-zero pair).  Listed small parameters only.
def rot(mask, s, N, ALL):
    return ((mask >> s) | (mask << (N - s))) & ALL

def binary_filter(L1, h1, d, k1, use_period=True):
    L = L1 * d; h = h1 * d; g0 = h - L; ones = L1 * k1; ALL = (1 << L) - 1
    survivors = 0; primitive_survivors = 0; examples = []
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
        if use_period and any(Cs[t + g0 - 1] != Cs[t - 1] for t in range(1, L - g0)):
            continue
        survivors += 1
        w = tuple((mask >> i) & 1 for i in range(L))
        if period_of(w) is None:
            primitive_survivors += 1
            if len(examples) < 2:
                examples.append(w)
    return survivors, primitive_survivors, examples

cases_C = [(3, 5, 5, 2), (3, 5, 5, 3), (3, 5, 7, 3), (3, 5, 7, 4),
           (4, 7, 5, 2), (5, 7, 4, 2), (5, 8, 4, 2), (5, 9, 4, 2), (2, 3, 7, 3)]
for (L1, h1, d, k1) in cases_C:
    surv, prim, ex = binary_filter(L1, h1, d, k1, use_period=True)
    from math import comb
    expected = comb(d, k1)  # period-d binary words with k1 ones per block
    assert surv == expected and prim == 0, (L1, h1, d, k1, surv, prim, expected)
    print(f"    NUMERIC-INT binary L1={L1} h1={h1} d={d} k1={k1}: "
          f"survivors(period+divisibility)={surv}=C(d,k1), primitive={prim} (exact)")
print("[ok] [C] binary exhaustive (listed parameters): divisibility+period-g0 "
      "survivors are exactly the period-d words, none primitive (finite evidence)")

# Without the period condition, primitive divisibility-only words do exist
# at (2,3,7): the period condition is essential (finite check).
surv_np, prim_np, ex_np = binary_filter(2, 3, 7, 3, use_period=False)
assert prim_np > 0, (surv_np, prim_np)
print(f"    NUMERIC-INT binary (2,3,7) divisibility-only: survivors={surv_np}, "
      f"primitive={prim_np} (exact; period condition essential)")
print("[ok] [C2] (2,3,7) without period-g0: primitive divisibility-only words "
      "exist (exact finite check)")

# --------------------------------------------------------------------------
# [D] Small alphabet-4 / alphabet-3 exhaustive g filters (listed cases).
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

def alphabet_filter(counts, L1, g0):
    survivors = 0; primitive = 0; periods = set()
    for w in gen_words(counts):
        L = len(w); ok = True; mats = [None]
        for s in range(1, L):
            m = lag_matrix(w, s, A=len(counts))
            if any(v % L1 for row in m for v in row):
                ok = False; break
            mats.append(m)
        if not ok:
            continue
        if any(mats[t + g0] != mats[t] for t in range(1, L - g0)):
            continue
        survivors += 1
        p = period_of(w); periods.add(p)
        if p is None:
            primitive += 1
    return survivors, primitive, periods

# (3,5,4), k=(1,1,1,1): g counts (3,3,3,3)
surv, prim, periods = alphabet_filter((3, 3, 3, 3), 3, 8)
assert (surv, prim) == (24, 0) and periods == {4}, (surv, prim, periods)
print(f"    NUMERIC-INT alphabet4 (3,5,4) k=1111 counts=3333: survivors={surv}, "
      f"primitive={prim}, periods={sorted(str(x) for x in periods)} (exact)")
# (3,5,4), k=(2,1,1,0): g counts (6,3,3,0)
surv, prim, periods = alphabet_filter((6, 3, 3, 0), 3, 8)
assert (surv, prim) == (12, 0) and periods == {4}, (surv, prim, periods)
print(f"    NUMERIC-INT alphabet3 (3,5,4) k=2110 counts=6330: survivors={surv}, "
      f"primitive={prim}, periods={sorted(str(x) for x in periods)} (exact)")
print("[ok] [D] alphabet<=4 exhaustive (listed cases): survivors exactly "
      "period-4 words, none primitive (finite evidence)")

# --------------------------------------------------------------------------
# [E] (iii) boundary ratio constants with the sharp T_B bound.
# Phi_BND >= gamma^2/35 for gamma<=1; T_B <= (7+ceil(log2(16L)))/3 for u>=3;
# M <= 6125*L/h^4.  Ratio >= gamma^2*h^4/(35*6125*T_B*L).
assert 35 * 6125 == 214375
assert Fraction(104, 3) < 35  # denominator 32+(8/3)gamma <= 104/3 for gamma<=1
def TB_max(L):
    c = (16 * L - 1).bit_length()  # ceil(log2(16L)) for L>=1 (16L not a power issue: exact below via check)
    # exact ceil(log2(x)) for x>=1:
    x = 16 * L; c = 0
    while (1 << c) < x:
        c += 1
    return Fraction(7 + c, 3)
for L in (18, 100, 1000, 11857, 3035232):
    tb = TB_max(L)
    assert tb <= L  # coarse bound also holds on samples; sharp bound is the formula
    # condition for ratio>=kappa at the minimal nonzero gap gamma>=1/(L1*h):
    # ratio > d/(214375*T_B*L1); this is >=1e-9 iff d*10^9 >= 214375*T_B*L1.
    print(f"    NUMERIC-INT L={L} T_Bmax={tb} (exact Fraction)")
# exact threshold example: d=4,L1=5 (h1=7) at L=20 satisfies the sufficient
# inequality; d=4,L1=100000 fails it (both exact Fraction comparisons).
def feat_sufficient(d, L1, L):
    return Fraction(d, 214375 * TB_max(L) * L1) >= Fraction(1, 10 ** 9)
assert feat_sufficient(4, 5, 20) is True
assert feat_sufficient(4, 100000, 400000) is False
print("[ok] [E] (iii) constants: 35*6125=214375, T_Bmax formula, sufficient "
      "condition d/(214375*T_B*L1)>=1e-9 exact on samples (proof in note)")

print("OK: all R_W^tiny checks passed")
