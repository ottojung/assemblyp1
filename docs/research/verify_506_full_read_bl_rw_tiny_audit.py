#!/usr/bin/env python3
"""Independent exact verifier for the audit of the tiny-residual note
(docs/research/full-read-bl-rw-tiny-506.md on
origin/research/506-s50-rwtiny-20261212; verifier 33ffdc39, note 5ae9b1ca).

Standard library and fractions.Fraction only; no randomness; no floating
point in any decision.  This verifier was written independently of the
shipped verifier: it re-derives the numbers below by its own enumeration
and matrix code.  Finite checks are evidence for the listed instances
only; the all-parameter statements (same-lag lemma, period g0, total
sums, e=1 emptiness, boundary sufficient condition) are the text proofs
audited in full-read-bl-rw-tiny-audit-506.md.
"""
from fractions import Fraction
from math import comb, gcd
from itertools import combinations, permutations

# --------------------------------------------------------------------------
# Helpers (own implementations).
def lag_matrix(w, t, A=4):
    """C_w(t;a,b) = #{i: w_i=a, w_{i+t}=b} (indices mod len(w))."""
    n = len(w)
    m = [[0] * A for _ in range(A)]
    for i in range(n):
        m[w[i]][w[(i + t) % n]] += 1
    return m

def smallest_period(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and all(w[i] == w[i % p] for i in range(n)):
            return p
    return None

def has_period(w, p):
    return all(w[i] == w[i % p] for i in range(len(w)))

def rot_fwd(mask, s, N, ALL):
    """Bit i of the result is bit (i+s) mod N of mask (bit i = position i)."""
    s %= N
    if s == 0:
        return mask & ALL
    return ((mask >> s) | (mask << (N - s))) & ALL

def mask_of_positions(pos):
    m = 0
    for p in pos:
        m |= 1 << p
    return m

def word_of_mask(mask, N):
    return tuple((mask >> i) & 1 for i in range(N))

def mat_eq_scaled(C1, n1, C2, n2):
    """True iff C1/n1 == C2/n2 entrywise (exact integers)."""
    return all(n2 * C1[a][b] == n1 * C2[a][b]
               for a in range(len(C1)) for b in range(len(C1[0])))

def transpose(M):
    return [list(row) for row in zip(*M)]

def mat_add(A, B, sign=1):
    return [[A[i][j] + sign * B[i][j] for j in range(len(A[0]))]
            for i in range(len(A))]

def mat_scale(c, A):
    return [[c * x for x in row] for row in A]

def outer(k):
    return [[k[i] * k[j] for j in range(len(k))] for i in range(len(k))]

def diag_of(k):
    n = len(k)
    return [[k[i] if i == j else 0 for j in range(n)] for i in range(n)]

# --------------------------------------------------------------------------
# [A] Total-sum parameter identities, correct form (all-parameter algebra
# checked on an exact sample range), and the shipped [A] label.
# Correct statement: with L1 = alpha*e + beta, 0 <= beta < e,
#   beta >= 1: (Q_L, R_L) = (alpha, d*beta - 1), and L1 - Q_L*e = beta;
#   beta = 0:  (Q_L, R_L) = (alpha - 1, d*e - 1), and L1 - Q_L*e = e.
# In both cases R_L + 1 = d * (L1 - Q_L*e).
for L1 in range(2, 101):
    for e in range(1, L1):
        h1 = L1 + e
        if gcd(L1, h1) != 1:
            continue
        alpha, beta = divmod(L1, e)
        for d in (1, 2, 3, 4, 5, 7, 11, 96):
            L, h, g0 = d * L1, d * h1, d * e
            QL, RL = divmod(L - 1, g0)
            QS, RS = divmod(h - 1, g0)
            assert QS == QL + 1 and RS == RL, (L1, e, d, QL, RL, QS, RS)
            coeff = L1 - QL * e
            if beta >= 1:
                assert (QL, RL) == (alpha, d * beta - 1), (L1, e, d)
                assert coeff == beta
            else:
                assert e == 1 and gcd(L1, e) == 1
                assert QL == alpha - 1 and RL == d * e - 1, (L1, e, d)
                assert coeff == e
            assert RL + 1 == d * coeff
print("[ok] [A] parameter identities in correct form: Q_S=Q_L+1, R_S=R_L; "
      "beta>=1: Q_L=alpha, R_L=d*beta-1, L1-Q_L*e=beta; "
      "beta=0 (iff e=1): Q_L=alpha-1, R_L=d*e-1, L1-Q_L*e=e "
      "(exact sample range L1<=100; proof in audited note)")

# The shipped verifier's [A] print line asserts the identity
# "L1 = Q_L*e + beta" on its sample range.  That identity is FALSE in the
# beta=0 case (there the correct identity is L1 = Q_L*e + e).  Exact
# counterexample at (L1,e,d) = (3,1,5):
L1, e, d = 3, 1, 5
L, g0 = d * L1, d * e
QL, RL = divmod(L - 1, g0)
alpha, beta = divmod(L1, e)
assert (QL, RL, alpha, beta) == (2, 4, 3, 0)
assert QL * e + beta == 2 != L1
print(f"    NUMERIC-INT shipped-[A] label counterexample: L1=3 e=1 d=5 gives "
      f"L={L} g0={g0} Q_L={QL} R_L={RL} alpha={alpha} beta={beta}, "
      f"Q_L*e+beta=2 != L1=3 (correct: Q_L*e+e=3) (exact)")
print("[ok] [A0] shipped [A] print identity 'L1=Q_L*e+beta' is false for "
      "beta=0; the note's Lemma TS proof itself uses the correct "
      "coefficient beta resp. e (repair R-A in the audit note)")

# --------------------------------------------------------------------------
# [B] Same-lag lemma, exhaustive binary pairs (own enumeration).
# For fixed binary counts (order-1 equal by construction), the full lag
# matrix at lag t is determined by C11(t): with N1 ones, N0 zeros,
# C10 = C01 = N1 - C11 and C00 = N0 - C01.  Hence equality of normalised
# lag matrices is equivalent to equality of the normalised C11 sequences.
# Signatures below use the exact common-denominator integer L*C_S(t)
# resp. h*C_g(t) for C11.  For every g-word we compare, as sets of S-words,
# {S : same-lag equality} and {S : all-zero Delta}; Lemma SL says they are
# equal.  (Finite instances only; the proof is in the note.)
def c11_sig(mask, N, scale, lags):
    ALL = (1 << N) - 1
    return tuple(scale * (mask & rot_fwd(mask, t, N, ALL)).bit_count()
                 for t in lags)

def sl_exhaustive(d, L1, h1, k1):
    L, h = d * L1, d * h1
    g0 = h - L
    ones_g, ones_S = L1 * k1, h1 * k1
    same_bucket, shifted_bucket = {}, {}
    for pos in combinations(range(h), ones_S):
        sm = mask_of_positions(pos)
        same_bucket.setdefault(
            c11_sig(sm, h, L, range(1, L)), set()).add(sm)
        shifted_bucket.setdefault(
            c11_sig(sm, h, L, range(g0 + 1, h)), set()).add(sm)
    allzero_pairs = 0
    allzero_g, allzero_S = set(), set()
    for pos in combinations(range(L), ones_g):
        gm = mask_of_positions(pos)
        gs = c11_sig(gm, L, h, range(1, L))
        s_same = same_bucket.get(gs, set())
        s_shift = shifted_bucket.get(gs, set())
        assert s_same == s_shift, (d, L1, h1, k1, "same-lag/all-zero sets differ")
        if s_shift:
            allzero_g.add(gm)
            allzero_S |= s_shift
            allzero_pairs += len(s_shift)
    return L, h, g0, allzero_pairs, allzero_g, allzero_S

sl_cases = [(2, 2, 3, 1), (3, 2, 3, 1), (3, 2, 3, 2),
            (4, 3, 4, 2), (4, 3, 5, 1), (2, 2, 5, 1)]
for (d, L1, h1, k1) in sl_cases:
    L, h, g0, npairs, zg, zS = sl_exhaustive(d, L1, h1, k1)
    e = h1 - L1
    prim_g = [m for m in zg if smallest_period(word_of_mask(m, L)) is None]
    prim_S = [m for m in zS if smallest_period(word_of_mask(m, h)) is None]
    if e == 1:
        # Every all-zero word on both sides has period d (Theorem E1
        # intermediate conclusion), hence no all-zero pair is primitive.
        assert all(has_period(word_of_mask(m, L), d) for m in zg)
        assert all(has_period(word_of_mask(m, h), d) for m in zS)
        assert not prim_g and not prim_S
    print(f"    NUMERIC-INT SL binary d={d} L1={L1} h1={h1} k1={k1}: "
          f"L={L} h={h} e={e} all-zero pairs={npairs} "
          f"all-zero g-words={len(zg)} all-zero S-words={len(zS)} "
          f"primitive g-words among them={len(prim_g)} "
          f"primitive S-words among them={len(prim_S)} (exact)")
print("[ok] [B] same-lag <=> all-zero-Delta set equality on exhaustive "
      "binary pairs at the listed parameters; for e=1 every all-zero "
      "word has period d (finite instances; proof in note)")

# Edge case outside the note's scope L<h<2L: L1=1, e=1.  Here
# g=(0,1) is primitive and the pair is all-zero, so Theorem E1 as a
# standalone sentence needs its scope hypothesis L1>=2 (equivalently
# h<2L) stated explicitly.
g_edge, S_edge = (0, 1), (0, 1, 0, 1)
assert gcd(len(g_edge), len(S_edge)) == 2
assert smallest_period(g_edge) is None and smallest_period(S_edge) == 2
g0_edge = len(S_edge) - len(g_edge)
for s in range(1, len(g_edge)):
    assert mat_eq_scaled(lag_matrix(S_edge, g0_edge + s, A=2), len(S_edge),
                         lag_matrix(g_edge, s, A=2), len(g_edge))
print("    NUMERIC-INT edge L1=1: L=2 h=4 d=2 e=1 g=(0,1) primitive, "
      "S=(0,1,0,1) period 2, order-1 equal, Delta all-zero (exact)")
print("[ok] [B-edge] unqualified 'e=1 => g non-primitive' is false at "
      "L1=1 (h=2L, outside L<h<2L); Theorem E1 needs the explicit "
      "hypothesis L<h<2L (hence L1>=2) -- repair R-E1 in the audit note")

# --------------------------------------------------------------------------
# [C] Total sums on concrete periodic all-zero instances (full matrices,
# alphabet 4), covering beta=0 and beta>=1; plus the base identity
# sum_t C_X(t) = c(X)c(X)^T on non-periodic deterministic words.
# Base identity:
for w in [(0, 1, 2, 0, 3, 1, 0, 2), (0, 0, 1, 2, 3, 3, 1),
          (2, 0, 1, 0, 0, 3, 1, 2, 2)]:
    n = len(w)
    tot = [[sum(lag_matrix(w, t)[a][b] for t in range(n)) for b in range(4)]
           for a in range(4)]
    cnt = [w.count(a) for a in range(4)]
    assert tot == outer(cnt), w
print("[ok] [C0] base total-sum identity sum_{t=0}^{N-1} C_X(t)=c c^T on "
      "deterministic non-periodic words (exact)")

def check_periodic_instance(B, L1, h1):
    d = len(B)
    g = B * L1
    S = B * h1
    L, h = len(g), len(S)
    g0 = h - L
    e = h1 - L1
    assert gcd(L, h) == d and g0 == d * e and gcd(L1, h1) == 1
    cntB = [B.count(a) for a in range(4)]
    k = cntB
    assert sum(k) == d
    # order-1 equal, all-zero Delta, same-lag, period g0 (nonzero lags)
    for t in range(1, L):
        assert mat_eq_scaled(lag_matrix(S, t), h, lag_matrix(g, t), L)
        assert mat_eq_scaled(lag_matrix(S, g0 + t), h, lag_matrix(g, t), L)
    for X, n in ((g, L), (S, h)):
        mats = [lag_matrix(X, t) for t in range(n)]
        for t in range(1, n - g0):
            assert mats[t + g0] == mats[t]
    # K_r from g; divisibility and margins
    Ks = {}
    for r in range(1, g0 + 1):
        Cg = lag_matrix(g, r)
        assert all(v % L1 == 0 for row in Cg for v in row)
        Kr = [[v // L1 for v in row] for row in Cg]
        assert [sum(row) for row in Kr] == k
        assert [sum(Kr[a][b] for a in range(4)) for b in range(4)] == k
        Ks[r] = Kr
    kk = outer(k)
    diagk = diag_of(k)
    total = [[sum(Ks[r][a][b] for r in range(1, g0 + 1)) for b in range(4)]
             for a in range(4)]
    assert total == mat_scale(e, kk), (B, L1, h1, "S1")
    QL, RL = divmod(L - 1, g0)
    partial = [[sum(Ks[r][a][b] for r in range(1, RL + 1)) for b in range(4)]
               for a in range(4)]
    gsum = mat_add(diagk, mat_add(mat_scale(QL, total), partial))
    assert gsum == mat_scale(L1, kk), (B, L1, h1, "Gsum")
    alpha, beta = divmod(L1, e)
    if beta >= 1:
        assert RL == d * beta - 1
        assert partial == mat_add(mat_scale(beta, kk), diagk, sign=-1)
    else:
        assert e == 1 and RL == d * e - 1
        assert partial == mat_add(kk, diagk, sign=-1)
        assert Ks[d] == diagk, (B, L1, h1, "K_d")
    if e == 1:
        assert has_period(g, d) and has_period(S, d)
    return d, e, beta

ts_instances = [
    ((0, 1, 2, 3), 3, 4),   # d=4 e=1 beta=0
    ((0, 1), 2, 3),         # d=2 e=1 beta=0
    ((0,), 2, 3),           # d=1 e=1 beta=0 (empty partial sum)
    ((0, 1, 2, 3), 3, 5),   # d=4 e=2 beta=1
    ((0, 1, 2, 3), 4, 7),   # d=4 e=3 beta=1
    ((0, 1, 2, 3), 5, 8),   # d=4 e=3 beta=2
    ((0, 1, 1, 2, 3), 4, 7),  # d=5 e=3 beta=1
    ((0, 0, 1, 2, 3), 5, 9),  # d=5 e=4 beta=1
]
for (B, L1, h1) in ts_instances:
    d, e, beta = check_periodic_instance(B, L1, h1)
    print(f"    NUMERIC-INT TS periodic B={B} L1={L1} h1={h1}: d={d} e={e} "
          f"beta={beta} S1+Gsum+partial hold, K_r margins=k (exact)")
print("[ok] [C] Lemma TS equations (S1), (Gsum), partial sums, and "
      "K_d=diag(k) for e=1, on concrete periodic all-zero instances "
      "covering beta=0/1/2 and d=1 (exact finite instances)")

# --------------------------------------------------------------------------
# [D] Block-template corollary: the intermediate period-d conclusion is
# needed, not primitivity of the template words.  Example with P!=Q whose
# g-word is NOT primitive (so the primitivity contradiction alone does
# not apply), while the period-M conclusion of Theorem E1's proof still
# contradicts P!=Q directly.
M, a = 3, 2
Qb, Pb = (0, 1, 0), (1, 0, 1)
g_b = Qb * (a - 1) + Pb
S_b = Qb * a + Pb
assert Pb != Qb
assert smallest_period(g_b) == 2 and smallest_period(S_b) is None
g0_b = len(S_b) - len(g_b)
assert any(not mat_eq_scaled(lag_matrix(S_b, g0_b + s, A=2), len(S_b),
                             lag_matrix(g_b, s, A=2), len(g_b))
           for s in range(1, len(g_b))), "example pair unexpectedly all-zero"
print(f"    NUMERIC-INT block-template example: M=3 a=2 Q={Qb} P={Pb} "
      f"g={g_b} smallest period 2 (non-primitive), S={S_b} primitive;"
      f" period-M conclusion would force P=Q (exact)")
print("[ok] [D] a Q^aP template pair need not have primitive g; the "
      "corollary must cite Theorem E1's period-M intermediate conclusion "
      "(plus order-1 derived from all-zero via same-lag row sums), not "
      "only its primitivity contradiction -- repair R-QP in audit note")

# --------------------------------------------------------------------------
# [E] Binary exhaustive g-alone filter (shipped [C] cases), independently
# re-run: survivors (C11 divisibility by L1 at all lags + period g0) are
# compared as SETS with the period-d words.  Full-matrix divisibility and
# period are checked on every survivor.
def binary_filter_sets(L1, h1, d, k1, use_period=True):
    L = L1 * d
    h = h1 * d
    g0 = h - L
    ones = L1 * k1
    ALL = (1 << L) - 1
    survivors = set()
    for pos in combinations(range(L), ones):
        mask = mask_of_positions(pos)
        Cs = []
        ok = True
        for s in range(1, L):
            c = (mask & rot_fwd(mask, s, L, ALL)).bit_count()
            if c % L1:
                ok = False
                break
            Cs.append(c // L1)
        if not ok:
            continue
        if use_period and any(Cs[t + g0 - 1] != Cs[t - 1]
                              for t in range(1, L - g0)):
            continue
        survivors.add(mask)
    return survivors

def period_d_binary_masks(d, L1, k1):
    out = set()
    for bpos in combinations(range(d), k1):
        bmask = mask_of_positions(bpos)
        mask = 0
        for rep in range(L1):
            mask |= bmask << (rep * d)
        out.add(mask)
    return out

def survivor_full_check(mask, L, L1, g0):
    w = word_of_mask(mask, L)
    mats = [None] + [lag_matrix(w, t, A=2) for t in range(1, L)]
    for t in range(1, L):
        assert all(v % L1 == 0 for row in mats[t] for v in row), (w, t)
    for t in range(1, L - g0):
        assert mats[t + g0] == mats[t], (w, t)
    return smallest_period(w)

cases_C = [(3, 5, 5, 2), (3, 5, 5, 3), (3, 5, 7, 3), (3, 5, 7, 4),
           (4, 7, 5, 2), (5, 7, 4, 2), (5, 8, 4, 2), (5, 9, 4, 2),
           (2, 3, 7, 3)]
for (L1, h1, d, k1) in cases_C:
    L = L1 * d
    g0 = (h1 - L1) * d
    surv = binary_filter_sets(L1, h1, d, k1, use_period=True)
    expected = period_d_binary_masks(d, L1, k1)
    assert len(expected) == comb(d, k1)
    assert surv == expected, (L1, h1, d, k1, len(surv), len(expected))
    prim = 0
    for m in surv:
        p = survivor_full_check(m, L, L1, g0)
        assert p is not None and d % p == 0
        if p is None:
            prim += 1
    assert prim == 0
    print(f"    NUMERIC-INT binary L1={L1} h1={h1} d={d} k1={k1}: "
          f"survivors={len(surv)}=C(d,k1), survivor set == period-d set, "
          f"primitive=0 (exact)")
print("[ok] [E] binary exhaustive (listed parameters): divisibility+"
      "period-g0 survivor SETS equal the period-d words (own enumeration; "
      "finite evidence only)")

# [F] Without the period condition at (2,3,7,3): counts and one primitive
# example checked with full matrices.
surv_np = binary_filter_sets(2, 3, 7, 3, use_period=False)
prim_np_masks = [m for m in surv_np
                 if smallest_period(word_of_mask(m, 14)) is None]
assert len(surv_np) == 119 and len(prim_np_masks) == 84, \
    (len(surv_np), len(prim_np_masks))
ex = word_of_mask(min(prim_np_masks), 14)
for t in range(1, 14):
    assert all(v % 2 == 0 for row in lag_matrix(ex, t, A=2) for v in row)
assert smallest_period(ex) is None
print(f"    NUMERIC-INT binary (2,3,7) divisibility-only: survivors=119, "
      f"primitive=84; example primitive word={ex} with all lag counts "
      f"even (exact)")
print("[ok] [F] (2,3,7) without period-g0: primitive divisibility-only "
      "words exist (exact finite check)")

# --------------------------------------------------------------------------
# [G] Alphabet-4 / alphabet-3 exhaustive filters (shipped [D] cases),
# survivor sets compared with the generated period-4 words.
def gen_words(counts):
    A = len(counts)
    n = sum(counts)
    word = [0] * n
    cnt = list(counts)
    def rec(pos):
        if pos == n:
            yield tuple(word)
            return
        for a in range(A):
            if cnt[a] > 0:
                cnt[a] -= 1
                word[pos] = a
                yield from rec(pos + 1)
                cnt[a] += 1
    yield from rec(0)

def alphabet_survivors(counts, L1, g0):
    A = len(counts)
    survivors = set()
    for w in gen_words(counts):
        L = len(w)
        mats = [None]
        ok = True
        for s in range(1, L):
            m = lag_matrix(w, s, A=A)
            if any(v % L1 for row in m for v in row):
                ok = False
                break
            mats.append(m)
        if not ok:
            continue
        if any(mats[t + g0] != mats[t] for t in range(1, L - g0)):
            continue
        survivors.add(w)
    return survivors

def period_words(block_counts, reps):
    d = sum(block_counts)
    out = set()
    for B in set(permutations(
            [a for a, c in enumerate(block_counts) for _ in range(c)])):
        out.add(B * reps)
    return out

surv4 = alphabet_survivors((3, 3, 3, 3), 3, 8)
exp4 = period_words((1, 1, 1, 1), 3)
assert surv4 == exp4 and len(surv4) == 24
assert all(smallest_period(w) == 4 for w in surv4)
print("    NUMERIC-INT alphabet4 (3,5,4) k=1111 counts=3333: survivors=24, "
      "primitive=0, survivor set == period-4 words (exact)")
surv3 = alphabet_survivors((6, 3, 3, 0), 3, 8)
exp3 = period_words((2, 1, 1, 0), 3)
assert surv3 == exp3 and len(surv3) == 12
assert all(smallest_period(w) == 4 for w in surv3)
print("    NUMERIC-INT alphabet3 (3,5,4) k=2110 counts=6330: survivors=12, "
      "primitive=0, survivor set == period-4 words (exact)")
print("[ok] [G] alphabet<=4 exhaustive (listed cases): survivor sets are "
      "exactly the period-4 words (own enumeration; finite evidence only)")

# --------------------------------------------------------------------------
# [H] Boundary constants for subcase (iii), Section 5 of the tiny note.
def ceil_log2(x):
    assert x >= 1
    return (x - 1).bit_length()

def ceil_log2_loop(x):
    c = 0
    while (1 << c) < x:
        c += 1
    return c

for L in range(2, 5001):
    assert ceil_log2(16 * L) == ceil_log2_loop(16 * L)
assert 35 * 6125 == 214375
assert Fraction(8750 * 7, 10) == 6125  # ln2 < 7/10 cap constant (I-ln2)
assert Fraction(32) + Fraction(8, 3) == Fraction(104, 3) < 35
# Phi_BND algebra: (g/2)^2/(8+(2/3)g) == g^2/(32+(8/3)g), and <= g^2/35
# lower bound direction: denominator <= 104/3 < 35 for g <= 1.
for num, den in [(1, 1), (1, 2), (3, 7), (1, 50), (49, 100)]:
    gm = Fraction(num, den)
    lhs = (gm / 2) ** 2 / (8 + Fraction(2, 3) * gm)
    rhs = gm * gm / (32 + Fraction(8, 3) * gm)
    assert lhs == rhs
    assert lhs >= gm * gm / 35

def TB_max(L):
    return Fraction(7 + ceil_log2(16 * L), 3)

def TB_of_u(L, u):
    return Fraction(u + 4 + ceil_log2(16 * L), u)

for L in (2, 18, 100, 1000, 11857, 3035232):
    for u in range(3, 60):
        assert TB_of_u(L, u) <= TB_max(L)
        if u > 3:
            assert TB_of_u(L, u) < TB_of_u(L, u - 1) or \
                ceil_log2(16 * L) + 4 == 0
for L, want in [(18, Fraction(16, 3)), (100, Fraction(6)),
                (1000, Fraction(7)), (11857, Fraction(25, 3)),
                (3035232, Fraction(11))]:
    assert TB_max(L) == want, (L, TB_max(L), want)
    print(f"    NUMERIC-INT L={L} T_Bmax={TB_max(L)} (exact Fraction)")

# Ratio algebra on sample parameters: gamma = m/(L1*h), m>=1 integer;
# gamma^2*h^4/(214375*T*L) >= h^2/(214375*T*L*L1^2) > d/(214375*T*L1).
for (d, L1, h1) in [(4, 5, 7), (4, 100000, 100003), (96, 31617, 31618),
                    (1, 2, 3), (7, 3, 5), (5, 9, 14)]:
    if gcd(L1, h1) != 1:
        continue
    L, h = d * L1, d * h1
    T = TB_max(L)
    for m in (1, 2, 7):
        gm = Fraction(m, L1 * h)
        lb = gm * gm * h ** 4 / (214375 * T * L)
        mid = Fraction(h * h, 214375 * T * L * L1 * L1)
        clean = Fraction(d, 214375 * T * L1)
        assert lb >= mid > clean

def feat_sufficient(d, L1, L):
    return Fraction(d, 214375 * TB_max(L) * L1) >= Fraction(1, 10 ** 9)

assert feat_sufficient(4, 5, 20) is True
assert feat_sufficient(4, 100000, 400000) is False
# Equivalence of the displayed forms (exact Fractions):
for (d, L1, L) in [(4, 5, 20), (4, 100000, 400000), (96, 31617, 3035232)]:
    assert feat_sufficient(d, L1, L) == \
        (Fraction(d * 10 ** 9) >= 214375 * TB_max(L) * L1)
print("[ok] [H] (iii) constants: 35*6125=214375, 8750*(7/10)=6125, "
      "denominator<35, T_B^max values, ratio algebra "
      "gamma^2*h^4/(214375*T*L) >= h^2/(214375*T*L*L1^2) > "
      "d/(214375*T*L1) on samples, sufficient-condition examples "
      "(exact Fractions)")

# --------------------------------------------------------------------------
# [I] Zero-gap Phi components (definitional samples for Section 4 of the
# tiny note / wholeread Section 5.2 formulas, as restated in the audited
# rwfix Section 1).  With gamma_a = gamma_w = Delta = 0 and
# gamma_Let < 1/(250 sqrt L), every component is 0 provided the UM/LIN9
# denominators are positive (sigma_a^2 >= 59/(3600L) > 0 by the noise;
# LIN9 denominator >= 400/L > 0).
for (sigma2, fw, L) in [(Fraction(59, 3600 * 100), Fraction(3, 100), 100),
                        (Fraction(1, 20 * 18), Fraction(0), 18)]:
    phi_um = Fraction(0) ** 2 / (2 * sigma2 + Fraction(0))
    phi_lin9 = Fraction(0) ** 2 / (400 * (fw + Fraction(1, L)) + Fraction(0))
    phi_bnd = Fraction(0) ** 2 / (8 + Fraction(0))
    assert phi_um == 0 and phi_lin9 == 0 and phi_bnd == 0
# Phi_Let piecewise convention: 0 below threshold (definitional).
def phi_let(gamma, L):
    # threshold comparison gamma >= 1/(250 sqrt L) squared exactly:
    if gamma * gamma * 62500 * L >= 1:
        return gamma * gamma / (L * L * (1 + 3 * gamma))
    return Fraction(0)
assert phi_let(Fraction(1, 10 ** 6), 3035232) == 0
print("[ok] [I] zero-gap Phi_UM/Phi_LIN9/Phi_BND numerators give 0 and "
      "Phi_Let=0 below threshold, on definitional samples (exact; "
      "sigma_a^2>0 from the substitution noise)")

print("OK: all tiny-audit checks passed")
