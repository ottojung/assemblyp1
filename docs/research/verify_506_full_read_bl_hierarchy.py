#!/usr/bin/env python3
"""Exact verifier for the hierarchy note (full-read-bl-hierarchy-506.md).

Standard library and fractions only; exact integer/Fraction arithmetic;
no randomness; no floating point in any decision.
Checks:
  [A] imported channel/lag constants re-checked (K M = I, lag values,
      product bound (59/56)^m, ln 2 < 1 via e > 8/3, guard4 E* boundary);
  [B] sparse template parameters for every k = 1..64 (inequalities,
      identical radius-k neighbourhoods) and, for sample k, per-block
      order-m equality (m <= k) and lag site-variation vanishing (s <= k);
  [C] finite instances (k,a): orders <= k equal, lags <= k Delta = 0,
      lag-(k+1) gap formula, W_block = 4(k+1)/h, distinct (L-1)-mers,
      primitivity, C-spacing gaps, read-pair law equality;
  [D] the explicit a_k(k) choice: letter-gap inequality and the
      h^4/L scale condition, for sample k;
  [E] bounded-linear-guard (G_k) acceptance constants: B*, threshold
      coefficient, component-count bound N_k <= 2^(2k+3);
  [F] the (L-1)-mer decoder of Section 4 recovers every start r on
      sample instances (a >= 3); the a=2 diagnostic of Section 4
      Remark (decoder fails exactly at r=prev+1 for k=1..6);
      guard4/guard3 run family lag-1 finite remark.
The all-k statements are the parametric proofs in the note; [B]-[F]
are exact finite evidence / finite template content.
"""
from collections import Counter
from fractions import Fraction as Fr

LETTERS = 'ACGT'


def ok(msg):
    print("[ok] " + msg)


def params(k):
    d = k + 1
    q1 = k + 1
    q2 = 2 * k + 2
    M = 4 * k + 8
    Q = ''.join('C' if i == q2 else 'A' for i in range(M))
    P = ''.join('C' if i == q1 else 'A' for i in range(M))
    return d, q1, q2, M, Q, P


def kcounts(X, m):
    X2 = X + X
    return Counter(X2[i:i + m] for i in range(len(X)))


def lagcounts(X, t):
    X2 = X + X
    n = len(X)
    return Counter((X2[i], X2[i + t]) for i in range(n))


def is_primitive(X):
    return all(X[i:] + X[:i] != X for i in range(1, len(X)))


def c_gaps(X):
    pos = [i for i, ch in enumerate(X) if ch == 'C']
    n = len(X)
    gaps = []
    for idx, p in enumerate(pos):
        q = pos[(idx + 1) % len(pos)]
        gaps.append((q - p) % n if idx + 1 < len(pos) else n - p + q)
    return gaps


# ---------------------------------------------------------------- [A]
# Channel: eps = 1/20, K diagonal 19/20 off 1/60; M = K^-1.
K = [[Fr(19, 20) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
Minv = [[Fr(59, 56) if i == j else Fr(-1, 56) for j in range(4)] for i in range(4)]
for i in range(4):
    for j in range(4):
        assert sum(K[i][t] * Minv[t][j] for t in range(4)) == (1 if i == j else 0)
lam = Fr(14, 15)
assert lam * lam == Fr(196, 225)
# Lag debiased values (product of two M-factors).
vals = {Fr(59, 56) * Fr(59, 56), Fr(59, 56) * Fr(-1, 56), Fr(1, 56) * Fr(1, 56)}
assert vals == {Fr(3481, 3136), Fr(-59, 3136), Fr(1, 3136)}
assert max(vals) - min(vals) <= 2
# Product bound: |prod of m M-factors| <= (59/56)^m < (59/56)^(k+2) for m <= k.
for k in (1, 2, 3, 8, 20, 50):
    Bstar = Fr(59, 56) ** (k + 2)
    assert Fr(3481, 3136) <= Bstar
    for m in range(1, k + 1):
        assert Fr(59, 56) ** m <= Bstar
# ln 2 < 1 because e > 1+1+1/2+1/6 = 8/3 > 2 (all further terms positive).
assert Fr(8, 3) > 2
# Guard4 E* boundary re-check: 98/(225L) >= 1/(250 sqrt L) iff 24500^2 >= 225^2 L.
assert 225 * 225 * 11856 <= 24500 * 24500 < 225 * 225 * 11857
ok("[A] e=1/20 channel KM=I, lambda^2=196/225, lag values, product bound, ln2<1, E* boundary (exact)")

# ---------------------------------------------------------------- [B]
for k in range(1, 65):
    d, q1, q2, M, Q, P = params(k)
    assert d == k + 1 and q1 == k + 1 and q2 == 2 * k + 2 and M == 4 * k + 8
    assert M > 2 * d and q2 - q1 == d > k and M - d > k
    assert q1 - k >= 1 and q2 + k < M
    assert Q.count('C') == 1 and Q[q2] == 'C' and P.count('C') == 1 and P[q1] == 'C'
    assert Q.count('A') == P.count('A') == M - 1
    assert [i for i in range(M) if Q[i] != P[i]] == [q1, q2]
    # Identical radius-k neighbourhoods except centre (all 'A' here).
    for t in range(1, k + 1):
        assert Q[q1 - t] == Q[q2 - t] == 'A'
        assert Q[q1 + t] == Q[q2 + t] == 'A'
ok("[B] parameters k=1..64: M=4k+8, q1=k+1, q2=2k+2, d=k+1, spacing/margins, radius-k neighbourhoods identical (exact)")


def blockm(block, nxt, m, M):
    WW = block + nxt
    return Counter(WW[i:i + m] for i in range(M))


def site_vec(vs, s, Qstr, q1, q2):
    c = Counter()
    for q, v in zip((q1, q2), vs):
        c[(Qstr[q - s], v)] += 1
        c[(v, Qstr[q + s])] += 1
    return c


for k in (1, 2, 3, 8, 20):
    d, q1, q2, M, Q, P = params(k)
    for m in range(1, k + 1):
        base = blockm(Q, Q, m, M)
        assert blockm(P, Q, m, M) == base
        assert blockm(Q, P, m, M) == base
        assert blockm(P, P, m, M) == base
    for s in range(1, k + 1):
        assert site_vec(('C', 'A'), s, Q, q1, q2) == site_vec(('A', 'C'), s, Q, q1, q2), (k, s)
ok("[B] sample k=1,2,3,8,20: per-block order-m (m<=k) equality for Q/P, lag site-variations vanish (s<=k) (exact)")

# ---------------------------------------------------------------- [C]
for (k, aval) in ((1, 3), (2, 3), (3, 3), (8, 3), (8, 4), (20, 3)):
    d, q1, q2, M, Q, P = params(k)
    S = Q * aval + P
    g = Q * (aval - 1) + P
    L, h = len(g), len(S)
    assert (L, h) == (aval * M, (aval + 1) * M) and L < h < 2 * L
    # Orders 1..k: cyclic frequencies equal.
    for m in range(1, k + 1):
        cs, cg = kcounts(S, m), kcounts(g, m)
        for w in set(cs) | set(cg):
            assert Fr(cs.get(w, 0), h) == Fr(cg.get(w, 0), L), (k, aval, m, w)
    # Lags 1..k: Delta_s = 0 for every ordered pair.
    g0 = h - L
    assert g0 == M
    for s in range(1, k + 1):
        ls, lg = lagcounts(S, g0 + s), lagcounts(g, s)
        for pair in set(ls) | set(lg):
            assert Fr(ls.get(pair, 0), h) == Fr(lg.get(pair, 0), L), (k, aval, s, pair)
    # Lag d = k+1 separates: ordered-pair gaps (C,C)=+1/h, (A,C)=(C,A)=-1/h, (A,A)=+1/h.
    ls, lg = lagcounts(S, M + d), lagcounts(g, d)
    gap = {pair: Fr(ls.get(pair, 0), h) - Fr(lg.get(pair, 0), L)
           for pair in set(ls) | set(lg)}
    assert gap.get(('C', 'C'), Fr(0)) == Fr(1, h), (k, aval, gap)
    assert gap.get(('A', 'C'), Fr(0)) == Fr(-1, h)
    assert gap.get(('C', 'A'), Fr(0)) == Fr(-1, h)
    assert gap.get(('A', 'A'), Fr(0)) == Fr(1, h)
    # Read-pair law equality: (clean_0, clean_{L-s}) law under S equals under g, s<=k.
    for s in range(1, k + 1):
        S2, g2 = S + S, g + g
        ps = Counter((S2[r], S2[r + L - s]) for r in range(h))
        pg = Counter((g2[r], g2[r + L - s]) for r in range(L))
        for pair in set(ps) | set(pg):
            assert Fr(ps.get(pair, 0), h) == Fr(pg.get(pair, 0), L), (k, aval, s, pair)
    # W_block = 4d/h (length-M missing blocks, brute force).
    S2 = S + S
    vecs = []
    for i in range(h):
        win = S2[i:i + M]
        vecs.append((win.count('A'), win.count('C')))
    meanA = Fr(sum(v[0] for v in vecs), h)
    meanC = Fr(sum(v[1] for v in vecs), h)
    Wblock = sum((Fr(v[0]) - meanA) ** 2 + (Fr(v[1]) - meanC) ** 2 for v in vecs) / h
    assert Wblock == Fr(4 * d, h), (k, aval, Wblock)
    # Distinct (L-1)-mers of S; both primitive; C-spacing gaps have unique M-d.
    mers = {(S + S)[i:i + L - 1] for i in range(h)}
    assert len(mers) == h, (k, aval, len(mers))
    assert is_primitive(S) and is_primitive(g)
    assert sorted(Counter(c_gaps(S)).items()) == sorted(Counter([M] * (aval - 1) + [M - d, M + d]).items())
    assert sorted(Counter(c_gaps(g)).items()) == sorted(Counter([M] * (aval - 2) + [M - d, M + d]).items()) if aval >= 3 else True
    print(f"    NUMERIC-INT k={k} a={aval}: M={M} L={L} h={h} W_block={Wblock} (exact)")
ok("[C] instances (k,a): orders<=k equal, lags<=k Delta=0, lag(k+1) gap=1/h, W_block=4d/h, distinct (L-1)-mers, primitive, read-pair laws equal (exact)")

# ---------------------------------------------------------------- [D]
def letter_coeff(k):
    # Squared letter-gap ratio = coeff * a/(a+1)^2 < coeff/a (see note Sec. 5).
    d, q1, q2, M, Q, P = params(k)
    return Fr(196, 225) ** 2 * 62500 * Fr(16 * d * d, M)


def a_of_k(k):
    coeff = letter_coeff(k)
    a_letter = coeff.numerator // coeff.denominator + 1  # > coeff, hence > coeff/a * a... ensures coeff/a<1
    return max(3, a_letter, 70000 * (2 * k + 7))


for k in (1, 2, 3, 8, 20, 50):
    d, q1, q2, M, Q, P = params(k)
    a = a_of_k(k)
    L, h = a * M, (a + 1) * M
    coeff = letter_coeff(k)
    # Check the algebraic identity for the squared ratio at this a.
    gap = Fr(196, 225) * Fr(4 * d, h)
    ratio2 = gap * gap * 62500 * L
    assert ratio2 == coeff * Fr(a, (a + 1) ** 2)
    assert ratio2 < 1 and coeff * Fr(1, a) < 1  # a/(a+1)^2 < 1/a used in proof
    assert Fr(a, (a + 1) ** 2) < Fr(1, a)
    # Scale condition h^4/L >= 70000*(2k+7) (proof: h^4/L > a^3 M^3 >= 70000*(2k+7)).
    assert Fr(h ** 4, L) >= 70000 * (2 * k + 7)
    assert a >= 3 and L < h < 2 * L
    print(f"    NUMERIC-INT k={k}: a_k={a} L={L} h={h} letter-ratio^2={ratio2} (exact Fraction<1)")
ok("[D] a_k(k) explicit: letter gap < 1/(250 sqrt L) and h^4/L >= 70000(2k+7), sample k=1,2,3,8,20,50 (exact)")

# ---------------------------------------------------------------- [E]
for k in range(1, 65):
    Nk = 4 ** (k + 1) + 16 * k
    assert Nk <= 2 ** (2 * k + 3), k
    # Induction step check uses 4^(k+1) >= 16k (base k=1 equality).
    assert 4 ** (k + 1) >= 16 * k
for k in (1, 2, 3, 8, 20, 50):
    Bstar = Fr(59, 56) ** (k + 2)
    Acoef = 2 * Bstar
    # Bernstein exponent coefficient: 3*A^2/(10*B*^2) = 6/5 >= 1.
    assert Fr(3, 10) * Acoef * Acoef / (Bstar * Bstar) == Fr(6, 5)
    # tau <= B* iff n >= 4v with v = u+2k+4 (Acoef = 2 B*).
    assert Acoef * Acoef == 4 * Bstar * Bstar
ok("[E] G_k constants: exponent coefficient 6/5, N_k<=2^(2k+3) for k=1..64, tau<=B* iff n>=4v (exact)")

# ---------------------------------------------------------------- [F]
def decode(W, k, aval, M, q1, q2):
    d = k + 1
    h = (aval + 1) * M
    L = aval * M
    cstar = aval * M + q1
    mstar = aval * M + q2
    pos = [i for i, ch in enumerate(W) if ch == 'C']
    spac = [pos[i + 1] - pos[i] for i in range(len(pos) - 1)]
    if (M - d) in spac:
        idx = spac.index(M - d)
        return (cstar - (pos[idx] + (M - d))) % h
    if (M + d) in spac:
        idx = spac.index(M + d)
        return (cstar - pos[idx]) % h
    rho = pos[0] % M
    if W[rho] == 'A':
        return (mstar - rho) % h
    rphase = (q2 - rho) % M
    target = (rphase - 1) % M
    cands = [x for x in range(mstar - M, cstar + 1) if x % M == target]
    assert len(cands) == 1, cands
    return (cands[0] - (L - 1)) % h


for (k, aval) in ((1, 3), (2, 3), (3, 3), (3, 4), (8, 3), (20, 3)):
    d, q1, q2, M, Q, P = params(k)
    S = Q * aval + P
    L, h = aval * M, (aval + 1) * M
    for r in range(h):
        W = (S + S)[r:r + L - 1]
        assert decode(W, k, aval, M, q1, q2) == r, (k, aval, r)
ok("[F] (L-1)-mer decoder (Sec.4 branches) recovers every start r on sample instances (exact)")

# a=2 boundary diagnostic (Section 4 Remark; audit d8d2ea50): the stated
# decoder fails at exactly one start r=prev+1 for k=1..6 at a=2 (e.g.
# k=1, M=12, prev=16, r=17 decodes to 31 != 17), while the (L-1)-mers
# remain distinct in those samples.  This confirms a>=3 is essential
# for this decoder; no a=2 membership claim is made.
for k in range(1, 7):
    d, q1, q2, M, Q, P = params(k)
    aval = 2
    S = Q * aval + P
    L, h = aval * M, (aval + 1) * M
    prev = (aval - 1) * M + q2
    fails = [r for r in range(h)
             if decode((S + S)[r:r + L - 1], k, aval, M, q1, q2) != r]
    assert fails == [prev + 1], (k, fails)
    mers = {(S + S)[i:i + L - 1] for i in range(h)}
    assert len(mers) == h, (k, len(mers))
    if k == 1:
        assert decode((S + S)[17:17 + L - 1], k, aval, M, q1, q2) == 31
print("    NUMERIC-INT a=2 diagnostic k=1: r=17 (prev+1) decodes to 31 != 17 (exact, finite remark)")
ok("[F] a=2 diagnostic: stated decoder fails exactly at r=prev+1 for k=1..6 "
   "(distinctness still holds in those samples); a>=3 essential for this decoder (exact)")

# Guard3 run family (Prop. 5.2): orders<=k agree but lag 1 does not (finite remark).
def runword(runs):
    return ''.join(ch * n for ch, n in runs)


for k in (3, 8):
    Sr = runword([('A', k + 1), ('C', k + 1), ('A', k + 2), ('C', k + 3), ('A', k + 3), ('C', k + 5)])
    Tr = runword([('A', k + 1), ('C', k + 2), ('A', k + 3), ('C', k + 4)])
    Lr, hr = len(Tr), len(Sr)
    ls, lg = lagcounts(Sr, (hr - Lr) + 1), lagcounts(Tr, 1)
    assert Fr(ls.get(('A', 'A'), 0), hr) - Fr(lg.get(('A', 'A'), 0), Lr) != 0
    print(f"    NUMERIC-INT guard3-run family k={k}: lag1 (A,A) gap = "
          f"{Fr(ls.get(('A','A'),0),hr)-Fr(lg.get(('A','A'),0),Lr)} (exact, finite remark)")
ok("[F] guard3 run family fails lag 1 at k=3,8 (finite remark; orders-only barrier does not give lags)")

print("OK: all hierarchy checks passed")
