#!/usr/bin/env python3
"""Independent exact verifier for the whole-read audit note.

Standard library and fractions only; exact integer/Fraction arithmetic;
no randomness; no floating point in any decision.

Blocks:
  [A] eps=1/20 channel constants recomputed from K, and an ln2 bracket
      by the atanh(1/3) series with N=10 (independent choice).
  [B] Psi_W gate / tau_B / runtime-absorption algebra: ceil-log2 sample
      bounds plus the exact integer identities behind the inductions
      16L<=2^L (L>=8) and 2L<=2^L (L>=2); boundary comparison identity;
      completeness union-bound arithmetic over 16(L-1) components.
  [C] Theorem R constants re-derived: C_W=2^60, kappa=1/10^9,
      8750/52500=1/6 against X5(2), the two-point (u-2) step, and every
      threshold/exponent inequality of cases (i)-(iv) with ln2>=69/100.
  [D] (FEAT) subclass ratios for classes (A)/(B)/(C) re-derived, with
      the sigma_a^2 inputs and monotonicity of Phi_UM / Phi_BND on grids.
  [E] Primitive-candidate D_B>0 lemma finite illustration, and distinct
      (L-1)-mers for all binary primitive words of length <=12.
  [F] Hierarchy sparse family: lag-(k+1) gap, orders/lags<=k agreement,
      distinct (L-1)-mers, primitivity, W_block=4d/h, and the Section 4
      decoder recovering every start at sample (k,a>=3); a_k letter bound.
  [G] Both 490-templates: sites, marker, lag-17 counts
      C_g=a*F_CC+a, C_S=(a+1)*F_CC+a+2, lags<=8 zero, W_block=68/h,
      distinct (L-1)-mers, and the marker decoder recovering every start;
      estar orders 1,9 and radius-8 neighbourhoods; a0=447556 minimality.
  [H] Guard4 defect family at b=22,40,62: lag-1 gaps 1/h, distinct mers.
  [I] Bookkeeping for the conditional general-delta constants and an
      abstract rational example showing the sub-1/h boundary term is not
      excluded by the definitions alone (route-enumeration check).

Finite instances are evidence for the parametric formulas; the
all-parameter statements are the proofs in the audited note.
"""
from collections import Counter
from fractions import Fraction as Fr

LETTERS = 'ACGT'


def ok(msg):
    print("[ok] " + msg)


def ceil_log2(n):
    assert n >= 1
    return (n - 1).bit_length()


def lag_counts(X, t):
    n = len(X)
    X2 = X + X
    c = Counter()
    for i in range(n):
        c[(X2[i], X2[i + t])] += 1
    return c


def boundary_delta(S, g, s, b, a):
    """Delta_{s,a,b} = R_S(g0+s;b,a) - R_g(s;b,a), exact Fraction."""
    h, L = len(S), len(g)
    g0 = h - L
    rs = lag_counts(S, g0 + s).get((b, a), 0)
    rg = lag_counts(g, s).get((b, a), 0)
    return Fr(rs, h) - Fr(rg, L)


def is_primitive(X):
    return all(X[i:] + X[:i] != X for i in range(1, len(X)))


def distinct_kmers(X, m):
    X2 = X + X
    return len({X2[i:i + m] for i in range(len(X))}) == len(X)


def kmer_freq(X, m):
    X2 = X + X
    n = len(X)
    return {w: Fr(c, n) for w, c in Counter(X2[i:i + m] for i in range(n)).items()}


def W_block_brute(S, L):
    h = len(S)
    g0 = h - L
    S2 = S + S
    rows = []
    for r in range(h):
        blk = S2[r:r + g0]
        rows.append(tuple(blk.count(ch) for ch in LETTERS))
    means = [Fr(sum(row[i] for row in rows), h) for i in range(4)]
    total = Fr(0)
    for row in rows:
        total += sum((Fr(row[i]) - means[i]) ** 2 for i in range(4))
    return total / h


def cyclic_window(X, r, m):
    n = len(X)
    X2 = X + X
    r %= n
    return X2[r:r + m]


# ---------------------------------------------------------------- [A]
K = [[Fr(19, 20) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
Minv = [[Fr(59, 56) if i == j else Fr(-1, 56) for j in range(4)] for i in range(4)]
for i in range(4):
    for j in range(4):
        assert sum(K[i][t] * Minv[t][j] for t in range(4)) == (1 if i == j else 0)
lam = Fr(14, 15)
assert lam * lam == Fr(196, 225)
assert Fr(59, 56) ** 9 < Fr(17, 10)
# E[M(a,Y)^2|clean] summed directly over the noisy letter Y, for a
# specific clean letter (index 0 = a, index 1 = a fixed letter != a).
def e_sq(clean_idx):
    tot = Fr(0)
    for y in range(4):
        p = Fr(19, 20) if y == clean_idx else Fr(1, 60)
        mval = Fr(59, 56) if y == 0 else Fr(-1, 56)
        tot += p * mval * mval
    return tot
assert e_sq(0) == Fr(3307, 3136)
assert e_sq(1) == Fr(59, 3136)
vals = [Fr(59, 56) * Fr(59, 56), Fr(59, 56) * Fr(-1, 56), Fr(-1, 56) * Fr(-1, 56)]
assert sorted(set(vals)) == [Fr(-59, 3136), Fr(1, 3136), Fr(3481, 3136)]
assert max(vals) - min(vals) == Fr(3540, 3136) < 2
assert Fr(3307, 3136) ** 2 < 4
# ln2 bracket, atanh series with N=10 (independent of the shipped N=7).
Nser = 10
partial = sum(Fr(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(Nser + 1))
ln2_low = 2 * partial
tail = 2 * Fr(1, 3) ** (2 * Nser + 3) / (2 * Nser + 3) * Fr(9, 8)
ln2_high = ln2_low + tail
assert Fr(69, 100) < ln2_low and ln2_high < Fr(7, 10)
assert ln2_low > Fr(1, 2)
ok("[A] KM=I, lambda^2=196/225, alpha^9<17/10, E[M^2] recomputed by summing "
   "over Y, lag values/range, 69/100<ln2<7/10 (exact)")

# ---------------------------------------------------------------- [B]
# ceil(log2) auxiliary bounds on samples; the parametric steps are the
# exact recurrences checked next.
for L in range(1, 3001):
    assert ceil_log2(16 * L) <= ceil_log2(L) + 4
    assert ceil_log2(2 * L) <= ceil_log2(L) + 1
# Induction bases and the step identity for 16L<=2^L (L>=8):
# 2^(L+1)-16(L+1) = 2*(2^L-16L) + (16L-16) >= 0 if 2^L>=16L and L>=1... at
# the base L=8 the surplus is 256-128=128>0 and 16L-16>0 for L>=2.
assert 16 * 8 <= 2 ** 8
for L in range(8, 2001):
    assert 2 ** (L + 1) - 16 * (L + 1) == 2 * (2 ** L - 16 * L) + (16 * L - 16)
    assert 16 * L <= 2 ** L
assert 2 * 2 <= 2 ** 2
for L in range(2, 2001):
    assert ceil_log2(2 * L) <= L
    assert ceil_log2(16 * L) <= L or L < 8
for L in range(18, 3001):
    assert 7 + ceil_log2(16 * L) <= 3 * L          # T_B^max<=L equivalent form
# Gate algebra: tau_B numerator bound and tau_B<=1/500 above the gate.
for u in (3, 4, 5, 10, 100, 1000):
    assert 4 <= 2 * u
    for L in (18, 19, 64, 1000, 10 ** 6):
        cL = ceil_log2(L)
        assert u + 4 + ceil_log2(16 * L) <= 2 * (u + cL + 3)
assert Fr(128, 10 ** 7 * 18) < Fr(1, 500 ** 2)
assert Fr(8) + Fr(4, 3) * Fr(1, 500) < 9          # Bernstein denominator <9
assert Fr(64, 9) > Fr(7, 10)                       # > ln2 upper bound
# Runtime absorption above Gate_W: n>=10^7*L*(u+ceil+3) implies L<=n and
# u<=n/(10^7 L); check the integer forms on samples satisfying the gate.
for (L, u) in [(18, 3), (18, 100), (1000, 3), (10 ** 5, 7)]:
    nmin = 10 ** 7 * L * (u + ceil_log2(L) + 3)
    assert L <= nmin and 10 ** 7 * L * u <= nmin
    assert L * L <= nmin * L                       # O(L^2) preprocessing <=O(nL) shape
    assert L <= nmin * L                           # primitivity O(L^2) likewise (L^2<=nL since L<=n)
# Boundary exact comparison identity, tested on deterministic integer tuples:
# |Acc/(3136 n) - Cnt/L| <= tau  <=>  |Acc*L-3136*n*Cnt|^2 <= 3136^2 L^2 n * (64T)
# where tau^2 = 64T/n, T=u+4+ceil(log2(16L)) a positive integer.
for (Acc, n, Cnt, L, T) in [(0, 1, 0, 18, 10), (3481, 5, 3, 18, 7),
                            (-59 * 7, 11, 17, 100, 13), (12345, 1000, 999, 1000, 20)]:
    lhs = abs(Acc * L - 3136 * n * Cnt) ** 2
    rhs = 3136 ** 2 * L * L * n * 64 * T
    rat = (Fr(Acc, 3136 * n) - Fr(Cnt, L)) ** 2 <= Fr(64 * T, n)
    assert rat == (lhs <= rhs)
# Completeness union-bound arithmetic over 16(L-1) boundary components.
for u in range(3, 50):
    assert Fr(1, 2 ** (u + 1)) + Fr(1, 2 ** (u + 2)) <= Fr(1, 2 ** u)
for L in (18, 19, 100, 10 ** 6):
    assert 16 * (L - 1) < 16 * L
    C = ceil_log2(16 * L)
    assert 2 ** C >= 16 * L                          # 2^-C <= 1/(16L)
ok("[B] gate/tau_B algebra, 16L<=2^L and 2L<=2^L induction recurrences, "
   "runtime absorption shapes, boundary comparison identity, union-bound "
   "arithmetic (exact)")

# ---------------------------------------------------------------- [C]
CW = 1 << 60
KAPPA = Fr(1, 10 ** 9)
LN2LO = Fr(69, 100)
assert Fr(8750, 52500) == Fr(1, 6)                   # K0/52500 = ln2/6 exactly
for u in range(3, 200):
    assert 3 * (u - 2) >= u                          # (u-2)/2 >= u/6
    assert 8 * u >= 6 * (u + 1)                      # exponent: 8u/6>=u+1 for u>=3
    assert 19 * (u - 3) >= 0                         # G=6u+19<=37u/3 form
    assert Fr(6 * u + 19, 8) >= Fr(7, 10) * (u + 1)  # median exponent
# Threshold constants, each re-derived from CW*kappa and ln2>=69/100.
assert CW * KAPPA >= 8                               # generic exponent
assert CW * 69 > 1568 * 100 * 10 ** 9                # letter tau<=gamma/2
assert CW * 69 >= 2368 * 100 * 10 ** 9               # letter per-group<=1/4
assert CW * 69 > 300 * 100 * 10 ** 9                 # LIN9 term1, boundary
assert CW * 59 * 69 >= 2048 * 2700 * 100 * 10 ** 9    # UM threshold
assert Fr(40000 * 52500 * 4, 9 * CW) < Fr(1, 2)      # LIN9 term2 at T_w/L<=4/9
assert Fr(2, 18) + Fr(1, 3) == Fr(4, 9)              # T_w/L endpoint at L=18
# Internal constant identities of Section 6.
assert Fr(59, 3600) * 8 == Fr(59, 450)               # UM sigma chain numerator
assert Fr(196 * 6, 1) == 1176 and 1176 * Fr(4, 3) == 1568   # letter chain
assert 48 * Fr(37, 3) == 592                         # letter per-group chain
assert 40000 * 52500 == 21 * 10 ** 8                 # LIN9 term2 coefficient
assert Fr(1, 1024) * 256 * 4 == 1                    # UM/LIN9 threshold normalisations (sample form)
ok("[C] Theorem R constants re-derived: 8750/52500=1/6, (u-2) step, "
   "CW=2^60 kappa=1/10^9 against every case-(i)-(iv) inequality (exact)")

# ---------------------------------------------------------------- [D]
K0UP = 8750 * 7 // 10
assert K0UP == 6125
assert Fr(1, 125000 * K0UP) > KAPPA                  # letter-large ratio
assert Fr(392, 225 * K0UP) > KAPPA                   # UM ratio
assert Fr(1, 33 * K0UP) > KAPPA                      # boundary-good ratio
assert 250 * 250 * 2 == 125000
for L in range(2, 500):
    assert 125000 * L >= 18                          # 1/(18L^2)>=1/(125000L^3)
    assert Fr(8, 5) ** 2 <= L ** 3                   # sigma^2<=1/(20L) input, L>=2
assert min(Fr(19, 20) * Fr(1, 20), Fr(1, 60) * Fr(59, 60)) == Fr(59, 3600)
assert max(Fr(19, 20) * Fr(1, 20), Fr(1, 60) * Fr(59, 60)) == Fr(19, 400)
for L in range(18, 500):
    assert 40 <= 3 * L                               # denom<=1/(8L) step
    # Phi_UM value identity at gamma=lambda/(Lh), sigma^2=1/(20L), sample h=L+1
    h = L + 1
    gam = lam / Fr(L * h)
    phi_at = (gam / 2) ** 2 / (Fr(1, 10 * L) + lam / Fr(3 * L * h))
    assert phi_at >= 2 * lam * lam / Fr(L * h * h)
# Phi_UM increasing in gamma and Phi_BND increasing in gamma, on exact grids.
def phi_um(g, s2):
    return (g / 2) ** 2 / (2 * s2 + g / 3)
grid = [Fr(i, 1000) for i in range(1, 200)]
vals_um = [phi_um(g, Fr(1, 37)) for g in grid]
assert all(vals_um[i] < vals_um[i + 1] for i in range(len(vals_um) - 1))
def phi_bnd(g):
    return (g / 2) ** 2 / (8 + Fr(2, 3) * g)
vals_b = [phi_bnd(g) for g in grid]
assert all(vals_b[i] < vals_b[i + 1] for i in range(len(vals_b) - 1))
for h in range(19, 2000):
    assert 32 + Fr(8, 3 * h) <= 33                   # Phi_BND>=1/(33h^2) at gamma=1/h
ok("[D] (FEAT) ratios letter/UM/boundary >kappa with K0<=6125; sigma^2 "
   "inputs; Phi_UM/Phi_BND monotone on grids (exact)")

# ---------------------------------------------------------------- [E]
def prim_binary(n):
    out = []
    for mask in range(1 << n):
        w = ''.join('C' if (mask >> (n - 1 - i)) & 1 else 'A' for i in range(n))
        if is_primitive(w):
            out.append(w)
    return out

def window_counter(X, L):
    X2 = X + X
    return Counter(X2[i:i + L] for i in range(len(X)))

for (L, h) in [(4, 5), (4, 6), (5, 7), (6, 8), (6, 9)]:
    gs = prim_binary(L)
    Ss = prim_binary(h)
    cg = {g: window_counter(g, L) for g in gs}
    cs = {S: window_counter(S, L) for S in Ss}
    for S in Ss:
        scaled_S = {w: c * L for w, c in cs[S].items()}
        for g in gs:
            scaled_g = {w: c * h for w, c in cg[g].items()}
            assert scaled_S != scaled_g, (L, h, S, g)
# Primitive length-n binary words (n<=12) have distinct (n-1)-mers.
for n in range(2, 13):
    for w in prim_binary(n):
        assert distinct_kmers(w, n - 1), w
ok("[E] window laws of primitive pairs always differ (finite); primitive "
   "binary words n<=12 have distinct (n-1)-mers (exact)")

# ---------------------------------------------------------------- [F]
def hier(k):
    d = k + 1
    q1, q2 = d, 2 * d
    M = 4 * k + 8
    Q = ''.join('C' if i == q2 else 'A' for i in range(M))
    P = ''.join('C' if i == q1 else 'A' for i in range(M))
    return d, q1, q2, M, Q, P

def hier_decoder(S, L, k, W):
    """Section 4.2 decoder of the audited hierarchy note, on window W."""
    h = len(S)
    d, q1, q2, M, Q, P = hier(k)
    cstar = (h - M) + q1
    mstar = (h - M) + q2
    coffs = [i for i, ch in enumerate(W) if ch == 'C']
    spacings = [(coffs[i + 1] - coffs[i], coffs[i]) for i in range(len(coffs) - 1)]
    for sp, j in spacings:
        if sp == M - d:
            return (cstar - (j + M - d)) % h
    for sp, j in spacings:
        if sp == M + d:
            return (cstar - j) % h
    rho = coffs[0] % M
    if W[rho] == 'A':
        return (mstar - rho) % h
    # case (3C): unique c_s in [mstar-M, cstar] with the required residue
    phase = (q2 - rho - 1) % M
    cand = [c for c in range(mstar - M, cstar + 1) if c % M == phase]
    assert len(cand) == 1, cand
    return (cand[0] - (L - 1)) % h

for (k, a) in [(1, 3), (2, 3), (3, 3), (5, 3), (8, 3), (8, 4), (20, 3)]:
    d, q1, q2, M, Q, P = hier(k)
    S = Q * a + P
    g = Q * (a - 1) + P
    L, h = len(g), len(S)
    assert boundary_delta(S, g, d, 'C', 'C') == Fr(1, h), (k, a)
    assert boundary_delta(S, g, d, 'A', 'C') == Fr(-1, h), (k, a)
    assert boundary_delta(S, g, d, 'C', 'A') == Fr(-1, h), (k, a)
    assert boundary_delta(S, g, d, 'A', 'A') == Fr(1, h), (k, a)
    for s in range(1, k + 1):
        for x in 'ACGT':
            for y in 'ACGT':
                assert boundary_delta(S, g, s, x, y) == 0, (k, a, s, x, y)
    for m in range(1, k + 1):
        assert kmer_freq(S, m) == kmer_freq(g, m), (k, a, m)
    assert is_primitive(S) and is_primitive(g)
    assert distinct_kmers(S, L - 1)
    assert W_block_brute(S, L) == Fr(4 * d, h), (k, a)
    for r in range(h):
        W = cyclic_window(S, r, L - 1)
        assert hier_decoder(S, L, k, W) == r, (k, a, r)
    print(f"    NUMERIC-INT hier k={k} a={a}: L={L} h={h} Delta_d(C,C)=1/{h} (exact)")
ok("[F] hierarchy lag-(k+1) gap, orders/lags<=k, distinct mers, W_block, "
   "and full decoder recovery at samples (exact)")

for k in (1, 2, 3, 8, 20):
    d, q1, q2, M, Q, P = hier(k)
    coeff = Fr(196, 225) ** 2 * 62500 * 16 * d * d / M
    ak = max(3, coeff.numerator // coeff.denominator + 1, 70000 * (2 * k + 7))
    assert Fr(ak) > coeff
    L, h = ak * M, (ak + 1) * M
    ratio2 = (lam * lam * Fr(4 * d, h)) ** 2 * 62500 * L
    assert ratio2 == coeff * ak / (ak + 1) ** 2 < 1
    print(f"    NUMERIC-INT hier k={k}: a_k={ak} letter-ratio^2={ratio2} (exact Fraction<1)")
ok("[F] hierarchy a_k letter inequality at sample k (exact)")

# ---------------------------------------------------------------- [G]
ESTAR_Q = ('CCACCCCCCAACAAACAAAAACCCCACCCAAACAAAACCCCCACCCAACACAACCACCCACCCAAACACC'
           'ACAAAAACAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAA'
           'ACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAA'
           'CCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCC'
           'ACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAA'
           'CCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCC'
           'ACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')
MI_Q = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACC'
        'ACAAAAACAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAA'
        'ACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAA'
        'CCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCC'
        'ACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAA'
        'CCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCC'
        'ACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')

def occ_starts(word, pat):
    return [i for i in range(len(word) - len(pat) + 1) if word[i:i + len(pat)] == pat]

def marker_decode_with_Q(Q, S, L, W):
    h = len(S)
    M0 = 490
    Kmark = Q[54:78]
    d_off = W.find(Kmark)
    assert d_off >= 0
    rmod = (54 - d_off) % M0
    p1 = (h - M0) + 20
    p2 = p1 + 17
    site1 = [(20 - rmod) % M0 + t * M0 for t in range(4)]
    site1 = [o for o in site1 if o < len(W)]
    for o in site1:
        if W[o] == 'C':
            return (p1 - o) % h
    site2 = [(37 - rmod) % M0 + t * M0 for t in range(4)]
    site2 = [o for o in site2 if o < len(W)]
    for o in site2:
        if W[o] == 'A':
            return (p2 - o) % h
    phase = (rmod - 1) % M0
    cand = [c for c in range(p2 - M0, p1 + 1) if c % M0 == phase]
    assert len(cand) == 1, cand
    return (cand[0] - (L - 1)) % h

for name, Q, Fexp in [('estar', ESTAR_Q, 131), ('mi', MI_Q, 120)]:
    assert len(Q) == 490 and set(Q) <= {'A', 'C'}, name
    assert Q[20] == 'A' and Q[37] == 'C' and Q[3] == 'C' and Q[54] == 'C', name
    Pl = list(Q)
    Pl[20], Pl[37] = 'C', 'A'
    P = ''.join(Pl)
    assert [i for i in range(490) if Q[i] != P[i]] == [20, 37], name
    Kmark = Q[54:78]
    for W2 in (Q + Q, Q + P, P + Q):
        occ = occ_starts(W2, Kmark)
        assert occ and all(o % 490 == 54 for o in occ), (name, occ[:5])
    Fcc = sum(1 for o in range(490) if o not in (3, 20, 37)
              and Q[o] == 'C' and Q[(o + 17) % 490] == 'C')
    assert Fcc == Fexp, (name, Fcc)
    for a in (2, 3, 4):
        S = Q * a + P
        g = Q * (a - 1) + P
        L, h = len(g), len(S)
        cg17 = lag_counts(g, 17).get(('C', 'C'), 0)
        cs17 = lag_counts(S, 490 + 17).get(('C', 'C'), 0)
        assert cg17 == a * Fcc + a and cs17 == (a + 1) * Fcc + a + 2, (name, a)
        assert boundary_delta(S, g, 17, 'C', 'C') == Fr(1, h), (name, a)
        if a <= 3:
            for s in range(1, 9):
                for x in 'ACGT':
                    for y in 'ACGT':
                        assert boundary_delta(S, g, s, x, y) == 0, (name, a, s, x, y)
            assert is_primitive(S) and is_primitive(g)
            assert distinct_kmers(S, L - 1)
            assert W_block_brute(S, L) == Fr(68, h), (name, a)
            for r in range(h):
                W = cyclic_window(S, r, L - 1)
                assert marker_decode_with_Q(Q, S, L, W) == r, (name, a, r)
        print(f"    NUMERIC-INT {name} a={a}: L={L} h={h} F_CC={Fcc} "
              f"C_g(17;CC)={cg17} C_S={cs17} Delta17=1/{h} (exact)")
    ok(f"[G] {name} template: sites, marker, lag-17 gap/counts, lags<=8 zero, "
       f"W_block=68/h, distinct mers, marker decoder (exact)")

# estar-only: orders 1,9 and radius-8 neighbourhoods.
Q = ESTAR_Q
Pl = list(Q)
Pl[20], Pl[37] = 'C', 'A'
P = ''.join(Pl)
for a in (2, 3):
    S = Q * a + P
    g = Q * (a - 1) + P
    for m in (1, 9):
        assert kmer_freq(S, m) == kmer_freq(g, m), (a, m)
ok("[G] estar orders 1 and 9 agree at a=2,3 (exact)")
for t in range(-8, 9):
    if t != 0:
        assert ESTAR_Q[20 + t] == ESTAR_Q[37 + t], t
ok("[G] estar radius-8 neighbourhoods of sites 20/37 identical (exact)")

def estar_ratio2(a):
    L = 490 * a
    h = 490 * (a + 1)
    return (lam * lam * Fr(68, h)) ** 2 * 62500 * L

const_estar = (lam * lam) ** 2 * 68 ** 2 * 62500 / 490
for a in (2, 3, 10, 447555, 447556):
    assert estar_ratio2(a) == const_estar * Fr(a, (a + 1) ** 2), a
assert estar_ratio2(447556) < 1 <= estar_ratio2(447555)
print(f"    NUMERIC-INT estar a0=447556: ratio^2={estar_ratio2(447556)} (exact Fraction<1)")
ok("[G] estar a0=447556 letter threshold minimal, ratio^2~a/(a+1)^2 (exact)")

# ---------------------------------------------------------------- [H]
def defect_word(n, starts):
    w = [('A' if i % 2 == 0 else 'C') for i in range(n)]
    for d0 in starts:
        for j, ch in enumerate('AACC'):
            w[(d0 + j) % n] = ch
    return ''.join(w)

for b in (22, 40, 62):
    L, h = 2 * b, 3 * b
    Sb = defect_word(h, [0, b - 2, 2 * b - 2])
    Tb = defect_word(L, [0, b - 2])
    assert boundary_delta(Sb, Tb, 1, 'A', 'A') == Fr(1, h), b
    assert boundary_delta(Sb, Tb, 1, 'C', 'C') == Fr(1, h), b
    assert boundary_delta(Sb, Tb, 1, 'A', 'A') + boundary_delta(Sb, Tb, 1, 'C', 'C') == Fr(2, 3 * b)
    assert is_primitive(Sb) and is_primitive(Tb)
    assert distinct_kmers(Sb, L - 1), b
    print(f"    NUMERIC-INT defect b={b}: L={L} h={h} Delta_1(A,A)=Delta_1(C,C)=1/{h} (exact)")
ok("[H] defect family lag-1 gaps 1/h, distinct (L-1)-mers (exact)")

# ---------------------------------------------------------------- [I]
assert (1 << 44) <= CW
assert 25 * CW <= (1 << 65)
assert 6 * 10 ** 15 < (1 << 65)
assert 3 * 10 ** 7 >= 10 ** 6
# Abstract route check (definitions only, no word pair): with h=200,
# gamma=1/(2h)<1/h, T_B=10, L=100, Phi_BND/T_B already exceeds
# kappa * (K0 L/h^4) (the cap in M<=cap), hence exceeds kappa*M for
# every D_B.  This shows only that the sub-1/h boundary term is not
# excluded by the *definitions* of R_W and Phi_eff; no word pair in
# R_W with these values is constructed.
_h, _L, _gam, _TB = 200, 100, Fr(1, 400), 10
_phi_b = (_gam / 2) ** 2 / (8 + Fr(2, 3) * _gam) / _TB
_cap = 8750 * Fr(69, 100) * _L / (_h ** 4)
assert _gam < Fr(1, _h) and _phi_b >= KAPPA * _cap
ok("[I] 2^65 bookkeeping; abstract sub-1/h boundary route not excluded "
   "by definitions alone (exact rational example, no pair claimed)")

print("OK: all whole-read audit checks passed")
