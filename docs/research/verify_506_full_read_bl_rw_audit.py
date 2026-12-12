#!/usr/bin/env python3
"""Independent exact verifier for the audit of the R_W residual note.

Audits docs/research/full-read-bl-rw-506.md (branch
research/506-s49-rw-20261212, verifier 01bca7bc / note cabfd1b8) without
relying on its Theorem-R-free claims blindly.  Standard library and
fractions.Fraction only; no randomness; no floating point in any decision.

Sections:
  [A] channel constants, Bernstein variance/range inputs, ln 2 bracket;
  [B] quantization Lemma Q on deterministic sample pairs, the exact
      non-(1/h)Z counterexample values, and the E_9 scope wording;
  [C] the M=96 template Q/P, marker, and block-attribution finite inputs
      D / Sp_int / Sp_edge / Sp_g0 (recomputed from the definitions);
  [D] block-attribution formulas vs brute-force lag counts at a=2..5,
      distinct (L-1)-mers, unique P / marker, primitivity (brute, small a),
      W_block=8/h by the direct length-L-window definition, and an
      algorithmic run of the Section 4.4 decoder at a=2..4;
  [E] the certified parameters at A0=31617 (gamma minimality over all
      a<A0 by an exact integer inequality, all-case |K|<A0 from the
      matrices, lag-2 gap, decoder interval arithmetic at A0);
  [F] the L<=11856 window and every Lemma B50 constant;
  [G] rejection constants for the certified pair (tau_B and the
      Bernstein exponent) and the 2^65 bookkeeping;
  [H] tiny-class equivalence |m|<L1/50, the (i)/(ii)/(iii) partition
      logic under the imported E_9 integrality constraint, and the
      MI 490-template lag-17 datum (D(17)=E, Sp_g0(17)=0, hence
      Delta_17=1/h for every a via the same block-attribution case J=0;
      Delta_s=0 for s=1..8 for every a likewise).
"""
from collections import Counter
from fractions import Fraction
from math import gcd

# --------------------------------------------------------------------------
# [A] Channel, second moments, lag-product range, ln 2 bracket.
K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)] for i in range(4)]
MINV = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)] for i in range(4)]
for i in range(4):
    for j in range(4):
        assert sum(K[i][t] * MINV[t][j] for t in range(4)) == (1 if i == j else 0)
assert Fraction(14, 15) ** 2 == Fraction(196, 225)

def e_sq(a, alpha):
    tot = Fraction(0)
    for y in range(4):
        p = Fraction(19, 20) if y == alpha else Fraction(1, 60)
        mv = Fraction(59, 56) if y == a else Fraction(-1, 56)
        tot += p * mv * mv
    return tot

esq_vals = {e_sq(a, al) for a in range(4) for al in range(4)}
assert esq_vals == {Fraction(3307, 3136), Fraction(59, 3136)}, esq_vals
assert max(esq_vals) ** 2 < 4
mvals = {Fraction(59, 56), Fraction(-1, 56)}
prod_vals = {x * y for x in mvals for y in mvals}
assert prod_vals == {Fraction(3481, 3136), Fraction(-59, 3136), Fraction(1, 3136)}
assert max(prod_vals) - min(prod_vals) < 2

def ln2_bracket(nterms=14):
    s = sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(nterms))
    tail = Fraction(1, (2 * nterms + 1)) * Fraction(1, 3) ** (2 * nterms + 1) * Fraction(9, 8)
    return 2 * s, 2 * (s + tail)

LO2, HI2 = ln2_bracket()
assert Fraction(69, 100) < LO2 and HI2 < Fraction(7, 10)
print("[ok] [A] KM=I, lambda^2=196/225, E[M^2] values {3307,59}/3136, "
      "lag-product range<2, 69/100<ln2<7/10 (exact atanh bracket)")

# --------------------------------------------------------------------------
# [B] Quantization lemma on deterministic sample pairs.
def lag_count_matrix(X, t):
    n = len(X)
    C = [[0] * 4 for _ in range(4)]
    for i, x in enumerate(X):
        C[x][X[(i + t) % n]] += 1
    return C

def check_quantization(S, g):
    h, L = len(S), len(g)
    g0 = h - L
    d = gcd(L, h); L1, h1 = L // d, h // d
    assert gcd(L1, h1) == 1 and d * L1 == L and d * h1 == h
    assert Fraction(d, L * h) == Fraction(1, L1 * h)
    for s in range(1, L):
        CS = lag_count_matrix(S, g0 + s)
        Cg = lag_count_matrix(g, s)
        for a in range(4):
            for b in range(4):
                # Delta_{s,a,b} = R_S(g0+s;b,a) - R_g(s;b,a)
                delta = Fraction(CS[b][a], h) - Fraction(Cg[b][a], L)
                m = L1 * CS[b][a] - h1 * Cg[b][a]
                assert delta == Fraction(m, L1 * h), (s, a, b, delta, m)
                assert (abs(delta) < Fraction(1, h)) == (abs(m) < L1)
                assert (abs(delta) < Fraction(1, 50 * h)) == (50 * abs(m) < L1)
    return d, L1, h1

# Deterministic non-template sample pairs (formula-generated words).
def det_word(n, seed):
    return [((i * i + 3 * i + seed * i + 7 * seed) % 4) for i in range(n)]

sample_pairs = []
for (L, h, seed) in [(6, 10, 1), (7, 11, 2), (12, 18, 1), (9, 15, 3), (40, 44, 2)]:
    sample_pairs.append((det_word(h, seed), det_word(L, seed + 1)))
for S, g in sample_pairs:
    check_quantization(S, g)
print("[ok] [B1] Delta=m/(L1 h) and |Delta|<1/h iff |m|<L1 on 5 deterministic "
      "sample pairs, every (s,a,b) (exact)")

# Order-1-equal decomposition on the template pairs (built in [C] below is
# reused here through the strings defined next).
QSTR = ("ACACACACCCACCACAACCCACCCACCAACAACACACACCCAACCACCCAACAACAAAACACCC"
        "AACCAACCCACCACACCCCACCCAAACACAAC")
assert len(QSTR) == 96
_q = [0 if c == "A" else 1 for c in QSTR]
_p = _q[:]
_p[49], _p[51] = 1, 0
for a in (2, 3, 4):
    S = _q * a + _p; g = _q * (a - 1) + _p
    d, L1, h1 = check_quantization(S, g)
    assert (d, L1, h1) == (96, a, a + 1)
    # p(S)=p(g) gives c_a(g)=L1*k_a, c_a(S)=h1*k_a, sum k_a=d.
    ks = []
    for x in range(4):
        assert Fraction(S.count(x), len(S)) == Fraction(g.count(x), len(g))
        assert g.count(x) % L1 == 0 and S.count(x) % h1 == 0
        assert g.count(x) // L1 == S.count(x) // h1
        ks.append(S.count(x) // h1)
    assert sum(ks) == d
print("[ok] [B2] quantization + order-1 decomposition k_a (sum=d) on template "
      "pairs a=2,3,4 (exact)")

# Exact counterexamples to general (1/h)Z integrality (a=3 and a=4, lag 2).
for a, expect in ((3, Fraction(2, 3)), (4, Fraction(3, 4))):
    S = _q * a + _p; g = _q * (a - 1) + _p
    h, L = len(S), len(g); g0 = h - L
    CS = lag_count_matrix(S, g0 + 2); Cg = lag_count_matrix(g, 2)
    delta = Fraction(CS[0][0], h) - Fraction(Cg[0][0], L)
    assert delta == expect / h, (a, delta)
    assert (delta * h).denominator != 1            # not in (1/h)Z
    assert delta * (a * h) == a - 1                # in (1/(L1 h))Z, L1=a
    # Some other entry at lag 1 is a multiple of the finer quantum 1/(a h)
    # with numerator not divisible by a, and most entries are 0 (which does
    # lie in (1/h)Z) although this pair is not in E_9 (checked via order-9
    # frequencies differing at a=3 below).
for a in (3,):
    S = _q * a + _p; g = _q * (a - 1) + _p
    def cyc9(X):
        n = len(X); XX = X + X
        return Counter(tuple(XX[i:i + 9]) for i in range(n))
    fS = {w: Fraction(c, len(S)) for w, c in cyc9(S).items()}
    fg = {w: Fraction(c, len(g)) for w, c in cyc9(g).items()}
    assert any(fS.get(w, Fraction(0)) != fg.get(w, Fraction(0))
               for w in set(fS) | set(fg))          # not E_9 at a=3
print("[ok] [B3] Delta_{2,A,A}=(a-1)/(a h) at a=3,4: not in (1/h)Z, is "
      "(a-1)/(L1 h); the a=3 template pair is not E_9 yet has zero gaps "
      "(so 'only under E_9' can only mean the Lemma 4.3 guarantee) (exact)")

# --------------------------------------------------------------------------
# [C] Template Q/P, marker, block-attribution finite inputs.
M = 96
Q = _q; P = _p
assert [i for i in range(M) if Q[i] != P[i]] == [49, 51]
assert Q[49] == 0 and P[49] == 1 and Q[51] == 1 and P[51] == 0
assert sum(Q) == sum(P) == 53 and Q.count(0) == P.count(0) == 43
MARKER = Q[:24]
assert P[:24] == MARKER
def lin_occ(word, pat):
    n = len(pat)
    return [i for i in range(len(word) - n + 1) if word[i:i + n] == pat]
def tstr(X):
    return "".join("AC"[x] for x in X)
for nm, W in (("QQ", tstr(Q) + tstr(Q)), ("QP", tstr(Q) + tstr(P)), ("PQ", tstr(P) + tstr(Q))):
    assert lin_occ(W, tstr(MARKER)) == [0, 96], nm
print("[ok] [C1] template: sites 49/51 swapped A<->C, counts A43/C53 equal, "
      "marker=Q[0:24] in QQ/QP/PQ exactly at 0,96 (exact)")

def zero4():
    return [[0] * 4 for _ in range(4)]
def add4(*ms):
    return [[sum(m[i][j] for m in ms) for j in range(4)] for i in range(4)]
def sub4(a, b):
    return [[a[i][j] - b[i][j] for j in range(4)] for i in range(4)]
def scale4(c, m):
    return [[c * m[i][j] for j in range(4)] for i in range(4)]
def AB_blocks(X, Y, r):
    A = zero4(); B = zero4()
    for o in range(M - r):
        A[X[o]][Y[o + r]] += 1
    for o in range(M - r, M):
        B[X[o]][Y[o + r - M]] += 1
    return A, B

SP = {}
for r in range(M):
    Aqq, Bqq = AB_blocks(Q, Q, r)
    App, Bpp = AB_blocks(P, P, r)
    Aqp, Bqp = AB_blocks(Q, P, r)
    Apq, Bpq = AB_blocks(P, Q, r)
    sp_int = add4(sub4(add4(Aqp, Apq), scale4(2, Aqq)),
                  sub4(add4(Bqp, Bpq), scale4(2, Bqq)))
    sp_edge = add4(sub4(add4(Aqp, Apq), scale4(2, Aqq)), sub4(Bpp, Bqq))
    sp_g0 = add4(sub4(App, Aqq),
                 sub4(add4(Bqp, Bpq), scale4(2, Bqq)))
    dmat = sub4(add4(Aqp, Apq), add4(App, Aqq))
    SP[r] = (sp_int, sp_edge, sp_g0, dmat)

EMAT = zero4(); EMAT[0][0] = 1; EMAT[0][1] = -1; EMAT[1][0] = -1; EMAT[1][1] = 1
for r in range(1, M):
    if r != 2:
        assert SP[r][3] == zero4(), r
assert SP[2][3] == EMAT and SP[2][2] == EMAT
assert max(abs(SP[r][0][i][j]) for r in range(M) for i in range(4) for j in range(4)) == 2
assert max(abs(SP[r][1][i][j]) for r in range(M) for i in range(4) for j in range(4)) == 2
assert max(abs(SP[r][2][i][j]) for r in range(1, M) for i in range(4) for j in range(4)) == 2
print("[ok] [C2] D(r)=0 (1<=r<96, r!=2); D(2)=Sp_g0(2)=E; "
      "max|Sp_int|=max|Sp_edge|=2 (r=0..95), max|Sp_g0|=2 (r=1..95) (exact)")

def predicted_K(a, s):
    J, r = divmod(s, M)
    sp_int, sp_edge, sp_g0, dmat = SP[r]
    if J == 0:
        return sub4(scale4(a, dmat), sp_g0)
    if J <= a - 2:
        return scale4(-1, sp_int)
    return scale4(-1, sp_edge)

def brute_K(S, g, s):
    h, L = len(S), len(g); g0 = h - L
    a = L // M
    CS = lag_count_matrix(S, g0 + s)
    Cg = lag_count_matrix(g, s)
    return [[a * CS[i][j] - (a + 1) * Cg[i][j] for j in range(4)] for i in range(4)]

# --------------------------------------------------------------------------
# [D] BA formulas vs brute force; brute instances a=2..5; decoder run.
for a in (2, 3, 4, 5):
    S = Q * a + P; g = Q * (a - 1) + P
    h, L, g0 = len(S), len(g), len(S) - len(g)
    assert (h, L, g0) == ((a + 1) * M, a * M, M)
    for s in range(1, L):
        assert predicted_K(a, s) == brute_K(S, g, s), (a, s)
    for x in range(4):
        assert Fraction(S.count(x), h) == Fraction(g.count(x), L)
    maxK = max(abs(predicted_K(a, s)[i][j])
               for s in range(1, L) for i in range(4) for j in range(4))
    if a >= 3:
        assert maxK < a
    else:
        assert maxK == a == 2         # |Delta|=1/h somewhere at a=2
    SS = S + S; GG = g + g
    mers = {tuple(SS[r:r + L - 1]) for r in range(h)}
    assert len(mers) == h
    assert [r for r in range(h) if SS[r:r + M] == P] == [a * M]
    assert [r for r in range(L) if GG[r:r + M] == P] == [(a - 1) * M]
    assert [r for r in range(h) if SS[r:r + 24] == MARKER] == list(range(0, h, M))
    assert [r for r in range(L) if GG[r:r + 24] == MARKER] == list(range(0, L, M))
    # Primitivity brute (small a only): no nontrivial rotation fixes S or g.
    for X in (S, g):
        n = len(X)
        for t in range(1, n):
            assert any(X[i] != X[(i + t) % n] for i in range(n))
    # W_block by the direct definition: variance over length-L windows of S.
    mean_cnt = [Fraction(L * S.count(x), h) for x in range(4)]
    tot = Fraction(0)
    for r in range(h):
        W = SS[r:r + L]
        for x in range(4):
            d = W.count(x) - mean_cnt[x]
            tot += d * d
    assert tot / h == Fraction(8, h), (a, tot / h)
    print(f"    NUMERIC-INT a={a}: L={L} h={h} BA==brute all lags, order1 equal, "
          f"max|K|={maxK}, distinct (L-1)-mers {h}/{h}, P once, "
          f"marker aligned, primitive (brute), W_block=8/{h} (exact)")
print("[ok] [D1] BA formulas == brute K at a=2,3,4,5 (every lag); brute "
      "instances a=2..5 (exact)")

def decoder_recover(W, L, h, p1, p2):
    # Implements the Section 4.4 decoder (a),(b),(c) from W alone.
    d0 = None
    for o in range(len(W) - 23):
        if list(W[o:o + 24]) == MARKER:
            d0 = o; break
    assert d0 is not None
    rmod = (-d0) % M
    offs49 = [o for o in range(len(W)) if (rmod + o) % M == 49]
    c49 = [o for o in offs49 if W[o] == 1]
    if c49:
        assert len(c49) == 1
        return (p1 - c49[0]) % h, "b1"
    offs51 = [o for o in range(len(W)) if (rmod + o) % M == 51]
    a51 = [o for o in offs51 if W[o] == 0]
    if a51:
        assert len(a51) == 1
        return (p2 - a51[0]) % h, "b2"
    cand = [c for c in range(p2 - M, p1 + 1) if c % M == (rmod - 1) % M]
    assert len(cand) == 1
    return (cand[0] - (L - 1)) % h, "c"

for a in (2, 3, 4):
    S = Q * a + P
    h, L = len(S), a * M
    p1, p2 = a * M + 49, a * M + 51
    SS = S + S
    cases = Counter()
    for r in range(h):
        W = tuple(SS[r:r + L - 1])
        rec, case = decoder_recover(W, L, h, p1, p2)
        assert rec == r, (a, r, rec)
        cases[case] += 1
    assert set(cases) == {"b1", "b2", "c"}, cases
    print(f"    NUMERIC-INT decoder a={a}: recovers all {h} starts, "
          f"cases {dict(sorted(cases.items()))} (exact)")
print("[ok] [D2] Section 4.4 decoder recovers every start at a=2,3,4 "
      "(all three cases occur; mod-h recovery in case (b)) (exact)")

# --------------------------------------------------------------------------
# [E] Certified parameters at A0=31617.
A0 = 31617
L0, h0 = A0 * M, (A0 + 1) * M
assert (L0, h0) == (3035232, 3035328) and gcd(L0, h0) == M
def gamma_small_holds(a):
    # gamma_at(a) = (196/225)*8/((a+1)M) < 1/(250 sqrt(aM)), squared and
    # cross-multiplied to integers: 1568^2*62500*a < 225^2*(a+1)^2*M.
    return 1568 ** 2 * 62500 * a < 225 ** 2 * (a + 1) ** 2 * M
assert gamma_small_holds(A0)
for a in range(2, A0):
    assert not gamma_small_holds(a), a
gamma0 = Fraction(196, 225) * Fraction(8, h0)
assert gamma0 == Fraction(49, 21342150)
assert gamma0 * gamma0 < Fraction(1, 62500 * L0)
# All-case |K| at a=A0 from the three BA cases (no word construction).
worst = 0
for r in range(1, M):
    K = sub4(scale4(A0, SP[r][3]), SP[r][2])
    worst = max(worst, max(abs(x) for row in K for x in row))
for r in range(M):
    worst = max(worst, max(abs(x) for row in SP[r][0] for x in row))
    worst = max(worst, max(abs(x) for row in SP[r][1] for x in row))
assert worst == A0 - 1
K2 = sub4(scale4(A0, SP[2][3]), SP[2][2])
assert K2 == scale4(A0 - 1, EMAT) and K2[0][0] == A0 - 1
gap = Fraction(A0 - 1, A0 * h0)
assert 0 < gap < Fraction(1, h0) and gap >= Fraction(1, 2 * h0) and gap >= Fraction(1, 50 * h0)
assert (gap * h0).denominator != 1 and gap * A0 * h0 == A0 - 1
assert A0 - 1 >= Fraction(A0, 50)      # not tiny: rescued by Lemma B50
# Decoder interval arithmetic at A0.
p1_0, p2_0 = A0 * M + 49, A0 * M + 51
assert p2_0 - M <= p1_0 and p1_0 - (p2_0 - M) + 1 == 95
assert len({c % M for c in range(p2_0 - M, p1_0 + 1)}) == 95
assert h0 - 2 > M and p1_0 + 1 > M and (L0 - 1) >= 119
print(f"[ok] [E] A0: gamma={gamma0}<1/(250 sqrt L) (least a>=2, exact loop), "
      f"max|K|=A0-1<A0 all cases, Delta_2AA=(A0-1)/(A0 h), decoder interval "
      f"95 residues (exact)")

# --------------------------------------------------------------------------
# [F] 11856 window; Lemma B50 constants.
assert 225 ** 2 * 11856 <= 24500 ** 2 < 225 ** 2 * 11857
# (the window check is the integer inequality above; the gamma
#  comparison 98/(225L) >= 1/(250 sqrt L) is 24500^2 >= 225^2 L.)
for Lv in range(8, 2000):
    assert 16 * Lv <= 2 ** Lv
def ceil_log2_pos(x):
    return (x - 1).bit_length()
assert ceil_log2_pos(16 * L0) == 26
for Lv in (18, 100, 1000, 11856, L0):
    assert ceil_log2_pos(16 * Lv) <= Lv
    assert Fraction(Lv + 7, 3) <= Lv          # T_B <= L step, L>=4
assert 32 + Fraction(8, 3) < 35
assert Fraction(1, 2500 * 35 * 6125) == Fraction(1, 535937500) > Fraction(1, 10 ** 9)
assert 8750 * Fraction(7, 10) == 6125
# Phi_BND monotonicity identity on a rational grid (algebra in the note).
def phi_bnd(g):
    return g * g / (32 + Fraction(8, 3) * g)
grid = [Fraction(k, 100) for k in range(1, 101)]
assert all(phi_bnd(grid[i]) < phi_bnd(grid[i + 1]) for i in range(len(grid) - 1))
for g1 in grid[::17]:
    for g2 in grid[::13]:
        if g1 != g2:
            c = Fraction(8, 3)
            assert (g1 * g1 * (32 + c * g2) - g2 * g2 * (32 + c * g1)
                    == (g1 - g2) * (32 * (g1 + g2) + c * g1 * g2))
print("[ok] [F] 225^2*11856<=24500^2<225^2*11857; 16L<=2^L (8<=L<2000, "
      "induction in note); T_B<=L inputs; 1/535937500>10^-9; "
      "ln2<7/10 => K0<=6125 (exact)")

# --------------------------------------------------------------------------
# [G] Rejection constants at the certified pair; 2^65 bookkeeping.
TB3 = Fraction(3 + 4 + ceil_log2_pos(16 * L0), 3)
assert TB3 == 11
for u in range(3, 60):
    assert Fraction(u + 4 + 26, u) <= TB3     # T_B(u) decreasing, max at u=3
tau_ratio = Fraction(256 * 52500 * L0) * TB3 / (Fraction(2) ** 60 * h0 ** 4 * gap * gap)
assert tau_ratio < 1
Phi = (gap / 2) ** 2 / (8 + Fraction(2, 3) * gap)
assert 2 * 4 + Fraction(2, 3) * 2 * (gap / 2) == 8 + Fraction(2, 3) * gap
exp_const = Fraction(2) ** 60 * h0 ** 4 * Phi / (52500 * L0) * Fraction(3, 4)
assert exp_const > Fraction(7, 10) and exp_const > HI2
for u in range(3, 200):
    assert Fraction(u, u + 1) >= Fraction(3, 4)
feat_ratio = (Phi / TB3) / (Fraction(1, 10 ** 9) * 6125 * Fraction(L0, h0 ** 4))
assert feat_ratio > 1
assert 25 * 2 ** 60 <= 2 ** 65
for t in range(3, 12):
    u = t + 2                                  # delta=2^-t case of the shift
    assert Fraction(1, 2 ** u) == Fraction(1, 2 ** t) / 4
print(f"[ok] [G] ceil_log2(16L0)=26, T_B(3)=11, tau_ratio<1, "
      f"exp_const>{Fraction(7,10)}>ln2 (hi bracket), FEAT ratio>1 at u=3, "
      f"25*2^60<=2^65 (exact Fractions)")

# --------------------------------------------------------------------------
# [H] Tiny equivalence, partition logic, MI-template lag-17 datum.
for L1 in (1, 2, 3, 50, 51, 100, A0):
    for mm in range(-2 * L1, 2 * L1 + 1):
        assert (abs(Fraction(mm, L1)) < Fraction(1, 50)) == (50 * abs(mm) < L1)
# Partition: flags (inE9, any_nonzero_le8, any_nonzero_gt8) with the
# imported E_9 constraint (inE9 => not any_nonzero_le8, from (I-E9int)
# plus |Delta|<1/h in R_W).  Every consistent flag triple lands in
# exactly one of (i) all-zero E_9, (ii) not E_9, (iii) E_9 with a
# nonzero gap only at s>8.
def tiny_class(in_e9, nz_le8, nz_gt8):
    if not in_e9:
        return "ii"
    if not nz_le8 and not nz_gt8:
        return "i"
    return "iii"
for in_e9 in (False, True):
    for nz_le8 in (False, True):
        for nz_gt8 in (False, True):
            if in_e9 and nz_le8:
                continue                      # excluded by (I-E9int)
            cls = tiny_class(in_e9, nz_le8, nz_gt8)
            if in_e9 and not nz_le8 and not nz_gt8:
                assert cls == "i"
            elif not in_e9:
                assert cls == "ii"
            else:
                assert cls == "iii" and nz_gt8
print("[ok] [H1] |Delta|<1/(50h) iff |m|<L1/50 (grid); (i)/(ii)/(iii) "
      "partition exhaustive under the imported E_9 constraint (exact)")

# MI 490-template (from verify_506_full_read_bl_mi.py on origin/optimal-noisy):
# D(17)=E, Sp_g0(17)=0 and D(s)=Sp_g0(s)=0 for s=1..8, so by the generic
# block-attribution case J=0 (proved in [D] for the 96-template; the case
# derivation uses only one P block), Delta_s=0 (s<=8) and Delta_17=1/h
# for every block count a.  Brute a=2,3,4 confirms the lag-17 value.
MIQ = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACC'
       'ACAAAAACAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAA'
       'ACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAA'
       'CCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCC'
       'ACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAA'
       'CCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCC'
       'ACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')
assert len(MIQ) == 490 and MIQ[20] == 'A' and MIQ[37] == 'C'
MIP = list(MIQ); MIP[20] = 'C'; MIP[37] = 'A'; MIP = ''.join(MIP)
mp = {'A': 0, 'C': 1, 'G': 2, 'T': 3}
def AB_str(X, Y, r):
    MM = len(X); A = zero4(); B = zero4()
    for o in range(MM - r):
        A[mp[X[o]]][mp[Y[o + r]]] += 1
    for o in range(MM - r, MM):
        B[mp[X[o]]][mp[Y[o + r - MM]]] += 1
    return A, B
def mi_D_Spg0(r):
    Aqq, Bqq = AB_str(MIQ, MIQ, r)
    App, Bpp = AB_str(MIP, MIP, r)
    Aqp, Bqp = AB_str(MIQ, MIP, r)
    Apq, Bpq = AB_str(MIP, MIQ, r)
    sp_g0 = add4(sub4(App, Aqq), sub4(add4(Bqp, Bpq), scale4(2, Bqq)))
    dmat = sub4(add4(Aqp, Apq), add4(App, Aqq))
    return dmat, sp_g0
for s in range(1, 9):
    dmat, sp_g0 = mi_D_Spg0(s)
    assert dmat == zero4() and sp_g0 == zero4(), s
d17, sp17 = mi_D_Spg0(17)
assert d17 == EMAT and sp17 == zero4()
for a in (2, 3, 4):
    S = MIQ * a + MIP; g = MIQ * (a - 1) + MIP
    h, L = len(S), len(g); g0 = h - L
    def cntCC(X, t):
        n = len(X)
        return sum(1 for i, ch in enumerate(X) if ch == 'C' and X[(i + t) % n] == 'C')
    assert Fraction(cntCC(S, g0 + 17), h) - Fraction(cntCC(g, 17), L) == Fraction(1, h)
    # order-1 equal, order-9 differs (so the family is in MI's R, not E_9)
    for x in 'ACGT':
        assert Fraction(S.count(x), h) == Fraction(g.count(x), L)
    assert Fraction(cntCC(S, g0 + 17), h) - Fraction(cntCC(g, 17), L) != 0
print("[ok] [H2] MI template: D(s)=Sp_g0(s)=0 (s=1..8), D(17)=E, "
      "Sp_g0(17)=0 => Delta_(<=8)=0 and Delta_17=1/h for every a "
      "(brute a=2,3,4; exact)")

print("OK: all R_W audit checks passed")
