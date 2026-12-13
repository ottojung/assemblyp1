#!/usr/bin/env python3
"""Exact verifier for the whole-read guard note (full-read-bl-wholeread-506.md).

Standard library and fractions only; exact integer/Fraction arithmetic;
no randomness; no floating point anywhere.

Checks:
  [A] eps=1/20 channel constants (K M=I, lambda, alpha^9<17/10,
      E[M^2] match/mismatch, lag-product values/range/Var bound) and a
      rigorous bracket 69/100 < ln 2 < 7/10 (atanh series, exact tail).
  [B] Psi_W gate/threshold design constants: gate conversion shape,
      tau_B <= 1/500 above the gate, ceil(log2) auxiliary bounds on
      sample ranges (parametric inductions are in the note text).
  [C] Reduction constants: C_W=2^60, kappa=1/10^9; every threshold and
      exponent inequality used in the FEAT reduction (Theorem R),
      with ln 2 replaced by 69/100 (lower) or 7/10 (upper) as needed.
  [D] FEAT subclass ratios: letter case (>kappa), UM case and
      boundary-good case all exceed kappa=1/10^9 (exact cross-products
      with K0 <= 8750*7/10 = 6125); sigma^2 <= 1/(20L) algebra input.
  [E] Primitive-candidate lemma finite illustration: no binary
      primitive pair (g,S), L<h<2L in the sample ranges, has equal
      length-L window laws (finite evidence only; proof is in text).
  [F] Hierarchy sparse family (finite instances): boundary lag-(k+1)
      gap = 1/h at (C,C), orders/lags <=k agreement, distinct
      (L-1)-mers, primitivity; a_k letter inequality for sample k.
  [G] The two 490-templates (estar Q and MI Q): sites, Q[3]=Q[54]=C,
      marker occurrences in QQ/QP/PQ, lag-17 gap = 1/h at (C,C) for
      a=2,3, lag<=8 gaps zero, W_block=68/h by brute force, distinct
      (L-1)-mers and primitivity at a=2,3, estar orders 1,9 agree;
      estar letter threshold
      a0=447556 minimality by exact squaring.
  [H] Guard4 defect family finite re-check at b=22,40: boundary
      lag-1 gaps Delta_1(A,A)=Delta_1(C,C)=1/h, distinct (L-1)-mers.
  [I] Small-L and delta-conversion bookkeeping: 2^44 <= 2^60,
      25*2^60 <= 2^65, 6*10^15 < 2^65.
  [J] Dominant-run difference (audit R3): for a deletion pair deleting
      g0 letters from a run of letter X with S-count c_run, the exact
      difference is g0*(h-c_run)/(L*h) != 0; it equals g0/(L*h) only
      if c_run = h-1 (exact word examples).

The all-parameter statements are the proofs in the note; [F]-[H] are
exact finite evidence for the parametric formulas.
"""
from collections import Counter
from fractions import Fraction as Fr

LETTERS = 'ACGT'


def ok(msg):
    print("[ok] " + msg)


def ceil_log2(n):
    assert n >= 1
    return (n - 1).bit_length()


def lagR(X, t):
    n = len(X)
    X2 = X + X
    c = Counter((X2[i], X2[i + t]) for i in range(n))
    return {k: Fr(v, n) for k, v in c.items()}


def delta_boundary(S, g, s, b, a):
    """Delta_{s,a,b} = R_S(g0+s;b,a) - R_g(s;b,a)."""
    h, L = len(S), len(g)
    g0 = h - L
    RS = lagR(S, g0 + s)
    Rg = lagR(g, s)
    return RS.get((b, a), Fr(0)) - Rg.get((b, a), Fr(0))


def is_primitive(X):
    return all(X[i:] + X[:i] != X for i in range(1, len(X)))


def distinct_kmers(X, m):
    X2 = X + X
    return len({X2[i:i + m] for i in range(len(X))}) == len(X)


def kmer_counts(X, m):
    X2 = X + X
    return Counter(X2[i:i + m] for i in range(len(X)))


def W_block_brute(S, L):
    h = len(S)
    g0 = h - L
    S2 = S + S
    # counts of each letter in the length-g0 missing block at each start
    rows = []
    for r in range(h):
        blk = S2[r:r + g0]
        rows.append(tuple(blk.count(ch) for ch in LETTERS))
    means = [Fr(sum(row[i] for row in rows), h) for i in range(4)]
    total = Fr(0)
    for row in rows:
        total += sum((Fr(row[i]) - means[i]) ** 2 for i in range(4))
    return total / h


# ---------------------------------------------------------------- [A]
K = [[Fr(19, 20) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
Minv = [[Fr(59, 56) if i == j else Fr(-1, 56) for j in range(4)] for i in range(4)]
for i in range(4):
    for j in range(4):
        assert sum(K[i][t] * Minv[t][j] for t in range(4)) == (1 if i == j else 0)
lam = Fr(14, 15)
assert lam * lam == Fr(196, 225)
assert Fr(59, 56) ** 9 < Fr(17, 10)
# E[M(w,Y)^2 | clean], match and mismatch cases (exact).
e_match = Fr(59, 56) ** 2 * Fr(19, 20) + 3 * Fr(1, 56) ** 2 * Fr(1, 60)
e_mismatch = Fr(59, 56) ** 2 * Fr(1, 60) + Fr(1, 56) ** 2 * (Fr(19, 20) + 2 * Fr(1, 60))
assert e_match == Fr(3307, 3136) and e_mismatch == Fr(59, 3136)
vals = {Fr(3481, 3136), Fr(-59, 3136), Fr(1, 3136)}
assert max(vals) - min(vals) == Fr(3540, 3136) < 2
assert Fr(3307, 3136) ** 2 < 4
# ln 2 bracket: ln2 = 2*atanh(1/3), atanh x = sum x^{2k+1}/(2k+1).
Nser = 7
partial = sum(Fr(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(Nser + 1))
ln2_low = 2 * partial
# tail k>N: denominators >= 2N+3, geometric ratio 1/9.
tail = 2 * Fr(1, 3) ** (2 * Nser + 3) / (2 * Nser + 3) * Fr(9, 8)
ln2_high = ln2_low + tail
assert ln2_low > Fr(69, 100) and ln2_high < Fr(7, 10)
ok("[A] KM=I, lambda^2=196/225, alpha^9<17/10, E[M^2]={3307,59}/3136, "
   "lag values range<2 Var-bound<4, 69/100<ln2<7/10 (exact)")

# ---------------------------------------------------------------- [B]
# Gate conversion inputs: ln2 > 1/2 (from [A] bracket >69/100).
assert ln2_low > Fr(1, 2)
# ceil(log2(16L)) <= ceil(log2 L)+4 and the tau_B numerator bound, samples.
for L in range(1, 5001):
    assert ceil_log2(16 * L) <= ceil_log2(L) + 4
    assert ceil_log2(2 * L) <= ceil_log2(L) + 1
for u in (3, 4, 5, 10, 100):
    for L in (18, 19, 20, 100, 1000, 10 ** 6):
        cL = ceil_log2(L)
        assert u + 4 + ceil_log2(16 * L) <= 2 * (u + cL + 3)
        # gate shape: u+ceil(log2 L)+3 <= 3(u+ln L) is implied by
        # ceil(log2 L) <= 2 ln L + 1 (ln2>=1/2) and 4 <= 2u+ln L (u>=3);
        # the integer part 4<=2u is checked here.
        assert 4 <= 2 * u
# tau_B <= 1/500 above gate: tau_B^2 <= 128/(10^7 L) <= 128/(10^7*18) < 1/500^2.
assert Fr(128, 10 ** 7 * 18) < Fr(1, 500 ** 2)
# B_w <= L for L>=2 (2L <= 2^L), samples; induction in text.
for L in range(2, 2001):
    assert ceil_log2(2 * L) <= L
# ceil(log2(16L)) <= L for L>=8 samples; T_B^max <= L for L>=18 samples.
for L in range(8, 5001):
    assert ceil_log2(16 * L) <= L
for L in range(18, 5001):
    assert 7 + ceil_log2(16 * L) <= 3 * L
ok("[B] gate conversion inputs (ln2>1/2, ceil-log2 bounds samples), "
   "tau_B<=1/500 above gate, B_w<=L and T_B^max<=L (exact)")

# ---------------------------------------------------------------- [C]
CW = 1 << 60
KAPPA = Fr(1, 10 ** 9)
LN2LO = Fr(69, 100)
# n*M >= CW*u*ln2/6 in both min cases: identity 8750/52500=1/6.
assert Fr(8750, 52500) == Fr(1, 6)
# UM threshold: CW*kappa*59*ln2 >= 2048*2700 (using ln2>=69/100 suffices).
assert CW * 59 * 69 >= 2048 * 2700 * 100 * 10 ** 9
# LIN9 term1 / boundary threshold: CW*kappa*ln2 > 300 (hence >48).
assert CW * 69 > 300 * 100 * 10 ** 9
# LIN9 term2: 2.1e9*(4/9)/CW < 1/2  <=>  2*21*10^8*4 < 9*CW.
assert 2 * 21 * 10 ** 8 * 4 < 9 * CW
# Letter threshold: CW*kappa*ln2 > 1568.
assert CW * 69 > 1568 * 100 * 10 ** 9
# Letter per-group prob <=1/4: CW*kappa*ln2 >= 2368.
assert CW * 69 >= 2368 * 100 * 10 ** 9
# Exponents: CW*kappa >= 8.
assert CW >= 8 * 10 ** 9
# Median lemma: (6u+19)/8 >= (7/10)(u+1) for all u>=0 (coeff+constant).
assert 10 * 6 >= 56 and 10 * 19 >= 56
# Letter group size/rate constants: G=6u+19 <= (37/3)u for u>=3 (19<=19u/3).
assert 19 * 3 <= 19 * 3  # equality at u=3: 6u+19=(37/3)u iff 57=57
assert (6 * 3 + 19) * 3 == 37 * 3
ok("[C] reduction constants C_W=2^60, kappa=1/10^9: UM/LIN9/boundary/letter "
   "threshold and exponent inequalities (exact, ln2 bracket)")

# ---------------------------------------------------------------- [D]
K0UP = 6125  # 8750 * 7/10, an upper bound for K0=8750 ln2
# Letter case1 ratio 1/(125000*K0) > kappa.
assert Fr(1, 125000 * K0UP) > KAPPA
# UM case2 ratio 392/(225*K0) > kappa.
assert Fr(392, 225 * K0UP) > KAPPA
# Boundary-good ratio 1/(33*K0) > kappa.
assert Fr(1, 33 * K0UP) > KAPPA
# sigma^2<=1/(20L) input: (8/5)^2 <= L^3 for L>=2 (400<=250*L^{3/2}).
assert Fr(8, 5) ** 2 <= 8
# Var(X_a/L) lower bound input: min per-position Bernoulli var is 59/3600.
assert min(Fr(19, 20) * Fr(1, 20), Fr(1, 60) * Fr(59, 60)) == Fr(59, 3600)
ok("[D] FEAT subclass ratios > kappa=1/10^9 with K0<=6125; "
   "sigma^2<=1/(20L) and Var>=59/(3600L) inputs (exact)")

# ---------------------------------------------------------------- [E]
def window_counter(X, L):
    X2 = X + X
    return Counter(X2[i:i + L] for i in range(len(X)))


def prim_words(n):
    out = []
    for mask in range(1 << n):
        w = ''.join('C' if (mask >> (n - 1 - i)) & 1 else 'A' for i in range(n))
        if is_primitive(w):
            out.append(w)
    return out


for (L, h) in [(4, 5), (4, 6), (5, 6), (5, 7), (6, 7), (6, 8), (6, 9)]:
    gs = prim_words(L)
    Ss = prim_words(h)
    cg = {g: window_counter(g, L) for g in gs}
    cs = {S: window_counter(S, L) for S in Ss}
    for S in Ss:
        scaled_S = {w: c * L for w, c in cs[S].items()}
        for g in gs:
            scaled_g = {w: c * h for w, c in cg[g].items()}
            assert scaled_S != scaled_g, (L, h, S, g)
ok("[E] binary primitive pairs L<=6<h<2L sampled: window laws always differ "
   "(finite illustration of the text lemma; exact)")

# ---------------------------------------------------------------- [F]
def hier_params(k):
    d = k + 1
    q1 = d
    q2 = 2 * d
    M = 4 * k + 8
    Q = ''.join('C' if i == q2 else 'A' for i in range(M))
    P = ''.join('C' if i == q1 else 'A' for i in range(M))
    return d, q1, q2, M, Q, P


for (k, a) in [(1, 3), (2, 3), (3, 3), (8, 3), (8, 4), (20, 3)]:
    d, q1, q2, M, Q, P = hier_params(k)
    S = Q * a + P
    g = Q * (a - 1) + P
    L, h = len(g), len(S)
    assert delta_boundary(S, g, d, 'C', 'C') == Fr(1, h), (k, a)
    for s in range(1, k + 1):
        for x in 'AC':
            for y in 'AC':
                assert delta_boundary(S, g, s, x, y) == 0, (k, a, s, x, y)
    # orders <=k frequencies agree (cyclic counts per length)
    for m in range(1, k + 1):
        assert {w: Fr(c, h) for w, c in kmer_counts(S, m).items()} == \
               {w: Fr(c, L) for w, c in kmer_counts(g, m).items()}, (k, a, m)
    assert is_primitive(S) and is_primitive(g)
    assert distinct_kmers(S, L - 1), (k, a)
    assert W_block_brute(S, L) == Fr(4 * d, h), (k, a)
    print(f"    NUMERIC-INT hier k={k} a={a}: L={L} h={h} Delta_d(C,C)=1/{h} (exact)")
ok("[F] hierarchy instances: lag-(k+1) gap 1/h, orders/lags<=k agree, "
   "distinct (L-1)-mers, primitive, W_block=4d/h (exact)")

# a_k letter inequality for sample k: ratio^2 = coeff_k * a/(a+1)^2 < 1.
for k in (1, 2, 3, 8, 20):
    d, q1, q2, M, Q, P = hier_params(k)
    coeff = Fr(196, 225) ** 2 * 62500 * 16 * d * d / M
    ak = max(3, coeff.numerator // coeff.denominator + 1, 70000 * (2 * k + 7))
    ak = max(ak, 3)
    L = ak * M
    h = (ak + 1) * M
    ratio2 = (lam * lam * Fr(4 * d, h)) ** 2 * 62500 * L
    assert ratio2 == coeff * ak / (ak + 1) ** 2 < 1, k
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


def occ_list(word, pat):
    return [i for i in range(len(word) - len(pat) + 1) if word[i:i + len(pat)] == pat]


for name, Q in [('estar', ESTAR_Q), ('mi', MI_Q)]:
    assert len(Q) == 490 and set(Q) <= {'A', 'C'}
    assert Q[20] == 'A' and Q[37] == 'C' and Q[3] == 'C' and Q[54] == 'C'
    Pl = list(Q)
    Pl[20] = 'C'
    Pl[37] = 'A'
    P = ''.join(Pl)
    assert [i for i in range(490) if Q[i] != P[i]] == [20, 37]
    Kmark = Q[54:78]
    for nm, W in [('QQ', Q + Q), ('QP', Q + P), ('PQ', P + Q)]:
        occ = occ_list(W, Kmark)
        assert occ and all(o % 490 == 54 for o in occ), (name, nm, occ)
    # common per-block (C,C) lag-17 count F_CC over offsets not in {3,20,37}
    Fcc = sum(1 for o in range(490) if o not in (3, 20, 37)
              and Q[o] == 'C' and Q[(o + 17) % 490] == 'C')
    for a in (2, 3):
        S = Q * a + P
        g = Q * (a - 1) + P
        L, h = len(g), len(S)
        assert delta_boundary(S, g, 17, 'C', 'C') == Fr(1, h), (name, a)
        for s in range(1, 9):
            for x in 'AC':
                for y in 'AC':
                    assert delta_boundary(S, g, s, x, y) == 0, (name, a, s, x, y)
        # parametric count formulas from the note text
        cg17 = sum(1 for i in range(L) if (g + g)[i] == 'C' and (g + g)[i + 17] == 'C')
        cs17 = sum(1 for i in range(h) if (S + S)[i] == 'C' and (S + S)[i + 490 + 17] == 'C')
        assert cg17 == a * Fcc + a and cs17 == (a + 1) * Fcc + a + 2, (name, a)
        assert is_primitive(S) and is_primitive(g)
        assert distinct_kmers(S, L - 1), (name, a)
        if name == 'estar':
            for m in (1, 9):
                assert {w: Fr(c, h) for w, c in kmer_counts(S, m).items()} == \
                       {w: Fr(c, L) for w, c in kmer_counts(g, m).items()}, (name, a, m)
        assert W_block_brute(S, L) == Fr(68, h), (name, a)
        print(f"    NUMERIC-INT {name} a={a}: L={L} h={h} F_CC={Fcc} "
              f"C_g(17;CC)={cg17} C_S={cs17} Delta17=1/{h} (exact)")
    ok(f"[G] {name} template: sites/offsets, marker in QQ/QP/PQ, lag-17 gap 1/h, "
       "lags<=8 zero, W_block=68/h, distinct (L-1)-mers at a=2,3 (exact)")
if True:
    ok("[G] estar orders 1 and 9 agree at a=2,3 (exact)")

# estar radius-8 identical neighbourhoods (E9 attribution input, finite).
for t in range(-8, 9):
    if t != 0:
        assert ESTAR_Q[20 + t] == ESTAR_Q[37 + t], t
ok("[G] estar template radius-8 neighbourhoods of sites 20/37 identical (exact)")

# estar certified a0: letter gap below threshold, minimal at a0 (exact squaring).
def estar_ratio2(a):
    L = 490 * a
    h = 490 * (a + 1)
    return (lam * lam * Fr(68, h)) ** 2 * 62500 * L


a0 = 447556
assert estar_ratio2(a0) < 1 <= estar_ratio2(a0 - 1)
print(f"    NUMERIC-INT estar a0={a0}: ratio^2={estar_ratio2(a0)} (exact Fraction<1)")
ok("[G] estar a0=447556 letter threshold minimal (exact)")

# ---------------------------------------------------------------- [H]
def defect_word(n, starts):
    w = [('A' if i % 2 == 0 else 'C') for i in range(n)]
    for d0 in starts:
        seg = ['A', 'A', 'C', 'C']
        for j in range(4):
            w[(d0 + j) % n] = seg[j]
    return ''.join(w)


for b in (22, 40):
    L = 2 * b
    h = 3 * b
    Sb = defect_word(h, [0, b - 2, 2 * b - 2])
    Tb = defect_word(L, [0, b - 2])
    assert delta_boundary(Sb, Tb, 1, 'C', 'C') == Fr(1, h), b
    assert delta_boundary(Sb, Tb, 1, 'A', 'A') == Fr(1, h), b
    assert is_primitive(Sb) and is_primitive(Tb)
    assert distinct_kmers(Sb, L - 1), b
    print(f"    NUMERIC-INT defect b={b}: L={L} h={h} Delta_1(A,A)=Delta_1(C,C)=1/{h} (exact)")
ok("[H] defect family b=22,40: lag-1 boundary gaps 1/h, distinct (L-1)-mers (exact)")

# ---------------------------------------------------------------- [I]
assert (1 << 44) <= CW
assert 25 * CW <= (1 << 65)
assert 6 * 10 ** 15 < (1 << 65)
assert 3 * 10 ** 7 >= 10 ** 6
ok("[I] small-L/delta bookkeeping: 2^44<=2^60, 25*2^60<=2^65, 2^65>6*10^15 (exact)")

# ---------------------------------------------------------------- [J]
# Dominant-run difference (audit repair R3). For a deletion pair (T,S)
# obtained by deleting g0=h-L letters from a run of letter X with
# c_run = count_X(S), count_X(T) = c_run-g0, hence exactly
#   p_X(S)-p_X(T) = c_run/h - (c_run-g0)/L = g0*(h-c_run)/(L*h),
# nonzero iff c_run<h, and equal to g0/(L*h) iff c_run=h-1.
for S, T, X in [('AAAAACG', 'AAACG', 'A'),   # c_run=5, h=7: diff 4/35 != 2/35
                ('AAAAAC', 'AAAAC', 'A')]:    # c_run=5=h-1, h=6: diff 1/30 = g0/(Lh)
    h, L = len(S), len(T)
    g0 = h - L
    c_run = S.count(X)
    assert T.count(X) == c_run - g0
    diff = Fr(c_run, h) - Fr(T.count(X), L)
    assert diff == Fr(g0 * (h - c_run), L * h) != 0
    assert (diff == Fr(g0, L * h)) == (c_run == h - 1), (S, T, X)
    print(f"    NUMERIC-INT dominant-run S={S} T={T} X={X}: h={h} L={L} g0={g0} "
          f"c_run={c_run} diff={diff} g0*(h-c_run)/(Lh)={Fr(g0 * (h - c_run), L * h)} "
          f"g0/(Lh)={Fr(g0, L * h)} (exact)")
ok("[J] dominant-run difference g0*(h-c_run)/(Lh)!=0, equals g0/(Lh) only if c_run=h-1 (exact)")

print("OK: all whole-read guard checks passed")
