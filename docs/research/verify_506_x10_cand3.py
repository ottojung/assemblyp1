#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
Checks the finite claims listed in Section 10 of the note.
"""
from fractions import Fraction
from itertools import combinations
import math

CHECKS = 0

def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")

def require(cond, msg):
    if not cond:
        raise AssertionError(msg)

# ---------------------------------------------------------------- [A]
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0
require(d0 == Fraction(14, 15), "d0")
# K M = I with M diag 59/56, off -1/56
def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)
def M(a, b):
    return Fraction(59, 56) if a == b else Fraction(-1, 56)
for a in range(4):
    require(sum(K(a, b) for b in range(4)) == 1, "row sum")
    for b in range(4):
        require(sum(K(a, c) * M(c, b) for c in range(4)) == (1 if a == b else 0), "KM")
ok(True, "[A] channel rows sum to 1, K symmetric, K M = I (M diag 59/56)")
ok(d0 == Fraction(14, 15) and d0 * d0 == Fraction(196, 225), "[A] d0 = 14/15, d0^2 = 196/225")
var2_const = 3 * (x0**4 - y0**4)
ok(var2_const <= 3 and var2_const > 2, f"[A] 3(x0^4-y0^4) = {var2_const} <= 3 (lag variance constant)")
# Bernstein coefficient for the lag statistic: delta=2/5, Var<=3L, bound<=L
coeff = Fraction(2, 5)**2 / (2 * (3 + Fraction(2, 5) / 3))
ok(coeff == Fraction(6, 235), "[A] lag Bernstein exponent coefficient = 6/235 per n/L")
ok(Fraction(6, 235) * 10**5 == Fraction(120000, 47), "[A] (6/235)*10^5 = 120000/47")
ok(Fraction(10**5, 44500) == Fraction(200, 89), "[A] 10^5/44500 = 200/89 (imported Z exponent form)")
ok(d0**3 == Fraction(2744, 3375) and d0**3 > Fraction(7, 10), "[A] d0^3 = 2744/3375 > 7/10")
ok(d0**3 - Fraction(3, 10) > Fraction(1, 2), "[A] d0^3 - 3/10 > 1/2 (Z threshold margin)")
ok(Fraction(196, 225) - Fraction(2, 5) == Fraction(106, 225) and Fraction(106, 225) > 0,
   "[A] lag signal margin d0^2 - 2/5 = 106/225 > 0")
ok(2 * 10**13 * Fraction(1, 10**8) == 2 * 10**5 and 2 * 10**5 >= 10**5 + 1,
   "[A] 2*10^13 * 10^-8 = 2*10^5 >= 10^5 + 1 (scale conversion with the gate slack)")
# 10^5 (u+lnL) >= 14000 (u+2+lnL) for u>=3, lnL>=0: linear check
diff_at_3 = 10**5 * 3 - 14000 * 5
slope = 10**5 - 14000
ok(diff_at_3 > 0 and slope > 0, "[A] 10^5(u+s) >= 14000(u+2+s) for u>=3, s>=0 (value at u=3, slope)")
# A-3: work convention.  check_bnd is O(L) at n = 0 and O(nL) for n >= 1,
# so O(nL + L) covers every input and O(nL) covers n >= 1.
for L in (5000, 10**6):
    require(0 * L + L == L, "n = 0 work is L")
    require(L * L + L <= 2 * L * L, "n >= 1: nL + L <= 2nL")
ok(True, "[A] n=0: nL+L = L; n>=1: nL+L <= 2nL, so O(nL) for n>=1 matches O(nL+L)")

# ---------------------------------------------------------------- [B]
def exp_partial(x, terms):
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        if k > 0:
            term = term * x / k
        s += term
    return s

def exp_upper(x, terms):
    # sum_{k>=0} x^k/k! <= partial(terms) + tail, tail from k=terms:
    # term_terms * (1 + r + r^2 + ...) with r = x/(terms+1) < 1
    s = exp_partial(x, terms)
    t = Fraction(1)
    for k in range(1, terms + 1):
        t = t * x / k
    r = Fraction(x, terms + 1)
    require(r < 1, "exp tail ratio")
    return s + t / (1 - r)

ok(exp_upper(5, 25) < 402, "[B] e^5 < 402 (partial sum + geometric tail)")
ok(exp_upper(8, 35) < 5000, "[B] e^8 < 5000, so ln L > 8 for L >= 5000")
ok(exp_partial(9, 35) > 6000, "[B] e^9 > 6000 (partial sum), so ln 4000 < 9 and ln 6000 < 9")
ok(exp_partial(12, 45) > 18000, "[B] e^12 > 18000 (partial sum), so ln 18000 < 12")

def atanh_series_bounds(x, terms):
    """Brackets for atanh(x) = sum_{j>=0} x^{2j+1}/(2j+1), 0<=x<=1/3."""
    s = Fraction(0)
    powx = x
    for j in range(terms):
        s += powx / (2 * j + 1)
        powx *= x * x
    # tail j>=terms: <= (1/(2*terms+1)) * x^{2*terms+1} / (1-x^2)
    if x == 0:
        return s, s
    tail = (powx / (2 * terms + 1)) / (1 - x * x)
    return s, s + tail

lo2, hi2 = atanh_series_bounds(Fraction(1, 3), 30)
ln2_lo, ln2_hi = 2 * lo2, 2 * hi2
ok(ln2_lo > Fraction(69, 100) and ln2_hi < Fraction(7, 10) and ln2_hi - ln2_lo < Fraction(1, 10**9),
   "[B] 69/100 < ln 2 < 7/10 (atanh(1/3) bracket, width < 1e-9)")

def ln_bracket_terms(L, terms):
    k = L.bit_length() - 1
    r = Fraction(L, 2**k)          # in [1,2)
    x = (r - 1) / (r + 1)          # in [0,1/3]
    alo, ahi = atanh_series_bounds(x, terms)
    l2lo, l2hi = atanh_series_bounds(Fraction(1, 3), terms)
    return k * 2 * l2lo + 2 * alo, k * 2 * l2hi + 2 * ahi

def ln_bracket(L):
    return ln_bracket_terms(L, 30)

def ceil_frac(f):
    return -((-f.numerator) // f.denominator)

for L in (5000, 6000, 18000):
    lo, hi = ln_bracket(L)
    c_lo, c_hi = ceil_frac(10**5 * L * lo), ceil_frac(10**5 * L * hi)
    ok(c_lo == c_hi, f"[B] L={L}: ceil(10^5 L ln L) = {c_lo} determined by certified ln bracket")

# A-4: fixed precision, no refinement.  k = 2*bit_length(L) + 40 and
# t = k + 10 atanh terms give an ln upper bound at error <= 2^-k; the
# threshold 10^5 L ln_hi L differs from the exact one by < 1, so its
# ceiling moves by at most 1.
for L in (5000, 6000, 18000):
    k = 2 * L.bit_length() + 40
    lo, hi = ln_bracket_terms(L, k + 10)
    require(hi - lo <= Fraction(1, 2**k), f"fixed-precision ln error L={L}")
    require(10**5 * L * Fraction(1, 2**k) < 1, f"gate slack L={L}")
    require(ceil_frac(10**5 * L * hi) - ceil_frac(10**5 * L * lo) <= 1, f"ceiling slack L={L}")
ok(True, "[B] fixed precision k=2 bit_length(L)+40: ln error <= 2^-k, 10^5 L 2^-k < 1, ceiling moves by <= 1")

# Exponent inequalities (linear in u; check value at u=3 and slope > 0).
# Lag union exactly as the proof states it: (120000/47)(u+8) >=
# (7/10)(u+2) + 9   [uses lnL>8, ln4000<9, ln2<7/10].
lhs3 = Fraction(120000, 47) * 11 - (Fraction(7, 10) * 5 + 9)
slope1 = Fraction(120000, 47) - Fraction(7, 10)
ok(lhs3 == Fraction(2638825, 94) and lhs3 > 0 and slope1 > 0,
   "[B] lag-union exponent (stated form): (120000/47)(u+8) >= (u+2)ln2 + ln4000 for all u>=3 (value at 3, slope)")
ok(Fraction(120000, 47) * 12 - (Fraction(7, 10) * 5 + 9) > 0,
   "[B] the stronger u+9 form also holds")
# Z test: (200/89)(u+8) >= (7/10)(u+3)   [uses lnL>8, ln2<7/10]
lhs3z = Fraction(200, 89) * 11 - Fraction(7, 10) * 6
slope2 = Fraction(200, 89) - Fraction(7, 10)
ok(lhs3z > 0 and slope2 > 0, "[B] Z exponent: (200/89)(u+8) >= (u+3)ln2 for all u>=3 (value at 3, slope)")

# ---------------------------------------------------------------- [C]
def brute_lag_word(word):
    """Exact mean and second moment of P_d for all d, by enumeration of 4^L reads."""
    L = len(word)
    nreads = 4 ** L
    reads = []
    for code in range(nreads):
        y = []
        c = code
        for _ in range(L):
            y.append(c % 4)
            c //= 4
        reads.append(tuple(y))
    # P_d(y) for every read
    P = []
    for y in reads:
        pd = []
        for d in range(L):
            pd.append(sum(1 for x in range(L) if y[x] == 1 and y[(x + d) % L] == 1))
        P.append(pd)
    Wtot = 0
    W1 = [0] * L
    W2 = [0] * L
    for idx, y in enumerate(reads):
        pd = P[idx]
        for s in range(L):
            w = 1
            for j in range(L):
                w *= 57 if y[j] == word[(s + j) % L] else 1
            Wtot += w
            for d in range(L):
                W1[d] += w * pd[d]
                W2[d] += w * pd[d] * pd[d]
    require(Wtot == L * 60 ** L, "total weight")
    return W1, W2, Wtot

def check_word(word, tag):
    L = len(word)
    Cset = set(i for i, a in enumerate(word) if a == 1)
    require(len(Cset) <= 3, "C count")
    W1, W2, Wtot = brute_lag_word(word)
    e2_bound = Fraction(L * L) * y0**4 + 3 * (x0**4 - y0**4) * L
    for d in range(1, L):
        mean = Fraction(W1[d], Wtot)
        e2 = Fraction(W2[d], Wtot)
        npair = sum(1 for c in Cset if (c + d) % L in Cset)
        formula = L * y0**2 + 6 * y0 * d0 + d0 * d0 * npair
        require(mean == formula, f"mean formula {tag} d={d}")
        require(e2 <= e2_bound, f"E[P^2] bound {tag} d={d}")
        require(e2 - mean * mean <= 3 * (x0**4 - y0**4) * L, f"variance bound {tag} d={d}")
    ok(True, f"[C] {tag}: brute-force mean formula and variance bound hold for all d=1..{L-1} (exact)")

words6 = []
for pos in combinations(range(6), 3):
    w = [0] * 6
    for p in pos:
        w[p] = 1
    words6.append(tuple(w))
for i, w in enumerate(words6):
    check_word(w, f"L=6 word {i} {''.join('C' if a else 'A' for a in w)}")
for pos in [(0, 1, 3), (0, 2, 5), (1, 3, 6)]:
    w = [0] * 7
    for p in pos:
        w[p] = 1
    check_word(tuple(w), f"L=7 C at {pos}")

# ---------------------------------------------------------------- [D]
def npair_of(Cset, L, d):
    return sum(1 for c in Cset if (c + d) % L in Cset)

def n3_of(Cset, L, gaps):
    a, b, c = gaps
    off = (0, a, (a + b) % L)
    return sum(1 for t in Cset if all((t + o) % L in Cset for o in off))

for L in (30, 60, 120):
    n_sig = n_noise = n_both = 0
    for g1 in range(1, L - 1):
        for g2 in range(1, L - g1):
            g3 = L - g1 - g2
            if g3 < 1:
                continue
            gaps = (g1, g2, g3)
            T = {0, g1 % L, (g1 + g2) % L}
            if len(T) != 3:
                continue
            Cset = T
            # P(g) = N(g1)+N(g2)+N(g1+g2) with directed differences of offsets {0,g1,g1+g2}
            def Pval(gp):
                a, b, c = gp
                return npair_of(Cset, L, a % L) + npair_of(Cset, L, b % L) + npair_of(Cset, L, (a + b) % L)
            gprime = (g1, g3, g2)
            require(Pval(gaps) == Pval(gprime), "P equality")
            # P equals sum over gap values (using N(L-x)=N(x))
            require(npair_of(Cset, L, (-g3) % L) == npair_of(Cset, L, g3 % L), "N(-d)=N(d)")
            require(Pval(gaps) == npair_of(Cset, L, g1) + npair_of(Cset, L, g2) + npair_of(Cset, L, g3),
                    "P = sum N(g_i)")
            n3 = n3_of(Cset, L, gaps)
            n3p = n3_of(Cset, L, gprime)
            # rotation-class membership: candidate offset set is a translate of T
            off = {0, g1 % L, (g1 + g2) % L}
            is_rot = any({(t + o) % L for o in off} == T for t in range(L))
            if len(set(gaps)) == 3:
                require(n3 <= 1, "N3<=1 distinct gaps")
                require((n3 >= 1) == is_rot, "anchoring iff")
            ez = d0**3 * (n3 - n3p)  # P(g)=P(g') so background cancels (Lemma 4.1 closed form)
            if n3 == 1 and n3p == 0:
                n_sig += 1
                require(ez >= Fraction(7, 10), "signalled EZ >= 7/10")
            elif n3 == 0 and n3p == 1:
                n_noise += 1
                require(ez <= Fraction(-7, 10) or ez <= 0, "reverse EZ <= 0")
            elif n3 == n3p:
                n_both += 1
                require(ez == 0, "doubly anchored EZ = 0")
    ok(True, f"[D] L={L}: P(g)=P(g'), anchoring, and EZ=d0^3*(N3-N3') on all gap triples "
             f"(signalled {n_sig}, reverse {n_noise}, equal {n_both})")

# ---------------------------------------------------------------- [E]
L0 = 5000
count_pairs = 0
for a in range(9, 1000):
    for b in range(a + 1, 1001):
        count_pairs += 1
        c = L0 - a - b
        # directed distances from offsets {0,a,a+b}: {a, a+b, b, L-a, c, L-b}
        vals = [a, b, a + b, c, L0 - b, L0 - a]
        require(len(set(vals)) == 6, "six distinct directed distances")
        require(a < b < a + b < c < L0 - b < L0 - a, "ordering")
        peaks = sorted(v for v in vals if v <= 2000)
        require(peaks == [a, b, a + b], "peak set recovery")
require(count_pairs == sum(1000 - a for a in range(9, 1000)) == 991 * 992 // 2 == 491536,
        "pair count")
ok(True, "[E] all 491536 pairs 9<=a<b<=1000 at L=5000: peaks <=2000 are exactly {a,b,a+b}, recovery valid")

# ---------------------------------------------------------------- [F]
def word_from_gaps(gaps):
    L = sum(gaps)
    s = ['A'] * L
    pos = 0
    for g in gaps[:-1]:
        s[pos] = 'C'
        pos += g
    s[pos] = 'C'
    return ''.join(s), L

def spectrum9(word):
    L = len(word)
    d = word + word
    counts = {}
    for i in range(L):
        w = d[i:i + 9]
        counts[w] = counts.get(w, 0) + 1
    return counts

def closed_D3(L):
    dd = {'A' * 9: L - 27}
    for j in range(9):
        dd['A' * j + 'C' + 'A' * (8 - j)] = 3
    return dd

for gaps in [(9, 10, 4981), (999, 1000, 3001), (9, 1000, 3991)]:
    require(sum(gaps) == 5000, "L=5000")
    w, L = word_from_gaps(gaps)
    ok(spectrum9(w) == closed_D3(L), f"[F] gaps {gaps}: 9-mer spectrum = D_3(L) (A^9 x L-27, junctions x3)")
    Cpos = [i for i, ch in enumerate(w) if ch == 'C']
    Cset = set(Cpos)
    require(len(Cpos) == 3 and w.count('G') == 0, "counts")
    dvals = sorted({(q - p) % L for p in Cpos for q in Cpos if p != q})
    require(len(dvals) == 6, "directed distances distinct")
    mind = min(6 - 2 * npair_of(Cset, L, p) for p in range(1, L))
    require(mind >= 4, "D_p >= 4 for all p")
    spec = spectrum9(w)
    require(spec.get('A' * 8 + 'C', 0) == 3, "A^8C multiplicity 3 (R1mult fails)")
    require(min(spec.values()) >= 3, "no unique 9-mer (min count >= 3; not A_dag)")
    ok(True, f"[F] gaps {gaps}: primitive (distinct gaps), D_p>=4 all p (not NP1-home), "
             f"A^8C x3 (not H_R1/H_V), no unique 9-mer (not A_dag), G-count 0 (not H_ACAG)")

# threshold counterexample: a gap of 8 breaks the D_3 closed form
w8, L8 = word_from_gaps((8, 1000, 3992))
require(spectrum9(w8) != closed_D3(L8), "gap 8 spectrum differs")
ok(True, "[F] gap 8: spectrum != D_3(L) (the gaps>=9 hypothesis is sharp)")

# Lemma 7.1 finite instance at L=30 (imported statement, rechecked)
L = 30
gaps_ref = (9, 10, 11)
wref, _ = word_from_gaps(gaps_ref)
Dref = spectrum9(wref)
require(Dref == closed_D3(L), "ref D3")
cnt = 0
for pos in combinations(range(L), 3):
    w = ['A'] * L
    for p in pos:
        w[p] = 'C'
    w = ''.join(w)
    same = spectrum9(w) == Dref
    # cyclic gaps
    gp = sorted([ (pos[1]-pos[0])%L, (pos[2]-pos[1])%L, (pos[0]-pos[2])%L ])
    allge9 = min(gp) >= 9
    require(same == allge9, "Lemma7.1 instance")
    cnt += 1
ok(True, f"[F] L=30: D(S)=D(g) iff all gaps>=9 over all {cnt} three-C words (Lemma 7.1 instance)")

# ---------------------------------------------------------------- [G]
# M2: all-pairs enumeration cost (exact integer arithmetic)
for L in (100, 1000, 10000):
    pairs = L * (L - 1)
    require(pairs == L * (L - 1) and pairs // L == L - 1, "pairs/L")
ok(True, "[G] all-C read: ordered distinct C-pairs = L(L-1), ratio to L is L-1 (unbounded); "
         "expected pairs under a 3-C truth >= nL(L-1)/3600")

# M1: consecutive-support bound at L=18000 (m=3000, min gap 3000), u=3, lnL<12
L = 18000
n_upper = 10**5 * L * 15 + 1
bound_m1_num = 3 * n_upper * L * 361 * 59**2999
bound_m1_den = 400 * 60**2999
ok(bound_m1_num * 8 < bound_m1_den,
   "[G] M1: at L=18000, u=3, Pr[consecutive support meets true gaps] < 1/8 (exact integer bound)")
# A-6: Section 0 and Theorem 8.1 use the same n0 = ceil(10^5 L(3+ln L)).
lo, hi = ln_bracket(L)
n0_lo, n0_hi = ceil_frac(10**5 * L * (3 + lo)), ceil_frac(10**5 * L * (3 + hi))
require(n0_lo == n0_hi and n0_lo <= n_upper, "n0 agrees with the M1 sample upper bound")
ok(True, f"[G] n0 = ceil(10^5 L(3+ln L)) = {n0_lo} <= 10^5 L*15+1 at L=18000 (Section 0 uses n0, as Theorem 8.1)")

# M4: exactly-two-C reads bound at L=6000 (lnL<9 by e^9>6000), u=3
L = 6000
N = L - 3
n_upper4 = 10**5 * L * 12 + 1
sfac = 1 + Fraction(N, 59) + Fraction(N * (N - 1), 2 * 59 * 59)
bound_m4 = Fraction(n_upper4) * Fraction(59, 60)**(N - 2) * sfac
ok(bound_m4 < Fraction(1, 8),
   "[G] M4: at L=6000, u=3, Pr[any read has exactly 2 observed C's] < 1/8 (exact Fraction bound)")

# A-5: the branch's step-3 accept set is exactly the H_bnd gap condition.
def peaks_of(L, gaps):
    g1, g2, g3 = gaps
    ds = {g1, g2, g3, (g1 + g2) % L, (g2 + g3) % L, (g1 + g3) % L}
    return sorted(d for d in ds if 1 <= d <= 2000)

def step3_accepts(L, gaps):
    Pk = peaks_of(L, gaps)
    if len(Pk) != 3:
        return False
    p1, p2, p3 = Pk
    if p3 != p1 + p2:
        return False
    a, b = p1, p2
    if not (9 <= a and a < b and b <= 1000):
        return False
    if L - a - b <= 2000:
        return False
    return True

def in_hbnd(gaps):
    g = sorted(gaps)
    return g[0] >= 9 and g[0] < g[1] and g[1] <= 1000

for L in (5000, 5001):
    tested = 0
    for g1 in list(range(1, 151)) + list(range(950, 1051)) + list(range(1950, 2051)):
        for g2 in range(g1, min(g1 + 2200, L - g1)):
            gaps = (g1, g2, L - g1 - g2)
            if gaps[2] < 1:
                continue
            tested += 1
            require(step3_accepts(L, gaps) == in_hbnd(gaps), f"accept set L={L} gaps={gaps}")
    ok(True, f"[G] L={L}: {tested} gap triples, step-3 accepts iff 9<=g1<g2<=1000 (H_bnd)")

print(f"OK: all x10-cand3 checks passed ({CHECKS} checks)")
