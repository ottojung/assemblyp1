#!/usr/bin/env python3
"""Exact finite verifier for docs/research/full-read-bl-guard4-506.md.

Standard library only; exact Fraction/integer arithmetic; no randomness;
no floating point in any decision (decimal printouts are labelled NUMERIC).
Run from the repository root:  python3 docs/research/verify_506_full_read_bl_guard4.py
"""
from fractions import Fraction
from collections import Counter
from math import factorial
import itertools


def ok(msg):
    print(f"[ok] {msg}")


# ---------- [A] channel constants and moment ingredients ----------
print("== [A] channel constants ==")
Kdiag = Fraction(19, 20)
Koff = Fraction(1, 60)
assert Kdiag + 3 * Koff == 1
ok("K rows sum to 1 (19/20 + 3/60)")
# M = K^{-1}: 59/56 diag, -1/56 off
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
K = [[Kdiag if a == b else Koff for b in range(4)] for a in range(4)]
for a in range(4):
    for b in range(4):
        s = sum(K[a][c] * M[c][b] for c in range(4))
        assert s == (1 if a == b else 0), (a, b, s)
ok("K M = I on the 4-letter simplex")
lam = Fraction(14, 15)
assert lam == 1 - Fraction(1, 20) * Fraction(4, 3)
ok("lambda = 1 - eps*4/3 = 14/15")
assert lam * lam == Fraction(196, 225) and Fraction(196, 225) * Fraction(1, 2) == Fraction(98, 225)
ok("lambda^2 = 196/225; (lambda^2)/2 = 98/225 (gap >= 98/(225L) from W >= 1/h, h < 2L)")
q2 = Kdiag * Kdiag + 3 * Koff * Koff
assert q2 == Fraction(271, 300)
ok("||q||^2 = 271/300 for q = (19/20,1/60,1/60,1/60)")
assert 1 - q2 == Fraction(29, 300)
ok("E||eta||^2 = 1 - ||q||^2 = 29/300 per position")


def Cmat(s):
    q = [Fraction(1, 60)] * 4
    q[s] = Fraction(19, 20)
    return [[(q[a] if a == b else Fraction(0)) - q[a] * q[b] for b in range(4)] for a in range(4)]


def inner(A, B):
    return sum(A[a][b] * B[a][b] for a in range(4) for b in range(4))


CA, CC = Cmat(0), Cmat(1)
isame, idiff = inner(CA, CA), inner(CA, CC)
assert isame == Fraction(137, 30000) and isame <= Fraction(1, 200)
ok(f"inner_same = ||C_A||_F^2 = {isame} <= 1/200")
assert idiff == Fraction(2131, 810000) and idiff >= Fraction(1, 400)
ok(f"inner_diff = <C_A,C_C>_F = {idiff} >= 1/400")
assert isame >= idiff
ok("inner_same >= inner_diff (||C_A - C_C||_F^2 >= 0, equal norms by symmetry)")
assert sum(CA[a][a] for a in range(4)) == Fraction(29, 300)
ok("tr(C_s) = 29/300 (operator norm <= trace for PSD C_s)")
# E||eta||^4: ||eta||^2 is 1/300 with prob 19/20, 187/100 with prob 1/60 each (x3)
E4 = Fraction(19, 20) * Fraction(1, 90000) + 3 * Fraction(1, 60) * Fraction(187, 100) ** 2
_frac = Fraction(19, 20) * Fraction(1, 90000) + Fraction(1, 20) * Fraction(34969, 10000)
assert E4 == _frac and E4 <= Fraction(1, 5)
ok(f"E||eta||^4 = {_frac} <= 1/5")
assert Fraction(59, 56) ** 9 < 2
ok("alpha^9 = (59/56)^9 < 2 (exact)")
assert 59 ** 9 < 2 * 56 ** 9 and 3307 < 6272
ok("59^9 < 2*56^9 and E[M^2|match] numerator 3307 < 6272 (so (3307/3136)^2 < 4)")
assert Fraction(532, 1125) <= Fraction(1, 2)
ok("532/1125 <= 1/2 (letter covariance-term constant)")
assert Fraction(29, 75) / 2 + 2 <= 3
ok("29/150 + 2 <= 3 (Var(Z) <= L^2(1+3*gap) coefficient)")
assert Fraction(1, 100) + Fraction(1, 2) + Fraction(1, 10) <= 1
ok("1/100 + 1/2 + 1/10 <= 1 (Var(Z) <= L^2(1+3*gap) constant term)")

print("== [A2] ln 2 bracket ==")
# ln 2 = 2*atanh(1/3) = 2 * sum_{k>=0} (1/3)^(2k+1)/(2k+1)
N = 40
x = Fraction(1, 3)
partial = sum(x ** (2 * k + 1) / (2 * k + 1) for k in range(N))
# tail <= x^(2N+1)/((2N+1)(1-x^2))  (geometric bound, all terms positive)
tail = x ** (2 * N + 1) / ((2 * N + 1) * (1 - x * x))
lo, hi = 2 * partial, 2 * (partial + tail)
assert Fraction(693147, 1000000) < lo and hi < Fraction(693148, 1000000)
assert hi < Fraction(7, 10)
ok(f"ln2 in ({float(lo):.6f}, {float(hi):.6f}) subset (0.693147, 0.693148); ln2 < 7/10")

# ---------- [B] defect family ----------
print("== [B] defect family (alternating background, defect segments 0011) ==")


def build(H, starts):
    w = [i % 2 for i in range(H)]
    for p in starts:
        assert [w[(p + j) % H] for j in range(4)] == [0, 1, 0, 1]
        w[(p + 1) % H] = 0
        w[(p + 2) % H] = 1
    return w


def rotations_distinct(w):
    n = len(w)
    return len({tuple(w[(r + j) % n] for j in range(n)) for r in range(n)}) == n


def cyclic_counts(word, k):
    n = len(word)
    return Counter(tuple(word[(r + j) % n] for j in range(k)) for r in range(n))


def letter_eq(word, t):
    n = len(word)
    return Fraction(sum(1 for i in range(n) if word[i] == word[(i + t) % n]), n)


def window_count_vars(word, L):
    """Variances of linear 9-mer counts in length-L windows, over uniform starts."""
    n = len(word)
    M = L - 8
    supp = sorted({tuple(word[(r + j) % n] for j in range(9)) for r in range(n)})
    idx = {w: i for i, w in enumerate(supp)}
    vecs = []
    for r in range(n):
        v = [0] * len(supp)
        for x in range(M):
            mer = tuple(word[(r + x + j) % n] for j in range(9))
            if mer in idx:
                v[idx[mer]] += 1
        vecs.append(v)
    m = len(supp)
    mean = [Fraction(sum(v[i] for v in vecs), n) for i in range(m)]
    diag = [sum((Fraction(v[i]) - mean[i]) ** 2 for v in vecs) / n for i in range(m)]
    return supp, mean, diag


for b in (22, 40, 80):
    H, L = 3 * b, 2 * b
    S = build(H, [0, b - 2, 2 * b - 2])
    T = build(L, [0, b - 2])
    assert rotations_distinct(S) and rotations_distinct(T)
    ok(f"b={b}: |S|={H}=3b, |T|={L}=2b, both primitive (all rotations distinct)")
    mers = {tuple(S[(r + j) % H] for j in range(L - 1)) for r in range(H)}
    assert len(mers) == H
    ok(f"b={b}: S has all {H} cyclic (L-1)-mers distinct => singleton L-spectrum fibre, S in C_506")
    for k in range(1, 18):
        cS, cT = cyclic_counts(S, k), cyclic_counts(T, k)
        assert all(Fraction(cS.get(p, 0), H) == Fraction(cT.get(p, 0), L) for p in set(cS) | set(cT)), k
    ok(f"b={b}: linear frequencies agree at every order 1..17 (E17, hence E9)")
    # W_block: missing blocks of length b in S
    vals = [sum(S[(r + j) % H] for j in range(b)) for r in range(H)]
    meanb = Fraction(sum(vals), H)
    varA = sum((Fraction(v) - meanb) ** 2 for v in vals) / H
    assert 2 * varA == Fraction(8, 3 * b)
    ok(f"b={b}: W_block (sum over letters) = {2 * varA} = 8/(3b); letter gap = lambda^2*W = {Fraction(196,225)*Fraction(8,3*b)}")
    devs = {Fraction(sum(S[(r + j) % H] for j in range(L))) - Fraction(L, 2) for r in range(H)}
    assert devs <= {Fraction(-1), Fraction(0), Fraction(1)}
    ok(f"b={b}: window A-count deviations lie in {{-1,0,1}} (exact)")
    suppS, mS, dS = window_count_vars(S, L)
    suppT, mT, dT = window_count_vars(T, L)
    assert suppS == suppT and len(suppS) == 12
    pure = [(0, 1, 0, 1, 0, 1, 0, 1, 0), (1, 0, 1, 0, 1, 0, 1, 0, 1)]
    fS_formula = Fraction(364, 3 * b) - Fraction(1600, b * b)
    fT_formula = Fraction(120, b) - Fraction(1600, b * b)
    assert mS == mT
    for wpat in pure:
        i = suppS.index(wpat)
        assert dS[i] == fS_formula and dT[i] == fT_formula, (b, wpat, dS[i], dT[i])
    ok(f"b={b}: pure-pattern count variances S={fS_formula}, T={fT_formula} (both pure patterns; diff 4/(3b))")
    diffs = [dS[i] - dT[i] for i in range(len(suppS))]
    assert all(d == 0 for i, d in enumerate(diffs) if suppS[i] not in pure)
    assert sum(diffs) == Fraction(8, 3 * b)
    ok(f"b={b}: defect-pattern count variances agree exactly; sum of diag diffs = 8/(3b)")
    dmu = sum(diffs) / Fraction((L - 8) ** 2)
    assert dmu == Fraction(8, 3 * b * (2 * b - 8) ** 2) == Fraction(16, 3 * L * (L - 8) ** 2)
    ok(f"b={b}: aggregate 9-mer second-moment gap Delta_mu = {dmu} = 16/(3L(L-8)^2)  NUMERIC={float(dmu):.3e}")
    e1S, e1T = letter_eq(S, 1), letter_eq(T, 1)
    assert e1S == e1T == Fraction(2, b)
    dlag1 = letter_eq(S, b + 1) - e1S
    dlag2 = letter_eq(S, b + 2) - letter_eq(S, 2)
    dlag3 = letter_eq(S, b + 3) - letter_eq(S, 3)
    assert dlag1 == Fraction(2, 3 * b) and dlag2 == Fraction(4, 3 * b) and dlag3 == Fraction(-2, 3 * b)
    ok(f"b={b}: lag letter-equality gaps Delta_1={dlag1}=4/(3L), Delta_2={dlag2}, Delta_3={dlag3} (exact)")
    # per-letter split of Delta_1: A-A and C-C each 1/(3b), summing to 2/(3b) = 4/(3L)
    def lag_pair(word, t, a):
        n = len(word)
        return Fraction(sum(1 for i in range(n) if word[i] == a and word[(i + t) % n] == a), n)
    dAA = lag_pair(S, b + 1, 0) - lag_pair(T, 1, 0)
    dCC = lag_pair(S, b + 1, 1) - lag_pair(T, 1, 1)
    assert dAA == dCC == Fraction(1, 3 * b) and dAA + dCC == dlag1
    ok(f"b={b}: per-letter Delta_1 is {dAA} for A and {dCC} for C = 1/(3b) each (sum 2/(3b))")
    # pure-pattern Var(T_w) difference: 1/(3b(b-4)^2) = (8/(3L^3))*(L/(L-8))^2
    assert Fraction(1, 3 * b * (b - 4) ** 2) == Fraction(8, 3 * L ** 3) * Fraction(L, L - 8) ** 2
    ok(f"b={b}: pure-pattern Var(T_w) difference = 1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2")

# ---------- [C] Psi_2 constants ----------
print("== [C] Psi_2 gate, completeness and soundness constants ==")
assert 36 * 4 ** 9 < 10 ** 7 * 18 ** 2 * 3
ok("gate: 36*4^9 tensor sweep absorbed (nL >= 10^7*18^2*3 at L>=18, u>=3)")
assert 9 * 10 ** 6 * 3 - 2 * 10 ** 6 > 0
ok("gate: 10^7*L*(u+lnL) >= 10^6*L*(u+2+lnL) for Psi_9 at exponent u+2")
# Theorem C: the old displayed threshold is false; exact counterexample L=18, u=3, n=1619999999
gate18 = 10 ** 7 * 18 * (3 + 5 + 1)
assert gate18 == 1620000000
n_bad = gate18 - 1
assert n_bad == 1619999999
# ln 18 < 29/10 because e^(29/10) > sum_{k=0}^{8} (29/10)^k/k! > 18 (all Taylor terms positive)
x = Fraction(29, 10)
exp_partial = sum(x ** k / factorial(k) for k in range(9))
assert exp_partial > 18
assert n_bad > 10 ** 7 * 18 * (3 + x)
assert n_bad < gate18
ok("Theorem C counterexample: L=18,u=3,n=1619999999 >= 10^7*18*(3+ln18) (ln18<29/10) but n < gate=1620000000")
# C_G = 3*10^7: gate <= 3*10^7 L(u+lnL), using ceil(log2 L)+1 <= log2 L+2 <= 2lnL+2u
assert 2 * lo > 1
ok("C_G = 3*10^7: gate <= 3*10^7 L(u+lnL) (ceil(log2 L)+1 <= log2 L+2 <= 2lnL+2u; ln2 > 1/2)")
# lag completeness: tau <= 1/500, exponent >= 64u/9
assert Fraction(64, 10 ** 7 * 18) <= Fraction(1, 250000)
ok("lag completeness: tau_lag^2 = 64u/n <= 1/250000, so tau_lag <= 1/500")
assert 8 + Fraction(4, 3) * Fraction(1, 500) < 9
ok("lag completeness Bernstein denominator <= 9, exponent >= 64u/9")
assert 577 * 3 >= 630 and 577 > 0
ok("lag completeness: 64u/9 >= (u+10)*ln2 for u>=3 (577u >= 630), per-component <= 2^{-(u+9)}")
# lag soundness
assert 5 * 2 ** 40 * 18 >= 1024 * 52500
ok("lag soundness: 5*2^40*L >= 1024*52500 for L>=18, so tau_lag < gap/2 (gap >= 1/(2L) on E9)")
assert 50 * 2 ** 40 * 18 - 52920000 > 0 and 3 * (50 * 2 ** 40 * 18 - 52920000) - 158760000 > 0
ok("lag soundness Bernstein exponent >= (u+3)*ln2 for u>=3, L>=18 (per-component <= 2^{-(u+2)})")
# letter median-of-means completeness
assert 900 <= 455 * 2
ok("letter Var(Z) <= L^2/9: 1/(5L) <= 91/900 iff 900 <= 455L (worst case L=2)")
assert 249 * 3 >= 416 and 249 > 0
ok("letter group failure <= 1/4: 8G/(441u) <= 1/4 iff 416 <= 249u (G=6u+13, u>=3)")
assert 4 * 3 + 18 > 0
ok("letter median failure exp(-G/8) <= 2^{-(u+2)}: (6u+13)/8 >= (u+2)*7/10 (ln2<7/10)")
assert 10 ** 7 * 18 * 3 >= 2 * (6 * 3 + 13)
ok("gate gives n/G >= 2 (group size m >= n/(2G))")
# letter rejection lemma at gap >= 1/(250 sqrt(L))
assert 514500 * 250000 <= 2 ** 40
ok("letter rejection (i): tau_L <= 1/(500 sqrt(L)) at n >= 5*2^40*N*, so gap >= 1/(250 sqrt(L)) implies gap >= 2*tau_L")
assert 5497558138880 - 637560000000 > 0 and 4859998138880 * 3 - 1381380000000 > 0
ok("letter rejection (ii): n >= 32*G*L^2*(1+3gap)/gap^2 whenever gap >= 1/(250 sqrt(L)) (exact integer check)")
# E* emptiness range from Lemma 4.1: 98/(225L) >= 1/(250 sqrt L) iff 225^2 L <= 24500^2
assert 225 ** 2 * 11856 == 600210000 <= 24500 ** 2 == 600250000
assert 225 ** 2 * 11857 == 600260625 > 24500 ** 2
ok("E* empty for L <= 11856: 225^2*11856 = 600210000 <= 24500^2 = 600250000 < 600260625 = 225^2*11857")
# generalized letter lemma in the unconditional range: n >= 5*2^40 L^3 u/52500 >= 2024000 G L^3
assert 32 * 62500 * 253 == 250 * 2024000
A40 = 5 * 2 ** 40
rhs = 52500 * 2024000
assert A40 * 3 - rhs * 31 > 0 and A40 - 6 * rhs > 0
ok("letter route for L<=11856: 5*2^40*u >= 106260000000*(6u+13) for u>=3")
# Proposition 7.1 repaired constants: G = 31, tau_L/SD_g = sqrt(11907000/18073)
assert 6 * 3 + 13 == 31
ok("Proposition 7.1: G = 6u+13 = 31 at u=3 (the note previously printed 25)")
c2 = Fraction(583, 81000)
ratio2 = Fraction(147, 31 * c2)
assert ratio2 == Fraction(11907000, 18073) and ratio2 > 1
ok(f"Proposition 7.1: tau_L/SD_g = sqrt({ratio2}) ≈ {float(ratio2) ** 0.5:.3f} (NUMERIC) > 1")
assert 3 * Fraction(1, 4) <= 1
ok("completeness allocation: 3 components each <= 2^{-(u+2)} give total <= 2^-u")

# ---------- [D] composition bookkeeping ----------
print("== [D] composition constants (conditional, unchanged) ==")
assert 125 * 5 * 2 ** 40 < 2 ** 4148
ok("125 * (5*2^40) < 2^4148 (Psi_2 soundness constant absorbed; C = 2^4149 unchanged)")
assert 2 ** 4148 < 2 ** 4149
ok("2^4148 < 2^4149")
assert 25 * 2 ** 40 == 27487790694400
ok("conditional tag constants: 5*max(2.4e12, 5*2^40) = 25*2^40 = 27487790694400")
assert 5 * (3 * 10 ** 13) == 150000000000000
ok("conditional tag-11 constant: 5*max(3e13, 5*2^40) = 1.5e14")

print("OK: all guard4 checks passed")
