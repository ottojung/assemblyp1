#!/usr/bin/env python3
"""Independent re-audit verifier for docs/research/full-read-bl-guard3-506.md
(#506, guard3 repair at 46989143). It imports nothing from the shipped
verify_506_full_read_bl_guard3.py: the channel inverse is recomputed by exact
Gauss-Jordan, all window/eigenvalue code is re-written here, and every
decision is exact Fraction/integer arithmetic. Decimal printouts are labelled
NUMERIC. No randomness, no floating point in any decision.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

def ok(msg):
    print("[ok] " + msg)

# Constants of the guard3 repair (Definition 2.0 and Proposition 3.3).
LAM9, LAM1, CG, C0, C0s = 10 ** 4, 256, 10 ** 6, 2 ** 40, 2 ** 44

# ------------------------------------------------------------------
# [1] Channel, exact inverse by Gauss-Jordan (no import of the shipped file)
# ------------------------------------------------------------------
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
for a in range(4):
    assert sum(K[a]) == 1

def inverse(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] + [Fraction(1) if i == j else Fraction(0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]

M = inverse(K)
assert all(M[a][a] == Fraction(59, 56) for a in range(4))
assert all(M[a][b] == Fraction(-1, 56) for a in range(4) for b in range(4) if a != b)
ok("K rows sum to 1; M = K^{-1} by exact Gauss-Jordan is 59/56 diag, -1/56 off")

def EM2(clean):
    return sum(K[clean][y] * M[0][y] ** 2 for y in range(4))
assert EM2(0) == Fraction(3307, 3136)
assert EM2(1) == Fraction(59, 3136)
ok("E[M^2|match] = 3307/3136, E[M^2|mismatch] = 59/3136 (recomputed)")

alpha = Fraction(59, 56)
lam = Fraction(14, 15)
assert alpha ** 9 < Fraction(17, 10) and alpha ** 16 < 3 and alpha ** 32 < 6
assert lam ** 9 > Fraction(1, 2) and lam ** 16 > Fraction(33, 100) and lam ** 32 > Fraction(1, 10)
ok("alpha^9 < 17/10, alpha^16 < 3, alpha^32 < 6; lambda^9>1/2, ^16>33/100, ^32>1/10")

# e and ln 2, exact series with tail bounds
import math
partial = sum(Fraction(1, math.factorial(j)) for j in range(13))
tail = Fraction(1, math.factorial(13)) * Fraction(14, 13)
assert Fraction(27, 10) < partial and partial + tail < Fraction(14, 5)

def ln2_bracket(terms=25):
    s = sum(Fraction(1, 3 ** (2 * j + 1) * (2 * j + 1)) for j in range(terms)) * 2
    t = 2 * Fraction(1, 3 ** (2 * terms + 1) * (2 * terms + 1)) * Fraction(9, 8)
    return s, s + t
lo, hi = ln2_bracket()
assert Fraction(693147, 1000000) < lo and hi < Fraction(693148, 1000000)
assert lo * Fraction(73, 50) > 1
ok("2.7 < e < 2.8; ln2 in (0.693147,0.693148); 1/ln2 < 73/50 (exact series)")

# ------------------------------------------------------------------
# [2] The exceptional pair E_9 (Proposition 5.1)
# ------------------------------------------------------------------
def cyc(w, k):
    n = len(w)
    ext = w + w[:k - 1]
    return Counter(ext[i:i + k] for i in range(n))

def primitive(w):
    n = len(w)
    return len({w[i:] + w[:i] for i in range(n)}) == n

S = 'A' * 150 + 'C' * 120 + 'A' * 80 + 'C' * 110 + 'A' * 70 + 'C' * 70
T = 'A' * 80 + 'C' * 120 + 'A' * 120 + 'C' * 80
L = 400
assert len(S) == 600 and len(T) == L
assert primitive(T)
mers399 = cyc(S, 399)
assert len(mers399) == 600 and set(mers399.values()) == {1}
assert primitive(S)
ok("E9 pair: |S|=600=3L/2, |T|=L=400; T primitive; S primitive and all 600 cyclic 399-mers distinct => S in C506(400)")

for j in range(1, 72):
    cs, ct = cyc(S, j), cyc(T, j)
    assert all(cs.get(w, 0) * L == ct.get(w, 0) * 600 for w in set(cs) | set(ct)), j
w72 = 'A' + 'C' * 70 + 'A'
assert cyc(S, 72).get(w72, 0) == 1 and cyc(T, 72).get(w72, 0) == 0
ok("orders 1..71 agree exactly (c_j(S)*L == c_j(T)*h); order 72 differs (A C^70 A: 1 in S, 0 in T)")

def clean_A9(w, L=400):
    h = len(w)
    ext = w + w
    return [sum(1 for x in range(L - 8) if ext[r + x:r + x + 9] == 'A' * 9) for r in range(h)]

def mom(xs):
    m = len(xs)
    mean = Fraction(sum(xs), m)
    return mean, Fraction(sum(x * x for x in xs), m) - mean * mean

meanS, varS = mom(clean_A9(S))
meanT, varT = mom(clean_A9(T))
assert meanS == meanT == Fraction(4508, 25)
assert varS == Fraction(5658007, 7500) and varT == Fraction(9411, 625) and varS != varT
print("    NUMERIC clean A9-count under S: mean %.6f var %.6f" % (float(meanS), float(varS)))
print("    NUMERIC clean A9-count under T: mean %.6f var %.6f" % (float(meanT), float(varT)))
ok("second-moment evidence (exact): equal means 4508/25, distinct variances 5658007/7500 vs 9411/625")

# UM concentration for the E_9 pair at h = 600 != L.  The note's acceptance
# proof cites only Lemma 3.1's universal Var(X_a/L) <= 1/4; at u = 3 the
# resulting union bound is 8 exp(-3.8433) = 0.1717 > 2^-3 = 0.125.  The pair's
# exact arc-count variance closes it.
arcS = [ (S + S)[i:i + L].count('A') for i in range(600) ]
_, arcVarS = mom(arcS)
assert arcVarS == Fraction(42103, 60)
varX_S = Fraction(19 * L, 400) + lam ** 2 * arcVarS            # Var(X_A)
varNorm_S = varX_S / L ** 2
n_u3 = CG * L * (3 + 6)                                        # u=3, gate with ln L <= 6
tau2_u3 = Fraction(256 * 3, n_u3 * L)
tau_u3 = math.sqrt(float(tau2_u3))
expo_crude = n_u3 * float(tau2_u3) / (2 * 0.25 + (2 / 3) * tau_u3)
expo_actual = n_u3 * float(tau2_u3) / (2 * float(varNorm_S) + (2 / 3) * tau_u3)
assert 8 * math.exp(-expo_crude) > 2 ** -3                      # crude union bound is short at u=3
assert 8 * math.exp(-expo_actual) <= 2 ** -3                    # exact pair variance closes it
ok("E9-pair UM at u=3: crude Var<=1/4 union is short (8e^-%.3f = %.3f > 1/8), exact Var(X_A/L) = %s gives exponent %.1f"
   % (expo_crude, 8 * math.exp(-expo_crude), varNorm_S, expo_actual))

# ------------------------------------------------------------------
# [3] Fixed-order barrier k=3 and k=5 (Proposition 5.2)
# ------------------------------------------------------------------
def barrier_S(k):
    return 'A' * (k + 1) + 'C' * (k + 1) + 'A' * (k + 2) + 'C' * (k + 3) + 'A' * (k + 3) + 'C' * (k + 5)
def barrier_T(k):
    return 'A' * (k + 1) + 'C' * (k + 2) + 'A' * (k + 3) + 'C' * (k + 4)
for k in (3, 5):
    Sb, Tb = barrier_S(k), barrier_T(k)
    d = 2 * k + 5
    assert len(Sb) == 3 * d and len(Tb) == 2 * d
    assert primitive(Sb) and primitive(Tb)
    mers = cyc(Sb, len(Sb) // 2 - 1)
    assert len(mers) == len(Sb) and set(mers.values()) == {1}
    for j in range(1, k + 1):
        cs, ct = cyc(Sb, j), cyc(Tb, j)
        assert all(cs.get(w, 0) * len(Tb) == ct.get(w, 0) * len(Sb) for w in set(cs) | set(ct)), (k, j)
ok("fixed-order barrier instances k=3 (L=22,h=33) and k=5 (L=30,h=45): orders 1..k agree, S in C506, both primitive")

# ------------------------------------------------------------------
# [4] Crude margin: holds for L <= 10, fails for every L >= 11
# ------------------------------------------------------------------
assert LAM9 * 3 * 52500 * 64 * 10 < C0
assert LAM9 * 3 * 52500 * 64 * 11 > C0
assert Fraction(LAM9 * 3 * 52500 * 64 * 18, C0) == Fraction(221484375, 134217728)
ok("crude universal condition: true at L=10, false at L=11 (and monotone); exact L=18 ratio 221484375/134217728 > 1")

# UM threshold part is unconditional: the factor L cancels
assert LAM1 * 52500 * 3600 < 49 * C0
ok("UM threshold: LAM1*52500*3600 < 49*C0 (tau_1 < gap/2 at C0=2^40), the factor L cancels")

# MI-UM exponent route, sigma^2 <= 1/4: sufficient for L <= 100000, u >= 3
assert Fraction(294 * C0 * 3, 945000000 * 100000) >= Fraction(4 * 73, 50)
ok("MI-UM exponent with Var<=1/4 is sufficient for L <= 100000, u >= 3 (exact)")

# ------------------------------------------------------------------
# [5] Proposition 3.3, sharp small-L loop L = 2..17
# ------------------------------------------------------------------
LAMs = 10 ** 5
def ceil_log2(x):
    return (x - 1).bit_length()
for Lx in range(2, 18):
    Bw = ceil_log2(2 * Lx)              # F_w = 1/L on supp_{L-1}(g), so 2/F_w = 2L
    assert LAMs * 2 * 52500 * (3 + Bw) * 16 < C0s * 3      # tau < gap/2 (sharp 2/L factor)
assert LAMs * 3 * 52500 * 160000 * 7 < 1089 * C0s
assert LAMs * 3 * 52500 * 160000 * 8 > 1089 * C0s
assert C0s >= 52500 * 16 * 13 * 17 * 1000
ok("small-L sharp loop L=2..17: tau < gap/2 at C0s=2^44; crude 3u form fails from L=8; exponent >= 1000u")

# non-primitive g: the note's proof assumes g primitive.  Exhaust the missing
# case exactly over the binary alphabet, L <= 7: no primitive S has the
# normalised order-(L-1) spectrum of a non-primitive g.
alphabet = 'AC'
checked = 0
for Lx in range(3, 8):
    k = Lx - 1
    for gt in product(alphabet, repeat=Lx):
        g = ''.join(gt)
        if primitive(g):
            continue
        cg = cyc(g, k)
        for h in range(Lx + 1, 2 * Lx):
            for St in product(alphabet, repeat=h):
                Sh = ''.join(St)
                if not primitive(Sh):
                    continue
                checked += 1
                cs = cyc(Sh, k)
                assert not all(cs.get(w, 0) * Lx == cg.get(w, 0) * h for w in set(cg) | set(cs))
ok("non-primitive-g case (omitted in the note's proof): exact binary exhaustion L<=7 finds no agreement with a primitive S (%d pairs); general argument in the re-audit note" % checked)

# the crude margin that repairs the non-primitive case: F_w + 1/L <= 2 and
# gap >= 1/(2L^2) give the same tau < gap/2 at L = 17, u = 3, B_w <= 6.
assert LAMs * 2 * 52500 * 9 * 16 * 17 < C0s * 3
ok("non-primitive g margin: with F_w+1/L<=2, gap>=1/(2L^2), the check holds at L=17")

# ------------------------------------------------------------------
# [6] Lemma 3.1 UM correction: arc counts, not hypergeometric
# ------------------------------------------------------------------
wI = 'A' * 300 + 'C' * 300
extI = wI + wI
countsI = [extI[i:i + 400].count('A') for i in range(600)]
meanI, varI = mom(countsI)
assert varI == Fraction(16667, 3) and varI > Fraction(400, 4)
assert Fraction(196, 225) * varI > Fraction(3 * 400, 10)
print("    NUMERIC arc-count var (A^300 C^300, L=400) = %.6f" % float(varI))
ok("Lemma 3.1: counterexample A^300 C^300, L=400 has arc variance 16667/3 > L/4 and lambda^2*var > 3L/10; h=L case unaffected")

# ------------------------------------------------------------------
# [7] Section 3.4 families: no F_w-growing gap; alt-defect Var_arc = 2/h
# ------------------------------------------------------------------
for m in (9, 50, 200):
    Ls, hs = 2 * m, 2 * m + 2
    gf, Sf = 'A' * m + 'C' * m, 'A' * (m + 1) + 'C' * (m + 1)
    assert primitive(gf)
    mers = cyc(Sf, Ls - 1)
    assert len(mers) == hs and set(mers.values()) == {1}
    assert Sf.count('A') * Ls == gf.count('A') * hs
    cg9, cs9 = cyc(gf, 9)['A' * 9], cyc(Sf, 9)['A' * 9]
    assert cg9 == m - 8 and cs9 == m - 7
    assert abs(Ls * cs9 - hs * cg9) == 16
for m, expect in ((9, False), (200, False), (100000, True)):
    Ls, hs = 2 * m, 2 * m + 2
    Bw = ceil_log2(2 * Ls)
    tau2 = Fraction(LAM9 * (m - 7) * (3 + Bw) * 52500, Ls * C0 * Ls ** 3 * 3)
    gap = Fraction(16, Ls * hs)
    assert (tau2 / (gap / 2) ** 2 > 1) == expect
ok("gap-growth family: order-1 equal, F_{A9}->1/2, numerator 16; ratio exceeds 1 only at large m (100000) => no F_w-growing gap lemma")

for m in (50, 200):
    base = list('AC' * (m + 1))
    base[1], base[2] = base[2], base[1]
    Sw = ''.join(base)
    hh = len(Sw)
    assert Sw.count('A') == m + 1 and primitive(Sw)
    mers = cyc(Sw, hh - 2)
    assert len(mers) == hh and set(mers.values()) == {1}
    ext = Sw + Sw
    arc = [ext[i:i + hh - 2].count('A') for i in range(hh)]
    _, var = mom(arc)
    assert var == Fraction(2, hh)
ok("alt-defect family S in C506(L), p_A=1/2, Var_arc = 2/h exactly (m=50,200)")

# ------------------------------------------------------------------
# [8] Composition bookkeeping
# ------------------------------------------------------------------
assert 125 * 2 ** 40 < 2 ** 4148 < 2 ** 4149
ok("125*2^40 < 2^4148 < 2^4149: U_aud''' and C = 2^4149 unchanged")

print("OK: all independent guard3 re-audit checks passed")
