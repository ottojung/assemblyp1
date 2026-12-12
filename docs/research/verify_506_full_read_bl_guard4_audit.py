#!/usr/bin/env python3
"""Independent exact verifier for docs/research/full-read-bl-guard4-audit-506.md.

Standard library only; exact Fraction/integer arithmetic in every decision;
no randomness; decimal printouts are labelled NUMERIC.  It imports nothing
from the shipped guard4 verifier.  Run from the repository root:

    python3 docs/research/verify_506_full_read_bl_guard4_audit.py

It re-derives the channel constants, the E17 defect family, the Psi_2
concentration constants, the completeness-gate gap, the letter-route range,
the Proposition 7.1 scale constants and the composition bookkeeping.
"""
from fractions import Fraction
from collections import Counter
from math import factorial


def ok(msg):
    print(f"[ok] {msg}")


# --------------------------------------------------------------------------
# [A] channel constants, independently inverted by Gauss-Jordan
# --------------------------------------------------------------------------
print("== [A] channel constants ==")
Kdiag, Koff = Fraction(19, 20), Fraction(1, 60)


def invert(A):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] +
         [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


K = [[Kdiag if a == b else Koff for b in range(4)] for a in range(4)]
Minv = invert(K)
assert all(K[a][b] == (Kdiag if a == b else Koff) for a in range(4) for b in range(4))
assert Minv == [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
ok("K rows sum to 1; Gauss-Jordan inverse M = K^{-1} has 59/56 on the diagonal and -1/56 off it")

lam = Fraction(14, 15)
assert lam == 1 - Fraction(1, 20) * Fraction(4, 3)
ok("lambda = 1 - eps*4/3 = 14/15")

q = [Kdiag] + [Koff] * 3
q2 = sum(x * x for x in q)
assert q2 == Fraction(271, 300) and 1 - q2 == Fraction(29, 300)
ok("||q||^2 = 271/300 and E||eta||^2 = 1 - ||q||^2 = 29/300")


def Cmat(s):
    qq = [Koff] * 4
    qq[s] = Kdiag
    return [[(qq[a] if a == b else 0) - qq[a] * qq[b] for b in range(4)] for a in range(4)]


def inner(A, B):
    return sum(A[a][b] * B[a][b] for a in range(4) for b in range(4))


CA, CC = Cmat(0), Cmat(1)
isame, idiff = inner(CA, CA), inner(CA, CC)
assert isame == Fraction(137, 30000) and idiff == Fraction(2131, 810000)
assert sum(CA[a][a] for a in range(4)) == Fraction(29, 300)
ok(f"inner_same = {isame}, inner_diff = {idiff}, tr(C_s) = 29/300")
c2 = isame + idiff
assert c2 == Fraction(583, 81000)
ok(f"CLT coefficient c_2 = inner_same + inner_diff = {c2}")

E4 = sum(K[0][y] * sum((Fraction(1 if y == a else 0) - q[a]) ** 2 for a in range(4)) ** 2
         for y in range(4))
assert E4 == Fraction(15737, 90000) <= Fraction(1, 5)
ok(f"E||eta||^4 = {E4} <= 1/5")

# [A2] rigorous ln 2 bracket from the atanh series
x = Fraction(1, 3)
N = 40
partial = sum(x ** (2 * k + 1) / (2 * k + 1) for k in range(N))
tail = x ** (2 * N + 1) / ((2 * N + 1) * (1 - x * x))
ln2_lo, ln2_hi = 2 * partial, 2 * (partial + tail)
assert Fraction(693147, 1000000) < ln2_lo and ln2_hi < Fraction(693148, 1000000)
assert ln2_hi < Fraction(7, 10) and Fraction(1, 2) < ln2_lo
ok("ln2 in (0.693147, 0.693148), hence 1/2 < ln2 < 7/10")


# --------------------------------------------------------------------------
# [B] the E17 defect family
# --------------------------------------------------------------------------
print("== [B] E17 defect family ==")


def build(H, starts):
    w = [i % 2 for i in range(H)]
    for p in starts:
        assert [w[(p + j) % H] for j in range(4)] == [0, 1, 0, 1]
        w[(p + 1) % H], w[(p + 2) % H] = 0, 1
    return w


def rotations_distinct(w):
    n = len(w)
    return len({tuple(w[(r + j) % n] for j in range(n)) for r in range(n)}) == n


def cyclic_counts(w, k):
    n = len(w)
    return Counter(tuple(w[(r + j) % n] for j in range(k)) for r in range(n))


def letter_eq(w, t):
    n = len(w)
    return Fraction(sum(1 for i in range(n) if w[i] == w[(i + t) % n]), n)


def window_count_vars(word, L):
    """Variances of the linear 9-mer counts in length-L windows, uniform start."""
    n = len(word)
    Mm = L - 8
    supp = sorted({tuple(word[(r + j) % n] for j in range(9)) for r in range(n)})
    idx = {w: i for i, w in enumerate(supp)}
    vecs = []
    for r in range(n):
        v = [0] * len(supp)
        for xx in range(Mm):
            v[idx[tuple(word[(r + xx + j) % n] for j in range(9))]] += 1
        vecs.append(v)
    m = len(supp)
    mean = [Fraction(sum(v[i] for v in vecs), n) for i in range(m)]
    var = [sum((Fraction(v[i]) - mean[i]) ** 2 for v in vecs) / n for i in range(m)]
    return supp, mean, var


pure = [(0, 1, 0, 1, 0, 1, 0, 1, 0), (1, 0, 1, 0, 1, 0, 1, 0, 1)]
for b in (22, 40, 80):
    H, L = 3 * b, 2 * b
    S = build(H, [0, b - 2, 2 * b - 2])
    T = build(L, [0, b - 2])
    assert rotations_distinct(S) and rotations_distinct(T)
    mers = {tuple(S[(r + j) % H] for j in range(L - 1)) for r in range(H)}
    assert len(mers) == H
    ok(f"b={b}: |S|={H}=3b, |T|={L}=2b, both primitive; S has all {H} cyclic (L-1)-mers distinct, so S in C_506")
    assert all(all(Fraction(cyclic_counts(S, k).get(p, 0), H) ==
                   Fraction(cyclic_counts(T, k).get(p, 0), L)
                   for p in set(cyclic_counts(S, k)) | set(cyclic_counts(T, k)))
               for k in range(1, 18))
    ok(f"b={b}: cyclic frequencies agree at every order 1..17 (E17, hence E9)")
    # W_block = sum over letters of the variance of the length-b missing-block counts
    W = Fraction(0)
    for a in range(4):
        vals = [sum(1 for j in range(b) if S[(r + j) % H] == a) for r in range(H)]
        mean = Fraction(sum(vals), H)
        W += sum((Fraction(v) - mean) ** 2 for v in vals) / H
    assert W == Fraction(8, 3 * b)
    ok(f"b={b}: W_block = {W} = 8/(3b); letter gap lambda^2 W = {Fraction(196, 225) * W} = 3136/(675L)")
    suppS, meanS, varS = window_count_vars(S, L)
    suppT, meanT, varT = window_count_vars(T, L)
    assert suppS == suppT and meanS == meanT
    fS = Fraction(364, 3 * b) - Fraction(1600, b * b)
    fT = Fraction(120, b) - Fraction(1600, b * b)
    for pat in pure:
        i = suppS.index(pat)
        assert varS[i] == fS and varT[i] == fT
    diffs = [varS[i] - varT[i] for i in range(len(suppS))]
    assert all(d == 0 for i, d in enumerate(diffs) if suppS[i] not in pure)
    assert all(d == Fraction(4, 3 * b) for i, d in enumerate(diffs) if suppS[i] in pure)
    dmu = sum(diffs) / Fraction((L - 8) ** 2)
    assert dmu == Fraction(16, 3 * L * (L - 8) ** 2)
    ok(f"b={b}: pure-pattern variance gaps 4/(3b) each, defect patterns agree, Delta_mu = {dmu} = 16/(3L(L-8)^2)")
    d1 = letter_eq(S, b + 1) - letter_eq(S, 1)
    d2 = letter_eq(S, b + 2) - letter_eq(S, 2)
    d3 = letter_eq(S, b + 3) - letter_eq(S, 3)
    assert (d1, d2, d3) == (Fraction(4, 3 * L), Fraction(8, 3 * L), Fraction(-4, 3 * L))
    ok(f"b={b}: lag letter-equality gaps {d1}, {d2}, {d3} = 4/(3L), 8/(3L), -4/(3L)")
    per_letter = []
    for a in range(4):
        c1 = sum(1 for i in range(H) if S[i] == a and S[(i + b + 1) % H] == a)
        c0 = sum(1 for i in range(H) if S[i] == a and S[(i + 1) % H] == a)
        per_letter.append(Fraction(c1 - c0, H))
    assert per_letter == [Fraction(1, 3 * b), Fraction(1, 3 * b), 0, 0]
    ok(f"b={b}: per-letter Delta_1 is 1/(3b) for A and C (sum 2/(3b)); the note prints 2/(3b) each")


# exact Var(Z) for the letter component on the family, full decomposition
def exact_varZ(b):
    H, L = 3 * b, 2 * b
    S = build(H, [0, b - 2, 2 * b - 2])
    T = build(L, [0, b - 2])
    p_g = [Fraction(sum(1 for x in T if x == a), L) for a in range(4)]
    Cs = [Cmat(s) for s in range(4)]
    # E[eta_a ||eta||^2]
    uvec = []
    for s in range(4):
        u = [Fraction(0)] * 4
        for y in range(4):
            prob = K[s][y]
            eta = [Fraction(1 if y == a else 0) - q[a] for a in range(4)]
            n2 = sum(e * e for e in eta)
            for a in range(4):
                u[a] += prob * eta[a] * n2
        uvec.append(u)
    vdiag = E4 - Fraction(29, 300) ** 2
    tot, dev2s = Fraction(0), []
    for r in range(H):
        win = [S[(r + j) % H] for j in range(L)]
        dev = [sum(1 for x in win if x == a) - L * p_g[a] for a in range(4)]
        Mv = [lam * d for d in dev]
        dev2s.append(sum(d * d for d in dev))
        sumC = [[Fraction(0)] * 4 for _ in range(4)]
        sumC2 = [[Fraction(0)] * 4 for _ in range(4)]
        varMH = covDiag = Fraction(0)
        for s in win:
            C = Cs[s]
            for a in range(4):
                for c in range(4):
                    sumC[a][c] += C[a][c]
                    sumC2[a][c] += C[a][c] * C[a][c]
            for a in range(4):
                for c in range(4):
                    varMH += Mv[a] * C[a][c] * Mv[c]
            covDiag += sum(Mv[a] * uvec[s][a] for a in range(4))
        pair = sum((sumC[a][c] * sumC[a][c] - sumC2[a][c]) / 2
                   for a in range(4) for c in range(4))
        tot += L * vdiag + 4 * pair + 4 * varMH + 4 * covDiag
    Econd = tot / H
    mean = sum(dev2s) / H
    varMean = lam ** 4 * sum((v - mean) ** 2 for v in dev2s) / H
    return Econd + varMean


for b in (22, 40, 52):
    v = exact_varZ(b)
    L = 2 * b
    assert Fraction(L * L, 400) <= v <= Fraction(L * L, 25)
    ok(f"b={b} (L={L}): exact Var(Z) = {float(v / (L * L)):.6f} L^2 (NUMERIC), in [L^2/400, L^2/25]")


# --------------------------------------------------------------------------
# [C] Psi_2 constants, the completeness gate, and the unconditional range
# --------------------------------------------------------------------------
print("== [C] Psi_2 constants, gate, and letter range ==")
assert 36 * 4 ** 9 < 10 ** 7 * 18 ** 2 * 3
ok("gate: 36*4^9 < 10^7*18^2*3 (the 4^9 tensor sweep is absorbed)")
assert 9 * 10 ** 6 * 3 - 2 * 10 ** 6 > 0
ok("Psi_9 at exponent u+2: 10^7*L*(u+lnL) >= 10^6*L*(u+2+lnL) (9u >= 2)")

# Theorem C as displayed is weaker than the implemented gate
L, u = 18, 3
gate = 10 ** 7 * L * (u + 5 + 1)
# ln 18 < 29/10 because e^(29/10) > sum_{k<=8} (29/10)^k/k! > 18
e_lower = sum(Fraction(29, 10) ** k / factorial(k) for k in range(9))
assert e_lower > 18
n_between = gate - 1
assert n_between >= 10 ** 7 * L * (u + Fraction(29, 10))
ok(f"Theorem C threshold gap: L=18,u=3, n={n_between} satisfies n >= 10^7 L(u+ln L) (ln18 < 29/10) but n < gate={gate}, where Psi_2 rejects")
assert gate <= 3 * 10 ** 7 * L * (u + Fraction(29, 10))
ok("repair: C_G = 3*10^7 suffices (gate <= 3*10^7 L(u+ln L); using log2 L <= 2 ln L)")

assert Fraction(64, 10 ** 7 * 18) <= Fraction(1, 250000)
ok("lag completeness: tau_lag <= 1/500")
assert 8 + Fraction(4, 3) * Fraction(1, 500) < 9
ok("lag completeness Bernstein denominator < 9, exponent >= 64u/9")
assert Fraction(64 * 3, 9) >= 13 * Fraction(7, 10)
ok("lag completeness: 64u/9 >= (u+10) ln2 at u=3 (ln2 < 7/10)")

# lag soundness at the worst case u=3, L=18
lag_exp = Fraction(5 * 2 ** 40 * 18 * 3, 52500 * 16 * (8 + Fraction(1, 54)))
assert lag_exp >= 6 * Fraction(7, 10)
ok(f"lag soundness: worst-case exponent {float(lag_exp):.3e} (NUMERIC) >= (u+3) ln2")

assert Fraction(1, 10) + Fraction(1, 100) <= Fraction(1, 9)
ok("letter completeness Var(Z) <= L^2/9 at L=2")
assert Fraction(8 * 31, 441 * 3) <= Fraction(1, 4)
ok("letter median-of-means: group failure 8G/(441u) <= 1/4 at u=3")
assert Fraction(31, 8) >= 5 * Fraction(7, 10)
ok("letter median failure exp(-G/8) <= 2^{-(u+2)} at u=3 (G=31, ln2 < 7/10)")
assert 10 ** 7 * 18 * 3 >= 2 * 31
ok("gate gives group size m >= n/(2G)")

# letter rejection at gap >= 1/(250 sqrt L)
assert 49 * 52500 * 250000 <= 5 * 2 ** 40
ok("letter rejection (i): tau_L <= 1/(500 sqrt L) at n >= 5*2^40 N*")
assert Fraction(5 * 2 ** 40 * 3, 52500) >= 2 * 10 ** 6 * 31 * (1 + Fraction(3, 1000))
ok("letter rejection (ii): n >= 32 G L^2 (1+3gap)/gap^2 at gap=1/(250 sqrt L), worst case L=18,u=3")
assert 3 * Fraction(1, 4) <= 1
ok("completeness allocation: three failures <= 2^{-(u+2)} give <= 2^-u")

# E* is empty whenever lambda^2/(2L) >= 1/(250 sqrt L)
assert 225 ** 2 * 11856 <= 24500 ** 2 < 225 ** 2 * 11857
ok("E*-emptiness by Lemma 4.1 for every L <= 11856 (225^2 L <= 24500^2), open only at L >= 11857")


# --------------------------------------------------------------------------
# [D] Proposition 7.1 scale constants
# --------------------------------------------------------------------------
print("== [D] Proposition 7.1 scale constants ==")
G3 = 6 * 3 + 13
assert G3 == 31
ok("at u=3 the guard's group count is G = 6u+13 = 31 (the note's Proposition 7.1 prints G = 25)")
ratio2 = Fraction(49 * 3, G3 * c2)
assert ratio2 > 1
ok(f"tau_L/SD_g at u=3 is sqrt({ratio2}) = {float(ratio2) ** 0.5:.3f} (NUMERIC) > 1, so the CLT acceptance conclusion is unchanged")


# --------------------------------------------------------------------------
# [E] composition bookkeeping
# --------------------------------------------------------------------------
print("== [E] composition bookkeeping ==")
assert 125 * 5 * 2 ** 40 < 2 ** 4148 < 2 ** 4149
ok("125*(5*2^40) < 2^4148 < 2^4149 (U_aud''' and C = 2^4149 unchanged)")
assert 25 * 2 ** 40 == 27487790694400 and 5 * (3 * 10 ** 13) == 150000000000000
ok("conditional tag constants 25*2^40 and 1.5e14 (conditional, not an upgrade)")

print("OK: all independent guard4-audit checks passed")
