#!/usr/bin/env python3
"""Independent bounded checks for the audit of the near-periodic repair note.

Standard library only.  Exact integer / Fraction arithmetic throughout except
where a line is explicitly labelled numeric (floating point, evidence only).
Written from the definitions in the problem setting and in
`near-periodic-repair-506.md`; it does not import the audited verifier.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import e, gcd, log, sqrt
from random import Random


# ------------------------------------------------------------------ utilities
def rot(w, s):
    return w[s:] + w[:s]


def minperiod(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


def D(S, g):
    n = len(S)
    return sum(S[x] != S[(x + g) % n] for x in range(n))


def fold_majority(S, h):
    """Folded majority word of length h and the number of disagreeing positions.

    Ties are broken by the smallest letter.
    """
    L = len(S)
    V = []
    for c in range(h):
        cnt = Counter(S[x] for x in range(c, L, h))
        V.append(min(cnt, key=lambda a: (-cnt[a], a)))
    V = tuple(V)
    r = sum(S[x] != V[x % h] for x in range(L))
    return V, r


def divisors(L):
    return [h for h in range(1, L + 1) if L % h == 0]


def candidates(S):
    """The note's candidate filter on h < L, plus the running minimum."""
    L = len(S)
    out = []
    running = None
    for h in divisors(L):
        if h == L:
            continue
        Dh = D(S, h)
        if (Dh <= F(L, 2 * h)) and (running is None or 3 * Dh <= running):
            out.append((h, Dh))
        if running is None or Dh < running:
            running = Dh
    return out


# --------------------------------------------------------- channel constants
K_aa = F(19, 20)
K_ab = F(1, 60)
assert K_aa + 3 * K_ab == 1                       # K is a stochastic matrix
mu = K_aa ** 2 + 3 * K_ab ** 2
p0 = 1 - mu
p_ne = 2 * K_aa * K_ab + 2 * K_ab ** 2
assert mu == F(271, 300) and p0 == F(29, 300) and p_ne == F(29, 900)
assert (1 - p_ne) - p0 == F(196, 225)             # lambda^2
alpha, beta = F(59, 56), F(-1, 56)
assert alpha + 3 * beta == 1
assert K_aa * alpha + 3 * K_ab * beta == 1
assert K_ab * alpha + (K_aa + 2 * K_ab) * beta == 0
print(f"[ok] channel constants exact: mu={mu}, p0={p0}, p_ne={p_ne}, "
      f"lambda^2=196/225, alpha={alpha}, beta={beta}")


# ------------------------- 1. Lemma 2.1: {g : D_g <= 2r} = p Z_L, p = min>0
# Exhaustive binary L <= 12 and ternary L <= 7, all minimal-period W, all
# defect sets with r <= M/4, all defect letters (binary: the other letter;
# ternary: every choice for r <= 2, then a fixed choice plus seeded random
# choices).
checked_sub = 0


def check_subgroup(L, p, W, E, letters, alphabet):
    global checked_sub
    M = L // p
    S = [W[x % p] for x in range(L)]
    for y, a in zip(E, letters):
        S[y] = a
    S = tuple(S)
    if minperiod(S) != L:
        return
    H = [g for g in range(L) if D(S, g) <= 2 * len(E)]
    assert H == [g for g in range(L) if g % p == 0], (L, p, W, E, letters)
    assert min(g for g in H if g > 0) == p
    assert all(2 * D(S, g) >= 3 * M for g in range(L) if g % p), (L, p, W, E)
    checked_sub += 1


for L in range(4, 13):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(2), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    check_subgroup(L, p, W, E, tuple(1 - W[y % p] for y in E), 2)

rng = Random(506)
for L in range(4, 8):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(3), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    choices = [tuple((W[y % p] + 1) % 3 for y in E)]
                    if r <= 2:
                        choices = list(product(*[[(W[y % p] + 1) % 3,
                                                  (W[y % p] + 2) % 3] for y in E]))
                    else:
                        choices += [tuple((W[y % p] + rng.randrange(1, 3)) % 3
                                          for y in E) for _ in range(4)]
                    for letters in choices:
                        check_subgroup(L, p, W, E, letters, 3)
print(f"[ok] subgroup identity {{g: D_g<=2r}} = p Z_L, p = min positive, and "
      f"D_g >= 3M/2 off p Z_L: {checked_sub} exact words "
      f"(binary L<=12 all defect letters, ternary L<=7)")


# -------------------------------------- 2. d_W(s) >= 2 for s not 0 mod p
checked_dw = 0
for p in range(1, 13):
    for W in product(range(2), repeat=p):
        if minperiod(W) != p:
            continue
        for s in range(1, p):
            assert sum(W[c] != W[(c + s) % p] for c in range(p)) >= 2
            checked_dw += 1
for p in range(1, 8):
    for W in product(range(3), repeat=p):
        if minperiod(W) != p:
            continue
        for s in range(1, p):
            assert sum(W[c] != W[(c + s) % p] for c in range(p)) >= 2
            checked_dw += 1
print(f"[ok] d_W(s) >= 2 for s != 0 (mod p) on {checked_dw} minimal-period words")


# ------------------- 3./4. candidate count and Lemma 2.4 (selection rule)
checked_sel = 0
max_cands = 0
for L in range(4, 15):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(2), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    S = [W[x % p] for x in range(L)]
                    for y in E:
                        S[y] = 1 - W[y % p]
                    S = tuple(S)
                    if minperiod(S) != L:
                        continue
                    cand = candidates(S)
                    hs = [h for h, _ in cand]
                    assert p in hs, (L, p, W, E, hs)
                    bound = log(L / 2, 3) + 1
                    assert len(cand) <= bound + 1e-12, (L, p, W, E, cand, bound)
                    max_cands = max(max_cands, len(cand))
                    admissible = [(fold_majority(S, h)[1], h) for h in hs
                                  if fold_majority(S, h)[1] <= F(L, 4 * h)]
                    assert admissible
                    rh, h = min(admissible)
                    assert h % p == 0, (L, p, W, E, h, rh)
                    assert rh <= r, (L, p, W, E, h, rh, r)
                    checked_sel += 1
print(f"[ok] candidate count <= log_3(L/2)+1 (observed max {max_cands}) and "
      f"selection with the admissibility filter returns h a multiple of p with "
      f"r_h <= min(r, M_h/4): {checked_sel} exact words (binary L<=14)")


# ------------------- 5. the L=2000 representation-collision family (Thm 2.2)
L0, p0, Ws = 2000, 2, "AC"
E0 = list(range(1, 1993, 8))
assert len(E0) == 249
S0 = [Ws[x % p0] for x in range(L0)]
for y in E0:
    S0[y] = "A"
S0 = tuple(S0)
M0 = L0 // p0
profiles = {h: fold_majority(S0, h) for h in divisors(L0)}
assert profiles[2] == (tuple("AC"), 249)
assert profiles[4][1] == 249
assert "".join(profiles[8][0]) == "AAACACAC" and profiles[8][1] == 1
assert all(profiles[h][1] == 1 for h in (8, 16, 40, 200))
assert D(S0, 2) == 498 and D(S0, 8) == 2
assert 8 <= sqrt(L0 / log(L0))
# the selected representation under the rule is h=8 with one defect
cand0 = candidates(S0)
adm0 = [(profiles[h][1], h) for h, _ in cand0 if profiles[h][1] <= F(L0, 4 * h)]
assert min(adm0) == (1, 8), adm0
# V_8 is not a rotation of W: so the folding stage does not return W when h*>p
V8 = profiles[8][0]
assert not any(rot(V8, s) == tuple(Ws) for s in range(8))
# but [S] is reconstructed from (V_8, c0, a)
c0 = next(c for c in range(8) if any(S0[x] != V8[x % 8] for x in range(c, L0, 8)))
a0 = next(S0[x] for x in range(c0, L0, 8) if S0[x] != V8[c0])
for y in range(c0, L0, 8):
    rec = list(V8[x % 8] for x in range(L0))
    rec[y] = a0
    assert any(rot(tuple(rec), s) == S0 for s in range(L0))
print("[ok] L=2000 family: r_2=249, r_4=249, r_8=r_16=r_40=r_200=1, D_2=498, "
      "D_8=2; the rule selects (r,h)=(1,8); V_8=AAACACAC is not a rotation of "
      "W=AC; [S] is recovered from (V_8,c0,a) for every y = c0 mod 8")


# ------------------------------- 6. one-defect representation determines [S]
checked_r1 = 0
for h in range(2, 8):
    for mult in range(2, 6):
        L1 = h * mult
        for V in product(range(3), repeat=h):
            if minperiod(V) != h:
                continue
            for c0 in range(h):
                for a0 in range(3):
                    if a0 == V[c0]:
                        continue
                    for y in range(c0, L1, h):
                        S1 = list(V[x % h] for x in range(L1))
                        S1[y] = a0
                        if minperiod(S1) != L1:
                            continue
                        for y2 in range(c0, L1, h):
                            S2 = list(V[x % h] for x in range(L1))
                            S2[y2] = a0
                            assert any(rot(tuple(S2), s) == tuple(S1)
                                       for s in range(L1))
                        checked_r1 += 1
print(f"[ok] total-defect-one reconstruction: every y in the defect residue "
      f"gives the same rotation class ({checked_r1} exact cases)")


# ---------------------- 7. Bernstein / Chernoff constants, union-bound grid
assert F(49, 295) > F(1, 8)                       # bin majority exponent
assert F(1681, 4420) > 0                          # alignment worst case d=2
for Mm in range(2, 1000):                         # per-letter exponent >= 49/485 n/M
    assert F(49, 225) / (2 * Mm + F(14, 45)) >= F(49, 485) / Mm
# medoid Chernoff with c1=1: K = t+lnL seeds, each exact with prob >= 1-eta
eta = F(1, 100000)
q_exact = 1 - eta
# exact exponent D(1/2 || q) = (1/2)ln(1/(4 q (1-q)))
exponent = 0.5 * log(1.0 / (4.0 * float(q_exact) * float(eta)))
assert exponent > 5.0
for t in (3.0, 30.0, 1000.0):
    K = t + log(2000.0)
    assert exponent * K >= t * log(2) + log(3), (t, exponent * K)
# union bounds on the divisor grid (numeric), using M = L/p and the actual
# exponents rather than a conservative M=2
numeric_ok = True
for Lg in (2000, 5000, 20000, 100000, 1000000):
    for pg in divisors(Lg):
        if 2 * pg > Lg or pg > sqrt(Lg / log(Lg)):
            continue
        Mg = Lg / pg
        for t in (3.0, 8.0, 30.0):
            # bin majority over all reads: p exp(-(49/295) n M) <= delta/3
            expo = (49.0 / 295.0) * 16 * Lg * (t + log(Lg)) * Mg
            if expo < t * log(2) + log(pg) + log(3):
                numeric_ok = False
            # per-letter test: 3p exp(-(49/485) n/M) <= delta/3
            expo2 = (49.0 / 485.0) * 16 * pg * (t + log(Lg))
            if expo2 < t * log(2) + log(3 * pg) + log(3):
                numeric_ok = False
            # alignment: p exp(-(1681/4420) M) <= delta/3
            if (1681.0 / 4420.0) * Mg < t * log(2) + log(pg) + log(3):
                numeric_ok = False
assert numeric_ok
print("[ok] constants: 49/295>1/8, 1681/4420>0, per-letter 49/485 for M>=2; "
      "medoid Chernoff exponent ~5.06 per seed; union bounds hold on the "
      "L>=2000 divisor grid (numeric)")


# ------------- 7b. corrected folding lemma: p not dividing h => r_h >= M-r
checked_fold = 0
for L in range(4, 15):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(2), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    S = [W[x % p] for x in range(L)]
                    for y in E:
                        S[y] = 1 - W[y % p]
                    S = tuple(S)
                    if minperiod(S) != L:
                        continue
                    for h in divisors(L):
                        if h == L or h % p == 0:
                            continue
                        _, rh = fold_majority(S, h)
                        assert rh >= M - r, (L, p, W, E, h, rh, M - r)
                        checked_fold += 1
print(f"[ok] corrected folding lemma r_h >= M-r whenever p does not divide h "
      f"({checked_fold} exact instances, binary L<=14)")


# ----------------- 7c. per-seed exactness eta with the factor 3, and medoid metric
# per-bin majority failure <= 3 exp(-(49/295) M) <= exp(-M/8) once M >= 27
for Mm in range(27, 5000):
    assert 3 * e ** (-(49.0 / 295.0) * Mm) <= e ** (-Mm / 8.0)
worst_eta = 0.0
for Lg in (2000, 5000, 20000, 100000, 1000000):
    for pg in divisors(Lg):
        if 2 * pg > Lg or pg > sqrt(Lg / log(Lg)):
            continue
        Mg = Lg / pg
        eta_g = 3 * pg * e ** (-(49.0 / 295.0) * Mg)
        worst_eta = max(worst_eta, eta_g)
        assert eta_g <= 1e-5, (Lg, pg, eta_g)
# min-shift Hamming distance on rotation classes is a metric (exact, random):
# d(X,Z) <= d(X,Y) + d(Y,Z) for the repair of Lemma 3.3's medoid comparison.
def shift_dist(X, Y):
    h = len(X)
    return min(sum(X[c] != Y[(c + s) % h] for c in range(h)) for s in range(h))

rng2 = Random(506506)
checked_tri = 0
for h in range(2, 11):
    for _ in range(60):
        X = tuple(rng2.randrange(4) for _ in range(h))
        Y = tuple(rng2.randrange(4) for _ in range(h))
        Z = tuple(rng2.randrange(4) for _ in range(h))
        assert shift_dist(X, Z) <= shift_dist(X, Y) + shift_dist(Y, Z)
        checked_tri += 1
print(f"[ok] per-seed eta <= 3h exp(-(49/295)M) <= {worst_eta:.2e} <= 1e-5 on "
      f"the divisor grid, and 3exp(-(49/295)M)<=exp(-M/8) for M>=27; "
      f"min-shift Hamming triangle inequality on {checked_tri} random triples")


# ------------------------------- 8. p above sqrt(L/ln L): seed bound fails
L0 = 2000
worst = 0.0
for pg in divisors(L0):
    if 2 * pg > L0 or pg > sqrt(L0 / log(L0)):
        continue
    worst = max(worst, pg * e ** (-(L0 // pg) / 8.0))
assert worst <= 3e-6
pg = 500
Mg = L0 // pg
assert pg > sqrt(L0 / log(L0)) and Mg == 4
assert pg * e ** (-Mg / 8.0) > 300
# the class is nonempty at M=4: W = A^499 C, one defect, r=1 <= M/4
Wbig = "A" * 499 + "C"
Sbig = list((Wbig * 4)[:L0])
Sbig[0] = "C"
Sbig = tuple(Sbig)
assert minperiod(Sbig) == L0
Vbig, rbig = fold_majority(Sbig, 500)
assert rbig == 1 and rbig <= F(L0, 4 * 500)
# and r^2 can exceed L: r = M/4 gives r^2 <= L ln L / 16, which exceeds L
# exactly when L > e^16 (numeric); at L=2000 the factor is ln(2000)/16 < 1
for Lg in (2000, 10 ** 7, 10 ** 9):
    assert (log(Lg) > 16) == (Lg > e ** 16)
assert log(2000) / 16 < 1 < log(10 ** 9) / 16
print("[ok] p>sqrt(L/lnL): L=2000,p=500,M=4 is populated (W=A^499 C, one "
      "defect) and p e^(-M/8)>300, so the seed bound fails; in range the max "
      f"is {worst:.2e}")


# ------------------------------------------------ 9. work accounting checks
# K^2 <= n is exactly t+lnL <= 16L/c1^2 with c1=1
for Lg in (2000, 5000, 20000, 100000):
    for t in (3.0, 30.0, 1000.0):
        if t + log(Lg) <= 16 * Lg:
            assert (t + log(Lg)) ** 2 <= 16 * Lg * (t + log(Lg))
# h log h <= L on the folding range
for Lg in (2000, 5000, 20000, 100000, 1000000):
    for hg in divisors(Lg):
        if hg <= sqrt(Lg / log(Lg)):
            assert hg * log(hg) <= Lg
# the selection front end is not included in Theorem B: it needs D_h (or an
# r_h estimate) at every divisor.  Count the divisors as the front-end factor.
for Lg in (2000, 5000, 20000, 100000, 1000000):
    print(f"    L={Lg}: tau(L)={len(divisors(Lg))} candidate evaluations "
          f"needed by the exact selection")
print("[ok] work range K^2<=n and h log h<=L hold; selection needs one "
      "folding/convolutions per divisor, i.e. O(nL tau(L)) or O(nL log L) by "
      "all-lag convolution, not O(nL)")
print("OK: all near-periodic repair audit checks passed")
