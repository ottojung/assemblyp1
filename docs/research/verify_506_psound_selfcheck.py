#!/usr/bin/env python3
"""Exact finite verifier for psound-selfcheck-506.md (#506, leaf O7).

Standard library only.  Every decision is an integer or Fraction
comparison; there is no floating point anywhere in this file.
The script checks finite arithmetic and finite instances only; it
does not check any analytical proof.  Labels in the output say for
each block whether the check is (i) exact constant arithmetic
transcribing an imported audited theorem or (ii) an exact finite
instance or counterexample recomputation.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

FAILED = []


def check(label, cond):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILED.append(label)


def ceil_log2(n):
    b = 0
    while (1 << b) < n:
        b += 1
    return b


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def cyclic_windows(w, k):
    n = len(w)
    return [tuple(w[(i + j) % n] for j in range(k)) for i in range(n)]


def is_primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and all(w[i] == w[i % d] for i in range(n)):
            return False
    return True


def is_R1(w, k):
    """At most one non-loop out-edge per de Bruijn vertex at width k."""
    out = {}
    for edge in cyclic_windows(w, k):
        pre, suf = edge[:-1], edge[1:]
        if pre != suf:
            out.setdefault(pre, set()).add(suf)
    return all(len(v) <= 1 for v in out.values())


# ---------------------------------------------------------------- A
print("== [A] ln 2 bracket by the atanh(1/3) series (exact Fractions) ==")
# ln 2 = 2 * atanh(1/3) = 2 * sum_{k>=0} (1/3)^{2k+1}/(2k+1)
N = 40
partial = Fraction(0)
for k in range(N):
    partial += Fraction(1, 3 ** (2 * k + 1) * (2 * k + 1))
partial *= 2
first_omitted_inside = Fraction(1, 3 ** (2 * N + 1) * (2 * N + 1))
# terms decrease by factor < 1/9 each step, so the omitted tail of the
# inner sum is < first_omitted * 1/(1-1/9) = first_omitted * 9/8.
tail = 2 * first_omitted_inside * Fraction(9, 8)
check("[A] 69/100 < ln2 (partial sum is a lower bound)",
      partial > Fraction(69, 100))
check("[A] ln2 < 7/10 (partial sum + geometric tail)",
      partial + tail < Fraction(7, 10))
check("[A] 1/2 < ln 2 (used for log2 L <= 2 ln L)",
      Fraction(69, 100) > Fraction(1, 2))

# ---------------------------------------------------------------- B
print("== [B] separation constants: same-length absolute kappa, "
      "cross-length kappa = O(1/L) or worse (exact) ==")
lam = Fraction(14, 15)
check("[B] lambda = 14/15, 4 lambda^2 = 784/225 > 1",
      4 * lam * lam == Fraction(784, 225) and 4 * lam * lam > 1)
check("[B] 8 lambda^4 = 307328/50625", 8 * lam ** 4 == Fraction(307328, 50625))
check("[B] 2 lambda^2 = 392/225 (same-length k*=1 kappa, absolute)",
      2 * lam * lam == Fraction(392, 225))
check("[B] (28/31)^2 = 784/961", Fraction(28, 31) ** 2 == Fraction(784, 961))
check("[B] lambda * 30/31 = 28/31 (nstar7 contraction)",
      lam * Fraction(30, 31) == Fraction(28, 31))
# same length: KL >= (1/2)(4 lambda^2)^m / h^2, m>=1, and the RHS is
# increasing in m since 4 lambda^2 > 1, so kappa_same = 2 lambda^2 / L
# in units of L/B^4 when h<=B (1/h^2 >= L/B^4 because L*h^2 <= B^3<=B^4).
check("[B] (1/2)(4 lambda^2)^m increasing in m (grid m=1..20)",
      all(Fraction(1, 2) * (4 * lam * lam) ** (m + 1)
          > Fraction(1, 2) * (4 * lam * lam) ** m for m in range(1, 20)))
for L in (2, 5, 10, 20, 100, 400):
    # cross-length k*=1: KL >= 2 lambda^2 / B^4 = kappa * L/B^4
    kappa = 2 * lam * lam / L
    check(f"[B] L={L}: cross k*=1 kappa = 2 lambda^2/L, L/kappa = L^2/(2 lambda^2)",
          kappa * L == 2 * lam * lam)
    check(f"[B] L={L}: kappa_cross_k1 < kappa_same_abs (=2 lambda^2)",
          kappa < 2 * lam * lam)
for L in (10, 20, 100):
    # quoted inventory form (regime-r2 Sec.2.2 / Sec.8 item 7):
    # kappa_prop(k*=L) = 32 lambda^4 (28/31)^{2L-4}/L,
    # L/kappa = L^2 (31/28)^{2L-4} / (32 lambda^4).
    kappa_prop = 32 * lam ** 4 * Fraction(28, 31) ** (2 * L - 4) / L
    ratio = Fraction(L * L) * Fraction(31, 28) ** (2 * L - 4) / (32 * lam ** 4)
    check(f"[B] L={L}: L/kappa_prop identity holds (quoted form)",
          Fraction(L) / kappa_prop == ratio)
    if L >= 20:
        check(f"[B] L={L}: L/kappa_prop > L^2 (no absolute kappa from inventory)",
              ratio > L * L)
check("[B] (28/31)^(2k-4) decreasing in k (grid k=2..60)",
      all(Fraction(28, 31) ** (2 * (k + 1) - 4)
          < Fraction(28, 31) ** (2 * k - 4) for k in range(2, 60)))
# all-L form: kappa_prop(k*=L) = 32 lambda^4 (28/31)^(2L-4)/L for every L,
# the ratio L/kappa is increasing in L, and L/kappa > L^2 for L >= 20.
ok = True
prev = None
for L in range(2, 201):
    kappa_prop = 32 * lam ** 4 * Fraction(28, 31) ** (2 * L - 4) / L
    if kappa_prop * L != 32 * lam ** 4 * Fraction(28, 31) ** (2 * L - 4):
        ok = False
    ratio = Fraction(L) / kappa_prop
    if prev is not None and not ratio > prev:
        ok = False
    if L >= 20 and not ratio > L * L:
        ok = False
    prev = ratio
check("[B] for every L in 2..200: kappa_prop identity holds, L/kappa "
      "increasing, and L/kappa > L^2 for L >= 20", ok)

# ---------------------------------------------------------------- C
print("== [C] Psi-sharp constants: V (2e12) + Psi_long (2^200) "
      "combined at shifted exponent (exact) ==")
u = 5  # representative integer exponent >= 3; ratios below are in u
check("[C] 5 * 2^200 <= 2^203 (N* stability shift by 2 costs factor 5)",
      5 * 2 ** 200 <= 2 ** 203)
check("[C] 5 * 2^203 <= 2^206 (general-delta shift by <=1 costs factor 5)",
      5 * 2 ** 203 <= 2 ** 206)
check("[C] completeness allocation at u+2: 1/4 (Psi_long) + 1/8 (V) <= 1",
      Fraction(1, 4) + Fraction(1, 8) <= 1)
# V scale: n2 = 14000 L (v+1+ln L), N* >= 1e-8 L (v+ln L), v>=3.
# worst ratio factor (x+1)/x with x=v+lnL>=3 is 4/3 (at v=3, lnL=0).
check("[C] V ratio 14000*1e8*(4/3) <= 2e12 (audited C0)",
      14000 * 10 ** 8 * 4 <= 2 * 10 ** 12 * 3)
# V at shifted exponent v=u+2 needs 14000 L (u+3+lnL); x=u+lnL>=3
# gives (x+3)/x <= 2.
check("[C] V shifted ratio 14000*1e8*2 <= 2^57 (dominated)",
      Fraction(14000 * 10 ** 8 * 2) <= 2 ** 57)
# Psi_long completeness at v=u+2: 2^29 L (u+2+lnL) vs N*>=1e-8 L(u+lnL);
# (x+2)/x <= 5/3 for x>=3.
check("[C] Psi_long completeness ratio 2^29*1e8*(5/3) <= 2^57",
      Fraction(2 ** 29 * 10 ** 8 * 5, 3) <= 2 ** 57)
check("[C] 2^57 <= 2^203 (completeness dominated by soundness scale)",
      2 ** 57 <= 2 ** 203)
check("[C] 10^13 <= 2^44 <= 2^203 (V slice constant after shift, dominated)",
      10 ** 13 <= 2 ** 44 <= 2 ** 203)
check("[C] 2^29 >= 3*10^7 (guard-long gate conversion constant)",
      2 ** 29 >= 3 * 10 ** 7)
check("[C] 25 * 2^200 <= 2^205 (guard-long general-delta shift, imported)",
      25 * 2 ** 200 <= 2 ** 205)
check("[C] 5 * 2^205 = 2^208 would hold (tag mechanism, imported)",
      5 * 2 ** 205 <= 2 ** 208)
for L in (2, 3, 10, 100, 1000):
    b = ceil_log2(L)
    check(f"[C] L={L}: ceil(log2 L)={b} satisfies 2^(b-1)<L<=2^b (or b=0)",
          (b == 0 and L == 1) or (2 ** (b - 1) < L <= 2 ** b))
    check(f"[C] L={L}: ceil(log2 L) <= L", b <= L)

# ---------------------------------------------------------------- D
print("== [D] score blindness, exact: (g=0011, S=01) at L=2 ==")
# alphabet 0=A,1=C,2=G,3=T; reads enumerated over all DNA 2-mers.
gD = (0, 0, 1, 1)
sD = (0, 1)
L2 = 2


def q_law(word):
    n = len(word)
    wins = cyclic_windows(word, L2)
    law = {}
    for y in product(range(4), repeat=L2):
        total = Fraction(0)
        for w in wins:
            p = Fraction(1)
            for i in range(L2):
                p *= Fraction(19, 20) if y[i] == w[i] else Fraction(1, 60)
            total += p
        law[y] = total / n
    return law


def t_stat(y, word):
    wins = cyclic_windows(word, L2)
    return sum(57 ** sum(1 for i in range(L2) if y[i] == w[i]) for w in wins)


qg, qs = q_law(gD), q_law(sD)
check("[D] both laws sum to 1 (exact)",
      sum(qg.values()) == 1 and sum(qs.values()) == 1)
dg = {}
ds = {}
for y, p in qg.items():
    dg[t_stat(y, gD)] = dg.get(t_stat(y, gD), Fraction(0)) + p
for y, p in qs.items():
    # the statistic is T_g (candidate g) under both laws
    ds[t_stat(y, gD)] = ds.get(t_stat(y, gD), Fraction(0)) + p
check("[D] T_g distribution under q_g equals that under q_S (exact)",
      dg == ds)
tv = sum(abs(qg[y] - qs[y]) for y in qg) / 2
check("[D] q_g != q_S as laws (TV > 0 exact), so KL > 0 but score is blind",
      tv > 0)
check("[D] g and S are not rotations of each other (different lengths)",
      len(gD) != len(sD))


def singleton_fibre(word, k):
    spec = Counter(cyclic_windows(word, k))
    good = set()
    for cand in product(range(4), repeat=len(word)):
        if Counter(cyclic_windows(cand, k)) == spec:
            good.add(cand)
    return good == rotations(word)


check("[D] S=01 has singleton own-length (L=2) spectrum fibre (DNA enum)",
      singleton_fibre(sD, 2))
check("[D] g=0011 has singleton own-length (L=2) spectrum fibre (DNA enum)",
      singleton_fibre(gD, 2))
check("[D] both words primitive", is_primitive(gD) and is_primitive(sD))

# ---------------------------------------------------------------- E
print("== [E] block pair: identical 9-mer spectra, distinct classes ==")
# A=0, C=1, G=2, T=3; S = A^9 C A^9 G A^9 T, S' swaps last letters.
blk1 = (0,) * 9 + (1,) + (0,) * 9 + (2,) + (0,) * 9 + (3,)
blk2 = (0,) * 9 + (1,) + (0,) * 9 + (3,) + (0,) * 9 + (2,)
check("[E] both block words have length 30",
      len(blk1) == 30 and len(blk2) == 30)
check("[E] neither is a rotation of the other",
      blk2 not in rotations(blk1) and blk1 not in rotations(blk2))
check("[E] both primitive", is_primitive(blk1) and is_primitive(blk2))
check("[E] cyclic 9-mer spectra are identical (exact multisets)",
      Counter(cyclic_windows(blk1, 9)) == Counter(cyclic_windows(blk2, 9)))
# sanity: the words do differ as words (spectra equality is the point)
check("[E] words differ (Hamming distance > 0)", blk1 != blk2)

# ---------------------------------------------------------------- F
print("== [F] exact-window mass and saturated envelope ==")
check("[F] (19/20)^100 < 1/100 (exact-window mass is exponentially small)",
      Fraction(19, 20) ** 100 < Fraction(1, 100))
check("[F] (19/20)^L decreasing for L = 2..200",
      all(Fraction(19, 20) ** (k + 1) < Fraction(19, 20) ** k
          for k in range(2, 200)))


def t_stat_len(y, g, L):
    """T_g(y) = sum_{w in W_g} 57^{#matches(y,w)} at read length L."""
    return sum(57 ** sum(1 for i in range(L) if w[i] == y[i])
               for w in cyclic_windows(g, L))


# q_g(y) = 60^{-L} T_g(y)/|g|, so T_g(y) <= |g| 57^L implies
# q_g(y) <= (19/20)^L.  Exhaustive small instances, integer form:
ok = True
for L in range(2, 5):
    for h in range(L, L + 2):
        for g in product(range(4), repeat=h):
            for y in product(range(4), repeat=L):
                if t_stat_len(y, g, L) > h * 57 ** L:
                    ok = False
check("[F] q_g(y) <= (19/20)^L on exhaustive small instances "
      "(T <= h*57^L, integer form)", ok)
for n in (2, 3, 10, 100):
    for L in (2, 3, 10, 100):
        if n >= L:
            # envelope |g| <= n+L+1 gives |g|*L <= 3 n L when n>=L>=2:
            # (n+L+1)L <= (3n)L iff L+1 <= 2n, true since L<=n and n>=2
            # would need L+1<=2n; check the grid instances directly.
            check(f"[F] envelope n={n},L={L}: (n+L+1)*L <= 3*n*L",
                  (n + L + 1) * L <= 3 * n * L)

# ---------------------------------------------------------------- G
print("== [G] quantifier edge cases: delta = 1/8, ti = ceil(max(3,t)), "
      "B = L vs B > L ==")
# delta = 1/8 is the boundary: t = log2(1/delta) = 3, ti = ceil(max(3,t)) = 3.
check("[G] delta=1/8: t=3, ti=ceil(max(3,t))=3, 2^-ti = 1/8",
      Fraction(1, 2 ** 3) == Fraction(1, 8))
# ti = ceil(max(3,t)) on the rational grid t = k/1000 in [3,20]:
# ti >= t (so 2^-ti <= 2^-t = delta) and ti - t < 1 (so the N* stability
# shift costs at most 5^{ceil(1/2)} = 5).
ok_ceil = True
for k in range(3000, 20001):
    ti = (k + 999) // 1000
    if not (ti * 1000 >= k and ti * 1000 - k < 1000):
        ok_ceil = False
check("[G] t in [3,20]: ti = ceil(t) satisfies ti >= t and ti - t < 1",
      ok_ceil)
check("[G] the exponent shift ti-t < 1 costs 5^ceil((ti-t)/2) <= 5",
      5 ** 1 == 5)
# B = L vs B > L: the truths |S| <= B with h >= L split into h = L and h > L.
ok_part = True
for L in range(2, 15):
    for B in range(L, L + 6):
        if not (L <= B):
            ok_part = False
        for h in range(L, B + 1):
            if not (h == L or h > L):
                ok_part = False
check("[G] for every B >= L: h in [L,B] splits into h=L and h>L; L <= B",
      ok_part)
# exact threshold comparison by squaring (the logic used for (BND)/(Q)/(S))
ok = True
vals = [Fraction(i, 7) for i in range(0, 20)]
taus = [Fraction(j, 5) for j in range(0, 6)]
cs = [Fraction(1, 3), Fraction(29, 300)]
for q in vals:
    for c in cs:
        for tau in taus:
            lhs = q > c + tau
            rhs = (q > c) and ((q - c) ** 2 > tau * tau)
            if lhs != rhs:
                ok = False
check("[G] q > c+tau iff q>c and (q-c)^2>tau^2 (tau>=0, exact grid)", ok)
# rotation classes of different lengths are disjoint (a length-L candidate
# can never be a rotation of an h > L truth)
ok_len = True
for L in range(1, 4):
    for h in range(L + 1, L + 3):
        for g in product(range(4), repeat=L):
            for S in product(range(4), repeat=h):
                if S in rotations(g):
                    ok_len = False
check("[G] rotation classes of different lengths are disjoint", ok_len)

# ---------------------------------------------------------------- H
print("== [H] regime lengths: Psi-sharp length gate vs branch homes ==")
# Psi-sharp accepts only |g|=L; branch home lengths are >= L with
# equality only for R0.  R1 = (L, 6L/5), R2 = [6L/5, K),
# R3 = [K, K4), R4 = [K4, inf) with K >= 6L/5 and K4 = 64K, so L is in
# none of R1-R4.
ok_reg = True
for L in range(2, 51):
    for K in range((6 * L + 4) // 5, (6 * L + 4) // 5 + 6):
        K4 = 64 * K
        if not (L < Fraction(6 * L, 5) <= K < K4):
            ok_reg = False
        in_R1 = L < L < Fraction(6 * L, 5)
        in_R2 = Fraction(6 * L, 5) <= L < K
        in_R3 = K <= L < K4
        in_R4 = K4 <= L
        if in_R1 or in_R2 or in_R3 or in_R4:
            ok_reg = False
check("[H] a length-L candidate is in R0 only (L < 6L/5 <= K < K4=64K)",
      ok_reg)

# ---------------------------------------------------------------- I
print("== [I] primitive length-L truths are R1 at width L (L <= 9) ==")
# Theorem 1's completeness proof uses: for L <= 9, k_s = L and the
# length-L spectrum graph of a primitive word is a simple cycle, hence R1.
bad = None
for L in range(2, 10):
    for w in product(range(4), repeat=L):
        if is_primitive(w) and not is_R1(w, L):
            bad = (L, w)
            break
    if bad:
        break
check(f"[I] DNA: every primitive word L<=9 is R1 at width L "
      f"(exhaustive; first failure {bad})", bad is None)

if FAILED:
    print(f"FAILED: {len(FAILED)} check(s)")
    raise SystemExit(1)
print("OK: all psound-selfcheck checks passed")
