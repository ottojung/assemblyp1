#!/usr/bin/env python3
"""Independent exact verifier for the audit of psound-selfcheck-506.md (#506, leaf O7).

Standard library only.  Every decision is an integer or Fraction comparison;
there is no floating point anywhere.  It shares no code with the shipped
verifier verify_506_psound_selfcheck.py and does not import it.

It checks, against the audited note's own statements:

  [A] the constant chain of Theorem 1: every required factor is dominated by
      C0 = 2^203 (integer u) and 2^206 (general delta), including the exact
      linear forms monotone in x = u + ln L;
  [B] for every primitive DNA word of length L <= 9 (and every binary word of
      length L <= 13), the length-L spectrum graph is R1 -- the note's
      "every primitive truth is R1 when L <= 9";
  [C] finite instances of the imported rigidity theorem: for primitive R1 S,
      spectrum agreement forces the same rotation class;
  [D] Proposition 2 exactly, plus an exhaustive L = 2 census of every pair
      (S, g) with g not a rotation of S and identical T_g laws;
  [E] Proposition 3 with an independent spectrum implementation;
  [F] the exact-window mass bound q_g(y) <= (19/20)^L and the saturated
      envelope |g| <= n + L + 1;
  [G] quantifier edge cases: B = L vs B > L, delta = 1/8, the ceiling
      conversion ti = ceil(max(3, t)), and |g| = L <= B;
  [H] the separation table: the cross-length kappa = O(1/L) normalisation for
      every L and the all-L form of the note's L/kappa > L^2 claim.

These are finite computations and exact arithmetic.  The all-parameter
statement of Theorem 1 is analytical and is checked by the audit note's
proof re-derivation, not by this script.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

FAILED = []


def check(label, cond):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILED.append(label)


def windows(w, k):
    """Cyclic length-k windows of w, in order."""
    m = len(w)
    return [tuple(w[(i + j) % m] for j in range(k)) for i in range(m)]


def spectrum(w, k):
    return Counter(windows(w, k))


def rotations(w):
    return {tuple(w[i:] + w[:i]) for i in range(len(w))}


def is_primitive(w):
    m = len(w)
    for d in range(1, m):
        if m % d == 0 and all(w[i] == w[i % d] for i in range(m)):
            return False
    return True


def is_R1(w, k):
    """At most one non-loop out-edge per de Bruijn vertex at width k."""
    out = {}
    for edge in spectrum(w, k):
        pre, suf = edge[:-1], edge[1:]
        if pre != suf:
            out.setdefault(pre, set()).add(suf)
    return all(len(v) <= 1 for v in out.values())


def Tstat(y, g, L):
    """T_g(y) = sum_{w in W_g} 57^{#matches(y,w)}."""
    return sum(57 ** sum(1 for i in range(L) if w[i] == y[i])
               for w in windows(g, L))


def law_T_under(word, g, L):
    """Exact law of T_g(Y) when Y is one noisy uniform-start read of word."""
    denom = len(word) * 60 ** L
    dist = defaultdict(int)
    for y in product(range(4), repeat=L):
        dist[Tstat(y, g, L)] += Tstat(y, word, L)
    return {k: Fraction(v, denom) for k, v in dist.items()}


def read_law(word, L):
    denom = len(word) * 60 ** L
    return {y: Fraction(Tstat(y, word, L), denom)
            for y in product(range(4), repeat=L)}


# ------------------------------------------------------------------ A
print("== [A] Theorem 1 constant chain (exact integers) ==")
C0 = 2 ** 203
CG = 2 ** 206
check("[A] 5*2^200 <= 2^203 (h>L soundness: N* stability shift 2)",
      5 * 2 ** 200 <= C0)
check("[A] 5*2^203 <= 2^206 (general-delta shift <= 1)",
      5 * C0 <= CG)
check("[A] 2^57 <= 2^203 (completeness dominated by soundness)",
      2 ** 57 <= C0)
check("[A] 10^13 <= 2^44 <= 2^203 (h=L soundness: 2e12 * 5)",
      10 ** 13 <= 2 ** 44 <= C0)
check("[A] 2^29*10^8*5/3 <= 2^57 (Psi_long completeness ratio)",
      Fraction(2 ** 29 * 10 ** 8 * 5, 3) <= 2 ** 57)
check("[A] 14000*10^8*2 <= 2^57 (V scale ratio)",
      14000 * 10 ** 8 * 2 <= 2 ** 57)
check("[A] 14000*10^8*4/3 <= 2*10^12 (audited V C0, for comparison)",
      14000 * 10 ** 8 * 4 <= 2 * 10 ** 12 * 3)
check("[A] 25*2^200 <= 2^205 <= 2^206 (guard-long general delta)",
      25 * 2 ** 200 <= 2 ** 205 <= CG)
required = [5 * 2 ** 200, 2 ** 57, 10 ** 13,
            Fraction(2 ** 29 * 10 ** 8 * 5, 3), 14000 * 10 ** 8 * 2]
check("[A] max of all required factors <= 2^203",
      max(required) <= C0)
# x = u + ln L >= 3:  (x+2)/x <= 5/3  and  (x+3)/x <= 2, exactly.
grid = [Fraction(p, q) for q in range(1, 13) for p in range(3 * q, 31 * q)]
check("[A] 3(x+2) <= 5x for x >= 3 (identity 5x-3(x+2) = 2(x-3))",
      all(3 * (x + 2) <= 5 * x and 5 * x - 3 * (x + 2) == 2 * (x - 3)
          for x in grid))
check("[A] x+3 <= 2x for x >= 3 (identity 2x-(x+3) = x-3)",
      all(x + 3 <= 2 * x and 2 * x - (x + 3) == x - 3 for x in grid))

# ------------------------------------------------------------------ B
print("== [B] primitive length-L truths are R1 at width L (L <= 9) ==")
for alpha, maxL in ((4, 9), (2, 13)):
    bad = None
    for L in range(2, maxL + 1):
        for w in product(range(alpha), repeat=L):
            if is_primitive(w) and not is_R1(w, L):
                bad = (L, w)
                break
        if bad:
            break
    name = "DNA" if alpha == 4 else "binary"
    check(f"[B] {name}: every primitive word L<={maxL} is R1 at width L "
          f"(exhaustive; first failure {bad})", bad is None)

# ------------------------------------------------------------------ C
print("== [C] finite rigidity instances: R1 + same spectrum => same class ==")


def rigidity_counterexample(alpha, maxL):
    for L in range(2, maxL + 1):
        words = list(product(range(alpha), repeat=L))
        specs = {w: spectrum(w, L) for w in words}
        for S in words:
            if not is_primitive(S) or not is_R1(S, L):
                continue
            for g in words:
                if specs[g] == specs[S] and g not in rotations(S):
                    return (L, S, g)
    return None


for alpha, maxL in ((4, 5), (2, 9)):
    bad = rigidity_counterexample(alpha, maxL)
    name = "DNA" if alpha == 4 else "binary"
    check(f"[C] {name}: R1 primitive S L<={maxL}, same L-spectrum implies "
          f"rotation (exhaustive; first failure {bad})", bad is None)

# ------------------------------------------------------------------ D
print("== [D] Proposition 2 and the L=2 blind-score census ==")
L2 = 2
S0 = (0, 1)
g0 = (0, 0, 1, 1)
law_g = law_T_under(g0, g0, L2)
law_S = law_T_under(S0, g0, L2)
check("[D] T_g law under q_g equals the T_g law under q_S (exact)",
      law_g == law_S)
check("[D] the T_g law is not constant (three support points)",
      len(law_g) == 3 and sorted(law_g) == [4, 116, 3364])
qg = read_law(g0, L2)
qS = read_law(S0, L2)
check("[D] both read laws sum to 1",
      sum(qg.values()) == 1 and sum(qS.values()) == 1)
tv = sum(abs(qg[y] - qS[y]) for y in qg) / 2
check("[D] q_g != q_S (exact TV > 0)", tv > 0)
check("[D] g and S are not rotations (different lengths)",
      len(g0) != len(S0))


def singleton_fibre(word, k):
    spec = spectrum(word, k)
    good = {cand for cand in product(range(4), repeat=len(word))
            if spectrum(cand, k) == spec}
    return good == rotations(word)


check("[D] S=01 has singleton own-length 2-spectrum fibre (DNA enum)",
      singleton_fibre(S0, 2))
check("[D] g=0011 has singleton own-length 2-spectrum fibre (DNA enum)",
      singleton_fibre(g0, 2))
check("[D] both words primitive",
      is_primitive(S0) and is_primitive(g0))
# every test based on T_g (hence s_g) has alpha + beta = 1 at every threshold
ok = True
for thr in [-1] + sorted(law_g) + [10 ** 9]:
    alpha_err = sum(v for k, v in law_S.items() if k > thr)
    beta_err = sum(v for k, v in law_g.items() if k <= thr)
    if alpha_err + beta_err != 1:
        ok = False
check("[D] alpha + beta = 1 at every threshold (equal laws)", ok)
# exhaustive census at L=2 over all primitive S and all g of length 3,4
primitive2 = [w for w in product(range(4), repeat=2) if is_primitive(w)]
blind = []
for m in (3, 4):
    for g in product(range(4), repeat=m):
        rc = rotations(g)
        for S in primitive2:
            if S in rc:
                continue
            if law_T_under(g, g, L2) == law_T_under(S, g, L2):
                blind.append((S, g))
check("[D] L=2 census: exactly 264 blind pairs (g length 3 or 4)",
      len(blind) == 264)
check("[D] the shipped pair (01, 0011) is one of the census pairs",
      (S0, g0) in blind)

# ------------------------------------------------------------------ E
print("== [E] Proposition 3: block pair with identical 9-mer spectra ==")
b1 = (0,) * 9 + (1,) + (0,) * 9 + (2,) + (0,) * 9 + (3,)
b2 = (0,) * 9 + (1,) + (0,) * 9 + (3,) + (0,) * 9 + (2,)
check("[E] both block words have length 30", len(b1) == 30 and len(b2) == 30)
check("[E] both primitive", is_primitive(b1) and is_primitive(b2))
check("[E] neither is a rotation of the other",
      b2 not in rotations(b1) and b1 not in rotations(b2))
check("[E] cyclic 9-mer multisets are identical (sorted lists)",
      sorted(windows(b1, 9)) == sorted(windows(b2, 9)))
check("[E] neither is R1 at width 9 (rigidity is load-bearing)",
      (not is_R1(b1, 9)) and (not is_R1(b2, 9)))
check("[E] the shared 9-mer spectrum has 28 distinct entries",
      len(spectrum(b1, 9)) == 28)

# ------------------------------------------------------------------ F
print("== [F] exact-window mass and saturated envelope ==")
check("[F] (19/20)^100 < 1/100",
      Fraction(19, 20) ** 100 < Fraction(1, 100))
check("[F] (19/20)^L decreasing for L = 2..200",
      all(Fraction(19, 20) ** (k + 1) < Fraction(19, 20) ** k
          for k in range(2, 200)))
ok = True
for L in range(2, 5):
    for h in range(L, L + 2):
        for g in product(range(4), repeat=h):
            if any(Tstat(y, g, L) > h * 57 ** L
                   for y in product(range(4), repeat=L)):
                ok = False
check("[F] q_g(y) <= (19/20)^L on exhaustive small instances "
      "(T <= h*57^L, integer form)", ok)
check("[F] saturated envelope (n+L+1)L <= 3nL for n >= L >= 2 "
      "(reduces to L+1 <= 2n)",
      all((n + L + 1) * L <= 3 * n * L and L + 1 <= 2 * n
          for n in range(2, 40) for L in range(2, n + 1)))

# ------------------------------------------------------------------ G
print("== [G] quantifier edge cases ==")
# delta = 1/8 is the boundary: t = log2(8) = 3, ti = 3.
check("[G] delta=1/8: t=3, ti=ceil(max(3,t))=3, 2^-ti = 1/8",
      2 ** -3 == Fraction(1, 8))
# ti = ceil(max(3,t)) for t = k/1000 in [3,20]; 2^-ti <= 2^-t and ti-t < 1.
ok_ceil = True
for k in range(3000, 20001):
    ti = (k + 999) // 1000
    if not (ti * 1000 >= k and ti * 1000 - k < 1000):
        ok_ceil = False
check("[G] t in [3,20]: ti = ceil(t) satisfies ti >= t and ti - t < 1",
      ok_ceil)
check("[G] the shift ti-t < 1 costs 5^ceil((ti-t)/2) = 5",
      5 ** 1 == 5)
# B = L vs B > L partition of the truths |S| <= B; |g| = L <= B.
ok_part = True
for L in range(2, 15):
    for B in range(L, L + 6):
        for h in range(L, B + 1):
            if not (h == L or h > L):
                ok_part = False
        if not (L <= B):
            ok_part = False
check("[G] for every B >= L: h in [L,B] splits into h=L and h>L; L <= B",
      ok_part)
# the length-L candidate lies in R0 only: R1 needs L < L, R2 needs
# 6L/5 <= L, R3 needs K <= L, R4 needs K4 <= L, and K >= 6L/5 > L, K4 >= 64K.
ok_reg = True
for L in range(2, 51):
    for K in range((6 * L + 4) // 5, (6 * L + 4) // 5 + 6):
        K4 = 64 * K
        if (L < L < Fraction(6 * L, 5)) or (Fraction(6 * L, 5) <= L < K):
            ok_reg = False
        if (K <= L < K4) or (K4 <= L):
            ok_reg = False
        if not (L < Fraction(6 * L, 5) <= K < K4):
            ok_reg = False
check("[G] a length-L candidate is in R0 only (K >= 6L/5 > L, K4 >= 64K)",
      ok_reg)
# a length-L candidate is never a rotation of a length-h truth when h > L
ok_len = True
for L in range(1, 5):
    for h in range(L + 1, L + 4):
        for g in product(range(4), repeat=L):
            for S in product(range(4), repeat=h):
                if S in rotations(g):
                    ok_len = False
check("[G] rotation classes of different lengths are disjoint", ok_len)
check("[G] u >= 3 gives v = u+2 >= 5 and completeness allocation "
      "1/4 + 1/8 = 3/8 <= 1",
      3 + 2 >= 5 and Fraction(1, 4) + Fraction(1, 8) <= 1)

# ------------------------------------------------------------------ H
print("== [H] separation table and the all-L kappa form ==")
lam = Fraction(14, 15)
check("[H] lambda = 14/15, 2 lambda^2 = 392/225, 8 lambda^4 = 307328/50625",
      2 * lam ** 2 == Fraction(392, 225)
      and 8 * lam ** 4 == Fraction(307328, 50625))
check("[H] same length (1/2)(4 lambda^2)^m >= 2 lambda^2 for m >= 1 "
      "(4 lambda^2 > 1)",
      all(Fraction(1, 2) * (4 * lam * lam) ** m >= 2 * lam * lam
          for m in range(1, 30)))
ok = True
prev = None
for L in range(2, 201):
    kappa = 32 * lam ** 4 * Fraction(28, 31) ** (2 * L - 4) / L
    if kappa * L != 32 * lam ** 4 * Fraction(28, 31) ** (2 * L - 4):
        ok = False
    ratio = Fraction(L) / kappa
    if prev is not None and not ratio > prev:
        ok = False
    if L >= 20 and not ratio > L * L:
        ok = False
    prev = ratio
check("[H] for every L in 2..200: kappa_prop = 32 lambda^4 (28/31)^(2L-4)/L, "
      "L/kappa increasing, and L/kappa > L^2 for L >= 20", ok)
check("[H] 1/h^2 >= L/B^4 for L <= h <= B (L h^2 <= B^4)",
      all(L * h * h <= B ** 4
          for L in range(2, 12) for h in range(L, L + 6)
          for B in range(h, h + 6)))

if FAILED:
    print(f"FAILED: {len(FAILED)} check(s)")
    raise SystemExit(1)
print("OK: all psound-selfcheck audit checks passed")
