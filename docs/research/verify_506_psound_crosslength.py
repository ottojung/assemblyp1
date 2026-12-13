#!/usr/bin/env python3
"""Exact finite verifier for the repaired psound-crosslength-506.md (#506, M2, O7).

Standard library only.  Every decision is an integer or Fraction
comparison; there is no floating point anywhere in this file.  The
script checks finite arithmetic and finite instances only; it does not
check any analytical proof.  Labels say for each block whether the
check is (i) exact constant arithmetic transcribing a proved inequality
or (ii) an exact finite instance / counterexample recomputation.

The note was repaired after the independent audit
(psound-crosslength-audit-506.md).  Block [E] contains the audit's
counterexample as a regression test: the raw noisy frequency is biased,
the deconvolved one is not.
"""
from fractions import Fraction
from itertools import product

FAILED = []


def check(label, cond):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILED.append(label)


def ln2_bracket(terms=40):
    """69/100 < ln 2 < 7/10 by the atanh(1/3) series with geometric tail."""
    x = Fraction(1, 3)
    partial = Fraction(0)
    for k in range(terms):
        partial += x ** (2 * k + 1) / (2 * k + 1)
    lower = 2 * partial
    k = terms
    term = 2 * x ** (2 * k + 1) / (2 * k + 1)
    tail = term / (1 - x * x)
    return lower, lower + tail


def ln_bounds(x, terms=60):
    """Certified lower/upper bounds for ln x, x >= 2 (atanh series)."""
    def small(y):
        z = Fraction(y - 1, y + 1)
        partial = Fraction(0)
        for k in range(terms):
            partial += z ** (2 * k + 1) / (2 * k + 1)
        low = 2 * partial
        k = terms
        term = 2 * z ** (2 * k + 1) / (2 * k + 1)
        return low, low + term / (1 - z * z)
    x = Fraction(x)
    shifts = 0
    while x > 5:
        x /= 2
        shifts += 1
    lo, hi = small(x)
    lo2, hi2 = small(2)
    return lo + shifts * lo2, hi + shifts * hi2


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def is_primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and all(w[i] == w[i % d] for i in range(n)):
            return False
    return True


def count_pattern(w, offsets, pattern):
    n = len(w)
    return sum(1 for x in range(n)
               if all(w[(x + t) % n] == c for t, c in zip(offsets, pattern)))


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def pair_matrix(w):
    m = {}
    n = len(w)
    for x in range(n):
        key = (w[x], w[(x + 1) % n])
        m[key] = m.get(key, 0) + 1
    return m


def kgram_matrix(w, k):
    m = {}
    n = len(w)
    for x in range(n):
        key = tuple(w[(x + j) % n] for j in range(k))
        m[key] = m.get(key, 0) + 1
    return m


LETTERS = "ACGT"
Kmatch, Kmis = Fraction(19, 20), Fraction(1, 60)


def Ksub(a, b):
    return Kmatch if a == b else Kmis


def Kinv(a, b):
    return (Fraction(15, 14) if a == b else Fraction(0)) - Fraction(1, 56)


# ---------------------------------------------------------------- A
print("== [A] ln 2 bracket by the atanh(1/3) series (exact Fractions) ==")
lo, hi = ln2_bracket()
check("[A] ln2 > 69/100", lo > Fraction(69, 100))
check("[A] ln2 < 7/10", hi < Fraction(7, 10))

# ---------------------------------------------------------------- B
print("== [B] gap lemma: |D(S)/h - D(g)/m| is 0 or >= 1/lcm(h,m) ==")
zero_gap_cross = []
checked = 0
for h in range(2, 7):
    for m in range(2, 7):
        for S in ("".join(p) for p in product("AC", repeat=h)):
            for g in ("".join(p) for p in product("AC", repeat=m)):
                lcm = h * m // gcd(h, m)
                for r in (1, 2):
                    for offsets in product(range(0, min(h, m, 3)), repeat=r):
                        if len(set(offsets)) != r:
                            continue
                        for pattern in product("AC", repeat=r):
                            ds = count_pattern(S, offsets, pattern)
                            dg = count_pattern(g, offsets, pattern)
                            diff = Fraction(ds, h) - Fraction(dg, m)
                            checked += 1
                            if diff != 0:
                                assert abs(diff) >= Fraction(1, lcm), (S, g, offsets, pattern)
                            elif h != m:
                                zero_gap_cross.append((S, g, r, offsets, pattern))
check(f"[B] {checked} exact cross checks over binary words h,m = 2..6, r <= 2, no violation", True)
check("[B] zero gaps with h != m exist (the gap is not a separation by itself)",
      len(zero_gap_cross) > 0)

# ---------------------------------------------------------------- C
print("== [C] L=2 proportional example: q_S = q_g with h != m, both primitive ==")
S4 = "AACC"
G8 = "AAACCCAC"
check("[C] |S| = 4, |g| = 8", (len(S4), len(G8)) == (4, 8))
check("[C] S primitive", is_primitive(S4))
check("[C] g primitive", is_primitive(G8))
ps, pg = pair_matrix(S4), pair_matrix(G8)
check("[C] pair multiset of g is exactly twice that of S",
      all(pg.get(k, 0) == 2 * v for k, v in ps.items()) and
      all(ps.get(k, 0) * 2 == v for k, v in pg.items()))
check("[C] hence q_S = q_g exactly (L = 2: q = K^{tensor 2} on the pair multiset / length)",
      all(Fraction(pg.get(k, 0), 8) == Fraction(ps.get(k, 0), 4) for k in set(ps) | set(pg)))
fibre = []
for w in ("".join(p) for p in product("ACGT", repeat=4)):
    if pair_matrix(w) == ps:
        fibre.append(w)
check("[C] the length-2 spectrum fibre of S is exactly its rotation class",
      set(fibre) == rotations(S4))

# ---------------------------------------------------------------- D
print("== [D] order-2 normalised spectrum does not determine the length ==")
check("[D] S and g above have equal normalised order-2 spectra despite h != m",
      all(Fraction(ps.get(k, 0), len(S4)) == Fraction(pg.get(k, 0), len(G8))
          for k in set(ps) | set(pg)))
check("[D] their normalised order-3 spectra differ (so the first differing order is 3 here)",
      {k: Fraction(v, 4) for k, v in kgram_matrix(S4, 3).items()} !=
      {k: Fraction(v, 8) for k, v in kgram_matrix(G8, 3).items()})

# ---------------------------------------------------------------- E
print("== [E] R-1: the raw noisy mean is biased; the deconvolved mean is not ==")
# The audit's regression instance: S = AACC, L = k = 2, w = AA.
pairs = [(S4[i], S4[(i + 1) % 4]) for i in range(4)]
noisy_AA = sum(Ksub(u, "A") * Ksub(v, "A") for (u, v) in pairs) / 4
check("[E] E[P_hat(AA)] = 841/3600 (the audit's exact counterexample, regression)",
      noisy_AA == Fraction(841, 3600))
check("[E] D_AA(S)/h = 1/4 and the bias is 59/3600",
      Fraction(ps[("A", "A")], 4) == Fraction(1, 4) and Fraction(1, 4) - noisy_AA == Fraction(59, 3600))
check("[E] K K^{-1} = I on the four letters",
      all(sum(Ksub(a, c) * Kinv(c, b) for c in LETTERS) == (1 if a == b else 0)
          for a in LETTERS for b in LETTERS))
check("[E] max absolute column sum of K^{-1} is 31/28",
      max(sum(abs(Kinv(c, b)) for c in LETTERS) for b in LETTERS) == Fraction(31, 28))
# E[P_dec(AA)] = sum_u c(AA,u) Q(u), Q(u) = sum_v K^{tensor 2}(u,v) p(v)
dec_AA = Fraction(0)
for u2 in product(LETTERS, repeat=2):
    Q = sum(Ksub(u2[0], v[0]) * Ksub(u2[1], v[1]) for v in pairs) / 4
    dec_AA += Kinv("A", u2[0]) * Kinv("A", u2[1]) * Q
check("[E] E[P_dec(AA)] = 1/4 (unbiased after deconvolution)", dec_AA == Fraction(1, 4))
check("[E] variance inflation (31/28)^18 < 7", (Fraction(31, 28)) ** 18 < 7)
check("[E] range (31/28)^9 < 3", (Fraction(31, 28)) ** 9 < 3)
check("[E] Q_S(AA) <= 1, hence Var(P_hat(AA)) <= 1/n", noisy_AA <= 1)

# ---------------------------------------------------------------- F
print("== [F] Theorem D constants (deconvolved statistic, U >= L, spread, G' = 2^23; R-8) ==")
Gp = 2 ** 23
C0 = 2 ** 60
cB = Fraction(1, 52500)
check("[F] C0 cB >= G' (so B <= U at n >= C0 N*, B > L)", C0 * cB >= Gp)
# R-8 (re-audit): correct Bernstein exponent on the spread slice is
# >= G'u/960 in one case (per-read variance < 7/L); the 3a21e718
# two-case split used the mean variance 7/n as a per-read variance.
check("[F] spread denominator 14/L + 1/(8U^2) <= 15/L for U>=L (grid incl. 2^30)",
      all(Fraction(14, L) + Fraction(1, 8 * U * U) <= Fraction(15, L)
          for (L, U) in [(2, 2), (3, 7), (100, 100), (999, 5000), (2 ** 30, 2 ** 30)]))
check("[F] spread exponent G'u/960 >= (u+19) ln2 at u=3 (using ln2 < 7/10) and slope G'/960 > 7/10",
      Fraction(Gp * 3, 960) >= 22 * Fraction(7, 10) and Fraction(Gp, 960) > Fraction(7, 10))
check("[F] the same spread bound already holds with G' = 2^20 (constant not tight)",
      Fraction(2 ** 20 * 3, 960) >= 22 * Fraction(7, 10)
      and Fraction(2 ** 20, 960) > Fraction(7, 10))
check("[F] 2 tau = 1/(4U^2) < 1/U^2", Fraction(2, 8) < 1)
check("[F] B <= U implies 1/(B U) >= 1/U^2", all(Fraction(1, b * uu) >= Fraction(1, uu * uu)
                                                 for b in range(2, 50) for uu in range(b, 60)))
check("[F] delta conversion: 2^63 >= 5 * 2^60", 2 ** 63 >= 5 * 2 ** 60)
# ti = ceil(max(3,t)): 2^-ti <= 2^-t and ti <= t+1, exactly on a grid of t
ok_delta = True
for num, den in [(3, 1), (7, 2), (25, 8), (1000, 1), (2 ** 40, 3)]:
    t = Fraction(num, den)
    ti = max(3, -((-t.numerator) // t.denominator))  # ceil(t) since t >= 3 here
    # 2^-ti <= 2^-t  iff  ti >= t  iff  ti * den >= num  (no huge powers formed)
    ok_delta &= (ti * den >= num) and ti <= t + 1
check("[F] ti = ceil(t): 2^-ti <= 2^-t and ti <= t+1", ok_delta)
# the missing U >= L is not forced by the imports: X5(3) lower bound at L = 1000
Lq = 1000
lnlo, lnhi = ln_bounds(Lq)
check("[F] certified ln 1000 bounds", Fraction(69, 10) < lnlo and lnhi < 7)
n_low = C0 * Fraction(1, 10 ** 8) * Lq * (3 + lnlo)
check("[F] at L = 1000, u = 3, n = C0 10^-8 L(u + ln L) gives U < L (n < G' L^3 u)",
      n_low < Gp * Lq ** 3 * 3)

# ---------------------------------------------------------------- G
print("== [G] R-5: Proposition E's exact constants (raw statistic only) ==")
f_match, f_mis = Fraction(19, 20), Fraction(1, 60)


def pair_count_moments(S, L):
    """Exact E and E[X^2] of the number of adjacent AA pairs in a length-L read."""
    h = len(S)
    f = {c: (f_match if c == "A" else f_mis) for c in "ACGT"}
    EX = Fraction(0)
    EX2 = Fraction(0)
    for p in range(h):
        for j in range(L - 1):
            EX += f[S[(p + j) % h]] * f[S[(p + j + 1) % h]]
            for j2 in range(L - 1):
                positions = {j: S[(p + j) % h], j + 1: S[(p + j + 1) % h],
                             j2: S[(p + j2) % h], j2 + 1: S[(p + j2 + 1) % h]}
                prod = Fraction(1)
                for c in positions.values():
                    prod *= f[c]
                EX2 += prod
    return EX / h, EX2 / h


delta_exact = f_match ** 2 - f_mis ** 2
c2 = delta_exact ** 2 / 16
grid = []
for m in range(2, 11):
    for L in range(2, min(m, 9) + 1):
        S = "A" * m + "C" * (m + 1)
        EX, EX2 = pair_count_moments(S, L)
        grid.append((m, L, EX2 - EX * EX))
check("[G] exact Var(X) >= (1/16)(L-1)^2 Delta^2 on the grid m = 2..10, L = 2..min(m,9)",
      all(v >= Fraction(1, 16) * (L - 1) ** 2 * delta_exact ** 2 for (m, L, v) in grid))
check("[G] Delta = 3248/3600, not 3249/3600 (the first version forgot (1/60)^2)",
      delta_exact == Fraction(3248, 3600) and delta_exact != Fraction(3249, 3600))
check("[G] c2 = (3248/3600)^2/16 = 41209/810000", c2 == Fraction(41209, 810000))
check("[G] Var(P_hat) <= 1/(4n) always, so L/(100n) fails for L > 25 (exact at L = 100)",
      Fraction(1, 4) < Fraction(100, 100))
Lbig = 2 ** 22
bound = Fraction(2 ** 20 * 3, 8 * c2 * Lbig)
check("[G] raw exponent bound at L = 2^22, u = 3, G' = 2^20 is 151875/82418 < 8*(69/100)",
      bound == Fraction(151875, 82418) and bound < Fraction(8 * 69, 100))
req = 8 * Lbig * c2 * 8 * Fraction(69, 100) / 3
check("[G] required ceiling constant 3975390691328/1265625 > 2^20",
      req == Fraction(3975390691328, 1265625) and req > 2 ** 20)
check("[G] V0 = L c2 differs from the first version's L/100 and the verifier's 3L/20",
      c2 != Fraction(1, 100) and c2 != Fraction(3, 20))

# ---------------------------------------------------------------- H
print("== [H] R-6: Proposition H's boundary is L >= 2172 ==")
lam4 = Fraction(14, 15) ** 4


def ratio(L):
    B = 2 * L
    n = C0 * cB * B ** 4 * 3 / L
    tau2 = Fraction(18, 10) * L ** 3 * 5 / n
    q = Fraction(2, B * B)
    return lam4 * q * q / tau2


first = next(L for L in range(2, 10 ** 5) if ratio(L) < 1)
check("[H] first L with ratio < 1 is 2172 (not 2151)", first == 2172)
check("[H] ratio > 1 at L = 2171, so 'L > 2150' is not exact", ratio(2171) > 1)

# ---------------------------------------------------------------- I
print("== [I] R-7: Section 5.1 is missing a factor 1/L ==")
bound_L = C0 * cB * 2 * (Fraction(14, 15) ** 2)
check("[I] n KL >= C0 cB 2 lambda^2 u / L, so u needs L <= C0 cB 2 lambda^2",
      bound_L == Fraction(16140901064495857664, 421875))
check("[I] 2^45 < C0 cB 2 lambda^2 < 2^46 (exact threshold ~ 3.83e13)",
      2 ** 45 < bound_L < 2 ** 46)
check("[I] the chain without /L fails at L = 2^46", bound_L < 2 ** 46)

# ---------------------------------------------------------------- J
print("== [J] Theorem F: the identity holds; the KEY-L pairing needs Dmax/PER-S ==")


def Cpair(w, t, a, b=None):
    n = len(w)
    if b is None:
        b = a
    return sum(1 for x in range(n) if w[x] == a and w[(x + t) % n] == b)


def letter_count(w, a):
    return sum(1 for c in w if c == a)


def window_var(w, L, a):
    n = len(w)
    cnt = [sum(1 for i in range(L) if w[(x + i) % n] == a) for x in range(n)]
    mean = Fraction(L * letter_count(w, a), n)
    return sum((c - mean) ** 2 for c in cnt) / n


def lagmat(w, s, a, b):
    n = len(w)
    return Fraction(sum(1 for x in range(n) if w[x] == a and w[(x + s) % n] == b), n)


def Dmax_spectrum(S, g, L):
    """Guard-long Dmax extended to |g| != L (compare S at lag h-L+s with g at lag s)."""
    h, m = len(S), len(g)
    g0 = h - L
    return max(abs(lagmat(S, g0 + s, a, b) - lagmat(g, s, a, b))
               for s in range(1, L) for a in LETTERS for b in LETTERS)


instances = 0
ok_identity = True
for h in range(2, 7):
    for m in range(2, 7):
        for S in ("".join(p) for p in product("AC", repeat=h)):
            for g in ("".join(p) for p in product("AC", repeat=m)):
                if not all(Fraction(letter_count(S, a), h) == Fraction(letter_count(g, a), m)
                           for a in "AC"):
                    continue
                for L in range(2, min(h, m) + 1):
                    for a in "AC":
                        dvar = window_var(S, L, a) - window_var(g, L, a)
                        nt = [m * Cpair(S, t, a) - h * Cpair(g, t, a) for t in range(1, L)]
                        rhs = Fraction(2, h * m) * sum((L - t) * nt[t - 1] for t in range(1, L))
                        instances += 1
                        ok_identity &= (dvar == rhs)
                        if dvar != 0:
                            ok_identity &= abs(dvar) >= Fraction(2, h * m)
check(f"[J] {instances} exact instances of DeltaVar = 2 sum (L-t) n_t/(hm) and the quantum",
      ok_identity)
# the pairing n_{L-t} = n_t is NOT implied by g's symmetry alone
S6, g4, L4 = "AAACCC", "AACC", 4
nt4 = [L4 * Cpair(S6, t, "A") - len(S6) * Cpair(g4, t, "A") for t in range(1, L4)]
check("[J] counterexample to 'cyclic symmetry of g gives n_{L-t} = n_t': n_1 = 2, n_3 = -6",
      nt4[0] == 2 and nt4[2] == -6)
check("[J] that counterexample is outside KEY-L's hypothesis (Dmax > 1/(2h))",
      Dmax_spectrum(S6, g4, L4) > Fraction(1, 2 * len(S6)))
# under Dmax < 1/(2h) the pairing holds (PER-S), and the factor is 1/h, not L/h^2
Sb, gb, Lb, ab = "AAACACCACC", "AACACC", 6, "A"
ntb = [Lb * Cpair(Sb, t, ab) - len(Sb) * Cpair(gb, t, ab) for t in range(1, Lb)]
dvar = window_var(Sb, Lb, ab) - window_var(gb, Lb, ab)
check("[J] Dmax instance satisfies Dmax = 1/30 < 1/(2h) = 1/20",
      Dmax_spectrum(Sb, gb, Lb) == Fraction(1, 30))
check("[J] under Dmax the pairing n_{L-t} = n_t holds on the diagonal",
      all(ntb[t - 1] == ntb[Lb - t - 1] for t in range(1, Lb)))
check("[J] DeltaVar = (1/h) sum n_t = 3/5, and (L/h^2) sum n_t = 9/25 is different",
      dvar == Fraction(1, len(Sb)) * sum(ntb)
      and dvar == Fraction(3, 5)
      and dvar != Fraction(Lb, len(Sb) ** 2) * sum(ntb))

# ---------------------------------------------------------------- K
print("== [K] Proposition G: a primitive zero instance at |g| > L ==")
check("[K] Var_t^S(C_a) = Var_t^g(C_a) for every a at L = 2 (exact)",
      all(window_var(S4, 2, a) == window_var(G8, 2, a) for a in LETTERS))
check("[K] both primitive, p equal",
      is_primitive(S4) and is_primitive(G8)
      and all(Fraction(letter_count(S4, a), 4) == Fraction(letter_count(G8, a), 8) for a in LETTERS))
check("[K] Dmax(S,g) = 0 in the extended definition", Dmax_spectrum(S4, G8, 2) == 0)

# ---------------------------------------------------------------- L
print("== [L] Section 5.3: the noisy Hellinger factor (28/31)^{2k} ==")
check("[L] spread sqrt-form: (28/31)^36 C0 cB G' / 64 >= 1",
      (Fraction(28, 31)) ** 36 * C0 * cB * Gp / 64 >= 1)
check("[L] (value only; the C0 cB form needs m <= B) (28/31)^18 C0 cB / 8 >= 1",
      (Fraction(28, 31)) ** 18 * C0 * cB / 8 >= 1)
# with p_max <= 1 the exponent bound is (28/31)^18 sqrt(C0 cB G') u/(8L); at L = 2^30
# it is below u.  The square of the ratio to u is (28/31)^36 C0 cB G' / (64 L^2).
ratio2 = (Fraction(28, 31)) ** 36 * C0 * cB * Gp / 64
check("[L] with p_max <= 1 the bound is below u at L = 2^30 (ratio^2 < 1)",
      ratio2 < Fraction((2 ** 30) ** 2))
ok = True
for pn, pd in [(1, 10), (1, 3), (7, 10), (1, 2), (9, 10)]:
    for qn, qd in [(1, 10), (1, 3), (7, 10), (1, 2), (9, 10)]:
        p, q = Fraction(pn, pd), Fraction(qn, qd)
        pmax = max(p, q)
        gamma = abs(p - q)
        lhs = (p + q - gamma * gamma / (4 * pmax)) ** 2
        ok = ok and lhs >= 4 * p * q
check("[L] (sqrt p - sqrt p')^2 >= gamma^2/(4 p_max) on an exact grid", ok)

print()
if FAILED:
    print("FAILED:", FAILED)
    raise SystemExit(1)
print("OK: all psound-crosslength checks passed")
